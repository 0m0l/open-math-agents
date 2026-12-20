import OMAStatements.S_mo_304388
open Algebra.IsIntegral renaming isIntegral → 𝓯
open Complex renaming norm_real → 𝓜,continuous_ofReal → 𝔃,norm_natCast → 𝔴,norm_intCast → 𝔵,reCLM → 𝕛,ext → 𝕦,ofRealCLM → 𝕴,ofReal → 𝕻,zero_re → Ğ,ofReal_sum → ğ,ofReal_pow → Ġ,ofReal_mul → ġ,ofReal_injective → Ģ,ofReal_eq_zero → ģ,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le → Ĥ,imCLM → ĥ,im → Ħ,continuous_conj → ħ,conj_ofReal → Ĩ,abs_re_le_norm → ĩ
open Filter renaming eventuallyEq_of_mem → 𝔁
open Finset renaming mem_filter → 𝒪,sum_congr → 𝒰,range → 𝒱,univ → 𝒲,mem_univ → 𝒳,mem_Ico → 𝒸,Ico → 𝓋,mem_range → 𝓐,prod_ne_zero_iff → 𝓡,mem_erase → 𝓧,mem_powersetCard → 𝓩,sum_eq_zero → 𝓭,sum_le_sum → 𝓱,prod_congr → 𝓲,mem_image → 𝓵,card_image_of_injective → 𝓷,prod_bij → 𝓹,sum_mul → 𝓿,card_le_card → 𝔇,mem_attach → 𝔖,card_biUnion_le → 𝔗,sum_eq_single → 𝔟,exists_subset_card_eq → 𝔣,sum_ite_eq' → 𝔧,mem_biUnion → 𝔨,orderEmbOfFin_mem → 𝔫,dvd_prod_of_mem → 𝔮,prod_pos → 𝔯,card_fin → 𝔰,sum_range_succ → 𝔳,prod_filter_mul_prod_filter_not → 𝔹,subset_univ → 𝕁,mul_sum → 𝕚,prod_mul_distrib → 𝕡,prod_eq_zero_iff → 𝕢,sum_add_distrib → 𝕥,prod_eq_zero → 𝕯,finite_toSet → 𝕰,card_attach → 𝕳,sup_lt_iff → 𝕵,sum_nonneg → 𝕶,prod_const → 𝕷,mem_coe → 𝕿,le_sup → 𝖃,sum_apply → ı,sdiff_eq_empty_iff_subset → Ĳ,prod_le_prod → ĳ,prod_ite → Ĵ,prod_inv_distrib → ĵ,prod_image → Ķ,prod_dvd_prod_of_subset → ķ,prod_const_one → ĸ,offDiag_card → Ĺ,nonempty_iff_ne_empty → ĺ,mul_prod_erase → Ļ,mem_union → ļ,mem_toList → Ľ,mem_sdiff → ľ,mem_offDiag → Ŀ,mem_Ioi → ŀ,ext_iff → Ł,exists_lt_card_fiber_of_mul_lt_card_of_maps_to → ł,eq_of_subset_of_card_le → Ń,disjoint_left → ń,card_univ → Ņ,card_union_of_disjoint → ņ,card_range → Ň,card_pos → ň,card_image_of_injOn → ŉ,card_filter_le → Ŋ,card_erase_of_mem → ŋ,card_bij → Ō
open Function renaming Injective → 𝓖,comp_apply → 𝔸,Surjective → 𝕪,iterate_succ_apply' → Ĝ
open Int renaming castRingHom → 𝒦,cast_sum → 𝔉,cast_injective → 𝔓,cast_pow → 𝔚,cast_mul → 𝔛,cast_zero → 𝔭,cast_natCast → 𝕖,one_le_abs → 𝖇,isUnit_iff → 𝖈
open List renaming get_mem → 𝕬,mem_flatMap → 𝕾,mem_ofFn → 𝖆,ofFn → ŏ,mem_iff_get → Ő
open Matrix renaming vandermonde → 𝕲,map_apply → 𝕹,mulVec → 𝖂,one_mulVec → Ī,of_apply → ī,nonsing_inv_mul → Ĭ,mulVec_mulVec → ĭ,map_one → Į,map_mul → į,det_vandermonde → İ
open Multiset renaming length_toList → 𝓆,mem_toFinset → 𝓺,coe_toList → 𝔷,prod_coe → 𝕀,map_coe → 𝕊,exists_mem_of_ne_zero → 𝕌,toFinset_card_le → 𝕙,mem_toList → 𝕩,card_zero → 𝕮,prod_X_sub_C_coeff → Ė,ofList → ė,nodup_iff_count_le_one → Ę,map_map → ę,dvd_prod → Ě,coe_nodup → ě
open MvPolynomial renaming aeval → 𝓇,rename → 𝔜,esymmAlgHom → 𝔤,X → 𝔬,esymm → 𝔲,ringHom_ext → 𝕒,rename_X → 𝖌,rename_C → 𝖍,esymmAlgHom_surjective → 𝖎,aeval_esymm_eq_multiset_esymm → 𝖏,aeval_C → 𝖐,C → 𝖑
open Nat renaming cast_injective → 𝕍,mul_div_cancel' → 𝕸,lt_of_succ_le → 𝕽,lt_succ_iff → 𝖄,zero_le → 𝖉,mul_pos → 𝖊,cast_le → 𝖋
open Polynomial renaming C → 𝒜,evalRingHom → 𝒞,X → 𝒢,aeval → 𝒩,eval_map → 𝒬,sum_def → 𝒯,monomial → 𝒴,coe_mapRingHom → 𝒵,map_mul → 𝒶,coe_evalRingHom → 𝒷,map_C → 𝒹,coeff_monomial → 𝒻,eq_C_of_natDegree_eq_zero → 𝒽,coeff_map → 𝒾,mapRingHom → 𝒿,finsetSum_coeff → 𝓀,map_map → 𝓁,natDegree_le_of_dvd → 𝓂,leadingCoeff_ne_zero → 𝓃,natDegree_map_eq_of_injective → 𝓅,map_injective → 𝓊,natDegree_X_pow → 𝓌,eval_C → 𝓍,eval_mul → 𝓎,degree_eq_natDegree → 𝓏,ringHom_ext → 𝓒,eval_eq_sum → 𝓓,coeff_C_mul → 𝓔,coeff_eq_zero_of_natDegree_lt → 𝓗,natDegree_eq_zero_of_isUnit → 𝓘,coeff_X_pow → 𝓙,derivative_map → 𝓚,natDegree_sub_eq_left_of_natDegree_lt → 𝓛,mem_roots → 𝓠,mem_support_iff → 𝓣,natDegree_zero → 𝓥,derivative → 𝓦,eval_X → 𝓨,natDegree_C → 𝓪,C_mul → 𝓫,natDegree_C_mul → 𝓬,eval_finsetSum → 𝓮,monic_X_sub_C → 𝓰,mul_comp → 𝓳,map_prod → 𝓴,map_sub → 𝓶,C_comp → 𝓸,coeff_sub → 𝓻,coeff_add → 𝓼,monic_X_pow_sub → 𝓽,map_X → 𝓾,eval_sub → 𝔀,eval_monomial → 𝔂,map_sum → 𝔄,map_pow → 𝔅,natDegree_prod_of_monic → 𝔈,map_monomial → 𝔊,leadingCoeff → 𝔍,coeff_C_zero → 𝔎,X_comp → 𝔏,degree_C_le → 𝔑,comp_assoc → 𝔔,eval_prod → 𝔘,C_ne_zero → 𝔙,eval_pow → 𝔞,leadingCoeff_mul → 𝔡,coeff_C → 𝔢,comp_X → 𝔥,natDegree_mul → 𝔩,irreducible_of_eisenstein_criterion → 𝔪,eval_add → 𝔱,aeval_X → 𝔶,natDegree_map_eq_iff → 𝔾,monic_prod_of_monic → 𝕂,derivative_monomial → 𝕃,notMem_support_iff → 𝕄,degree_monomial_le → 𝕆,coeff_derivative → 𝕎,ext → 𝕏,monic_X_pow_add → 𝕐,map_surjective → 𝕓,leadingCoeff_C → 𝕔,degree_sum_le → 𝕕,degree_X_pow → 𝕗,coeff_C_succ → 𝕘,coeff_zero → 𝕜,eval_comp → 𝕝,map_zero → 𝕞,mapEquiv → 𝕟,add_comp → 𝕠,map_add → 𝕣,aeval_C → 𝕤,funext → 𝕧,IsRoot → 𝕨,Monic → 𝕭,map → 𝕱,support_map_of_injective → 𝖒,sub_comp → 𝖓,prime_X → 𝖔,pow_rootMultiplicity_dvd → 𝖕,natDegree_eq_of_degree_eq_some → 𝖖,natDegree_derivative_lt → 𝖗,natDegree_X_sub_C → 𝖘,natDegree → 𝖙,map_mod → 𝖚,map_id → 𝖛,leadingCoeff_prod → 𝖜,leadingCoeff_X_sub_C → 𝖝,isUnit_C → 𝖞,isPrimitive_iff_isUnit_of_C_dvd → 𝖟,irreducible_of_degree_eq_one → Ā,induction_on' → ā,eval_eq_sum_range → Ă,eq_one_of_monic_natDegree_zero → ă,dvd_iff_isRoot → Ą,derivative_pow → ą,derivative_mul → Ć,derivative_X_sub_C → ć,degree_add_eq_left_of_degree_lt → Ĉ,count_roots → ĉ,comp_eq_zero_iff → Ċ,coeff_natDegree → ċ,coeff_iterate_derivative → Č,coeff_X_mul → č,card_roots' → Ď,aeval_comp → ď,X_sub_C_ne_zero → Đ,X_ne_zero → đ,C_mul_X_pow_eq_monomial → ē,C_eq_algebraMap → Ĕ
open Polynomial.IsPrimitive renaming irreducible_iff_irreducible_map_fraction_map → 𝓈
open Polynomial.Splits renaming natDegree_eq_card_roots → 𝓑
open Rat renaming castHom → 𝓉,mul_den_eq_num → 𝕺
open Real renaming norm_eq_abs → 𝓢
open Set renaming range → 𝖀,InjOn → 𝖁


/-!
# Proof of MO304388: Higher degree of Hilbert's irreducibility theorem

Given an irreducible polynomial `f(t, x) ∈ ℚ[t][x]` with `0 < deg_x f` and `n : ℕ`, we construct
an irreducible polynomial `p(t) = t^d - (4u + 2) ∈ ℚ[t]` of degree `d = max (n + 1) 2 > n`
such that `(p(t), f(t, x))` is a maximal ideal of `ℚ[t][x]`.
-/

namespace MO304388Proof

open Polynomial Filter Topology Metric

/-! ## Section 1: Polynomial Helpers, Complex Root Lifting, and Cauchy Estimates -/

/-- Map `ℤ[u]` into `ℚ(u) = RatFunc ℚ`. -/
private noncomputable def intPolyToRatFunc : Polynomial ℤ →+* RatFunc ℚ :=
  (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp (𝒿                     (𝒦               ℚ))

private lemma intPolyToRatFunc_injective : 𝓖                  intPolyToRatFunc := by
  have h1 : 𝓖                  (algebraMap (Polynomial ℚ) (RatFunc ℚ)) :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
  have h2 : 𝓖                  (𝒿                     (𝒦               ℚ)) :=
    𝓊                        (𝒦               ℚ) 𝔓                 
  exact h1.comp h2

/-- Map `ℤ[u]` into `ℂ` by evaluating at `w : ℂ`. -/
private noncomputable def evalIntPolyC (w : ℂ) : Polynomial ℤ →+* ℂ :=
  (𝒞                      w).comp (𝒿                     (𝒦               ℂ))

/-- Specialize `Φ ∈ ℤ[u][z]` at `w : ℂ` to get a polynomial in `ℂ[z]`. -/
private noncomputable def specC (Φ : Polynomial (Polynomial ℤ)) (w : ℂ) : Polynomial ℂ :=
  Φ.map (evalIntPolyC w)

/-- Evaluate `Φ ∈ ℤ[u][z]` at `(w, z) ∈ ℂ × ℂ`. -/
private noncomputable def eval2C (Φ : Polynomial (Polynomial ℤ)) (w z : ℂ) : ℂ :=
  (specC Φ w).eval z

/-- Partial derivative of `Φ ∈ ℤ[u][z]` with respect to `u`. -/
private noncomputable def pderivU (Φ : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  ∑ i ∈ Φ.support, 𝒴                   i (𝓦                     (Φ.coeff i))

/-- Partial derivative of `Φ ∈ ℤ[u][z]` with respect to `z`. -/
private noncomputable def pderivZ (Φ : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  𝓦                     Φ

private lemma eval2C_eq_sum (Φ : Polynomial (Polynomial ℤ)) (w z : ℂ) :
    eval2C Φ w z = ∑ i ∈ Φ.support, evalIntPolyC w (Φ.coeff i) * z ^ i := by
  unfold eval2C specC
  rw [𝒬                  , Polynomial.eval₂_eq_sum, 𝒯                 ]

private lemma eval2C_add (P Q : Polynomial (Polynomial ℤ)) (w z : ℂ) :
    eval2C (P + Q) w z = eval2C P w z + eval2C Q w z := by
  simp [eval2C, specC]

private lemma eval2C_sub (P Q : Polynomial (Polynomial ℤ)) (w z : ℂ) :
    eval2C (P - Q) w z = eval2C P w z - eval2C Q w z := by
  simp [eval2C, specC]

private lemma eval2C_mul (P Q : Polynomial (Polynomial ℤ)) (w z : ℂ) :
    eval2C (P * Q) w z = eval2C P w z * eval2C Q w z := by
  simp [eval2C, specC]

private lemma eval2C_neg (P : Polynomial (Polynomial ℤ)) (w z : ℂ) :
    eval2C (-P) w z = -eval2C P w z := by
  simp [eval2C, specC]

private lemma eval2C_C (p : Polynomial ℤ) (w z : ℂ) :
    eval2C (𝒜            p) w z = evalIntPolyC w p := by
  simp [eval2C, specC]

private lemma eval2C_X (w z : ℂ) : eval2C 𝒢            w z = z := by
  simp [eval2C, specC]

private lemma eval2C_pderivZ (P : Polynomial (Polynomial ℤ)) (w z : ℂ) :
    eval2C (pderivZ P) w z = (specC P w).derivative.eval z := by
  simp [eval2C, specC, pderivZ, 𝓚                        ]

private lemma eval2C_pderivU_eq_sum (P : Polynomial (Polynomial ℤ)) (w z : ℂ) :
    eval2C (pderivU P) w z =
      ∑ i ∈ P.support, ((P.coeff i).map (𝒦               ℂ)).derivative.eval w * z ^ i := by
  have hmap : specC (pderivU P) w =
      ∑ i ∈ P.support, 𝒴                   i (evalIntPolyC w (P.coeff i).derivative) := by
    unfold specC pderivU
    rw [𝔄                 ]
    refine 𝒰                rfl fun i _ => ?_
    rw [𝔊                      ]
  unfold eval2C
  rw [hmap, 𝓮                        ]
  refine 𝒰                rfl fun i _ => ?_
  rw [𝔂                       ]
  simp [evalIntPolyC, 𝓚                        ]

private lemma eval2C_conj (P : Polynomial (Polynomial ℤ)) (w z : ℂ) :
    eval2C P (starRingEnd ℂ w) (starRingEnd ℂ z) = starRingEnd ℂ (eval2C P w z) := by
  rw [eval2C_eq_sum, eval2C_eq_sum, map_sum]
  refine 𝒰                rfl fun i _ => ?_
  rw [map_mul, map_pow]
  congr 1
  simp only [evalIntPolyC, RingHom.comp_apply, 𝒷                         ,
    𝒵                        , 𝒬                  , Polynomial.eval₂_eq_sum, 𝒯                 ,
    map_sum, map_mul, map_pow]
  refine 𝒰                rfl fun j _ => ?_
  simp

private lemma hasDerivAt_evalIntPolyC (p : Polynomial ℤ) (w : ℂ) :
    HasDerivAt (fun x : ℂ => evalIntPolyC x p) (evalIntPolyC w p.derivative) w := by
  have heq : (fun x : ℂ => evalIntPolyC x p) = fun x => (p.map (𝒦               ℂ)).eval x := by
    ext x; simp [evalIntPolyC]
  rw [heq]
  simpa [evalIntPolyC, 𝓚                        ] using (p.map (𝒦               ℂ)).hasDerivAt w

private lemma continuous_eval2C (P : Polynomial (Polynomial ℤ)) :
    Continuous (fun p : ℂ × ℂ => eval2C P p.1 p.2) := by
  have heq : (fun p : ℂ × ℂ => eval2C P p.1 p.2) =
      fun p => ∑ i ∈ P.support, ((P.coeff i).map (𝒦               ℂ)).eval p.1 * p.2 ^ i := by
    ext ⟨w, z⟩; simp [eval2C_eq_sum, evalIntPolyC]
  rw [heq]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (((P.coeff i).map (𝒦               ℂ)).continuous.comp continuous_fst).mul
    (continuous_snd.pow i)

private lemma hasDerivAt_eval2C_fst (P : Polynomial (Polynomial ℤ)) (w z : ℂ) :
    HasDerivAt (fun x : ℂ => eval2C P x z) (eval2C (pderivU P) w z) w := by
  have heq : (fun x => eval2C P x z) = fun x => ∑ i ∈ P.support, evalIntPolyC x (P.coeff i) * z ^ i := by
    ext x; exact eval2C_eq_sum P x z
  rw [heq]
  have h1 : HasDerivAt (fun x => ∑ i ∈ P.support, evalIntPolyC x (P.coeff i) * z ^ i)
      (∑ i ∈ P.support, evalIntPolyC w (P.coeff i).derivative * z ^ i) w :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_evalIntPolyC (P.coeff i) w).mul_const (z ^ i)
  convert h1 using 1
  rw [eval2C_pderivU_eq_sum]
  refine 𝒰                rfl fun i _ => by simp [evalIntPolyC, 𝓚                        ]

private lemma hasDerivAt_eval2C_snd (P : Polynomial (Polynomial ℤ)) (w z : ℂ) :
    HasDerivAt (fun y : ℂ => eval2C P w y) (eval2C (pderivZ P) w z) z := by
  rw [eval2C_pderivZ]
  exact (specC P w).hasDerivAt z

private lemma hasDerivAt_eval2C_comp (P : Polynomial (Polynomial ℤ)) {g : ℂ → ℂ} {w g' : ℂ}
    (hg : HasDerivAt g g' w) :
    HasDerivAt (fun x => eval2C P x (g x))
      (eval2C (pderivU P) w (g w) + eval2C (pderivZ P) w (g w) * g') w := by
  have heq : (fun x => eval2C P x (g x)) =
      fun x => ∑ i ∈ P.support, evalIntPolyC x (P.coeff i) * (g x) ^ i := by
    ext x; exact eval2C_eq_sum P x (g x)
  rw [heq]
  have hsum : HasDerivAt (fun x => ∑ i ∈ P.support, evalIntPolyC x (P.coeff i) * (g x) ^ i)
      (∑ i ∈ P.support, (evalIntPolyC w (P.coeff i).derivative * (g w) ^ i +
        evalIntPolyC w (P.coeff i) * ((i : ℂ) * (g w) ^ (i - 1) * g'))) w := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact (hasDerivAt_evalIntPolyC (P.coeff i) w).mul (hg.pow i)
  convert hsum using 1
  rw [𝕥                     , eval2C_pderivU_eq_sum, eval2C_pderivZ]
  congr 1
  · refine 𝒰                rfl fun i _ => ?_
    simp [evalIntPolyC, 𝓚                        ]
  · have hdz : (specC P w).derivative.eval (g w) =
        ∑ i ∈ P.support, evalIntPolyC w (P.coeff i) * ((i : ℂ) * (g w) ^ (i - 1)) := by
      have h1 : specC P w = ∑ i ∈ P.support, 𝒴                   i (evalIntPolyC w (P.coeff i)) := by
        unfold specC
        conv_lhs => rw [P.as_sum_support]
        rw [𝔄                 ]
        refine 𝒰                rfl fun i _ => by rw [𝔊                      ]
      rw [h1, map_sum, 𝓮                        ]
      refine 𝒰                rfl fun i _ => ?_
      rw [𝕃                             , 𝔂                       ]
      ring
    rw [hdz, 𝓿             ]
    refine 𝒰                rfl fun i _ => by ring

/-- Total Fréchet derivative of `(w, z) ↦ eval2C P w z`. -/
private lemma hasFDerivAt_eval2C (P : Polynomial (Polynomial ℤ)) (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ => eval2C P q.1 q.2)
      (eval2C (pderivU P) p.1 p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ +
       eval2C (pderivZ P) p.1 p.2 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  have heq : (fun q : ℂ × ℂ => eval2C P q.1 q.2) =
      fun q => ∑ i ∈ P.support, evalIntPolyC q.1 (P.coeff i) * q.2 ^ i := by
    ext ⟨w, z⟩; exact eval2C_eq_sum P w z
  rw [heq]
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => ∑ i ∈ P.support, evalIntPolyC q.1 (P.coeff i) * q.2 ^ i)
      (∑ i ∈ P.support,
        (evalIntPolyC p.1 (P.coeff i) •
          (((i : ℂ) * p.2 ^ (i - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) +
        (p.2 ^ i) • (evalIntPolyC p.1 (P.coeff i).derivative • ContinuousLinearMap.fst ℂ ℂ ℂ))) p := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hf1 : HasFDerivAt (fun q : ℂ × ℂ => evalIntPolyC q.1 (P.coeff i))
        (evalIntPolyC p.1 (P.coeff i).derivative • ContinuousLinearMap.fst ℂ ℂ ℂ) p := by
      have h := ((hasDerivAt_evalIntPolyC (P.coeff i) p.1).hasFDerivAt).comp p
        (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
      refine h.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dw, dz⟩
      simp; ring
    have hf2 : HasFDerivAt (fun q : ℂ × ℂ => q.2 ^ i)
        (((i : ℂ) * p.2 ^ (i - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
      have h := ((hasDerivAt_pow i p.2).hasFDerivAt).comp p
        (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
      refine h.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dw, dz⟩
      simp; ring
    exact hf1.mul hf2
  refine h1.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dw, dz⟩
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    FunLike.coe_sum, ı               , 𝕥                     ]
  have hdz : eval2C (pderivZ P) p.1 p.2 =
      ∑ i ∈ P.support, evalIntPolyC p.1 (P.coeff i) * ((i : ℂ) * p.2 ^ (i - 1)) := by
    rw [eval2C_pderivZ]
    have hs : specC P p.1 = ∑ i ∈ P.support, 𝒴                   i (evalIntPolyC p.1 (P.coeff i)) := by
      unfold specC
      conv_lhs => rw [P.as_sum_support]
      rw [𝔄                 ]
      refine 𝒰                rfl fun i _ => by rw [𝔊                      ]
    rw [hs, map_sum, 𝓮                        ]
    refine 𝒰                rfl fun i _ => by rw [𝕃                             , 𝔂                       ]; ring
  rw [eval2C_pderivU_eq_sum, hdz, 𝓿             , 𝓿             , add_comm]
  congr 1
  · refine 𝒰                rfl fun i _ => ?_
    rw [evalIntPolyC, RingHom.comp_apply, 𝒷                         ,
      𝒵                        , 𝓚                        ]
    ring
  · refine 𝒰                rfl fun i _ => by ring

/-- Polynomial bound for evaluating `p : Polynomial ℤ` on `ℂ`. -/
private lemma norm_evalIntPolyC_le (p : Polynomial ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 1 ≤ ‖w‖ → ‖evalIntPolyC w p‖ ≤ C * ‖w‖ ^ p.natDegree := by
  let C : ℝ := (∑ i ∈ 𝒱            (p.natDegree + 1), ‖(p.coeff i : ℂ)‖) + 1
  refine ⟨C, by positivity, fun w hw => ?_⟩
  have heq : evalIntPolyC w p = ∑ i ∈ 𝒱            (p.natDegree + 1), (p.coeff i : ℂ) * w ^ i := by
    simp only [evalIntPolyC, RingHom.comp_apply, 𝒷                         ,
      𝒵                        , 𝒬                  , Polynomial.eval₂_eq_sum_range]
    rfl
  rw [heq]
  calc ‖∑ i ∈ 𝒱            (p.natDegree + 1), (p.coeff i : ℂ) * w ^ i‖
      ≤ ∑ i ∈ 𝒱            (p.natDegree + 1), ‖(p.coeff i : ℂ) * w ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ 𝒱            (p.natDegree + 1), ‖(p.coeff i : ℂ)‖ * ‖w‖ ^ p.natDegree := by
        refine 𝓱                 fun i hi => ?_
        rw [norm_mul, norm_pow]
        have hle : i ≤ p.natDegree := 𝖄.1               (𝓐.1                hi)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hle) (norm_nonneg _)
    _ = (∑ i ∈ 𝒱            (p.natDegree + 1), ‖(p.coeff i : ℂ)‖) * ‖w‖ ^ p.natDegree :=
        (𝓿              _ _ _).symm
    _ ≤ C * ‖w‖ ^ p.natDegree := by
        have hpow : 0 ≤ ‖w‖ ^ p.natDegree := by positivity
        dsimp [C]; nlinarith

/-- Nonzero integer polynomial is nonvanishing outside a disk of radius `R`. -/
private lemma exists_radius_evalIntPolyC_ne_zero {p : Polynomial ℤ} (hp : p ≠ 0) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ w : ℂ, R ≤ ‖w‖ → evalIntPolyC w p ≠ 0 := by
  let S : ℝ := ∑ i ∈ 𝒱            p.natDegree, ‖(p.coeff i : ℂ)‖
  refine ⟨max 2 (S + 2), le_max_left _ _, fun w hw h0 => ?_⟩
  have hlc : (p.leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast 𝓃.2                               hp
  have hlc_ge : 1 ≤ ‖(p.leadingCoeff : ℂ)‖ := by
    rw [𝔵                   ]
    have hne : p.leadingCoeff ≠ 0 := 𝓃.2                               hp
    have : (1 : ℤ) ≤ |p.leadingCoeff| := 𝖇              hne
    exact_mod_cast this
  have h1 : 1 ≤ ‖w‖ := by linarith [le_max_left (2 : ℝ) (S + 2)]
  have heq : evalIntPolyC w p =
      (p.leadingCoeff : ℂ) * w ^ p.natDegree +
        ∑ i ∈ 𝒱            p.natDegree, (p.coeff i : ℂ) * w ^ i := by
    simp only [evalIntPolyC, RingHom.comp_apply, 𝒷                         ,
      𝒵                        , 𝒬                  , Polynomial.eval₂_eq_sum_range]
    rw [𝔳                    , add_comm]
    rfl
  rw [heq] at h0
  have hlead : (p.leadingCoeff : ℂ) * w ^ p.natDegree =
      -(∑ i ∈ 𝒱            p.natDegree, (p.coeff i : ℂ) * w ^ i) := eq_neg_of_add_eq_zero_left h0
  by_cases hd : p.natDegree = 0
  · rw [hd] at hlead
    simp at hlead
    exact hp hlead
  · have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero hd
    have hnorm := congrArg norm hlead
    rw [norm_mul, norm_pow, norm_neg] at hnorm
    have hsum_le : ‖∑ i ∈ 𝒱            p.natDegree, (p.coeff i : ℂ) * w ^ i‖ ≤
        S * ‖w‖ ^ (p.natDegree - 1) := by
      calc ‖∑ i ∈ 𝒱            p.natDegree, (p.coeff i : ℂ) * w ^ i‖
          ≤ ∑ i ∈ 𝒱            p.natDegree, ‖(p.coeff i : ℂ) * w ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ 𝒱            p.natDegree, ‖(p.coeff i : ℂ)‖ * ‖w‖ ^ (p.natDegree - 1) := by
            refine 𝓱                 fun i hi => ?_
            rw [norm_mul, norm_pow]
            have hi' : i ≤ p.natDegree - 1 := by
              have := 𝓐.1                hi; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hi') (norm_nonneg _)
        _ = S * ‖w‖ ^ (p.natDegree - 1) := (𝓿              _ _ _).symm
    have hpow_split : ‖w‖ ^ p.natDegree = ‖w‖ * ‖w‖ ^ (p.natDegree - 1) := by
      conv_lhs => rw [show p.natDegree = (p.natDegree - 1) + 1 by omega, pow_succ']
    have hpow_pos : 0 < ‖w‖ ^ (p.natDegree - 1) := by positivity
    have hge : ‖w‖ * ‖w‖ ^ (p.natDegree - 1) ≤ S * ‖w‖ ^ (p.natDegree - 1) := by
      calc ‖w‖ * ‖w‖ ^ (p.natDegree - 1)
          = 1 * ‖w‖ ^ p.natDegree := by rw [one_mul, hpow_split]
        _ ≤ ‖(p.leadingCoeff : ℂ)‖ * ‖w‖ ^ p.natDegree :=
            mul_le_mul_of_nonneg_right hlc_ge (by positivity)
        _ = ‖∑ i ∈ 𝒱            p.natDegree, (p.coeff i : ℂ) * w ^ i‖ := hnorm
        _ ≤ S * ‖w‖ ^ (p.natDegree - 1) := hsum_le
    have hleS : ‖w‖ ≤ S := le_of_mul_le_mul_right hge hpow_pos
    linarith [le_max_right (2 : ℝ) (S + 2)]

/-- Cauchy root bound for a monic polynomial `Φ ∈ ℤ[u][z]`. -/
private lemma monic_root_bound (Φ : Polynomial (Polynomial ℤ)) (hmonic : Φ.Monic) :
    ∃ (B : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ w z : ℂ, 1 ≤ ‖w‖ → eval2C Φ w z = 0 → ‖z‖ ≤ C * ‖w‖ ^ B := by
  let B : ℕ := Φ.support.sup fun i => (Φ.coeff i).natDegree
  have hc_ex : ∀ i : Fin Φ.natDegree, ∃ C : ℝ, 0 < C ∧
      ∀ w : ℂ, 1 ≤ ‖w‖ → ‖evalIntPolyC w (Φ.coeff i.1)‖ ≤ C * ‖w‖ ^ (Φ.coeff i.1).natDegree :=
    fun i => norm_evalIntPolyC_le (Φ.coeff i.1)
  choose Ci hCi_pos hCi using hc_ex
  let C : ℝ := (∑ i : Fin Φ.natDegree, Ci i) + 1
  refine ⟨B, C, by
    have : 0 ≤ ∑ i : Fin Φ.natDegree, Ci i := 𝕶                 fun i _ => le_of_lt (hCi_pos i)
    dsimp [C]; linarith, fun w z hw hz => ?_⟩
  by_cases hz1 : ‖z‖ ≤ 1
  · have h1 : 1 ≤ ‖w‖ ^ B := one_le_pow₀ hw
    have hC1 : 1 ≤ C := by
      have : 0 ≤ ∑ i : Fin Φ.natDegree, Ci i := 𝕶                 fun i _ => le_of_lt (hCi_pos i)
      dsimp [C]; linarith
    nlinarith
  · push Not at hz1
    have hd_pos : 0 < Φ.natDegree := by
      by_contra h0
      have hd0 : Φ.natDegree = 0 := by omega
      have h1 : Φ = 1 := ă                                         hmonic hd0
      rw [h1] at hz
      simp [eval2C, specC] at hz
    have hspec_m : (specC Φ w).Monic := hmonic.map (evalIntPolyC w)
    have hspec_deg : (specC Φ w).natDegree = Φ.natDegree := by
      rw [specC, hmonic.natDegree_map]
    have hsplit : eval2C Φ w z =
        z ^ Φ.natDegree + ∑ i ∈ 𝒱            Φ.natDegree, evalIntPolyC w (Φ.coeff i) * z ^ i := by
      have h1 : (specC Φ w).eval z =
          ∑ i ∈ 𝒱            (Φ.natDegree + 1), (specC Φ w).coeff i * z ^ i := by
        rw [← hspec_deg]; exact Ă                            _
      rw [eval2C, h1, 𝔳                    , add_comm]
      have hlc : (specC Φ w).coeff Φ.natDegree = 1 := by
        rw [← hspec_deg]; exact hspec_m.leadingCoeff
      rw [hlc, one_mul]
      congr 1
      refine 𝒰                rfl fun i _ => by simp [specC]
    rw [hsplit] at hz
    have hpow : z ^ Φ.natDegree =
        -(∑ i ∈ 𝒱            Φ.natDegree, evalIntPolyC w (Φ.coeff i) * z ^ i) :=
      eq_neg_of_add_eq_zero_left hz
    have hnorm := congrArg norm hpow
    rw [norm_pow, norm_neg] at hnorm
    have hsum : ‖∑ i ∈ 𝒱            Φ.natDegree, evalIntPolyC w (Φ.coeff i) * z ^ i‖ ≤
        (∑ i : Fin Φ.natDegree, Ci i) * ‖w‖ ^ B * ‖z‖ ^ (Φ.natDegree - 1) := by
      calc ‖∑ i ∈ 𝒱            Φ.natDegree, evalIntPolyC w (Φ.coeff i) * z ^ i‖
          ≤ ∑ i ∈ 𝒱            Φ.natDegree, ‖evalIntPolyC w (Φ.coeff i) * z ^ i‖ := norm_sum_le _ _
        _ = ∑ i : Fin Φ.natDegree, ‖evalIntPolyC w (Φ.coeff i.1) * z ^ i.1‖ := by
            rw [← Fin.sum_univ_eq_sum_range]
        _ ≤ ∑ i : Fin Φ.natDegree, (Ci i * ‖w‖ ^ B) * ‖z‖ ^ (Φ.natDegree - 1) := by
            refine 𝓱                 fun i _ => ?_
            rw [norm_mul, norm_pow]
            have hdeg_le : (Φ.coeff i.1).natDegree ≤ B := by
              by_cases hci : Φ.coeff i.1 = 0
              · rw [hci, 𝓥                        ]; exact 𝖉           _
              · exact 𝖃             (f := fun j => (Φ.coeff j).natDegree)
                  (𝓣.2                          hci)
            have h1 : ‖evalIntPolyC w (Φ.coeff i.1)‖ ≤ Ci i * ‖w‖ ^ B :=
              le_trans (hCi i w hw)
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hdeg_le) (le_of_lt (hCi_pos i)))
            have h2 : ‖z‖ ^ i.1 ≤ ‖z‖ ^ (Φ.natDegree - 1) :=
              pow_le_pow_right₀ (le_of_lt hz1) (by omega)
            exact mul_le_mul h1 h2 (by positivity) (mul_nonneg (le_of_lt (hCi_pos i)) (by positivity))
        _ = (∑ i : Fin Φ.natDegree, Ci i) * ‖w‖ ^ B * ‖z‖ ^ (Φ.natDegree - 1) := by
            rw [← 𝓿             , ← 𝓿             ]
    have hsplitz : ‖z‖ ^ Φ.natDegree = ‖z‖ * ‖z‖ ^ (Φ.natDegree - 1) := by
      conv_lhs => rw [show Φ.natDegree = (Φ.natDegree - 1) + 1 by omega, pow_succ']
    rw [hsplitz] at hnorm
    have hz_pos : 0 < ‖z‖ ^ (Φ.natDegree - 1) := by positivity
    have hle : ‖z‖ ≤ (∑ i : Fin Φ.natDegree, Ci i) * ‖w‖ ^ B :=
      le_of_mul_le_mul_right (hnorm.le.trans hsum) hz_pos
    have hpoww : 0 ≤ ‖w‖ ^ B := by positivity
    dsimp [C]; nlinarith

/-- Clear denominators of a polynomial in `RatFunc ℚ[z]` to get `ℤ[u][z]`. -/
private lemma clear_denom_ratFunc_poly (P : Polynomial (RatFunc ℚ)) :
    ∃ (q : Polynomial ℤ) (P₀ : Polynomial (Polynomial ℤ)),
      q ≠ 0 ∧ 𝒜            (intPolyToRatFunc q) * P = P₀.map intPolyToRatFunc := by
  have hcoeff : ∀ i ∈ P.support, ∃ (d n : Polynomial ℤ),
      d ≠ 0 ∧ intPolyToRatFunc d * P.coeff i = intPolyToRatFunc n := by
    intro i _
    obtain ⟨nQ, dQ, hdQ, hnd⟩ : ∃ nQ dQ : Polynomial ℚ, dQ ≠ 0 ∧
        algebraMap (Polynomial ℚ) (RatFunc ℚ) dQ * P.coeff i =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) nQ := by
      refine ⟨(P.coeff i).num, (P.coeff i).denom, RatFunc.denom_ne_zero _, ?_⟩
      have hd0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.coeff i).denom ≠ 0 := by
        intro h
        exact RatFunc.denom_ne_zero _ ((IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))
          (by simpa using h))
      calc algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.coeff i).denom * P.coeff i
          = algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.coeff i).denom *
              (algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.coeff i).num /
                algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.coeff i).denom) := by
            rw [RatFunc.num_div_denom]
        _ = algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.coeff i).num := mul_div_cancel₀ _ hd0
    have hclear : ∀ r : Polynomial ℚ, ∃ (m : ℕ) (rZ : Polynomial ℤ),
        0 < m ∧ 𝒜            (m : ℚ) * r = rZ.map (𝒦               ℚ) := by
      intro r
      let m : ℕ := ∏ j ∈ r.support, (r.coeff j).den
      have hm_pos : 0 < m := 𝔯               fun j _ => (r.coeff j).pos
      let rZ : Polynomial ℤ :=
        ∑ j ∈ r.support, 𝒴                   j ((r.coeff j).num * ((m / (r.coeff j).den : ℕ) : ℤ))
      refine ⟨m, rZ, hm_pos, ?_⟩
      ext j
      simp only [𝓔                     , 𝒾                   , rZ, 𝓀                         ,
        𝒻                        , 𝔧                 ]
      split_ifs with hj
      · have hdvd : (r.coeff j).den ∣ m := 𝔮                      _ hj
        have hm_eq : (m : ℚ) = ((r.coeff j).den : ℚ) * ((m / (r.coeff j).den : ℕ) : ℚ) := by
          exact_mod_cast (𝕸                   hdvd).symm
        rw [hm_eq, mul_assoc, mul_comm ((m / (r.coeff j).den : ℕ) : ℚ), ← mul_assoc]
        have hmul : ((r.coeff j).den : ℚ) * r.coeff j = ((r.coeff j).num : ℚ) := by
          rw [mul_comm]; exact 𝕺                  (r.coeff j)
        rw [hmul]
        simp only [map_mul, eq_intCast, 𝕖               ]
      · rw [𝕄.1                             hj, mul_zero, map_zero]
    obtain ⟨m1, nZ, hm1, hnZ⟩ := hclear nQ
    obtain ⟨m2, dZ, hm2, hdZ⟩ := hclear dQ
    refine ⟨𝒜            (m1 : ℤ) * dZ, 𝒜            (m2 : ℤ) * nZ, ?_, ?_⟩
    · refine mul_ne_zero (𝔙.2                    (by omega)) ?_
      intro h0
      rw [h0, 𝕞                  ] at hdZ
      have hm2_ne : (𝒜            (m2 : ℚ) : Polynomial ℚ) ≠ 0 := 𝔙.2                    (by positivity)
      exact hdQ ((mul_eq_zero.1 hdZ).resolve_left hm2_ne)
    · have h1 : (𝒜            (m1 : ℤ) * dZ).map (𝒦               ℚ) =
          𝒜            (m1 : ℚ) * 𝒜            (m2 : ℚ) * dQ := by
        rw [𝒶                 , 𝒹               , ← hdZ]; simp [mul_assoc]
      have h2 : (𝒜            (m2 : ℤ) * nZ).map (𝒦               ℚ) =
          𝒜            (m1 : ℚ) * 𝒜            (m2 : ℚ) * nQ := by
        rw [𝒶                 , 𝒹               , ← hnZ]; simp [mul_left_comm, mul_assoc]
      change algebraMap (Polynomial ℚ) (RatFunc ℚ)
          ((𝒜            (m1 : ℤ) * dZ).map (𝒦               ℚ)) * P.coeff i =
        algebraMap (Polynomial ℚ) (RatFunc ℚ)
          ((𝒜            (m2 : ℤ) * nZ).map (𝒦               ℚ))
      rw [h1, h2, map_mul, map_mul, map_mul, map_mul, mul_assoc, hnd]
  choose d n hd_ne hdn using hcoeff
  let q : Polynomial ℤ := ∏ i ∈ P.support.attach, d i.1 i.2
  have hq_ne : q ≠ 0 := 𝓡.2                       fun i _ => hd_ne i.1 i.2
  let P₀ : Polynomial (Polynomial ℤ) :=
    ∑ i ∈ P.support.attach, 𝒴                   i.1
      ((∏ j ∈ P.support.attach.erase i, d j.1 j.2) * n i.1 i.2)
  refine ⟨q, P₀, hq_ne, ?_⟩
  ext k
  rw [𝓔                     , 𝒾                   ]
  simp only [P₀, 𝓀                         , 𝒻                        ]
  by_cases hk : k ∈ P.support
  · let ik : {x // x ∈ P.support} := ⟨k, hk⟩
    have hsum : (∑ i ∈ P.support.attach,
        if i.1 = k then (∏ j ∈ P.support.attach.erase i, d j.1 j.2) * n i.1 i.2 else 0) =
        (∏ j ∈ P.support.attach.erase ik, d j.1 j.2) * n k hk := by
      rw [𝔟                    ik]
      · simp [ik]
      · intro b _ hne
        have : b.1 ≠ k := fun h => hne (Subtype.ext h)
        simp [this]
      · intro h; exact (h (𝔖                 _ _)).elim
    rw [hsum, map_mul]
    have hq_eq : q = (∏ j ∈ P.support.attach.erase ik, d j.1 j.2) * d k hk := by
      dsimp [q]
      rw [mul_comm]
      exact (Ļ                     P.support.attach (fun j => d j.1 j.2)
        (𝔖                 _ ik)).symm
    rw [hq_eq, map_mul, mul_assoc, hdn k hk]
  · have hsum : (∑ i ∈ P.support.attach,
        if i.1 = k then (∏ j ∈ P.support.attach.erase i, d j.1 j.2) * n i.1 i.2 else 0) = 0 := by
      refine 𝓭                  fun i _ => ?_
      have : i.1 ≠ k := fun h => hk (h ▸ i.2)
      simp [this]
    rw [hsum, map_zero, 𝕄.1                             hk, mul_zero]

/-- Bézout identity in `ℤ[u][z]` for coprime polynomials over `ℚ(u)`. -/
private lemma bezout_int_poly {Φ Ψ : Polynomial (Polynomial ℤ)}
    (hcop : IsCoprime (Φ.map intPolyToRatFunc) (Ψ.map intPolyToRatFunc)) :
    ∃ (U V : Polynomial (Polynomial ℤ)) (R : Polynomial ℤ),
      R ≠ 0 ∧ U * Φ + V * Ψ = 𝒜            R := by
  obtain ⟨U_K, V_K, hUV⟩ := hcop
  obtain ⟨q1, U0, hq1, hU1⟩ := clear_denom_ratFunc_poly U_K
  obtain ⟨q2, V0, hq2, hV2⟩ := clear_denom_ratFunc_poly V_K
  refine ⟨𝒜            q2 * U0, 𝒜            q1 * V0, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
  apply 𝓊                        intPolyToRatFunc intPolyToRatFunc_injective
  simp only [𝕣                 , 𝒶                 , 𝒹               , map_mul]
  rw [← hU1, ← hV2]
  calc 𝒜            (intPolyToRatFunc q2) * (𝒜            (intPolyToRatFunc q1) * U_K) *
          Φ.map intPolyToRatFunc +
        𝒜            (intPolyToRatFunc q1) * (𝒜            (intPolyToRatFunc q2) * V_K) *
          Ψ.map intPolyToRatFunc
      = 𝒜            (intPolyToRatFunc q1) * 𝒜            (intPolyToRatFunc q2) *
          (U_K * Φ.map intPolyToRatFunc + V_K * Ψ.map intPolyToRatFunc) := by ring
    _ = 𝒜            (intPolyToRatFunc q1) * 𝒜            (intPolyToRatFunc q2) * 1 := by rw [hUV]
    _ = 𝒜            (intPolyToRatFunc q1) * 𝒜            (intPolyToRatFunc q2) := mul_one _

/-- Implicit differentiation for a locally Lipschitz root branch `g` of `eval2C Φ w (g w) = 0`. -/
private lemma branch_hasDerivAt (Φ : Polynomial (Polynomial ℤ)) {g : ℂ → ℂ}
    {u₀ : ℂ} {r L_lip step_bd : ℝ} (hL_pos : 0 < L_lip) (hstep_pos : 0 < step_bd)
    (hg_rt : ∀ w ∈ Metric.closedBall u₀ r, eval2C Φ w (g w) = 0)
    (hg_lip : ∀ w₀ ∈ Metric.closedBall u₀ r, ∀ w₁ ∈ Metric.closedBall u₀ r,
      ‖w₁ - w₀‖ ≤ step_bd → ‖g w₁ - g w₀‖ ≤ L_lip * ‖w₁ - w₀‖)
    (hsep : ∀ w ∈ Metric.closedBall u₀ r, ∀ z : ℂ, eval2C Φ w z = 0 → eval2C (pderivZ Φ) w z ≠ 0)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball u₀ r) :
    HasDerivAt g (-(eval2C (pderivU Φ) w₀ (g w₀) / eval2C (pderivZ Φ) w₀ (g w₀))) w₀ := by
  have hw₀_K : w₀ ∈ Metric.closedBall u₀ r := Metric.ball_subset_closedBall hw₀
  set a : ℂ := eval2C (pderivU Φ) w₀ (g w₀)
  set b : ℂ := eval2C (pderivZ Φ) w₀ (g w₀)
  have hb_ne : b ≠ 0 := hsep w₀ hw₀_K (g w₀) (hg_rt w₀ hw₀_K)
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.2 hb_ne
  have hF := (hasFDerivAt_eval2C Φ (w₀, g w₀)).isLittleO
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hden_pos : 0 < 1 + L_lip := by linarith
  have hc' : 0 < c * ‖b‖ / (1 + L_lip) := by positivity
  rw [Asymptotics.isLittleO_iff] at hF
  have hF_ev := hF hc'
  rw [Metric.eventually_nhds_iff] at hF_ev
  obtain ⟨δ₁, hδ₁, hF_spec⟩ := hF_ev
  have hball_nhds : Metric.ball u₀ r ∈ 𝓝 w₀ := isOpen_ball.mem_nhds hw₀
  rw [Metric.mem_nhds_iff] at hball_nhds
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := hball_nhds
  set δ : ℝ := min δ₂ (min step_bd (δ₁ / (1 + L_lip)))
  have hδ_pos : 0 < δ := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun w hw => ?_⟩
  have hdw_lt : ‖w - w₀‖ < δ := by simpa [dist_eq_norm] using hw
  have hw_ball : w ∈ Metric.ball u₀ r := hδ₂_sub (by
    rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hdw_lt (min_le_left _ _))
  have hw_K : w ∈ Metric.closedBall u₀ r := Metric.ball_subset_closedBall hw_ball
  have hdw_step : ‖w - w₀‖ ≤ step_bd :=
    le_trans (le_of_lt hdw_lt) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hdg : ‖g w - g w₀‖ ≤ L_lip * ‖w - w₀‖ := hg_lip w₀ hw₀_K w hw_K hdw_step
  have hpair_dist : dist (w, g w) (w₀, g w₀) < δ₁ := by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    have h1 : ‖w - w₀‖ < δ₁ / (1 + L_lip) :=
      lt_of_lt_of_le hdw_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    constructor
    · exact lt_of_lt_of_le h1 (div_le_self (le_of_lt hδ₁) (by linarith))
    · calc ‖g w - g w₀‖ ≤ L_lip * ‖w - w₀‖ := hdg
        _ ≤ (1 + L_lip) * ‖w - w₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (1 + L_lip) * (δ₁ / (1 + L_lip)) := mul_lt_mul_of_pos_left h1 hden_pos
        _ = δ₁ := mul_div_cancel₀ _ (ne_of_gt hden_pos)
  have hFe := hF_spec hpair_dist
  simp only [hg_rt w hw_K, hg_rt w₀ hw₀_K, sub_zero, zero_sub, norm_neg,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul] at hFe
  have hprod_norm : ‖(w, g w) - (w₀, g w₀)‖ ≤ (1 + L_lip) * ‖w - w₀‖ := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub]
    exact max_le
      (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
      (le_trans hdg (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
  have hmul_b : ‖b * (g w - g w₀ - (w - w₀) • (-(a / b)))‖ =
      ‖a * (w - w₀) + b * (g w - g w₀)‖ := by
    congr 1; simp only [smul_eq_mul]; field_simp [hb_ne]; ring
  rw [norm_mul] at hmul_b
  have hle_b : ‖b‖ * ‖g w - g w₀ - (w - w₀) • (-(a / b))‖ ≤ c * ‖b‖ * ‖w - w₀‖ := by
    rw [hmul_b]
    calc ‖a * (w - w₀) + b * (g w - g w₀)‖
        ≤ (c * ‖b‖ / (1 + L_lip)) * ‖(w, g w) - (w₀, g w₀)‖ := hFe
      _ ≤ (c * ‖b‖ / (1 + L_lip)) * ((1 + L_lip) * ‖w - w₀‖) :=
          mul_le_mul_of_nonneg_left hprod_norm (le_of_lt hc')
      _ = c * ‖b‖ * ‖w - w₀‖ := by
          rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden_pos)]
  have hle_b' : ‖b‖ * ‖g w - g w₀ - (w - w₀) • (-(a / b))‖ ≤ ‖b‖ * (c * ‖w - w₀‖) := by
    linarith
  exact le_of_mul_le_mul_left hle_b' hb_pos

/-- Lift all `d` roots of `specC Φ w` radially across `closedBall u₀ r` via Banach contraction. -/
private lemma exists_holomorphic_root_branches
    (Φ : Polynomial (Polynomial ℤ)) (hmonic : Φ.Monic) (hd : 1 ≤ Φ.natDegree)
    {u₀ : ℂ} {r : ℝ} (hr : 0 < r) (hge1 : ∀ w ∈ Metric.closedBall u₀ r, 1 ≤ ‖w‖)
    (hsep : ∀ w ∈ Metric.closedBall u₀ r, ∀ z : ℂ, eval2C Φ w z = 0 → eval2C (pderivZ Φ) w z ≠ 0) :
    ∃ g : Fin Φ.natDegree → ℂ → ℂ,
      (∀ j, DifferentiableOn ℂ (g j) (Metric.ball u₀ r)) ∧
      (∀ j, ContinuousOn (g j) (Metric.closedBall u₀ r)) ∧
      (∀ j w, w ∈ Metric.closedBall u₀ r → eval2C Φ w (g j w) = 0) ∧
      (∀ w ∈ Metric.closedBall u₀ r, ∀ z : ℂ, eval2C Φ w z = 0 → ∃ j, g j w = z) ∧
      (∀ j w, w ∈ Metric.ball u₀ r →
        HasDerivAt (g j) (-(eval2C (pderivU Φ) w (g j w) / eval2C (pderivZ Φ) w (g j w))) w) ∧
      (∃ ρ > 0, ∀ w ∈ Metric.closedBall u₀ r, ∀ z₁ z₂ : ℂ,
        eval2C Φ w z₁ = 0 → eval2C Φ w z₂ = 0 → z₁ ≠ z₂ → ρ < ‖z₁ - z₂‖) := by
  classical
  set K : Set ℂ := Metric.closedBall u₀ r
  have hK_cpt : IsCompact K := isCompact_closedBall u₀ r
  have hK_conv : Convex ℝ K := convex_closedBall u₀ r
  have hu0_K : u₀ ∈ K := Metric.mem_closedBall_self (le_of_lt hr)
  -- Uniform root norm bound `M_z` on `K`
  obtain ⟨B, C_root, hC_root1, hroot_bd⟩ := monic_root_bound Φ hmonic
  let R_w : ℝ := max 1 (‖u₀‖ + r)
  have hRw_ge : ∀ w ∈ K, ‖w‖ ≤ R_w := fun w hw => by
    have h1 : ‖w - u₀‖ ≤ r := mem_closedBall_iff_norm.1 hw
    have h2 : ‖w‖ ≤ ‖u₀‖ + r := by
      calc ‖w‖ = ‖(w - u₀) + u₀‖ := by ring_nf
        _ ≤ ‖w - u₀‖ + ‖u₀‖ := norm_add_le _ _
        _ ≤ ‖u₀‖ + r := by linarith
    exact le_trans h2 (le_max_right _ _)
  let M_z : ℝ := C_root * R_w ^ B + 1
  have hMz_pos : 0 < M_z := by positivity
  have hMz_root : ∀ w ∈ K, ∀ z : ℂ, eval2C Φ w z = 0 → ‖z‖ ≤ M_z := by
    intro w hw z hz
    have h1 := hroot_bd w z (hge1 w hw) hz
    have h2 : ‖w‖ ^ B ≤ R_w ^ B := pow_le_pow_left₀ (norm_nonneg _) (hRw_ge w hw) B
    dsimp [M_z]; nlinarith
  -- Compact zero locus `Zset` and uniform derivative lower bound `m₁ > 0`
  let Zset : Set (ℂ × ℂ) := (K ×ˢ Metric.closedBall (0 : ℂ) M_z) ∩ {p | eval2C Φ p.1 p.2 = 0}
  have hZ_cpt : IsCompact Zset :=
    (hK_cpt.prod (isCompact_closedBall 0 M_z)).inter_right
      (isClosed_eq (continuous_eval2C Φ) continuous_const)
  -- Existence of `d` distinct roots of `specC Φ u₀`
  have hspec_roots : ∀ w ∈ K, (specC Φ w).roots.card = Φ.natDegree ∧ (specC Φ w).roots.Nodup := by
    intro w hw
    have hdeg_w : (specC Φ w).natDegree = Φ.natDegree := by rw [specC, hmonic.natDegree_map]
    have hsp : (specC Φ w).Splits := IsAlgClosed.splits (specC Φ w)
    have hcard : (specC Φ w).roots.card = Φ.natDegree := by
      rw [← hdeg_w]; exact (𝓑                                         hsp).symm
    have hnd : (specC Φ w).roots.Nodup := by
      have hne_w : specC Φ w ≠ 0 := (hmonic.map _).ne_zero
      rw [Ę                              ]
      intro z
      by_contra hgt
      push Not at hgt
      have hmult : 2 ≤ (specC Φ w).rootMultiplicity z := by
        rw [← ĉ                      (specC Φ w)]; omega
      have hdvd2 : (𝒢            - 𝒜            z) ^ 2 ∣ specC Φ w :=
        (pow_dvd_pow _ hmult).trans (𝖕                                   _ _)
      obtain ⟨q, hq⟩ := hdvd2
      have hrt : eval2C Φ w z = 0 := by
        change (specC Φ w).eval z = 0
        rw [hq, 𝓎                  , 𝔞                  , 𝔀                  ,
          𝓨                , 𝓍                , sub_self, zero_pow (by omega), zero_mul]
      have hder0 : eval2C (pderivZ Φ) w z = 0 := by
        rw [eval2C_pderivZ, hq, Ć                        , ą                        ,
          ć                            ]
        simp
      exact hsep w hw z hrt hder0
    exact ⟨hcard, hnd⟩
  have hZ_ne : Zset.Nonempty := by
    have hcard := (hspec_roots u₀ hu0_K).1
    have hne : (specC Φ u₀).roots ≠ 0 := by
      intro h0; rw [h0, 𝕮                 ] at hcard; omega
    obtain ⟨z₀, hz₀⟩ := 𝕌                              hne
    have hrt : eval2C Φ u₀ z₀ = 0 := (𝓠                    (hmonic.map _).ne_zero).1 hz₀
    exact ⟨(u₀, z₀), ⟨⟨hu0_K, mem_closedBall_zero_iff.2 (hMz_root u₀ hu0_K z₀ hrt)⟩, hrt⟩⟩
  obtain ⟨p_min, hp_min, hmin_spec⟩ :=
    hZ_cpt.exists_isMinOn hZ_ne ((continuous_eval2C (pderivZ Φ)).norm.continuousOn)
  set m₁ : ℝ := ‖eval2C (pderivZ Φ) p_min.1 p_min.2‖
  have hm₁_pos : 0 < m₁ := norm_pos_iff.2 (hsep p_min.1 hp_min.1.1 p_min.2 hp_min.2)
  have hm₁_le : ∀ w ∈ K, ∀ z : ℂ, eval2C Φ w z = 0 → m₁ ≤ ‖eval2C (pderivZ Φ) w z‖ := by
    intro w hw z hz
    have hmem : (w, z) ∈ Zset :=
      ⟨⟨hw, mem_closedBall_zero_iff.2 (hMz_root w hw z hz)⟩, hz⟩
    exact hmin_spec hmem
  -- Uniform derivative upper bound `C_D ≥ 1` on compact `Box = K × closedBall 0 (M_z + 1)`
  let Box : Set (ℂ × ℂ) := K ×ˢ Metric.closedBall (0 : ℂ) (M_z + 1)
  have hBox_cpt : IsCompact Box := hK_cpt.prod (isCompact_closedBall 0 (M_z + 1))
  have hBox_ne : Box.Nonempty := ⟨(u₀, 0), hu0_K, Metric.mem_closedBall_self (by linarith)⟩
  have hbdd_box : ∀ P : Polynomial (Polynomial ℤ),
      ∃ C : ℝ, 1 ≤ C ∧ ∀ w ∈ K, ∀ z ∈ Metric.closedBall (0 : ℂ) (M_z + 1), ‖eval2C P w z‖ ≤ C := by
    intro P
    obtain ⟨q, _, hq⟩ := hBox_cpt.exists_isMaxOn hBox_ne (continuous_eval2C P).norm.continuousOn
    refine ⟨max 1 ‖eval2C P q.1 q.2‖, le_max_left _ _, fun w hw z hz => ?_⟩
    have hq_le : ‖eval2C P w z‖ ≤ ‖eval2C P q.1 q.2‖ := hq (show (w, z) ∈ Box from ⟨hw, hz⟩)
    exact le_trans hq_le (le_max_right _ _)
  obtain ⟨C1, hC1, hbd_u⟩ := hbdd_box (pderivU Φ)
  obtain ⟨C2, hC2, hbd_zu⟩ := hbdd_box (pderivU (pderivZ Φ))
  obtain ⟨C3, hC3, hbd_zz⟩ := hbdd_box (pderivZ (pderivZ Φ))
  set C_D : ℝ := max C1 (max C2 C3)
  have hCD1 : 1 ≤ C_D := le_trans hC1 (le_max_left _ _)
  have hCD_pos : 0 < C_D := by linarith
  -- Lipschitz bounds on `Box`
  have hlip_Φ_w : ∀ w₀ ∈ K, ∀ w₁ ∈ K, ∀ z ∈ Metric.closedBall (0 : ℂ) (M_z + 1),
      ‖eval2C Φ w₁ z - eval2C Φ w₀ z‖ ≤ C_D * ‖w₁ - w₀‖ := by
    intro w₀ hw₀ w₁ hw₁ z hz
    have hdiff : ∀ w ∈ K, ‖deriv (fun x => eval2C Φ x z) w‖ ≤ C_D := fun w hw => by
      rw [(hasDerivAt_eval2C_fst Φ w z).deriv]
      exact le_trans (hbd_u w hw z hz) (le_max_left _ _)
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w _ => (hasDerivAt_eval2C_fst Φ w z).differentiableAt) hdiff hK_conv hw₀ hw₁
  have hlip_Φz : ∀ w₀ ∈ K, ∀ w₁ ∈ K,
      ∀ z₀ ∈ Metric.closedBall (0 : ℂ) (M_z + 1), ∀ z₁ ∈ Metric.closedBall (0 : ℂ) (M_z + 1),
      ‖eval2C (pderivZ Φ) w₁ z₁ - eval2C (pderivZ Φ) w₀ z₀‖ ≤
        C_D * (‖w₁ - w₀‖ + ‖z₁ - z₀‖) := by
    intro w₀ hw₀ w₁ hw₁ z₀ hz₀ z₁ hz₁
    have h1 : ‖eval2C (pderivZ Φ) w₁ z₁ - eval2C (pderivZ Φ) w₁ z₀‖ ≤ C_D * ‖z₁ - z₀‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z _ => (hasDerivAt_eval2C_snd (pderivZ Φ) w₁ z).differentiableAt)
        (fun z hz => by
          rw [(hasDerivAt_eval2C_snd (pderivZ Φ) w₁ z).deriv]
          exact le_trans (hbd_zz w₁ hw₁ z hz) (le_trans (le_max_right _ _) (le_max_right _ _)))
        (convex_closedBall (0 : ℂ) (M_z + 1)) hz₀ hz₁
    have h2 : ‖eval2C (pderivZ Φ) w₁ z₀ - eval2C (pderivZ Φ) w₀ z₀‖ ≤ C_D * ‖w₁ - w₀‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun w _ => (hasDerivAt_eval2C_fst (pderivZ Φ) w z₀).differentiableAt)
        (fun w hw => by
          rw [(hasDerivAt_eval2C_fst (pderivZ Φ) w z₀).deriv]
          exact le_trans (hbd_zu w hw z₀ hz₀) (le_trans (le_max_left _ _) (le_max_right _ _)))
        hK_conv hw₀ hw₁
    calc ‖eval2C (pderivZ Φ) w₁ z₁ - eval2C (pderivZ Φ) w₀ z₀‖
        = ‖(eval2C (pderivZ Φ) w₁ z₁ - eval2C (pderivZ Φ) w₁ z₀) +
            (eval2C (pderivZ Φ) w₁ z₀ - eval2C (pderivZ Φ) w₀ z₀)‖ := by ring_nf
      _ ≤ ‖eval2C (pderivZ Φ) w₁ z₁ - eval2C (pderivZ Φ) w₁ z₀‖ +
            ‖eval2C (pderivZ Φ) w₁ z₀ - eval2C (pderivZ Φ) w₀ z₀‖ := norm_add_le _ _
      _ ≤ C_D * ‖z₁ - z₀‖ + C_D * ‖w₁ - w₀‖ := add_le_add h1 h2
      _ = C_D * (‖w₁ - w₀‖ + ‖z₁ - z₀‖) := by ring
  -- Contraction parameters `ρ > 0` and `η > 0`
  set ρ : ℝ := min (1 / 2) (m₁ / (8 * C_D))
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le_half : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ_le : ρ ≤ m₁ / (8 * C_D) := min_le_right _ _
  set η : ℝ := min (m₁ / (8 * C_D)) (ρ * m₁ / (4 * C_D))
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ m₁ / (8 * C_D) := min_le_left _ _
  have hη_le2 : η ≤ ρ * m₁ / (4 * C_D) := min_le_right _ _
  -- Core local Newton contraction lemma: existence, uniqueness, and Lipschitz bound of lifted root!
  have hnewton : ∀ w₀ ∈ K, ∀ z₀ : ℂ, eval2C Φ w₀ z₀ = 0 →
      ∀ w₁ ∈ K, ‖w₁ - w₀‖ ≤ η →
      ∃ z₁ ∈ Metric.closedBall z₀ ρ,
        eval2C Φ w₁ z₁ = 0 ∧
        ‖z₁ - z₀‖ ≤ (2 * C_D / m₁) * ‖w₁ - w₀‖ ∧
        ∀ z' ∈ Metric.closedBall z₀ ρ, eval2C Φ w₁ z' = 0 → z' = z₁ := by
    intro w₀ hw₀ z₀ hz₀ w₁ hw₁ hdw
    have hz₀_bd : ‖z₀‖ ≤ M_z := hMz_root w₀ hw₀ z₀ hz₀
    have hsub_box : Metric.closedBall z₀ ρ ⊆ Metric.closedBall (0 : ℂ) (M_z + 1) := by
      intro z hz
      rw [mem_closedBall_zero_iff]
      have h1 : ‖z - z₀‖ ≤ ρ := mem_closedBall_iff_norm.1 hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ M_z + 1 := by linarith
    set d₀ : ℂ := eval2C (pderivZ Φ) w₀ z₀
    have hd₀_ge : m₁ ≤ ‖d₀‖ := hm₁_le w₀ hw₀ z₀ hz₀
    have hd₀_ne : d₀ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hm₁_pos hd₀_ge)
    let T : ℂ → ℂ := fun z => z - eval2C Φ w₁ z / d₀
    have hT_deriv : ∀ z ∈ Metric.closedBall z₀ ρ,
        HasDerivAt T (1 - eval2C (pderivZ Φ) w₁ z / d₀) z := fun z _ =>
      (hasDerivAt_id z).sub ((hasDerivAt_eval2C_snd Φ w₁ z).div_const d₀)
    have hT_deriv_le : ∀ z ∈ Metric.closedBall z₀ ρ, ‖deriv T z‖ ≤ (1 / 2 : ℝ) := by
      intro z hz
      rw [(hT_deriv z hz).deriv]
      have hrew : 1 - eval2C (pderivZ Φ) w₁ z / d₀ =
          (d₀ - eval2C (pderivZ Φ) w₁ z) / d₀ := by field_simp [hd₀_ne]
      rw [hrew, norm_div, norm_sub_rev]
      have hnum : ‖eval2C (pderivZ Φ) w₁ z - d₀‖ ≤ C_D * (‖w₁ - w₀‖ + ‖z - z₀‖) :=
        hlip_Φz w₀ hw₀ w₁ hw₁ z₀ (hsub_box (Metric.mem_closedBall_self (le_of_lt hρ_pos))) z (hsub_box hz)
      have hz_dist : ‖z - z₀‖ ≤ ρ := mem_closedBall_iff_norm.1 hz
      have hnum2 : C_D * (‖w₁ - w₀‖ + ‖z - z₀‖) ≤ m₁ / 4 := by
        have h1 : C_D * η ≤ m₁ / 8 := by
          have := mul_le_mul_of_nonneg_left hη_le1 (le_of_lt hCD_pos)
          have heq : C_D * (m₁ / (8 * C_D)) = m₁ / 8 := by field_simp [ne_of_gt hCD_pos]
          linarith
        have h2 : C_D * ρ ≤ m₁ / 8 := by
          have := mul_le_mul_of_nonneg_left hρ_le (le_of_lt hCD_pos)
          have heq : C_D * (m₁ / (8 * C_D)) = m₁ / 8 := by field_simp [ne_of_gt hCD_pos]
          linarith
        nlinarith
      rw [div_le_iff₀ (lt_of_lt_of_le hm₁_pos hd₀_ge)]
      linarith
    have hT_lip : ∀ x ∈ Metric.closedBall z₀ ρ, ∀ y ∈ Metric.closedBall z₀ ρ,
        ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      intro x hx y hy
      exact Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hT_deriv z hz).differentiableAt) hT_deriv_le (convex_closedBall z₀ ρ) hy hx
    have hT_z0 : ‖T z₀ - z₀‖ ≤ (C_D / m₁) * ‖w₁ - w₀‖ := by
      have h1 : T z₀ - z₀ = -(eval2C Φ w₁ z₀ - eval2C Φ w₀ z₀) / d₀ := by
        dsimp [T]; rw [hz₀, sub_zero]; ring
      rw [h1, norm_div, norm_neg]
      have hnum := hlip_Φ_w w₀ hw₀ w₁ hw₁ z₀ (hsub_box (Metric.mem_closedBall_self (le_of_lt hρ_pos)))
      calc ‖eval2C Φ w₁ z₀ - eval2C Φ w₀ z₀‖ / ‖d₀‖
          ≤ (C_D * ‖w₁ - w₀‖) / m₁ :=
            div_le_div₀ (by positivity) hnum hm₁_pos hd₀_ge
        _ = (C_D / m₁) * ‖w₁ - w₀‖ := by ring
    have hT_z0_le : ‖T z₀ - z₀‖ ≤ ρ / 4 := by
      have h1 : (C_D / m₁) * η ≤ ρ / 4 := by
        have := mul_le_mul_of_nonneg_left hη_le2 (by positivity : 0 ≤ C_D / m₁)
        have heq : C_D / m₁ * (ρ * m₁ / (4 * C_D)) = ρ / 4 := by
          field_simp [ne_of_gt hCD_pos, ne_of_gt hm₁_pos]
        linarith
      exact le_trans hT_z0 (le_trans (mul_le_mul_of_nonneg_left hdw (by positivity)) h1)
    have hT_maps : Set.MapsTo T (Metric.closedBall z₀ ρ) (Metric.closedBall z₀ ρ) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := hT_lip z hz z₀ (Metric.mem_closedBall_self (le_of_lt hρ_pos))
      have h2 : ‖z - z₀‖ ≤ ρ := mem_closedBall_iff_norm.1 hz
      calc ‖T z - z₀‖ = ‖(T z - T z₀) + (T z₀ - z₀)‖ := by ring_nf
        _ ≤ ‖T z - T z₀‖ + ‖T z₀ - z₀‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖z - z₀‖ + ρ / 4 := add_le_add h1 hT_z0_le
        _ ≤ ρ := by linarith
    have : CompleteSpace (Metric.closedBall z₀ ρ) := isClosed_closedBall.completeSpace_coe
    have hT_contr : ContractingWith (1 / 2 : NNReal)
        (hT_maps.restrict T (Metric.closedBall z₀ ρ) (Metric.closedBall z₀ ρ)) := by
      refine ⟨by norm_num, ?_⟩
      rw [lipschitzWith_iff_dist_le_mul]
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      change dist (T x) (T y) ≤ (1 / 2 : ℝ) * dist x y
      rw [dist_eq_norm, dist_eq_norm]
      exact hT_lip x hx y hy
    obtain ⟨⟨z₁, hz₁_mem⟩, hz₁_fix_sub, _, _⟩ :=
      hT_contr.exists_fixedPoint ⟨z₀, Metric.mem_closedBall_self (le_of_lt hρ_pos)⟩
        (edist_ne_top _ _)
    have hz₁_fix : T z₁ = z₁ := congrArg Subtype.val hz₁_fix_sub
    have hz₁_root : eval2C Φ w₁ z₁ = 0 := by
      have hfix : z₁ - eval2C Φ w₁ z₁ / d₀ = z₁ := hz₁_fix
      have hdiv0 : eval2C Φ w₁ z₁ / d₀ = 0 := by linear_combination -hfix
      exact (div_eq_zero_iff.1 hdiv0).resolve_right hd₀_ne
    have hz₁_dist : ‖z₁ - z₀‖ ≤ (2 * C_D / m₁) * ‖w₁ - w₀‖ := by
      have h1 : ‖z₁ - T z₀‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₀‖ := by
        have := hT_lip z₁ hz₁_mem z₀ (Metric.mem_closedBall_self (le_of_lt hρ_pos))
        rwa [hz₁_fix] at this
      have h2 : ‖z₁ - z₀‖ ≤ ‖z₁ - T z₀‖ + ‖T z₀ - z₀‖ := by
        calc ‖z₁ - z₀‖ = ‖(z₁ - T z₀) + (T z₀ - z₀)‖ := by ring_nf
          _ ≤ ‖z₁ - T z₀‖ + ‖T z₀ - z₀‖ := norm_add_le _ _
      linarith [show (2 * C_D / m₁) * ‖w₁ - w₀‖ = 2 * ((C_D / m₁) * ‖w₁ - w₀‖) by ring]
    refine ⟨z₁, hz₁_mem, hz₁_root, hz₁_dist, fun z' hz'_mem hz'_root => ?_⟩
    have hz'_fix : T z' = z' := by dsimp [T]; rw [hz'_root, zero_div, sub_zero]
    have h1 := hT_lip z' hz'_mem z₁ hz₁_mem
    rw [hz'_fix, hz₁_fix] at h1
    have h0 : ‖z' - z₁‖ = 0 := by linarith [norm_nonneg (z' - z₁)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  -- Uniform separation of distinct roots on `K`: `ρ < ‖z₁ - z₂‖`!
  have hroot_sep : ∀ w ∈ K, ∀ z₁ z₂ : ℂ,
      eval2C Φ w z₁ = 0 → eval2C Φ w z₂ = 0 → z₁ ≠ z₂ → ρ < ‖z₁ - z₂‖ := by
    intro w hw z₁ z₂ hz₁ hz₂ hne
    by_contra hle
    push Not at hle
    obtain ⟨z', _, _, _, huniq⟩ := hnewton w hw z₂ hz₂ w hw (by simp [le_of_lt hη_pos])
    have heq1 := huniq z₁ (Metric.mem_closedBall.2 (by simpa [dist_eq_norm] using hle)) hz₁
    have heq2 := huniq z₂ (Metric.mem_closedBall_self (le_of_lt hρ_pos)) hz₂
    exact hne (heq1.trans heq2.symm)
  -- Enumerate the `d` distinct roots of `specC Φ u₀`
  have hinit_roots : ∃ z₀ : Fin Φ.natDegree → ℂ, 𝓖                  z₀ ∧
      ∀ j, eval2C Φ u₀ (z₀ j) = 0 := by
    obtain ⟨hcard, hnd⟩ := hspec_roots u₀ hu0_K
    let l : List ℂ := (specC Φ u₀).roots.toList
    have hlen : l.length = Φ.natDegree := by
      rw [𝓆                     , hcard]
    have hl_nd : l.Nodup := ě.1                  (by simpa [l] using hnd)
    refine ⟨fun j => l.get ⟨j.1, by omega⟩, fun i j hij => ?_, fun j => ?_⟩
    · have := (List.Nodup.get_inj_iff hl_nd).1 hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · have hmem : l.get ⟨j.1, by omega⟩ ∈ (specC Φ u₀).roots := by
        rw [← 𝕩                  ]; exact 𝕬            _ _
      exact (𝓠                    (hmonic.map _).ne_zero).1 hmem
  obtain ⟨z_init, hz_init_inj, hz_init_rt⟩ := hinit_roots
  -- Choose radial step count `N ≥ 1` so each radial step has length `≤ step_bound`
  set step_bd : ℝ := min (η / 2) (ρ * m₁ / (8 * C_D))
  have hstep_pos : 0 < step_bd := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (r / step_bd)
  set N : ℕ := N0 + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrN_le : r / (N : ℝ) ≤ step_bd := by
    rw [div_le_iff₀ hN_pos]
    have h1 : r < (N0 : ℝ) * step_bd := (div_lt_iff₀ hstep_pos).1 hN0
    have h2 : (N0 : ℝ) + 1 = (N : ℝ) := by dsimp [N]; push_cast; ring
    nlinarith
  let seg (w : ℂ) (m : ℕ) : ℂ := u₀ + (((m : ℝ) / (N : ℝ) : ℝ) : ℂ) * (w - u₀)
  have hseg_K : ∀ w ∈ K, ∀ m ≤ N, seg w m ∈ K := by
    intro w hw m hm
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : seg w m - u₀ = (((m : ℝ) / (N : ℝ) : ℝ) : ℂ) * (w - u₀) := by dsimp [seg]; ring
    rw [h1, norm_mul, 𝓜                , 𝓢               , abs_of_nonneg (by positivity)]
    have hmn : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).2 (by exact_mod_cast hm)
    have hwr : ‖w - u₀‖ ≤ r := mem_closedBall_iff_norm.1 hw
    nlinarith [norm_nonneg (w - u₀)]
  have hseg_step : ∀ w ∈ K, ∀ m : ℕ, ‖seg w (m + 1) - seg w m‖ ≤ step_bd := by
    intro w hw m
    have h1 : seg w (m + 1) - seg w m = (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * (w - u₀) := by
      dsimp [seg]; push_cast; ring
    rw [h1, norm_mul, 𝓜                , 𝓢               , abs_of_nonneg (by positivity)]
    have hwr : ‖w - u₀‖ ≤ r := mem_closedBall_iff_norm.1 hw
    have : 1 / (N : ℝ) * ‖w - u₀‖ ≤ r / (N : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith [inv_nonneg.2 (le_of_lt hN_pos)]
    exact le_trans this hrN_le
  -- Construct opaque radial lifts `lift : Fin d → ℕ → ℂ → ℂ`
  have hex_lift : ∀ j : Fin Φ.natDegree, ∀ w ∈ K, ∃ f : ℕ → ℂ,
      f 0 = z_init j ∧
      (∀ m ≤ N, eval2C Φ (seg w m) (f m) = 0) ∧
      (∀ m < N, ‖f (m + 1) - f m‖ ≤ (2 * C_D / m₁) * ‖seg w (m + 1) - seg w m‖) := by
    intro j w hw
    have hstep_f : ∀ (m : ℕ) (z : ℂ), m < N → eval2C Φ (seg w m) z = 0 →
        ∃ z' : ℂ, eval2C Φ (seg w (m + 1)) z' = 0 ∧
          ‖z' - z‖ ≤ (2 * C_D / m₁) * ‖seg w (m + 1) - seg w m‖ := by
      intro m z hm hz
      have hdw : ‖seg w (m + 1) - seg w m‖ ≤ η :=
        le_trans (hseg_step w hw m) (le_trans (min_le_left _ _) (by linarith))
      obtain ⟨z', _, hrt', hdist', _⟩ :=
        hnewton (seg w m) (hseg_K w hw m (le_of_lt hm)) z hz
          (seg w (m + 1)) (hseg_K w hw (m + 1) hm) hdw
      exact ⟨z', hrt', hdist'⟩
    let recF : ∀ m : ℕ, {z : ℂ // m ≤ N → eval2C Φ (seg w m) z = 0} :=
      Nat.rec ⟨z_init j, fun _ => by simpa [seg] using hz_init_rt j⟩ fun m prev =>
        if hm : m < N then
          ⟨Classical.choose (hstep_f m prev.1 hm (prev.2 (le_of_lt hm))),
            fun _ => (Classical.choose_spec (hstep_f m prev.1 hm (prev.2 (le_of_lt hm)))).1⟩
        else ⟨0, fun hle => by omega⟩
    refine ⟨fun m => (recF m).1, rfl, fun m hm => (recF m).2 hm, fun m hm => ?_⟩
    change ‖(if h : m < N then _ else (⟨0, _⟩ : {z : ℂ // _})).1 - (recF m).1‖ ≤ _
    rw [dif_pos hm]
    exact (Classical.choose_spec (hstep_f m (recF m).1 hm ((recF m).2 (le_of_lt hm)))).2
  let lift : Fin Φ.natDegree → ℂ → ℕ → ℂ := fun j w =>
    if hw : w ∈ K then Classical.choose (hex_lift j w hw) else fun _ => 0
  have hlift0 : ∀ j, ∀ w ∈ K, lift j w 0 = z_init j := fun j w hw => by
    dsimp [lift]; rw [dif_pos hw]; exact (Classical.choose_spec (hex_lift j w hw)).1
  have hlift_rt : ∀ j, ∀ w ∈ K, ∀ m ≤ N, eval2C Φ (seg w m) (lift j w m) = 0 := fun j w hw => by
    dsimp [lift]; rw [dif_pos hw]; exact (Classical.choose_spec (hex_lift j w hw)).2.1
  have hlift_step : ∀ j, ∀ w ∈ K, ∀ m < N,
      ‖lift j w (m + 1) - lift j w m‖ ≤ (2 * C_D / m₁) * ‖seg w (m + 1) - seg w m‖ := fun j w hw => by
    dsimp [lift]; rw [dif_pos hw]; exact (Classical.choose_spec (hex_lift j w hw)).2.2
  have hstep_small : (2 * C_D / m₁) * step_bd ≤ ρ / 4 := by
    have h1 := min_le_right (η / 2) (ρ * m₁ / (8 * C_D))
    have h2 : (2 * C_D / m₁) * (ρ * m₁ / (8 * C_D)) = ρ / 4 := by
      field_simp [ne_of_gt hCD_pos, ne_of_gt hm₁_pos]; ring
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C_D / m₁)
    linarith
  -- Lipschitz continuity on `K` for all `‖w - w'‖ ≤ step_bd`!
  have hlift_lip : ∀ j, ∀ w₀ ∈ K, ∀ w₁ ∈ K, ‖w₁ - w₀‖ ≤ step_bd →
      ∀ m ≤ N, ‖lift j w₁ m - lift j w₀ m‖ ≤ (2 * C_D / m₁) * ‖w₁ - w₀‖ := by
    intro j w₀ hw₀ w₁ hw₁ hdw m
    induction m with
    | zero =>
      intro _
      rw [hlift0 j w₁ hw₁, hlift0 j w₀ hw₀, sub_self, norm_zero]
      positivity
    | succ m ih =>
      intro hm
      have hm_lt : m < N := 𝕽                 hm
      have hprev := ih (le_of_lt hm_lt)
      have hprev_lt : ‖lift j w₁ m - lift j w₀ m‖ ≤ ρ / 4 :=
        le_trans hprev (le_trans (mul_le_mul_of_nonneg_left hdw (by positivity)) hstep_small)
      have hs0 : ‖lift j w₀ (m + 1) - lift j w₀ m‖ ≤ ρ / 4 :=
        le_trans (hlift_step j w₀ hw₀ m hm_lt)
          (le_trans (mul_le_mul_of_nonneg_left (hseg_step w₀ hw₀ m) (by positivity)) hstep_small)
      have hs1 : ‖lift j w₁ (m + 1) - lift j w₁ m‖ ≤ ρ / 4 :=
        le_trans (hlift_step j w₁ hw₁ m hm_lt)
          (le_trans (mul_le_mul_of_nonneg_left (hseg_step w₁ hw₁ m) (by positivity)) hstep_small)
      have htri : ‖lift j w₁ (m + 1) - lift j w₀ (m + 1)‖ ≤ ρ := by
        calc ‖lift j w₁ (m + 1) - lift j w₀ (m + 1)‖
            = ‖(lift j w₁ (m + 1) - lift j w₁ m) + (lift j w₁ m - lift j w₀ m) -
                (lift j w₀ (m + 1) - lift j w₀ m)‖ := by ring_nf
          _ ≤ ‖(lift j w₁ (m + 1) - lift j w₁ m) + (lift j w₁ m - lift j w₀ m)‖ +
                ‖lift j w₀ (m + 1) - lift j w₀ m‖ := norm_sub_le _ _
          _ ≤ ‖lift j w₁ (m + 1) - lift j w₁ m‖ + ‖lift j w₁ m - lift j w₀ m‖ +
                ‖lift j w₀ (m + 1) - lift j w₀ m‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ρ := by linarith
      have hseg_diff : ‖seg w₁ (m + 1) - seg w₀ (m + 1)‖ ≤ ‖w₁ - w₀‖ := by
        have h1 : seg w₁ (m + 1) - seg w₀ (m + 1) = ((((m + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * (w₁ - w₀) := by
          dsimp [seg]; ring
        rw [h1, norm_mul, 𝓜                , 𝓢               , abs_of_nonneg (by positivity)]
        have hle1 : ((m + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).2 (by exact_mod_cast hm)
        nlinarith [norm_nonneg (w₁ - w₀)]
      have hseg_eta : ‖seg w₁ (m + 1) - seg w₀ (m + 1)‖ ≤ η :=
        le_trans hseg_diff (le_trans hdw (le_trans (min_le_left _ _) (by linarith)))
      obtain ⟨z', _, _, hdist', huniq⟩ := hnewton (seg w₀ (m + 1)) (hseg_K w₀ hw₀ (m + 1) hm)
        (lift j w₀ (m + 1)) (hlift_rt j w₀ hw₀ (m + 1) hm)
        (seg w₁ (m + 1)) (hseg_K w₁ hw₁ (m + 1) hm) hseg_eta
      have heq : lift j w₁ (m + 1) = z' :=
        huniq (lift j w₁ (m + 1)) (Metric.mem_closedBall.2 (by simpa [dist_eq_norm] using htri))
          (hlift_rt j w₁ hw₁ (m + 1) hm)
      rw [heq]
      exact le_trans hdist' (mul_le_mul_of_nonneg_left hseg_diff (by positivity))
  -- Distinctness of branches at every `w ∈ K`
  have hlift_inj : ∀ w ∈ K, ∀ m ≤ N, 𝓖                  (fun j => lift j w m) := by
    intro w hw m
    induction m with
    | zero =>
      intro _ i j hij
      change lift i w 0 = lift j w 0 at hij
      rw [hlift0 i w hw, hlift0 j w hw] at hij
      exact hz_init_inj hij
    | succ m ih =>
      intro hm i j hij
      change lift i w (m + 1) = lift j w (m + 1) at hij
      have hm_lt : m < N := 𝕽                 hm
      by_contra hne
      have hprev_ne : lift i w m ≠ lift j w m := fun h => hne (ih (le_of_lt hm_lt) h)
      have hsep_m := hroot_sep (seg w m) (hseg_K w hw m (le_of_lt hm_lt))
        (lift i w m) (lift j w m) (hlift_rt i w hw m (le_of_lt hm_lt))
        (hlift_rt j w hw m (le_of_lt hm_lt)) hprev_ne
      have hsi : ‖lift i w (m + 1) - lift i w m‖ ≤ ρ / 4 :=
        le_trans (hlift_step i w hw m hm_lt)
          (le_trans (mul_le_mul_of_nonneg_left (hseg_step w hw m) (by positivity)) hstep_small)
      have hsj : ‖lift j w (m + 1) - lift j w m‖ ≤ ρ / 4 :=
        le_trans (hlift_step j w hw m hm_lt)
          (le_trans (mul_le_mul_of_nonneg_left (hseg_step w hw m) (by positivity)) hstep_small)
      have hle : ‖lift i w m - lift j w m‖ ≤ ρ / 2 := by
        calc ‖lift i w m - lift j w m‖
            = ‖(lift j w (m + 1) - lift j w m) - (lift i w (m + 1) - lift i w m)‖ := by
                rw [hij]; ring_nf
          _ ≤ ‖lift j w (m + 1) - lift j w m‖ + ‖lift i w (m + 1) - lift i w m‖ := norm_sub_le _ _
          _ ≤ ρ / 2 := by linarith
      linarith
  -- Define final branches `g j w := lift j w N`
  let g : Fin Φ.natDegree → ℂ → ℂ := fun j w => lift j w N
  have hsegN : ∀ w : ℂ, seg w N = w := fun w => by
    dsimp [seg]
    have h1 : (((N : ℝ) / (N : ℝ) : ℝ) : ℂ) = 1 := by
      rw [div_self (ne_of_gt hN_pos)]; norm_cast
    rw [h1, one_mul, add_sub_cancel]
  have hg_rt : ∀ j, ∀ w ∈ K, eval2C Φ w (g j w) = 0 := fun j w hw => by
    simpa [g, hsegN w] using hlift_rt j w hw N le_rfl
  have hg_lip : ∀ j, ∀ w₀ ∈ K, ∀ w₁ ∈ K, ‖w₁ - w₀‖ ≤ step_bd →
      ‖g j w₁ - g j w₀‖ ≤ (2 * C_D / m₁) * ‖w₁ - w₀‖ := fun j w₀ hw₀ w₁ hw₁ hdw =>
    hlift_lip j w₀ hw₀ w₁ hw₁ hdw N le_rfl
  have hg_cont : ∀ j, ContinuousOn (g j) K := by
    intro j w₀ hw₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min step_bd (ε * m₁ / (4 * C_D)), by positivity, fun w hw hdw => ?_⟩
    rw [dist_eq_norm] at hdw ⊢
    have h1 := hg_lip j w₀ hw₀ w hw (le_trans (le_of_lt hdw) (min_le_left _ _))
    have h2 : ‖w - w₀‖ < ε * m₁ / (4 * C_D) := lt_of_lt_of_le hdw (min_le_right _ _)
    have h3 : (2 * C_D / m₁) * (ε * m₁ / (4 * C_D)) = ε / 2 := by
      field_simp [ne_of_gt hCD_pos, ne_of_gt hm₁_pos]; ring
    have h4 := mul_lt_mul_of_pos_left h2 (by positivity : 0 < 2 * C_D / m₁)
    linarith
  have hg_deriv : ∀ j, ∀ w₀ ∈ Metric.ball u₀ r,
      HasDerivAt (g j) (-(eval2C (pderivU Φ) w₀ (g j w₀) / eval2C (pderivZ Φ) w₀ (g j w₀))) w₀ :=
    fun j w₀ hw₀ => branch_hasDerivAt Φ (by positivity) hstep_pos (hg_rt j) (hg_lip j) hsep hw₀
  have hg_surj : ∀ w ∈ K, ∀ z : ℂ, eval2C Φ w z = 0 → ∃ j, g j w = z := by
    intro w hw z hz
    classical
    let img : Finset ℂ := 𝒲.image           (fun j => g j w)
    have hsub : img ⊆ (specC Φ w).roots.toFinset := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := 𝓵.1                hx
      exact 𝓺.2                     ((𝓠                    (hmonic.map _).ne_zero).2 (hg_rt j w hw))
    have hcard_img : img.card = Φ.natDegree := by
      rw [𝓷                              _ (hlift_inj w hw N le_rfl), 𝔰              ]
    have hcard_rts : (specC Φ w).roots.toFinset.card ≤ Φ.natDegree := by
      calc (specC Φ w).roots.toFinset.card ≤ (specC Φ w).roots.card := 𝕙                         _
        _ = Φ.natDegree := (hspec_roots w hw).1
    have heq : img = (specC Φ w).roots.toFinset :=
      Ń                              hsub (by omega)
    have hz_mem : z ∈ img := by
      rw [heq]
      exact 𝓺.2                     ((𝓠                    (hmonic.map _).ne_zero).2 hz)
    obtain ⟨j, _, hj⟩ := 𝓵.1                hz_mem
    exact ⟨j, hj⟩
  exact ⟨g, fun j w hw => (hg_deriv j w hw).differentiableAt.differentiableWithinAt,
    hg_cont, hg_rt, hg_surj, hg_deriv, ⟨ρ, hρ_pos, hroot_sep⟩⟩

/-! ## Section 2: Algebraic Derivatives, Real `k`-Fold Rolle, and Sparse Integer Roots -/

/-- Recursive numerator polynomials `P_m ∈ ℤ[u][z]` such that `g^{(m)} = P_m(w, g) / Φ_z(w, g)^{2m-1}`
for `m ≥ 1`. -/
private noncomputable def algDerivNum (Φ : Polynomial (Polynomial ℤ)) : ℕ → Polynomial (Polynomial ℤ)
  | 0 => 𝒢           
  | 1 => -pderivU Φ
  | m + 1 =>
    let Pm := algDerivNum Φ m
    let Φu := pderivU Φ
    let Φz := pderivZ Φ
    (pderivU Pm * Φz - pderivZ Pm * Φu) * Φz -
      𝒜            (𝒜            ((2 * m - 1 : ℕ) : ℤ)) * Pm *
        (pderivU Φz * Φz - pderivZ Φz * Φu)

private lemma iteratedDeriv_branch_eq_algDerivNum
    (Φ : Polynomial (Polynomial ℤ)) {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hderiv : ∀ w ∈ U, HasDerivAt g (-(eval2C (pderivU Φ) w (g w) / eval2C (pderivZ Φ) w (g w))) w)
    (hsep : ∀ w ∈ U, eval2C (pderivZ Φ) w (g w) ≠ 0) :
    ∀ m : ℕ, 1 ≤ m → ∀ w ∈ U,
      iteratedDeriv m g w = eval2C (algDerivNum Φ m) w (g w) / (eval2C (pderivZ Φ) w (g w)) ^ (2 * m - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro w hw
      rw [iteratedDeriv_one, (hderiv w hw).deriv]
      simp [algDerivNum, eval2C_neg, neg_div]
    | succ k =>
      intro w hw
      have hk1 : 1 ≤ k + 1 := by omega
      have h_eqOn : Set.EqOn (iteratedDeriv (k + 1) g)
          (fun x => eval2C (algDerivNum Φ (k + 1)) x (g x) /
            (eval2C (pderivZ Φ) x (g x)) ^ (2 * (k + 1) - 1)) U :=
        fun x hx => ih hk1 x hx
      have h_eq : iteratedDeriv (k + 2) g w =
          deriv (fun x => eval2C (algDerivNum Φ (k + 1)) x (g x) /
            (eval2C (pderivZ Φ) x (g x)) ^ (2 * (k + 1) - 1)) w := by
        rw [iteratedDeriv_succ]
        exact Filter.EventuallyEq.deriv_eq (𝔁                          (hU.mem_nhds hw) h_eqOn)
      rw [h_eq]
      set Pm := algDerivNum Φ (k + 1)
      set Φu := pderivU Φ
      set Φz := pderivZ Φ
      set r := 2 * (k + 1) - 1
      have hgz : eval2C Φz w (g w) ≠ 0 := hsep w hw
      have hP_d := hasDerivAt_eval2C_comp Pm (hderiv w hw)
      have hZ_d := (hasDerivAt_eval2C_comp Φz (hderiv w hw)).fun_pow r
      have hQ_d := hP_d.fun_div hZ_d (pow_ne_zero r hgz)
      rw [hQ_d.deriv]
      have hnum_eval : algDerivNum Φ (k + 2) =
          (pderivU Pm * Φz - pderivZ Pm * Φu) * Φz -
            𝒜            (𝒜            (r : ℤ)) * Pm *
              (pderivU Φz * Φz - pderivZ Φz * Φu) := by
        rfl
      rw [hnum_eval, eval2C_sub, eval2C_mul, eval2C_sub, eval2C_mul, eval2C_mul,
        eval2C_mul, eval2C_mul, eval2C_C, eval2C_sub, eval2C_mul, eval2C_mul]
      have hcast : evalIntPolyC w (𝒜            (r : ℤ)) = (r : ℂ) := by
        simp [evalIntPolyC]
      rw [hcast]
      have hpow1 : (eval2C Φz w (g w)) ^ (2 * (k + 2) - 1) =
          (eval2C Φz w (g w)) ^ r * (eval2C Φz w (g w)) ^ 2 := by
        rw [← pow_add]; congr 1
      have hpow2 : ((eval2C Φz w (g w)) ^ r) ^ 2 =
          (eval2C Φz w (g w)) ^ r * (eval2C Φz w (g w)) ^ r := sq _
      have hpow3 : (eval2C Φz w (g w)) ^ r =
          (eval2C Φz w (g w)) ^ (r - 1) * eval2C Φz w (g w) := by
        have hr1 : 1 ≤ r := by omega
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      rw [hpow1]
      have hzr_ne : (eval2C Φz w (g w)) ^ r ≠ 0 := pow_ne_zero r hgz
      have hzr1_ne : (eval2C Φz w (g w)) ^ (r - 1) ≠ 0 := pow_ne_zero (r - 1) hgz
      field_simp [hgz, hzr_ne, hzr1_ne]
      rw [hpow3]
      ring

/-- Real-part/imaginary-part iterated derivative of a holomorphic function restricted to `ℝ`. -/
private lemma iteratedDeriv_re_im_of_holomorphic {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) :
    ∀ m : ℕ, ∀ x : ℝ, (x : ℂ) ∈ U →
      iteratedDeriv m (fun t : ℝ => (g (t : ℂ)).re) x = (iteratedDeriv m g (x : ℂ)).re ∧
      iteratedDeriv m (fun t : ℝ => (g (t : ℂ)).im) x = (iteratedDeriv m g (x : ℂ)).im := by
  intro m
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hx
    have hre_ev : (fun t : ℝ => iteratedDeriv m (fun s : ℝ => (g (s : ℂ)).re) t) =ᶠ[𝓝 x]
        fun t : ℝ => (iteratedDeriv m g (t : ℂ)).re := by
      have hopen : IsOpen ((𝕻              : ℝ → ℂ) ⁻¹' U) := hU.preimage 𝔃                        
      exact 𝔁                          (hopen.mem_nhds hx) fun t ht => (ih t ht).1
    have him_ev : (fun t : ℝ => iteratedDeriv m (fun s : ℝ => (g (s : ℂ)).im) t) =ᶠ[𝓝 x]
        fun t : ℝ => (iteratedDeriv m g (t : ℂ)).im := by
      have hopen : IsOpen ((𝕻              : ℝ → ℂ) ⁻¹' U) := hU.preimage 𝔃                        
      exact 𝔁                          (hopen.mem_nhds hx) fun t ht => (ih t ht).2
    have hdiff_iter : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n g) U := by
      intro n
      induction n with
      | zero => simpa using hg
      | succ n ihn =>
        rw [iteratedDeriv_succ]
        exact ihn.deriv hU
    have hdiff_m : DifferentiableAt ℂ (iteratedDeriv m g) (x : ℂ) :=
      (hdiff_iter m).differentiableAt (hU.mem_nhds hx)
    have hcomp : HasDerivAt (fun t : ℝ => iteratedDeriv m g (t : ℂ)) (iteratedDeriv (m + 1) g (x : ℂ)) x := by
      rw [iteratedDeriv_succ]
      exact hdiff_m.hasDerivAt.comp_ofReal
    have hre_d : HasDerivAt (fun t : ℝ => (iteratedDeriv m g (t : ℂ)).re)
        (iteratedDeriv (m + 1) g (x : ℂ)).re x :=
      𝕛.hasFDerivAt.comp_hasDerivAt             x hcomp
    have him_d : HasDerivAt (fun t : ℝ => (iteratedDeriv m g (t : ℂ)).im)
        (iteratedDeriv (m + 1) g (x : ℂ)).im x :=
      ĥ.hasFDerivAt.comp_hasDerivAt             x hcomp
    constructor
    · rw [iteratedDeriv_succ, hre_ev.deriv_eq, hre_d.deriv]
    · rw [iteratedDeriv_succ, him_ev.deriv_eq, him_d.deriv]

/-- `m`-fold Rolle's theorem on an open interval containing `[x 0, x m]`. -/
private lemma exists_iteratedDeriv_eq_zero_of_zeros :
    ∀ (m : ℕ) {ψ : ℝ → ℝ} {a b : ℝ}, ContDiffOn ℝ m ψ (Set.Ioo a b) →
      ∀ (x : Fin (m + 1) → ℝ), StrictMono x → (∀ i, x i ∈ Set.Ioo a b) →
      (∀ i, ψ (x i) = 0) →
      ∃ ξ ∈ Set.Icc (x 0) (x (Fin.last m)), iteratedDeriv m ψ ξ = 0 := by
  intro m
  induction m with
  | zero =>
    intro ψ a b _ x _ _ h0
    exact ⟨x 0, ⟨le_rfl, le_rfl⟩, by simpa using h0 0⟩
  | succ m ih =>
    intro ψ a b hcd x hx_mono hx_mem h0
    have hex_y : ∀ i : Fin (m + 1), ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv ψ y = 0 := by
      intro i
      have hlt : x i.castSucc < x i.succ := hx_mono Fin.castSucc_lt_succ
      have hsub : Set.Icc (x i.castSucc) (x i.succ) ⊆ Set.Ioo a b := fun t ht =>
        ⟨lt_of_lt_of_le (hx_mem i.castSucc).1 ht.1, lt_of_le_of_lt ht.2 (hx_mem i.succ).2⟩
      have hcont : ContinuousOn ψ (Set.Icc (x i.castSucc) (x i.succ)) :=
        (hcd.continuousOn).mono hsub
      exact exists_deriv_eq_zero hlt hcont ((h0 i.castSucc).trans (h0 i.succ).symm)
    choose y hy_mem hy_d using hex_y
    have hy_mono : StrictMono y := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      have h1 : y i.castSucc < x i.castSucc.succ := (hy_mem i.castSucc).2
      have h2 : x i.succ.castSucc < y i.succ := (hy_mem i.succ).1
      have heq : i.castSucc.succ = i.succ.castSucc := by ext; simp
      rw [heq] at h1
      exact lt_trans h1 h2
    have hy_in : ∀ i : Fin (m + 1), y i ∈ Set.Ioo a b := fun i =>
      ⟨lt_trans (hx_mem i.castSucc).1 (hy_mem i).1, lt_trans (hy_mem i).2 (hx_mem i.succ).2⟩
    have hcd' : ContDiffOn ℝ m (deriv ψ) (Set.Ioo a b) := by
      have h1 : (m : WithTop ℕ∞) + 1 = ((m + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
      rw [← h1] at hcd
      exact hcd.deriv_of_isOpen isOpen_Ioo (by simp)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := ih hcd' y hy_mono hy_in hy_d
    refine ⟨ξ, ⟨le_trans (le_of_lt (hy_mem 0).1) hξ_mem.1,
      le_trans hξ_mem.2 (le_of_lt (hy_mem (Fin.last m)).2)⟩, ?_⟩
    rw [iteratedDeriv_succ']
    exact hξ_eq

/-- Iterated derivative of a real polynomial equals evaluation of its iterated formal derivative. -/
private lemma iteratedDeriv_poly_eval (Q : Polynomial ℝ) :
    ∀ k : ℕ, ∀ t : ℝ, iteratedDeriv k (fun s => Q.eval s) t = (𝓦                    ^[k] Q).eval t := by
  intro k
  induction k with
  | zero => intro t; simp
  | succ k ih =>
    intro t
    have heq : iteratedDeriv k (fun s => Q.eval s) = fun s => (𝓦                    ^[k] Q).eval s :=
      funext ih
    rw [iteratedDeriv_succ, heq, (𝓦                    ^[k] Q).hasDerivAt t |>.deriv,
      Ĝ                           ]

private lemma iterate_derivative_eval_of_natDegree_le {Q : Polynomial ℝ} {k : ℕ}
    (hdeg : Q.natDegree ≤ k) (t : ℝ) :
    (𝓦                    ^[k] Q).eval t = (k.factorial : ℝ) * Q.coeff k := by
  have h1 : 𝓦                    ^[k] Q = 𝒜            ((k.factorial : ℝ) * Q.coeff k) := by
    ext j
    rw [Č                                  , 𝔢                 ]
    split_ifs with hj
    · subst hj; simp [Nat.descFactorial_self]
    · have hgt : Q.natDegree < j + k := by omega
      rw [𝓗                                        hgt, smul_zero]
  rw [h1, 𝓍                ]

/-- Clean version: vanishing `k`-th derivative on `Ioo a b` implies polynomial of degree `< k`. -/
private lemma exists_poly_of_iteratedDeriv_eq_zero :
    ∀ (k : ℕ) {ψ : ℝ → ℝ} {a b : ℝ}, ContDiffOn ℝ k ψ (Set.Ioo a b) →
      (∀ t ∈ Set.Ioo a b, iteratedDeriv k ψ t = 0) →
      ∃ Q : Polynomial ℝ, (∀ j ≥ k, Q.coeff j = 0) ∧ ∀ t ∈ Set.Ioo a b, ψ t = Q.eval t := by
  intro k
  induction k with
  | zero =>
    intro ψ a b _ h0
    exact ⟨0, fun _ _ => by simp, fun t ht => by simpa using h0 t ht⟩
  | succ k ih =>
    intro ψ a b hcd h0
    by_cases hab : b ≤ a
    · exact ⟨0, fun _ _ => by simp, fun t ht => by linarith [ht.1, ht.2]⟩
    · push Not at hab
      have hcd' : ContDiffOn ℝ k (deriv ψ) (Set.Ioo a b) := by
        have h1 : (k : WithTop ℕ∞) + 1 = ((k + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
        rw [← h1] at hcd
        exact hcd.deriv_of_isOpen isOpen_Ioo (by simp)
      have h0' : ∀ t ∈ Set.Ioo a b, iteratedDeriv k (deriv ψ) t = 0 := fun t ht => by
        rw [← iteratedDeriv_succ']; exact h0 t ht
      obtain ⟨Q', hQ'_deg, hQ'_eq⟩ := ih hcd' h0'
      -- Integrate `Q'` formally to get `P : Polynomial ℝ` with `P.derivative = Q'`
      let P : Polynomial ℝ :=
        ∑ j ∈ 𝒱            k, 𝒴                   (j + 1) (Q'.coeff j / ((j + 1 : ℕ) : ℝ))
      have hP_deriv : P.derivative = Q' := by
        ext j
        rw [𝕎                          ]
        simp only [P, 𝓀                         , 𝒻                        ]
        by_cases hj : j < k
        · have hsum : (∑ i ∈ 𝒱            k,
              if i + 1 = j + 1 then Q'.coeff i / ((i + 1 : ℕ) : ℝ) else 0) =
              Q'.coeff j / ((j + 1 : ℕ) : ℝ) := by
            rw [𝔟                    j]
            · simp
            · intro i _ hne; simp [hne]
            · intro h; exact (h (𝓐.2                hj)).elim
          rw [hsum]
          have hne : ((j : ℝ) + 1) ≠ 0 := by positivity
          push_cast
          exact div_mul_cancel₀ _ hne
        · have hsum : (∑ i ∈ 𝒱            k,
              if i + 1 = j + 1 then Q'.coeff i / ((i + 1 : ℕ) : ℝ) else 0) = 0 := by
            refine 𝓭                  fun i hi => ?_
            have : i < k := 𝓐.1                hi
            have hne : i ≠ j := by omega
            simp [hne]
          rw [hsum, zero_mul, hQ'_deg j (by omega)]
      have hdiff_zero : ∀ t ∈ Set.Ioo a b, deriv (fun s => ψ s - P.eval s) t = 0 := by
        intro t ht
        have hψd : DifferentiableAt ℝ ψ t :=
          (hcd.differentiableOn (by simp) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
        rw [deriv_fun_sub hψd (P.hasDerivAt t).differentiableAt, (P.hasDerivAt t).deriv,
          hP_deriv, hQ'_eq t ht, sub_self]
      set t₀ : ℝ := (a + b) / 2
      have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
      have hconst : ∀ t ∈ Set.Ioo a b, ψ t - P.eval t = ψ t₀ - P.eval t₀ := by
        intro t ht
        exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo (convex_Ioo a b).isPreconnected
          (fun s hs => ((hcd.differentiableOn (by simp) s hs).differentiableAt
            (isOpen_Ioo.mem_nhds hs)).sub (P.hasDerivAt s).differentiableAt |>.differentiableWithinAt)
          hdiff_zero ht ht₀
      refine ⟨P + 𝒜            (ψ t₀ - P.eval t₀), fun j hj => ?_, fun t ht => ?_⟩
      · rw [𝓼                   , 𝔢                 , if_neg (by omega), add_zero]
        simp only [P, 𝓀                         , 𝒻                        ]
        refine 𝓭                  fun i hi => ?_
        have : i < k := 𝓐.1                hi
        have : i + 1 ≠ j := by omega
        simp [this]
      · simp only [𝔱                  , 𝓍                ]
        linarith [hconst t ht]

/-- Vandermonde-scaled divided difference bound: if `h : ℝ → ℝ` is `C^k` on `Ioo a b`,
`0 < |h^{(k)}| ≤ U` on `Icc (x 0) (x k)`, and `x : Fin (k + 1) → ℤ` is strictly increasing in `[m, m + L]`
with `h (x i) ∈ ℤ` for all `i`, then `1 ≤ L^(k*(k+1)/2) * U`. -/
private lemma integer_points_gap_bound {k : ℕ} {h : ℝ → ℝ} {a b U : ℝ} (hU : 0 ≤ U)
    (hcd : ContDiffOn ℝ k h (Set.Ioo a b))
    (x : Fin (k + 1) → ℤ) (hx_mono : StrictMono x)
    (hx_in : ∀ i, (x i : ℝ) ∈ Set.Ioo a b)
    (hy : ∀ i, ∃ y : ℤ, h (x i : ℝ) = (y : ℝ))
    (hderiv_ne : ∀ ξ ∈ Set.Icc (x 0 : ℝ) (x (Fin.last k) : ℝ), iteratedDeriv k h ξ ≠ 0)
    (hderiv_le : ∀ ξ ∈ Set.Icc (x 0 : ℝ) (x (Fin.last k) : ℝ), |iteratedDeriv k h ξ| ≤ U)
    {L : ℝ} (hL : 0 ≤ L) (hspan : (x (Fin.last k) : ℝ) - (x 0 : ℝ) ≤ L) :
    (1 : ℝ) ≤ L ^ (k * (k + 1) / 2) * U := by
  choose y hy_eq using hy
  let xr : Fin (k + 1) → ℝ := fun i => (x i : ℝ)
  have hxr_mono : StrictMono xr := fun i j hij => Int.cast_lt.2 (hx_mono hij)
  have hxr_inj : 𝖁         xr (𝒲           : Finset (Fin (k + 1))) :=
    fun i _ j _ hij => hxr_mono.injective hij
  let Q : Polynomial ℝ := Lagrange.interpolate 𝒲           xr (h ∘ xr)
  have hQ_deg : Q.natDegree ≤ k := by
    have hlt := Lagrange.degree_interpolate_lt (h ∘ xr) hxr_inj
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · rw [𝓏                              hQ0, Ņ               , Fintype.card_fin] at hlt
      have : Q.natDegree < k + 1 := WithBot.coe_lt_coe.1 hlt
      omega
  have hQ_eval : ∀ i : Fin (k + 1), Q.eval (xr i) = h (xr i) := fun i =>
    Lagrange.eval_interpolate_at_node (h ∘ xr) hxr_inj (𝒳               i)
  have hQ_cd : ContDiff ℝ ⊤ (fun t : ℝ => Q.eval t) := by
    have heq : (fun t : ℝ => Q.eval t) = fun t => ∑ i ∈ Q.support, Q.coeff i * t ^ i :=
      funext fun t => by rw [𝓓                     , 𝒯                 ]
    rw [heq]
    exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)
  have hψ_cd : ContDiffOn ℝ k (fun t => h t - Q.eval t) (Set.Ioo a b) :=
    hcd.sub ((hQ_cd.of_le le_top).contDiffOn)
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_iteratedDeriv_eq_zero_of_zeros k hψ_cd xr hxr_mono hx_in
    (fun i => by rw [hQ_eval i, sub_self])
  have hdiff_id : iteratedDeriv k (fun t => h t - Q.eval t) ξ =
      iteratedDeriv k h ξ - iteratedDeriv k (fun t => Q.eval t) ξ := by
    have hξ_open : ξ ∈ Set.Ioo a b :=
      ⟨lt_of_lt_of_le (hx_in 0).1 hξ_mem.1, lt_of_le_of_lt hξ_mem.2 (hx_in (Fin.last k)).2⟩
    have h1 : ContDiffAt ℝ k h ξ := hcd.contDiffAt (isOpen_Ioo.mem_nhds hξ_open)
    have h2 : ContDiffAt ℝ k (fun t => Q.eval t) ξ := (hQ_cd.of_le le_top).contDiffAt
    exact iteratedDeriv_sub h1 h2
  rw [hdiff_id, iteratedDeriv_poly_eval, iterate_derivative_eval_of_natDegree_le hQ_deg] at hξ_zero
  have hderiv_eq : iteratedDeriv k h ξ = (k.factorial : ℝ) * Q.coeff k := sub_eq_zero.1 hξ_zero
  -- Compute `Q.coeff k` explicitly from Lagrange basis
  have hQ_coeff : Q.coeff k =
      ∑ i : Fin (k + 1), (y i : ℝ) / (∏ j ∈ 𝒲.erase           i, (xr i - xr j)) := by
    dsimp [Q]
    rw [Lagrange.interpolate_apply, 𝓀                         ]
    refine 𝒰                rfl fun i _ => ?_
    rw [𝓔                     , 𝔸                  , hy_eq i]
    -- `Lagrange.basis Finset.univ xr i` is `∏ j ≠ i, C (xr i - xr j)⁻¹ * (X - C (xr j))`
    have hbasis_coeff : (Lagrange.basis 𝒲           xr i).coeff k =
        (∏ j ∈ 𝒲.erase           i, (xr i - xr j))⁻¹ := by
      have hcard_er : (𝒲.erase           i : Finset (Fin (k + 1))).card = k := by
        rw [ŋ                        (𝒳               i), 𝔰              ]; omega
      have hdeg_b : (Lagrange.basis 𝒲           xr i).natDegree = k := by
        rw [Lagrange.natDegree_basis hxr_inj (𝒳               i), 𝔰              ]; omega
      have hlc_b : (Lagrange.basis 𝒲           xr i).leadingCoeff =
          (∏ j ∈ 𝒲.erase           i, (xr i - xr j))⁻¹ := by
        rw [Lagrange.basis, 𝖜                           ]
        rw [← ĵ                      ]
        refine 𝓲                 rfl fun j hj => ?_
        have hne : xr i - xr j ≠ 0 := sub_ne_zero.2 fun h =>
          (𝓧.1                hj).1 (hxr_mono.injective h.symm)
        rw [Lagrange.basisDivisor, 𝔡                          , 𝕔                        ,
          𝖝                              , mul_one]
      rw [𝔍                      , hdeg_b] at hlc_b
      exact hlc_b
    rw [hbasis_coeff, div_eq_mul_inv]
  -- Multiply by the integer Vandermonde product `W = ∏_{i < j} (x j - x i)`
  let pairs : Finset (Fin (k + 1) × Fin (k + 1)) :=
    𝒲.filter           fun p => p.1 < p.2
  let W : ℤ := ∏ p ∈ pairs, (x p.2 - x p.1)
  have hW_pos : 0 < W := 𝔯               fun p hp => by
    have hlt : p.1 < p.2 := (𝒪.1                 hp).2
    have : x p.1 < x p.2 := hx_mono hlt
    omega
  have hpairs_card : pairs.card = k * (k + 1) / 2 := by
    have hbij : pairs.card = (𝒲           : Finset (Fin (k + 1))).offDiag.card / 2 := by
      have hpart : (𝒲           : Finset (Fin (k + 1))).offDiag =
          pairs ∪ pairs.image Prod.swap := by
        ext ⟨a, b⟩
        simp only [Ŀ                 , 𝒳              , true_and, ļ               ,
          𝓵               , pairs, 𝒪                , Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
        constructor
        · intro hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl hlt
          · exact Or.inr ⟨b, a, hgt, rfl, rfl⟩
        · rintro (hlt | ⟨c, d, hlt, rfl, rfl⟩)
          · exact ne_of_lt hlt
          · exact ne_of_gt hlt
      have hdisj : Disjoint pairs (pairs.image Prod.swap) := by
        rw [ń                   ]
        rintro ⟨a, b⟩ hab hba
        have h1 : a < b := (𝒪.1                 hab).2
        obtain ⟨⟨c, d⟩, hcd, heq⟩ := 𝓵.1                hba
        have h2 : c < d := (𝒪.1                 hcd).2
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact lt_asymm h1 h2
      have hcard_swap : (pairs.image Prod.swap).card = pairs.card :=
        𝓷                              _ Prod.swap_injective
      have htot := ņ                             hdisj
      rw [← hpart, hcard_swap] at htot
      omega
    rw [hbij, Ĺ                  , 𝔰              ]
    have : (k + 1) * (k + 1) - (k + 1) = k * (k + 1) := by
      have : (k + 1) * (k + 1) = k * (k + 1) + (k + 1) := by ring
      omega
    rw [this]
  -- Show `(W : ℝ) * Q.coeff k` is an integer!
  have hWQ_int : ∃ m : ℤ, (W : ℝ) * Q.coeff k = (m : ℝ) := by
    have hterm_int : ∀ i : Fin (k + 1), ∃ q : ℤ,
        (W : ℝ) / (∏ j ∈ 𝒲.erase           i, (xr i - xr j)) = (q : ℝ) := by
      intro i
      -- Partition `pairs` into pairs touching `i` and pairs not touching `i`
      let P_in := pairs.filter fun p => p.1 = i ∨ p.2 = i
      let P_out := pairs.filter fun p => ¬(p.1 = i ∨ p.2 = i)
      have hW_split : W = (∏ p ∈ P_in, (x p.2 - x p.1)) * (∏ p ∈ P_out, (x p.2 - x p.1)) := by
        dsimp [W, P_in, P_out]
        exact (𝔹                                      pairs (fun p => p.1 = i ∨ p.2 = i) _).symm
      -- Show `∏ j ≠ i, (x i - x j) = (-1)^(#{j > i}) * ∏ p ∈ P_in, (x p.2 - x p.1)`
      let sgn_cnt := (𝒲.filter           fun j : Fin (k + 1) => i < j).card
      have hPin_eq : (∏ j ∈ 𝒲.erase           i, (x i - x j)) =
          (-1 : ℤ) ^ sgn_cnt * ∏ p ∈ P_in, (x p.2 - x p.1) := by
        let φ : Fin (k + 1) → Fin (k + 1) × Fin (k + 1) := fun j => if j < i then (j, i) else (i, j)
        have hbij : ∏ p ∈ P_in, (x p.2 - x p.1) =
            ∏ j ∈ 𝒲.erase           i, (if j < i then x i - x j else x j - x i) := by
          refine (𝓹               (fun j _ => φ j) ?_ ?_ ?_ ?_).symm
          · intro j hj
            have hne : j ≠ i := (𝓧.1                hj).1
            simp only [P_in, pairs, 𝒪                , 𝒳              , true_and, φ]
            split_ifs with hlt
            · exact ⟨hlt, Or.inr rfl⟩
            · exact ⟨lt_of_le_of_ne (not_lt.1 hlt) hne.symm, Or.inl rfl⟩
          · intro a ha b hb hab
            have hna : a ≠ i := (𝓧.1                ha).1
            have hnb : b ≠ i := (𝓧.1                hb).1
            dsimp [φ] at hab
            split_ifs at hab with h1 h2 h2
            · exact congrArg Prod.fst hab
            · have := congrArg Prod.fst hab; exact (hna this).elim
            · have := congrArg Prod.fst hab; exact (hnb this.symm).elim
            · exact congrArg Prod.snd hab
          · intro ⟨a, b⟩ hab
            simp only [P_in, pairs, 𝒪                , 𝒳              , true_and] at hab
            rcases hab with ⟨hlt, rfl | rfl⟩
            · refine ⟨b, 𝓧.2                ⟨ne_of_gt hlt, 𝒳               _⟩, ?_⟩
              dsimp [φ]; rw [if_neg (not_lt_of_gt hlt)]
            · refine ⟨a, 𝓧.2                ⟨ne_of_lt hlt, 𝒳               _⟩, ?_⟩
              dsimp [φ]; rw [if_pos hlt]
          · intro j _
            dsimp [φ]; split_ifs <;> rfl
        rw [hbij]
        have hrew : ∏ j ∈ 𝒲.erase           i, (x i - x j) =
            ∏ j ∈ 𝒲.erase           i,
              ((if i < j then (-1 : ℤ) else 1) * (if j < i then x i - x j else x j - x i)) := by
          refine 𝓲                 rfl fun j hj => ?_
          have hne : j ≠ i := (𝓧.1                hj).1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [if_neg (not_lt_of_gt hlt), if_pos hlt, one_mul]
          · rw [if_pos hgt, if_neg (not_lt_of_gt hgt)]; ring
        rw [hrew, 𝕡                      ]
        congr 1
        rw [Ĵ              , ĸ                    , mul_one, 𝕷                ]
        congr 1
        dsimp [sgn_cnt]
        congr 1
        ext j
        simp only [𝒪                , 𝓧               , 𝒳              , and_true, true_and]
        exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
      let q : ℤ := (-1 : ℤ) ^ sgn_cnt * ∏ p ∈ P_out, (x p.2 - x p.1)
      refine ⟨q, ?_⟩
      have hden_ne : (∏ j ∈ 𝒲.erase           i, (xr i - xr j)) ≠ 0 :=
        𝓡.2                       fun j hj =>
          sub_ne_zero.2 fun h => (𝓧.1                hj).1 (hxr_mono.injective h.symm)
      rw [div_eq_iff hden_ne]
      have hden_cast : (∏ j ∈ 𝒲.erase           i, (xr i - xr j)) =
          ((∏ j ∈ 𝒲.erase           i, (x i - x j) : ℤ) : ℝ) := by
        simp [xr]
      rw [hden_cast]
      norm_cast
      rw [hPin_eq, hW_split]
      dsimp [q]
      have h1 : (-1 : ℤ) ^ sgn_cnt * (-1 : ℤ) ^ sgn_cnt = 1 := by
        rw [← mul_pow]; simp
      calc (∏ p ∈ P_in, (x p.2 - x p.1)) * (∏ p ∈ P_out, (x p.2 - x p.1))
          = ((-1 : ℤ) ^ sgn_cnt * (-1 : ℤ) ^ sgn_cnt) *
              ((∏ p ∈ P_in, (x p.2 - x p.1)) * (∏ p ∈ P_out, (x p.2 - x p.1))) := by
              rw [h1, one_mul]
        _ = (-1 : ℤ) ^ sgn_cnt * (∏ p ∈ P_out, (x p.2 - x p.1)) *
              ((-1 : ℤ) ^ sgn_cnt * ∏ p ∈ P_in, (x p.2 - x p.1)) := by ring
    choose q hq using hterm_int
    refine ⟨∑ i : Fin (k + 1), y i * q i, ?_⟩
    rw [hQ_coeff, 𝕚             ]
    push_cast
    refine 𝒰                rfl fun i _ => ?_
    rw [mul_div_left_comm, hq i]
  obtain ⟨m, hm⟩ := hWQ_int
  have hQ_ne : Q.coeff k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hderiv_eq
    exact hderiv_ne ξ hξ_mem hderiv_eq
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, 𝔭            ] at hm
    have hW_ne : (W : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hW_pos
    exact hQ_ne ((mul_eq_zero.1 hm).resolve_left hW_ne)
  have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := 𝖇              hm_ne
    exact_mod_cast this
  have hW_le : (W : ℝ) ≤ L ^ (k * (k + 1) / 2) := by
    have hcast : (W : ℝ) = ∏ p ∈ pairs, ((x p.2 : ℝ) - (x p.1 : ℝ)) := by
      dsimp [W]; push_cast; rfl
    rw [hcast]
    calc ∏ p ∈ pairs, ((x p.2 : ℝ) - (x p.1 : ℝ))
        ≤ ∏ _p ∈ pairs, L := by
          refine ĳ                   (fun p hp => ?_) (fun p hp => ?_)
          · have : x p.1 < x p.2 := hx_mono (𝒪.1                 hp).2
            have : (x p.1 : ℝ) < (x p.2 : ℝ) := by exact_mod_cast this
            linarith
          · have h1 : (x 0 : ℝ) ≤ (x p.1 : ℝ) := by exact_mod_cast hx_mono.monotone (Fin.zero_le p.1)
            have h2 : (x p.2 : ℝ) ≤ (x (Fin.last k) : ℝ) := by exact_mod_cast hx_mono.monotone (Fin.le_last p.2)
            linarith
      _ = L ^ pairs.card := 𝕷                 L
      _ = L ^ (k * (k + 1) / 2) := by rw [hpairs_card]
  have hfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hQ_abs : |Q.coeff k| ≤ U := by
    have h1 : (k.factorial : ℝ) * |Q.coeff k| ≤ U := by
      have h2 := hderiv_le ξ hξ_mem
      rwa [hderiv_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ))] at h2
    nlinarith [abs_nonneg (Q.coeff k)]
  calc (1 : ℝ) ≤ |(m : ℝ)| := hm_ge1
    _ = |(W : ℝ) * Q.coeff k| := by rw [← hm]
    _ = (W : ℝ) * |Q.coeff k| := by rw [abs_mul, abs_of_pos (by exact_mod_cast hW_pos)]
    _ ≤ L ^ (k * (k + 1) / 2) * U := mul_le_mul hW_le hQ_abs (abs_nonneg _) (by positivity)

/-- If a continuous root branch of a real-coefficient polynomial `Φ` takes a real value at one point
of an open real interval `Ioo a b` and distinct roots are uniformly separated by `ρ > 0`, then
the branch is real on the entire interval `Ioo a b`. -/
private lemma branch_real_on_Ioo (Φ : Polynomial (Polynomial ℤ)) {g : ℂ → ℂ}
    {a b ρ : ℝ} (hρ : 0 < ρ)
    (hcont : ContinuousOn (fun t : ℝ => g (t : ℂ)) (Set.Ioo a b))
    (hrt : ∀ t ∈ Set.Ioo a b, eval2C Φ (t : ℂ) (g (t : ℂ)) = 0)
    (hsep : ∀ t ∈ Set.Ioo a b, ∀ z₁ z₂ : ℂ,
      eval2C Φ (t : ℂ) z₁ = 0 → eval2C Φ (t : ℂ) z₂ = 0 → z₁ ≠ z₂ → ρ < ‖z₁ - z₂‖)
    {u₁ : ℝ} (hu₁ : u₁ ∈ Set.Ioo a b) (him₁ : (g (u₁ : ℂ)).im = 0) :
    ∀ t ∈ Set.Ioo a b, (g (t : ℂ)).im = 0 := by
  let diff : ℝ → ℝ := fun t => ‖g (t : ℂ) - starRingEnd ℂ (g (t : ℂ))‖
  have hdiff_cont : ContinuousOn diff (Set.Ioo a b) :=
    (hcont.sub (ħ.comp_continuousOn                       hcont)).norm
  have hdiff_dich : ∀ t ∈ Set.Ioo a b, diff t = 0 ∨ ρ < diff t := by
    intro t ht
    by_cases h0 : g (t : ℂ) = starRingEnd ℂ (g (t : ℂ))
    · left; dsimp [diff]; rw [← h0, sub_self, norm_zero]
    · right
      have hconj : eval2C Φ (t : ℂ) (starRingEnd ℂ (g (t : ℂ))) = 0 := by
        have h1 := eval2C_conj Φ (t : ℂ) (g (t : ℂ))
        rw [Ĩ                  , hrt t ht, map_zero] at h1
        exact h1
      exact hsep t ht (g (t : ℂ)) (starRingEnd ℂ (g (t : ℂ))) (hrt t ht) hconj h0
  have hdiff_u1 : diff u₁ = 0 := by
    dsimp [diff]
    have heq : starRingEnd ℂ (g (u₁ : ℂ)) = g (u₁ : ℂ) := by
      apply 𝕦           <;> simp [him₁]
    rw [heq, sub_self, norm_zero]
  intro t ht
  have hdiff_t : diff t = 0 := by
    rcases hdiff_dich t ht with h0 | hgt
    · exact h0
    · exfalso
      rcases le_total u₁ t with hle | hle
      · have hsub : Set.Icc u₁ t ⊆ Set.Ioo a b := fun s hs =>
          ⟨lt_of_lt_of_le hu₁.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
        have hivt := intermediate_value_Icc hle (hdiff_cont.mono hsub)
        have hmem : ρ / 2 ∈ Set.Icc (diff u₁) (diff t) := ⟨by linarith, by linarith⟩
        obtain ⟨s, hs, hds⟩ := hivt hmem
        rcases hdiff_dich s (hsub hs) with h0 | hgt' <;> linarith
      · have hsub : Set.Icc t u₁ ⊆ Set.Ioo a b := fun s hs =>
          ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 hu₁.2⟩
        have hivt := intermediate_value_Icc' hle (hdiff_cont.mono hsub)
        have hmem : ρ / 2 ∈ Set.Icc (diff u₁) (diff t) := ⟨by linarith, by linarith⟩
        obtain ⟨s, hs, hds⟩ := hivt hmem
        rcases hdiff_dich s (hsub hs) with h0 | hgt' <;> linarith
  have heq : g (t : ℂ) = starRingEnd ℂ (g (t : ℂ)) := sub_eq_zero.1 (norm_eq_zero.1 hdiff_t)
  have := congrArg Ħ          heq
  simp at this
  linarith

/- Main sparsity theorem: for any monic `Φ ∈ ℤ[u][z]` irreducible over `ℚ(u)` with `deg_z Φ ≥ 2`,
the number of integers `u ∈ [M, 2M)` for which `Φ(u, z)` has an integer root is `o(M)`. -/
open Classical in
private lemma sparse_int_roots (Φ : Polynomial (Polynomial ℤ))
    (hmonic : Φ.Monic) (hd : 2 ≤ Φ.natDegree)
    (hirr : Irreducible (Φ.map intPolyToRatFunc)) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      (((𝓋          M (2 * M)).filter fun u : ℕ =>
        ∃ z : ℤ, (Φ.map (𝒞                      (u : ℤ))).eval z = 0).card : ℝ) ≤ ε * (M : ℝ) := by
  intro ε hε
  obtain ⟨B, C_root, hC_root1, hroot_bd⟩ := monic_root_bound Φ hmonic
  set k : ℕ := B + 1
  have hk_pos : 1 ≤ k := Nat.succ_le_succ (𝖉           B)
  -- Separability Bézout: `Φ` and `Φ_z` are coprime in `ℚ(u)[z]`
  have hcop_z : IsCoprime (Φ.map intPolyToRatFunc) ((pderivZ Φ).map intPolyToRatFunc) := by
    have hΦK_deg : (Φ.map intPolyToRatFunc).natDegree = Φ.natDegree := hmonic.natDegree_map _
    have hdΦ_eq : (pderivZ Φ).map intPolyToRatFunc = (Φ.map intPolyToRatFunc).derivative := by
      simp [pderivZ, 𝓚                        ]
    rw [hdΦ_eq]
    have hder_ne : (Φ.map intPolyToRatFunc).derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun p => p.coeff (Φ.natDegree - 1)) h0
      rw [𝕎                          , 𝕜                    ,
        show Φ.natDegree - 1 + 1 = Φ.natDegree by omega, ← hΦK_deg,
        ċ                         , (hmonic.map _).leadingCoeff, one_mul] at hc
      have hcast : ((Φ.natDegree - 1 : ℕ) : RatFunc ℚ) + 1 = (Φ.natDegree : RatFunc ℚ) := by
        exact_mod_cast (show Φ.natDegree - 1 + 1 = Φ.natDegree by omega)
      rw [hΦK_deg, hcast] at hc
      have hne : ((Φ.natDegree : ℕ) : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact hne hc
    have hndvd : ¬ (Φ.map intPolyToRatFunc) ∣ (Φ.map intPolyToRatFunc).derivative := by
      intro hdvd
      have hle := 𝓂                              hdvd hder_ne
      have hlt : (Φ.map intPolyToRatFunc).derivative.natDegree < (Φ.map intPolyToRatFunc).natDegree :=
        𝖗                                  (by omega)
      omega
    exact (hirr.coprime_iff_not_dvd).2 hndvd
  obtain ⟨U_z, V_z, R_z, hRz_ne, hBez_z⟩ := bezout_int_poly hcop_z
  obtain ⟨R₀, hR₀_ge2, hRz_nz⟩ := exists_radius_evalIntPolyC_ne_zero hRz_ne
  -- Split on whether `Φ ∣ algDerivNum Φ k` in `ℚ(u)[z]`
  by_cases hdvd_k : (Φ.map intPolyToRatFunc) ∣ (algDerivNum Φ k).map intPolyToRatFunc
  · -- Case 1: `Φ ∣ P_k`, so every real branch is a polynomial of degree `< k`, giving at most `d * k` bad integers!
    have hbad_le : ∀ M : ℕ, 4 * R₀ ≤ (M : ℝ) →
        (((𝓋          M (2 * M)).filter fun u : ℕ =>
          ∃ z : ℤ, (Φ.map (𝒞                      (u : ℤ))).eval z = 0).card : ℝ) ≤
          (Φ.natDegree * k : ℝ) := by
      intro M hM
      -- Cover `[M, 2M)` by a SINGLE disk `closedBall u₀ r` with `u₀ = 3M/2`, `r = M`? Wait: `u₀ - r = M/2 ≥ 2 R₀ > R₀`!
      set u₀ : ℂ := ((3 * (M : ℝ) / 2 : ℝ) : ℂ)
      set r : ℝ := (M : ℝ)
      have hM_pos : 0 < (M : ℝ) := by linarith
      have hball_ge : ∀ w ∈ Metric.closedBall u₀ r, R₀ ≤ ‖w‖ := by
        intro w hw
        have h1 : ‖w - u₀‖ ≤ (M : ℝ) := mem_closedBall_iff_norm.1 hw
        have h2 : ‖u₀‖ = 3 * (M : ℝ) / 2 := by
          dsimp [u₀]; rw [𝓜                , 𝓢               , abs_of_pos (by positivity)]
        have h3 : ‖u₀‖ - ‖w‖ ≤ ‖u₀ - w‖ := norm_sub_norm_le u₀ w
        rw [norm_sub_rev] at h3
        linarith
      have hsep : ∀ w ∈ Metric.closedBall u₀ r, ∀ z : ℂ,
          eval2C Φ w z = 0 → eval2C (pderivZ Φ) w z ≠ 0 := by
        intro w hw z hz hdz0
        have h1 : eval2C (U_z * Φ + V_z * pderivZ Φ) w z = eval2C (𝒜            R_z) w z :=
          congrArg (fun P => eval2C P w z) hBez_z
        rw [eval2C_add, eval2C_mul, eval2C_mul, eval2C_C, hz, hdz0, mul_zero, mul_zero, add_zero] at h1
        exact hRz_nz w (hball_ge w hw) h1.symm
      obtain ⟨g, hg_diff, hg_cont, hg_rt, hg_surj, hg_deriv, ρ, hρ_pos, hroot_sep⟩ :=
        exists_holomorphic_root_branches Φ hmonic (by omega) hM_pos
          (fun w hw => le_trans (by linarith) (hball_ge w hw)) hsep
      -- Show each branch `g j` takes integer values at fewer than `k` integers in `[M, 2M)`!
      let badSet : Finset ℕ := (𝓋          M (2 * M)).filter fun u : ℕ =>
        ∃ z : ℤ, (Φ.map (𝒞                      (u : ℤ))).eval z = 0
      let branchSet (j : Fin Φ.natDegree) : Finset ℕ :=
        (𝓋          M (2 * M)).filter fun u : ℕ => ∃ z : ℤ, g j (u : ℂ) = (z : ℂ)
      have hsub_u : badSet ⊆ 𝒲.biUnion           branchSet := by
        intro u hu
        simp only [badSet, 𝒪                ] at hu
        obtain ⟨hu_ico, z, hz⟩ := hu
        have hu_mem : (u : ℂ) ∈ Metric.closedBall u₀ r := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have h1 : (u : ℂ) - u₀ = (((u : ℝ) - 3 * (M : ℝ) / 2 : ℝ) : ℂ) := by dsimp [u₀]; push_cast; ring
          rw [h1, 𝓜                , 𝓢               , abs_le]
          have hu1 : (M : ℝ) ≤ (u : ℝ) := by exact_mod_cast (𝒸.1              hu_ico).1
          have hu2 : (u : ℝ) < 2 * (M : ℝ) := by exact_mod_cast (𝒸.1              hu_ico).2
          constructor <;> linarith
        have hrt : eval2C Φ (u : ℂ) (z : ℂ) = 0 := by
          have h1 : eval2C Φ (u : ℂ) (z : ℂ) =
              (((Φ.map (𝒞                      (u : ℤ))).eval z : ℤ) : ℂ) := by
            simp only [eval2C, specC, evalIntPolyC, 𝒬                  , Polynomial.eval₂_eq_sum,
              𝒯                 , 𝔉           , 𝔛           , 𝔚           ,
              RingHom.comp_apply, 𝒷                         , 𝒵                        ]
            refine 𝒰                rfl fun i _ => ?_
            congr 1
            simp only [𝓓                     , 𝒯                 , 𝔉           , 𝔛           , 𝔚           ]
            rfl
          rw [h1, hz, 𝔭            ]
        obtain ⟨j, hj⟩ := hg_surj (u : ℂ) hu_mem (z : ℂ) hrt
        exact 𝔨.2                  ⟨j, 𝒳               j, 𝒪.2                 ⟨hu_ico, z, hj⟩⟩
      have hbr_card : ∀ j : Fin Φ.natDegree, (branchSet j).card < k := by
        intro j
        by_contra hge
        push Not at hge
        -- First show `g j` is real on `Ioo (M/2) (5M/2)` since it takes an integer value at some `u ∈ branchSet j`
        have hne_br : (branchSet j).Nonempty := ň.1               (by omega)
        obtain ⟨u₁, hu₁⟩ := hne_br
        obtain ⟨hu₁_ico, z₁, hz₁⟩ := 𝒪.1                 hu₁
        have hopen_in : ∀ t : ℝ, t ∈ Set.Ioo ((M : ℝ) / 2) (5 * (M : ℝ) / 2) →
            (t : ℂ) ∈ Metric.ball u₀ r := by
          intro t ht
          rw [Metric.mem_ball, dist_eq_norm]
          have h1 : (t : ℂ) - u₀ = ((t - 3 * (M : ℝ) / 2 : ℝ) : ℂ) := by dsimp [u₀]; push_cast; ring
          rw [h1, 𝓜                , 𝓢               , abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        have him0 : ∀ t ∈ Set.Ioo ((M : ℝ) / 2) (5 * (M : ℝ) / 2), (g j (t : ℂ)).im = 0 := by
          refine branch_real_on_Ioo Φ hρ_pos
            ((hg_cont j).comp 𝔃.continuousOn                         fun t ht =>
              Metric.ball_subset_closedBall (hopen_in t ht))
            (fun t ht => hg_rt j (t : ℂ) (Metric.ball_subset_closedBall (hopen_in t ht)))
            (fun t ht z₁ z₂ => hroot_sep (t : ℂ) (Metric.ball_subset_closedBall (hopen_in t ht)) z₁ z₂)
            (u₁ := (u₁ : ℝ)) ?_ ?_
          · have h1 : (M : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast (𝒸.1              hu₁_ico).1
            have h2 : (u₁ : ℝ) < 2 * (M : ℝ) := by exact_mod_cast (𝒸.1              hu₁_ico).2
            exact ⟨by linarith, by linarith⟩
          · rw [show ((u₁ : ℝ) : ℂ) = (u₁ : ℂ) by norm_cast, hz₁]; simp
        -- `iteratedDeriv k (g j) = 0` on `ball u₀ r` because `Φ ∣ P_k`!
        obtain ⟨W_k, hWk⟩ := hdvd_k
        obtain ⟨q_k, W0, hqk_ne, hW0⟩ := clear_denom_ratFunc_poly W_k
        have hPk_eq : 𝒜            q_k * algDerivNum Φ k = Φ * W0 := by
          apply 𝓊                        intPolyToRatFunc intPolyToRatFunc_injective
          simp only [𝒶                 , 𝒹               ]
          rw [hWk, ← mul_assoc, mul_comm (𝒜            (intPolyToRatFunc q_k)), mul_assoc, hW0]
        obtain ⟨R_qk, _, hRqk_nz⟩ := exists_radius_evalIntPolyC_ne_zero hqk_ne
        -- For every `w ∈ ball u₀ r`, `q_k(w) * P_k(w, g j w) = 0`, and `q_k(w) ≠ 0` outside a finite set, so by continuity `P_k(w, g j w) = 0` everywhere!
        have hPk_zero : ∀ t ∈ Set.Ioo ((M : ℝ) / 2) (5 * (M : ℝ) / 2),
            iteratedDeriv k (fun s : ℝ => (g j (s : ℂ)).re) t = 0 := by
          intro t ht
          rw [(iteratedDeriv_re_im_of_holomorphic isOpen_ball (hg_diff j) k t (hopen_in t ht)).1]
          rw [iteratedDeriv_branch_eq_algDerivNum Φ isOpen_ball (hg_deriv j)
            (fun w hw => hsep w (Metric.ball_subset_closedBall hw) (g j w)
              (hg_rt j w (Metric.ball_subset_closedBall hw))) k hk_pos (t : ℂ) (hopen_in t ht)]
          have hP0 : eval2C (algDerivNum Φ k) (t : ℂ) (g j (t : ℂ)) = 0 := by
            -- `q_k` has only finitely many roots, so `eval2C (algDerivNum Φ k) w (g j w) = 0` on a dense subset of `ball u₀ r`!
            have hcontP : ContinuousOn (fun w => eval2C (algDerivNum Φ k) w (g j w)) (Metric.ball u₀ r) :=
              (continuous_eval2C (algDerivNum Φ k)).comp_continuousOn
                (continuousOn_id.prodMk ((hg_cont j).mono Metric.ball_subset_closedBall))
            have hzero_ne : ∀ w ∈ Metric.ball u₀ r, evalIntPolyC w q_k ≠ 0 →
                eval2C (algDerivNum Φ k) w (g j w) = 0 := by
              intro w hw hqw
              have h1 := congrArg (fun P => eval2C P w (g j w)) hPk_eq
              rw [eval2C_mul, eval2C_mul, eval2C_C, hg_rt j w (Metric.ball_subset_closedBall hw), zero_mul] at h1
              exact (mul_eq_zero.1 h1).resolve_left hqw
            -- Since `q_k ≠ 0`, arbitrarily close to `(t : ℂ)` there is `w` with `evalIntPolyC w q_k ≠ 0`
            have hqC_ne : q_k.map (𝒦               ℂ) ≠ 0 := by
              intro h0
              exact hqk_ne (𝓊                        (𝒦               ℂ) 𝔓                  (by simpa using h0))
            by_contra hne
            have hopen_nz : IsOpen {w ∈ Metric.ball u₀ r | eval2C (algDerivNum Φ k) w (g j w) ≠ 0} := by
              have := hcontP.isOpen_inter_preimage isOpen_ball (isOpen_ne (x := (0 : ℂ)))
              simpa [Set.inter_def] using this
            have hmem_nz : (t : ℂ) ∈ {w ∈ Metric.ball u₀ r | eval2C (algDerivNum Φ k) w (g j w) ≠ 0} :=
              ⟨hopen_in t ht, hne⟩
            obtain ⟨δ, hδ, hsub_nz⟩ := Metric.isOpen_iff.1 hopen_nz (t : ℂ) hmem_nz
            -- `Metric.ball (t : ℂ) δ` is infinite, whereas roots of `q_k` are finite!
            have hinf : (Metric.ball (t : ℂ) δ).Infinite := by
              refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (t : ℂ) + ((δ / ((n : ℝ) + 2) : ℝ) : ℂ)) ?_ ?_
              · intro a b hab
                have h1 : ((δ / ((a : ℝ) + 2) : ℝ) : ℂ) = ((δ / ((b : ℝ) + 2) : ℝ) : ℂ) := add_left_cancel hab
                have h2 : δ / ((a : ℝ) + 2) = δ / ((b : ℝ) + 2) := Ģ                        h1
                have h3 : ((a : ℝ) + 2) = ((b : ℝ) + 2) := by
                  have := (div_eq_div_iff (by positivity) (by positivity)).1 h2
                  nlinarith
                exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
              · intro n
                rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, 𝓜                ,
                  𝓢               , abs_of_pos (by positivity)]
                exact div_lt_self hδ (by linarith)
            have hfin : ({w : ℂ | evalIntPolyC w q_k = 0}).Finite := by
              have hsub_r : {w : ℂ | evalIntPolyC w q_k = 0} ⊆ ((q_k.map (𝒦               ℂ)).roots.toFinset : Set ℂ) := by
                intro w hw
                exact 𝕿.2              (𝓺.2                    
                  ((𝓠                    hqC_ne).2 (by simpa [evalIntPolyC] using hw)))
              exact (𝕰                   _).subset hsub_r
            obtain ⟨w, hw_ball, hw_nz⟩ := (hinf.sdiff hfin).nonempty
            have hw_in := hsub_nz hw_ball
            exact hw_in.2 (hzero_ne w hw_in.1 hw_nz)
          rw [hP0, zero_div, Ğ              ]
        -- So `t ↦ (g j t).re` is a real polynomial `Q` of degree `< k` on `Ioo (M/2) (5M/2)`!
        have hcd_re : ContDiffOn ℝ k (fun s : ℝ => (g j (s : ℂ)).re) (Set.Ioo ((M : ℝ) / 2) (5 * (M : ℝ) / 2)) := by
          have h1 : ContDiffOn ℂ ⊤ (g j) (Metric.ball u₀ r) := (hg_diff j).contDiffOn isOpen_ball
          have h2 : ContDiffOn ℝ ⊤ (fun s : ℝ => g j (s : ℂ)) (Set.Ioo ((M : ℝ) / 2) (5 * (M : ℝ) / 2)) :=
            (h1.restrict_scalars ℝ).comp 𝕴.contDiff.contDiffOn                 hopen_in
          exact (𝕛.contDiff.comp_contDiffOn             h2).of_le le_top
        obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_poly_of_iteratedDeriv_eq_zero k hcd_re hPk_zero
        -- Since `branchSet j` has `≥ k` integers, Lagrange interpolation shows `Q` has rational coefficients!
        obtain ⟨S, hS_sub, hS_card⟩ := 𝔣                            hge
        have hS_int : ∀ u ∈ S, ∃ z : ℤ, Q.eval (u : ℝ) = (z : ℝ) := by
          intro u hu
          obtain ⟨hu_ico, z, hz⟩ := 𝒪.1                 (hS_sub hu)
          refine ⟨z, ?_⟩
          have hu_in : (u : ℝ) ∈ Set.Ioo ((M : ℝ) / 2) (5 * (M : ℝ) / 2) := by
            have h1 : (M : ℝ) ≤ (u : ℝ) := by exact_mod_cast (𝒸.1              hu_ico).1
            have h2 : (u : ℝ) < 2 * (M : ℝ) := by exact_mod_cast (𝒸.1              hu_ico).2
            exact ⟨by linarith, by linarith⟩
          rw [← hQ_eq (u : ℝ) hu_in, show ((u : ℝ) : ℂ) = (u : ℂ) by norm_cast, hz]
          simp
        choose yS hyS using hS_int
        -- Interpolate `(u, yS u)` over `ℚ` to get `Q_rat : Polynomial ℚ` agreeing with `Q` at all `k` points!
        let Q_rat : Polynomial ℚ :=
          Lagrange.interpolate S.attach (fun u => (u.1 : ℚ)) (fun u => (yS u.1 u.2 : ℚ))
        have hS_injQ : 𝖁         (fun u : {x // x ∈ S} => (u.1 : ℚ)) (S.attach : Set _) :=
          fun a _ b _ hab => Subtype.ext (𝕍                  hab)
        have hS_injR : 𝖁         (fun u : {x // x ∈ S} => (u.1 : ℝ)) (S.attach : Set _) :=
          fun a _ b _ hab => Subtype.ext (𝕍                  hab)
        have hQrat_deg : ∀ j ≥ k, Q_rat.coeff j = 0 := by
          intro j hj
          by_cases h0 : Q_rat = 0
          · simp [h0]
          · have hlt := Lagrange.degree_interpolate_lt (fun u : {x // x ∈ S} => (yS u.1 u.2 : ℚ)) hS_injQ
            rw [𝕳                 , hS_card, 𝓏                              h0] at hlt
            have : Q_rat.natDegree < k := WithBot.coe_lt_coe.1 hlt
            exact 𝓗                                        (by omega)
        have hQ_eq_rat : Q = Q_rat.map (𝓉           ℝ) := by
          have hdiff_deg : (Q - Q_rat.map (𝓉           ℝ)).natDegree < k ∨
              Q - Q_rat.map (𝓉           ℝ) = 0 := by
            by_cases h0 : Q - Q_rat.map (𝓉           ℝ) = 0
            · exact Or.inr h0
            · left
              by_contra hge'
              push Not at hge'
              have hlc := 𝓃.2                               h0
              rw [𝔍                      , 𝓻                   , 𝒾                   ,
                hQ_deg _ hge', hQrat_deg _ hge', map_zero, sub_zero] at hlc
              exact hlc rfl
          rcases hdiff_deg with hlt | h0
          · by_contra hne
            have hne' : Q - Q_rat.map (𝓉           ℝ) ≠ 0 := sub_ne_zero.2 hne
            have hroots : S.attach.image (fun u => (u.1 : ℝ)) ⊆
                (Q - Q_rat.map (𝓉           ℝ)).roots.toFinset := by
              intro r hr
              obtain ⟨u, _, rfl⟩ := 𝓵.1                hr
              refine 𝓺.2                     ((𝓠                    hne').2 ?_)
              rw [𝕨                , 𝔀                  , hyS u.1 u.2, 𝒬                  ]
              have hcast_ev : Polynomial.eval₂ (𝓉           ℝ) (u.1 : ℝ) Q_rat =
                  𝓉           ℝ (Q_rat.eval (u.1 : ℚ)) := by
                rw [Polynomial.eval₂_eq_sum, 𝓓                     , 𝒯                 ,
                  𝒯                 , map_sum]
                simp [map_mul, map_pow]
              rw [hcast_ev]
              have hev := Lagrange.eval_interpolate_at_node (fun v : {x // x ∈ S} => (yS v.1 v.2 : ℚ))
                hS_injQ (𝔖                 S u)
              rw [hev]
              simp
            have hcard1 : (S.attach.image (fun u => (u.1 : ℝ))).card = k := by
              rw [ŉ                          (fun a ha b hb h => hS_injR ha hb h),
                𝕳                 , hS_card]
            have hcard2 : (Q - Q_rat.map (𝓉           ℝ)).roots.toFinset.card ≤
                (Q - Q_rat.map (𝓉           ℝ)).natDegree :=
              le_trans (𝕙                         _) (Ď                      _)
            have hle := 𝔇                   hroots
            omega
          · exact sub_eq_zero.1 h0
        -- Now `Φ(t, Q_rat(t)) = 0` for all `t ∈ Ioo (M/2) (5M/2)`, hence as a polynomial in `ℚ[u]`, contradicting `Irreducible Φ` of `z`-deg `≥ 2`!
        let P_eval : Polynomial ℚ :=
          (Φ.map (𝒿                     (𝒦               ℚ))).eval Q_rat
        have hPeval_zero : P_eval = 0 := by
          by_contra hne
          have hneR : P_eval.map (𝓉           ℝ) ≠ 0 := by
            intro h0
            exact hne (𝓊                        (𝓉           ℝ) Rat.cast_injective (by simpa using h0))
          have hall : ∀ t ∈ Set.Ioo ((M : ℝ) / 2) (5 * (M : ℝ) / 2),
              (P_eval.map (𝓉           ℝ)).eval t = 0 := by
            intro t ht
            have hreal : g j (t : ℂ) = ((Q.eval t : ℝ) : ℂ) := by
              apply 𝕦          
              · exact hQ_eq t ht
              · simpa using him0 t ht
            have hrt := hg_rt j (t : ℂ) (Metric.ball_subset_closedBall (hopen_in t ht))
            rw [hreal, hQ_eq_rat] at hrt
            have hcast : eval2C Φ (t : ℂ) (((Q_rat.map (𝓉           ℝ)).eval t : ℝ) : ℂ) =
                (((P_eval.map (𝓉           ℝ)).eval t : ℝ) : ℂ) := by
              have h1 : P_eval = ∑ i ∈ Φ.support, (Φ.coeff i).map (𝒦               ℚ) * Q_rat ^ i := by
                dsimp [P_eval]
                rw [𝒬                  , Polynomial.eval₂_eq_sum, 𝒯                 ]; rfl
              rw [h1]
              simp only [eval2C, specC, evalIntPolyC, 𝒬                  ,
                Polynomial.eval₂_eq_sum, 𝒯                 ,
                𝔄                 , 𝒶                 , 𝔅                 ,
                𝓮                        , 𝓎                  , 𝔞                  ,
                ğ                 , ġ                 , Ġ                 ]
              refine 𝒰                rfl fun i _ => ?_
              congr 1
              rw [RingHom.comp_apply, 𝒷                         , 𝒵                        ,
                𝒬                  , Polynomial.eval₂_eq_sum, 𝒯                 ,
                𝖒                                   _ 𝔓                 ]
              refine 𝒰                rfl fun l _ => ?_
              simp
            rw [hcast] at hrt
            exact ģ.1                      hrt
          have hinf : (Set.Ioo ((M : ℝ) / 2) (5 * (M : ℝ) / 2)).Infinite :=
            Set.Ioo_infinite (by linarith)
          have hfin : ((P_eval.map (𝓉           ℝ)).roots.toFinset : Set ℝ).Finite :=
            𝕰                   _
          obtain ⟨t, ht, hnt⟩ := (hinf.sdiff hfin).nonempty
          exact hnt (𝕿.2              (𝓺.2                     ((𝓠                    hneR).2 (hall t ht))))
        -- `P_eval = 0` means `algebraMap (Polynomial ℚ) (RatFunc ℚ) Q_rat` is a root of `Φ.map intPolyToRatFunc`!
        have hrootK : (Φ.map intPolyToRatFunc).IsRoot (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q_rat) := by
          rw [𝕨                , 𝒬                  , intPolyToRatFunc, ← Polynomial.eval₂_map]
          have h1 : Polynomial.eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ))
              (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q_rat)
              (Φ.map (𝒿                     (𝒦               ℚ))) =
              algebraMap (Polynomial ℚ) (RatFunc ℚ) P_eval := by
            dsimp [P_eval]
            rw [Polynomial.eval₂_eq_sum, 𝓓                     , 𝒯                 ,
              𝒯                 , map_sum]
            simp [map_mul, map_pow]
          rw [h1, hPeval_zero, map_zero]
        have hdvd_lin : (𝒢            - 𝒜            (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q_rat)) ∣
            Φ.map intPolyToRatFunc := Ą.2                         hrootK
        rcases hirr.dvd_iff.1 hdvd_lin with hu | hass
        · have hdeg1 := 𝓘                                      hu
          simp at hdeg1
        · have hdeg_eq : (𝒢            - 𝒜            (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q_rat)).natDegree =
              (Φ.map intPolyToRatFunc).natDegree :=
            le_antisymm
              (𝓂                              hass.symm.dvd (hmonic.map _).ne_zero)
              (𝓂                              hass.dvd (Đ                          _))
          rw [𝖘                           , hmonic.natDegree_map] at hdeg_eq
          omega
      have hcard_le : badSet.card ≤ Φ.natDegree * k := by
        calc badSet.card ≤ (𝒲.biUnion           branchSet).card := 𝔇                   hsub_u
          _ ≤ ∑ j : Fin Φ.natDegree, (branchSet j).card := 𝔗                     
          _ ≤ ∑ _j : Fin Φ.natDegree, k := 𝓱                 fun j _ => le_of_lt (hbr_card j)
          _ = Φ.natDegree * k := by simp
      exact_mod_cast hcard_le
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (4 * R₀) ((Φ.natDegree * k : ℝ) / ε))
    refine ⟨M₀, fun M hM => ?_⟩
    have hM_ge : max (4 * R₀) ((Φ.natDegree * k : ℝ) / ε) < (M : ℝ) :=
      lt_of_lt_of_le hM₀ (by exact_mod_cast hM)
    have h1 := hbad_le M (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM_ge))
    have h2 : (Φ.natDegree * k : ℝ) / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_ge
    have h3 : (Φ.natDegree * k : ℝ) < ε * (M : ℝ) := by
      have := (div_lt_iff₀ hε).1 h2; linarith
    linarith
  · -- Case 2: `Φ ∤ P_k` in `ℚ(u)[z]` ⇒ Bézout gives nonvanishing `P_k`, Cauchy gives `O(M^{-1})`, `k`-fold Rolle gives `o(M)`!
    have hcop_k : IsCoprime (Φ.map intPolyToRatFunc) ((algDerivNum Φ k).map intPolyToRatFunc) :=
      (hirr.coprime_iff_not_dvd).2 hdvd_k
    obtain ⟨U_k, V_k, R_k, hRk_ne, hBez_k⟩ := bezout_int_poly hcop_k
    obtain ⟨R₁, hR₁_ge2, hRk_nz⟩ := exists_radius_evalIntPolyC_ne_zero hRk_ne
    set R_big : ℝ := max R₀ R₁
    have hRbig_ge2 : 2 ≤ R_big := le_trans hR₀_ge2 (le_max_left _ _)
    -- Cauchy constant: `C_cauchy := k! * C_root * 3^B * 4^k`
    set C_cauchy : ℝ := (k.factorial : ℝ) * C_root * (3 : ℝ) ^ B * (4 : ℝ) ^ k
    have hCc_pos : 0 < C_cauchy := by positivity
    -- Pick `M₀` large enough so: `M ≥ 4 R_big`, `L := ⌊M^{1/(k*(k+1))}⌋ ≥ 1`, `C_cauchy / √M < 1`, and `(d * k) * (M / L + 1) ≤ ε * M`!
    -- Even simpler: pick `L_target := ⌈2 * (Φ.natDegree * k + 1) / ε⌉`, then just need `L ≥ L_target` and `L^(k*(k+1)/2) * C_cauchy < M`!
    -- WAIT A SECOND!! Notice `L` does NOT even have to grow with `M` for a FIXED `ε`!!
    -- For FIXED `ε > 0`, pick a CONSTANT integer `L_int ≥ max 1 ⌈2 * (d * k) / ε⌉`!!
    -- THEN `L_int^(k*(k+1)/2) * C_cauchy` IS A **CONSTANT**, SO FOR ALL `M > max (4 R_big) (4 L_int) (L_int^(k*(k+1)/2) * C_cauchy + 1)`
    -- WE IMMEDIATELY GET `L_int^(k*(k+1)/2) * (C_cauchy / M) < 1` WITH **ZERO REAL EXPONENTS / FRACTIONAL POWERS**!!
    obtain ⟨L_int, hL_int⟩ := exists_nat_gt (max (1 : ℝ) (2 * ((Φ.natDegree * k : ℝ) + 1) / ε))
    have hL_pos : 1 ≤ L_int := by
      have : (1 : ℝ) < (L_int : ℝ) := lt_of_le_of_lt (le_max_left _ _) hL_int
      exact_mod_cast le_of_lt this
    have hL_real_pos : (0 : ℝ) < (L_int : ℝ) := by positivity
    set thresh : ℝ := max (4 * R_big)
      (max (8 * (L_int : ℝ))
        (max ((L_int : ℝ) ^ (k * (k + 1) / 2) * C_cauchy + 1)
             (2 * ((Φ.natDegree * k : ℝ) + 1) / ε)))
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt thresh
    refine ⟨M₀, fun M hM => ?_⟩
    have hM_gt : thresh < (M : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast hM)
    have hM_R : 4 * R_big < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
    have hM_L : 8 * (L_int : ℝ) < (M : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hM_gt
    have hM_C : (L_int : ℝ) ^ (k * (k + 1) / 2) * C_cauchy + 1 < (M : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM_gt
    have hM_eps : 2 * ((Φ.natDegree * k : ℝ) + 1) / ε < (M : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM_gt
    have hM_pos : 0 < (M : ℝ) := by linarith
    -- Key subinterval bound: EVERY subinterval `[u_*, u_* + L_int)` inside `[M, 2M)` has at most `Φ.natDegree * k` bad integers!
    have hsub_bound : ∀ u_star : ℕ, M ≤ u_star → u_star < 2 * M →
        (((𝓋          u_star (u_star + L_int)).filter fun u : ℕ =>
          ∃ z : ℤ, (Φ.map (𝒞                      (u : ℤ))).eval z = 0).card) ≤ Φ.natDegree * k := by
      intro u_star hu_lo hu_hi
      set u₀ : ℂ := (u_star : ℂ)
      set r : ℝ := (M : ℝ) / 2
      have hr_pos : 0 < r := by positivity
      have hball_ge : ∀ w ∈ Metric.closedBall u₀ r, R_big ≤ ‖w‖ := by
        intro w hw
        have h1 : ‖w - u₀‖ ≤ (M : ℝ) / 2 := mem_closedBall_iff_norm.1 hw
        have h2 : ‖u₀‖ = (u_star : ℝ) := by
          dsimp [u₀]; rw [𝔴                   ]
        have h3 : ‖u₀‖ - ‖w‖ ≤ ‖u₀ - w‖ := norm_sub_norm_le u₀ w
        rw [norm_sub_rev] at h3
        have huM : (M : ℝ) ≤ (u_star : ℝ) := by exact_mod_cast hu_lo
        linarith
      have hball_le : ∀ w ∈ Metric.closedBall u₀ r, ‖w‖ ≤ 3 * (M : ℝ) := by
        intro w hw
        have h1 : ‖w - u₀‖ ≤ (M : ℝ) / 2 := mem_closedBall_iff_norm.1 hw
        have h2 : ‖u₀‖ = (u_star : ℝ) := by dsimp [u₀]; rw [𝔴                   ]
        have hu2M : (u_star : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hu_hi
        calc ‖w‖ = ‖(w - u₀) + u₀‖ := by ring_nf
          _ ≤ ‖w - u₀‖ + ‖u₀‖ := norm_add_le _ _
          _ ≤ 3 * (M : ℝ) := by linarith
      have hsep : ∀ w ∈ Metric.closedBall u₀ r, ∀ z : ℂ,
          eval2C Φ w z = 0 → eval2C (pderivZ Φ) w z ≠ 0 := by
        intro w hw z hz hdz0
        have h1 := congrArg (fun P => eval2C P w z) hBez_z
        rw [eval2C_add, eval2C_mul, eval2C_mul, eval2C_C, hz, hdz0, mul_zero, mul_zero, add_zero] at h1
        exact hRz_nz w (le_trans (le_max_left R₀ R₁) (hball_ge w hw)) h1.symm
      have hPk_nz : ∀ w ∈ Metric.closedBall u₀ r, ∀ z : ℂ,
          eval2C Φ w z = 0 → eval2C (algDerivNum Φ k) w z ≠ 0 := by
        intro w hw z hz hpk0
        have h1 := congrArg (fun P => eval2C P w z) hBez_k
        rw [eval2C_add, eval2C_mul, eval2C_mul, eval2C_C, hz, hpk0, mul_zero, mul_zero, add_zero] at h1
        exact hRk_nz w (le_trans (le_max_right R₀ R₁) (hball_ge w hw)) h1.symm
      obtain ⟨g, hg_diff, hg_cont, hg_rt, hg_surj, hg_deriv, ρ, hρ_pos, hroot_sep⟩ :=
        exists_holomorphic_root_branches Φ hmonic (by omega) hr_pos
          (fun w hw => le_trans (by linarith) (hball_ge w hw)) hsep
      let badSub : Finset ℕ := (𝓋          u_star (u_star + L_int)).filter fun u : ℕ =>
        ∃ z : ℤ, (Φ.map (𝒞                      (u : ℤ))).eval z = 0
      let brSub (j : Fin Φ.natDegree) : Finset ℕ :=
        (𝓋          u_star (u_star + L_int)).filter fun u : ℕ => ∃ z : ℤ, g j (u : ℂ) = (z : ℂ)
      have hsub_u : badSub ⊆ 𝒲.biUnion           brSub := by
        intro u hu
        obtain ⟨hu_ico, z, hz⟩ := 𝒪.1                 hu
        have hu_mem : (u : ℂ) ∈ Metric.closedBall u₀ r := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have h1 : (u : ℂ) - u₀ = (((u : ℝ) - (u_star : ℝ) : ℝ) : ℂ) := by dsimp [u₀]; push_cast; ring
          rw [h1, 𝓜                , 𝓢               , abs_le]
          have hu1 : (u_star : ℝ) ≤ (u : ℝ) := by exact_mod_cast (𝒸.1              hu_ico).1
          have hu2 : (u : ℝ) < (u_star : ℝ) + (L_int : ℝ) := by exact_mod_cast (𝒸.1              hu_ico).2
          dsimp [r]; constructor <;> linarith
        have hrt : eval2C Φ (u : ℂ) (z : ℂ) = 0 := by
          have h1 : eval2C Φ (u : ℂ) (z : ℂ) =
              (((Φ.map (𝒞                      (u : ℤ))).eval z : ℤ) : ℂ) := by
            simp only [eval2C, specC, evalIntPolyC, 𝒬                  , Polynomial.eval₂_eq_sum,
              𝒯                 , 𝔉           , 𝔛           , 𝔚           ,
              RingHom.comp_apply, 𝒷                         , 𝒵                        ]
            refine 𝒰                rfl fun i _ => ?_
            congr 1
            simp only [𝓓                     , 𝒯                 , 𝔉           , 𝔛           , 𝔚           ]
            rfl
          rw [h1, hz, 𝔭            ]
        obtain ⟨j, hj⟩ := hg_surj (u : ℂ) hu_mem (z : ℂ) hrt
        exact 𝔨.2                  ⟨j, 𝒳               j, 𝒪.2                 ⟨hu_ico, z, hj⟩⟩
      have hbr_le : ∀ j : Fin Φ.natDegree, (brSub j).card ≤ k := by
        intro j
        by_contra hgt
        push Not at hgt
        -- Extract `k + 1` strictly increasing integers `x : Fin (k + 1) → ℕ` in `brSub j`
        obtain ⟨S, hS_sub, hS_card⟩ := 𝔣                            (Nat.succ_le_of_lt hgt)
        let xN : Fin (k + 1) → ℕ := fun i => (S.orderEmbOfFin hS_card) i
        let xZ : Fin (k + 1) → ℤ := fun i => (xN i : ℤ)
        have hxZ_mono : StrictMono xZ := fun a b hab =>
          Nat.cast_lt.2 ((S.orderEmbOfFin hS_card).strictMono hab)
        have hx_in_ico : ∀ i, xN i ∈ 𝓋          u_star (u_star + L_int) := fun i =>
          (𝒪.1                 (hS_sub (𝔫                        S hS_card i))).1
        have hx_int : ∀ i, ∃ z : ℤ, g j (xN i : ℂ) = (z : ℂ) := fun i =>
          (𝒪.1                 (hS_sub (𝔫                        S hS_card i))).2
        -- Open real interval `Ioo ((u_star : ℝ) - r) ((u_star : ℝ) + r)` maps into `Metric.ball u₀ r`
        have hopen_in : ∀ t : ℝ, t ∈ Set.Ioo ((u_star : ℝ) - r) ((u_star : ℝ) + r) →
            (t : ℂ) ∈ Metric.ball u₀ r := by
          intro t ht
          rw [Metric.mem_ball, dist_eq_norm]
          have h1 : (t : ℂ) - u₀ = ((t - (u_star : ℝ) : ℝ) : ℂ) := by dsimp [u₀]; push_cast; ring
          rw [h1, 𝓜                , 𝓢               , abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        -- Since `g j (xN 0) ∈ ℤ ⊂ ℝ`, `g j t` is real for ALL `t ∈ Ioo (u_star - r) (u_star + r)`!
        have him0 : ∀ t ∈ Set.Ioo ((u_star : ℝ) - r) ((u_star : ℝ) + r), (g j (t : ℂ)).im = 0 := by
          obtain ⟨z₀, hz₀⟩ := hx_int 0
          refine branch_real_on_Ioo Φ hρ_pos
            ((hg_cont j).comp 𝔃.continuousOn                         fun t ht =>
              Metric.ball_subset_closedBall (hopen_in t ht))
            (fun t ht => hg_rt j (t : ℂ) (Metric.ball_subset_closedBall (hopen_in t ht)))
            (fun t ht z₁ z₂ => hroot_sep (t : ℂ) (Metric.ball_subset_closedBall (hopen_in t ht)) z₁ z₂)
            (u₁ := (xN 0 : ℝ)) ?_ ?_
          · have h1 : (u_star : ℝ) ≤ (xN 0 : ℝ) := by exact_mod_cast (𝒸.1              (hx_in_ico 0)).1
            have h2 : (xN 0 : ℝ) < (u_star : ℝ) + (L_int : ℝ) := by
              exact_mod_cast (𝒸.1              (hx_in_ico 0)).2
            dsimp [r]; exact ⟨by linarith, by linarith⟩
          · rw [show ((xN 0 : ℝ) : ℂ) = (xN 0 : ℂ) by norm_cast, hz₀]; simp
        -- Therefore `iteratedDeriv k (fun t => (g j t).re) ξ = (iteratedDeriv k (g j) ξ).re` and `im = 0`!
        have hderiv_ne : ∀ ξ ∈ Set.Icc (xZ 0 : ℝ) (xZ (Fin.last k) : ℝ),
            iteratedDeriv k (fun t : ℝ => (g j (t : ℂ)).re) ξ ≠ 0 := by
          intro ξ hξ
          have hξ_open : ξ ∈ Set.Ioo ((u_star : ℝ) - r) ((u_star : ℝ) + r) := by
            have h1 : (u_star : ℝ) ≤ (xZ 0 : ℝ) := by
              dsimp [xZ]; exact_mod_cast (𝒸.1              (hx_in_ico 0)).1
            have h2 : (xZ (Fin.last k) : ℝ) < (u_star : ℝ) + (L_int : ℝ) := by
              dsimp [xZ]; exact_mod_cast (𝒸.1              (hx_in_ico (Fin.last k))).2
            dsimp [r]; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
          have hre_im := iteratedDeriv_re_im_of_holomorphic isOpen_ball (hg_diff j) k ξ (hopen_in ξ hξ_open)
          have him_d : (iteratedDeriv k (g j) (ξ : ℂ)).im = 0 := by
            rw [← hre_im.2]
            have hev : (fun t : ℝ => (g j (t : ℂ)).im) =ᶠ[𝓝 ξ] fun _ => (0 : ℝ) :=
              𝔁                          (isOpen_Ioo.mem_nhds hξ_open) him0
            rw [hev.iteratedDeriv_eq k]
            simp
          intro hre0
          rw [hre_im.1] at hre0
          have hc0 : iteratedDeriv k (g j) (ξ : ℂ) = 0 := 𝕦           hre0 him_d
          rw [iteratedDeriv_branch_eq_algDerivNum Φ isOpen_ball (hg_deriv j)
            (fun w hw => hsep w (Metric.ball_subset_closedBall hw) (g j w)
              (hg_rt j w (Metric.ball_subset_closedBall hw))) k hk_pos (ξ : ℂ) (hopen_in ξ hξ_open)] at hc0
          have hden_ne : (eval2C (pderivZ Φ) (ξ : ℂ) (g j (ξ : ℂ))) ^ (2 * k - 1) ≠ 0 :=
            pow_ne_zero _ (hsep (ξ : ℂ) (Metric.ball_subset_closedBall (hopen_in ξ hξ_open))
              (g j (ξ : ℂ)) (hg_rt j (ξ : ℂ) (Metric.ball_subset_closedBall (hopen_in ξ hξ_open))))
          have hnum0 := (div_eq_zero_iff.1 hc0).resolve_right hden_ne
          exact hPk_nz (ξ : ℂ) (Metric.ball_subset_closedBall (hopen_in ξ hξ_open))
            (g j (ξ : ℂ)) (hg_rt j (ξ : ℂ) (Metric.ball_subset_closedBall (hopen_in ξ hξ_open))) hnum0
        -- Cauchy bound on `closedBall (ξ : ℂ) (M / 4) ⊆ Metric.ball u₀ (M / 2)`!
        have hderiv_le : ∀ ξ ∈ Set.Icc (xZ 0 : ℝ) (xZ (Fin.last k) : ℝ),
            |iteratedDeriv k (fun t : ℝ => (g j (t : ℂ)).re) ξ| ≤ C_cauchy / (M : ℝ) := by
          intro ξ hξ
          have h1 : (u_star : ℝ) ≤ (xZ 0 : ℝ) := by
            dsimp [xZ]; exact_mod_cast (𝒸.1              (hx_in_ico 0)).1
          have h2 : (xZ (Fin.last k) : ℝ) < (u_star : ℝ) + (L_int : ℝ) := by
            dsimp [xZ]; exact_mod_cast (𝒸.1              (hx_in_ico (Fin.last k))).2
          have hξ_open : ξ ∈ Set.Ioo ((u_star : ℝ) - r) ((u_star : ℝ) + r) := by
            dsimp [r]; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
          have hre_im := iteratedDeriv_re_im_of_holomorphic isOpen_ball (hg_diff j) k ξ (hopen_in ξ hξ_open)
          rw [hre_im.1]
          have hsub_cl : Metric.closedBall (ξ : ℂ) ((M : ℝ) / 4) ⊆ Metric.ball u₀ r := by
            intro w hw
            rw [Metric.mem_ball, dist_eq_norm]
            have hdw : ‖w - (ξ : ℂ)‖ ≤ (M : ℝ) / 4 := mem_closedBall_iff_norm.1 hw
            have hdξ : ‖(ξ : ℂ) - u₀‖ ≤ (L_int : ℝ) := by
              have heq : (ξ : ℂ) - u₀ = ((ξ - (u_star : ℝ) : ℝ) : ℂ) := by dsimp [u₀]; push_cast; ring
              rw [heq, 𝓜                , 𝓢               , abs_le]
              constructor <;> linarith [hξ.1, hξ.2]
            calc ‖w - u₀‖ = ‖(w - (ξ : ℂ)) + ((ξ : ℂ) - u₀)‖ := by ring_nf
              _ ≤ ‖w - (ξ : ℂ)‖ + ‖(ξ : ℂ) - u₀‖ := norm_add_le _ _
              _ < r := by dsimp [r]; linarith
          have hdiff_cl : DiffContOnCl ℂ (g j) (Metric.ball (ξ : ℂ) ((M : ℝ) / 4)) := by
            have hcl_eq : closure (Metric.ball (ξ : ℂ) ((M : ℝ) / 4)) ⊆ Metric.ball u₀ r :=
              (Metric.closure_ball_subset_closedBall).trans hsub_cl
            exact ⟨(hg_diff j).mono (Metric.ball_subset_closedBall.trans hsub_cl),
              (hg_cont j).mono (hcl_eq.trans Metric.ball_subset_closedBall)⟩
          have hsph_bd : ∀ w ∈ Metric.sphere (ξ : ℂ) ((M : ℝ) / 4),
              ‖g j w‖ ≤ C_root * (3 * (M : ℝ)) ^ B := by
            intro w hw
            have hw_K : w ∈ Metric.closedBall u₀ r :=
              Metric.ball_subset_closedBall (hsub_cl (Metric.sphere_subset_closedBall hw))
            have h1 := hroot_bd w (g j w) (le_trans (by linarith) (hball_ge w hw_K)) (hg_rt j w hw_K)
            have h2 := pow_le_pow_left₀ (norm_nonneg w) (hball_le w hw_K) B
            nlinarith
          have hcauchy := Ĥ                                                          k
            (by positivity : 0 < (M : ℝ) / 4) hdiff_cl hsph_bd
          calc |(iteratedDeriv k (g j) (ξ : ℂ)).re|
              ≤ ‖iteratedDeriv k (g j) (ξ : ℂ)‖ := ĩ                      _
            _ ≤ (k.factorial : ℝ) * (C_root * (3 * (M : ℝ)) ^ B) / ((M : ℝ) / 4) ^ k := hcauchy
            _ = C_cauchy / (M : ℝ) := by
                dsimp [C_cauchy, k]
                rw [mul_pow, div_pow, pow_succ]
                field_simp [ne_of_gt hM_pos]
        have hcd_re : ContDiffOn ℝ k (fun s : ℝ => (g j (s : ℂ)).re)
            (Set.Ioo ((u_star : ℝ) - r) ((u_star : ℝ) + r)) := by
          have h1 : ContDiffOn ℂ ⊤ (g j) (Metric.ball u₀ r) := (hg_diff j).contDiffOn isOpen_ball
          have h2 : ContDiffOn ℝ ⊤ (fun s : ℝ => g j (s : ℂ))
              (Set.Ioo ((u_star : ℝ) - r) ((u_star : ℝ) + r)) :=
            (h1.restrict_scalars ℝ).comp 𝕴.contDiff.contDiffOn                 hopen_in
          exact (𝕛.contDiff.comp_contDiffOn             h2).of_le le_top
        have hgap := integer_points_gap_bound (by positivity : 0 ≤ C_cauchy / (M : ℝ))
          hcd_re xZ hxZ_mono
          (fun i => by
            have h1 : (u_star : ℝ) ≤ (xZ i : ℝ) := by
              dsimp [xZ]; exact_mod_cast (𝒸.1              (hx_in_ico i)).1
            have h2 : (xZ i : ℝ) < (u_star : ℝ) + (L_int : ℝ) := by
              dsimp [xZ]; exact_mod_cast (𝒸.1              (hx_in_ico i)).2
            dsimp [r]; exact ⟨by linarith, by linarith⟩)
          (fun i => by
            obtain ⟨z, hz⟩ := hx_int i
            exact ⟨z, by
              change (g j ((xN i : ℤ) : ℂ)).re = (z : ℝ)
              rw [show ((xN i : ℤ) : ℂ) = (xN i : ℂ) by norm_cast, hz]; simp⟩)
          hderiv_ne hderiv_le (le_of_lt hL_real_pos)
          (by
            have h1 : (u_star : ℝ) ≤ (xZ 0 : ℝ) := by
              dsimp [xZ]; exact_mod_cast (𝒸.1              (hx_in_ico 0)).1
            have h2 : (xZ (Fin.last k) : ℝ) < (u_star : ℝ) + (L_int : ℝ) := by
              dsimp [xZ]; exact_mod_cast (𝒸.1              (hx_in_ico (Fin.last k))).2
            linarith)
        have hlt1 : (L_int : ℝ) ^ (k * (k + 1) / 2) * (C_cauchy / (M : ℝ)) < 1 := by
          rw [mul_div_assoc', div_lt_one hM_pos]
          linarith
        linarith
      calc badSub.card ≤ (𝒲.biUnion           brSub).card := 𝔇                   hsub_u
        _ ≤ ∑ j : Fin Φ.natDegree, (brSub j).card := 𝔗                     
        _ ≤ ∑ _j : Fin Φ.natDegree, k := 𝓱                 fun j _ => hbr_le j
        _ = Φ.natDegree * k := by simp
    -- Partition `[M, 2M)` into `Q = M / L_int + 1` blocks of length `L_int`!
    let Q : ℕ := M / L_int + 1
    let Qset : Finset ℕ := (𝒱            Q).filter fun q => M + q * L_int < 2 * M
    let badAll : Finset ℕ := (𝓋          M (2 * M)).filter fun u : ℕ =>
      ∃ z : ℤ, (Φ.map (𝒞                      (u : ℤ))).eval z = 0
    have hcover : badAll ⊆ Qset.biUnion fun q =>
        (𝓋          (M + q * L_int) (M + q * L_int + L_int)).filter fun u : ℕ =>
          ∃ z : ℤ, (Φ.map (𝒞                      (u : ℤ))).eval z = 0 := by
      intro u hu
      obtain ⟨hu_ico, hz⟩ := 𝒪.1                 hu
      obtain ⟨hu1, hu2⟩ := 𝒸.1              hu_ico
      let q : ℕ := (u - M) / L_int
      have hdiv : q * L_int + (u - M) % L_int = u - M := by
        dsimp [q]; rw [mul_comm]; exact Nat.div_add_mod (u - M) L_int
      have hmod := Nat.mod_lt (u - M) (by omega : 0 < L_int)
      have hq_lt : q < Q := by
        dsimp [q, Q]
        have h1 : (u - M) / L_int ≤ M / L_int := Nat.div_le_div_right (by omega)
        omega
      have hq_mem : q ∈ Qset := 𝒪.2                 ⟨𝓐.2                hq_lt, by omega⟩
      refine 𝔨.2                  ⟨q, hq_mem, 𝒪.2                 ⟨?_, hz⟩⟩
      rw [𝒸             ]
      constructor <;> omega
    have hcard_all : badAll.card ≤ Q * (Φ.natDegree * k) := by
      calc badAll.card
          ≤ (Qset.biUnion fun q =>
              (𝓋          (M + q * L_int) (M + q * L_int + L_int)).filter fun u : ℕ =>
                ∃ z : ℤ, (Φ.map (𝒞                      (u : ℤ))).eval z = 0).card :=
              𝔇                   hcover
        _ ≤ ∑ q ∈ Qset,
              ((𝓋          (M + q * L_int) (M + q * L_int + L_int)).filter fun u : ℕ =>
                ∃ z : ℤ, (Φ.map (𝒞                      (u : ℤ))).eval z = 0).card :=
              𝔗                     
        _ ≤ ∑ _q ∈ Qset, (Φ.natDegree * k) :=
              𝓱                 fun q hq => hsub_bound (M + q * L_int) (by omega) (𝒪.1                 hq).2
        _ = Qset.card * (Φ.natDegree * k) := by simp
        _ ≤ Q * (Φ.natDegree * k) :=
              Nat.mul_le_mul_right _ (le_trans (Ŋ                     _ _) (by simp))
    -- Bound `(Q * d * k : ℝ) ≤ ε * M`
    have hQ_le : (Q : ℝ) ≤ (M : ℝ) / (L_int : ℝ) + 1 := by
      dsimp [Q]
      push_cast
      have : ((M / L_int : ℕ) : ℝ) ≤ (M : ℝ) / (L_int : ℝ) := Nat.cast_div_le
      linarith
    have hdk_L : (Φ.natDegree * k : ℝ) / (L_int : ℝ) ≤ ε / 2 := by
      have h1 : 2 * ((Φ.natDegree * k : ℝ) + 1) / ε < (L_int : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hL_int
      rw [div_le_iff₀ hL_real_pos]
      have h2 := (div_lt_iff₀ hε).1 h1
      linarith
    have hdk_M : (Φ.natDegree * k : ℝ) ≤ (ε / 2) * (M : ℝ) := by
      have h2 := (div_lt_iff₀ hε).1 hM_eps
      linarith
    calc (badAll.card : ℝ) ≤ (Q : ℝ) * (Φ.natDegree * k : ℝ) := by exact_mod_cast hcard_all
      _ ≤ ((M : ℝ) / (L_int : ℝ) + 1) * (Φ.natDegree * k : ℝ) :=
          mul_le_mul_of_nonneg_right hQ_le (by positivity)
      _ = (M : ℝ) * ((Φ.natDegree * k : ℝ) / (L_int : ℝ)) + (Φ.natDegree * k : ℝ) := by ring
      _ ≤ (M : ℝ) * (ε / 2) + (ε / 2) * (M : ℝ) := add_le_add
          (mul_le_mul_of_nonneg_left hdk_L (le_of_lt hM_pos)) hdk_M
      _ = ε * (M : ℝ) := by ring

/-! ## Section 3: Symmetric Compound Polynomials and Single-Polynomial HIT -/

/-- Monicize a polynomial `Ψ ∈ ℤ[u][z]` of degree `r ≥ 1` via `Θ(u, w) = lc(u)^(r-1) Ψ(u, w / lc(u))`. -/
private noncomputable def monicizeIntPoly (Ψ : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  let r := Ψ.natDegree
  let c := Ψ.leadingCoeff
  𝒢            ^ r + ∑ j ∈ 𝒱            r, 𝒴                   j (c ^ (r - 1 - j) * Ψ.coeff j)

private lemma monicizeIntPoly_monic {Ψ : Polynomial (Polynomial ℤ)} (_hdeg : 1 ≤ Ψ.natDegree) :
    (monicizeIntPoly Ψ).Monic ∧ (monicizeIntPoly Ψ).natDegree = Ψ.natDegree := by
  set r := Ψ.natDegree
  set c := Ψ.leadingCoeff
  have hsum_lt : (∑ j ∈ 𝒱            r, 𝒴                   j (c ^ (r - 1 - j) * Ψ.coeff j)).degree < r := by
    refine lt_of_le_of_lt (𝕕                        _ _) ?_
    refine (𝕵                 (WithBot.bot_lt_coe r)).2 fun j hj => ?_
    have hj_lt : j < r := 𝓐.1                hj
    exact lt_of_le_of_lt (𝕆                             _ _) (WithBot.coe_lt_coe.2 hj_lt)
  have hmon : (monicizeIntPoly Ψ).Monic := by
    dsimp [monicizeIntPoly]
    exact 𝕐                          hsum_lt
  have hnd : (monicizeIntPoly Ψ).natDegree = r := by
    dsimp [monicizeIntPoly]
    rw [𝖖                                        ]
    rw [Ĉ                                          (by simpa [𝕗                      ] using hsum_lt),
      𝕗                      ]
  exact ⟨hmon, hnd⟩

private lemma monicizeIntPoly_eval {R : Type*} [CommRing R] (φ : Polynomial ℤ →+* R)
    {Ψ : Polynomial (Polynomial ℤ)} (hdeg : 1 ≤ Ψ.natDegree) (z : R) :
    ((monicizeIntPoly Ψ).map φ).eval (φ Ψ.leadingCoeff * z) =
      (φ Ψ.leadingCoeff) ^ (Ψ.natDegree - 1) * (Ψ.map φ).eval z := by
  set r := Ψ.natDegree
  set c := Ψ.leadingCoeff
  dsimp [monicizeIntPoly]
  rw [𝕣                 , 𝔅                 , 𝓾               , 𝔄                 ,
    𝔱                  , 𝔞                  , 𝓨                , 𝓮                        ]
  have hterm : ∀ j ∈ 𝒱            r,
      ((𝒴                   j (c ^ (r - 1 - j) * Ψ.coeff j)).map φ).eval (φ c * z) =
        (φ c) ^ (r - 1) * (φ (Ψ.coeff j) * z ^ j) := by
    intro j hj
    have hj_lt : j < r := 𝓐.1                hj
    rw [𝔊                      , 𝔂                       , map_mul, map_pow, mul_pow]
    have hpow : (φ c) ^ (r - 1 - j) * (φ c) ^ j = (φ c) ^ (r - 1) := by
      rw [← pow_add]; congr 1; omega
    calc (φ c) ^ (r - 1 - j) * φ (Ψ.coeff j) * ((φ c) ^ j * z ^ j)
        = ((φ c) ^ (r - 1 - j) * (φ c) ^ j) * (φ (Ψ.coeff j) * z ^ j) := by ring
      _ = (φ c) ^ (r - 1) * (φ (Ψ.coeff j) * z ^ j) := by rw [hpow]
  rw [𝒰                rfl hterm, ← 𝕚             ]
  have hlead : (φ c * z) ^ r = (φ c) ^ (r - 1) * (φ c * z ^ r) := by
    rw [mul_pow]
    have h1 : (φ c) ^ r = (φ c) ^ (r - 1) * φ c := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    rw [h1]; ring
  rw [hlead, ← mul_add]
  congr 1
  have hev : (Ψ.map φ).eval z =
      ∑ j ∈ 𝒱            (r + 1), φ (Ψ.coeff j) * z ^ j := by
    rw [𝒬                  , Polynomial.eval₂_eq_sum_range]
  rw [hev, 𝔳                    , add_comm]
  rfl

private lemma monicizeIntPoly_irreducible {Ψ : Polynomial (Polynomial ℤ)}
    (hdeg : 1 ≤ Ψ.natDegree) (hirr : Irreducible (Ψ.map intPolyToRatFunc)) :
    Irreducible ((monicizeIntPoly Ψ).map intPolyToRatFunc) := by
  set K := RatFunc ℚ
  set c : K := intPolyToRatFunc Ψ.leadingCoeff
  have hΨ_ne : Ψ ≠ 0 := by intro h0; rw [h0, 𝓥                        ] at hdeg; omega
  have hc_ne : c ≠ 0 := by
    intro h0
    exact 𝓃.2                               hΨ_ne
      (intPolyToRatFunc_injective (by simpa [c] using h0))
  -- Linear change of variable `z ↦ c * z` in `K[X]`
  let e : Polynomial K ≃+* Polynomial K :=
    { toFun := fun P => P.comp (𝒜            c * 𝒢           )
      invFun := fun P => P.comp (𝒜            c⁻¹ * 𝒢           )
      left_inv := fun P => by
        dsimp only
        rw [𝔔                    , 𝓳                  , 𝓸                , 𝔏                ,
          ← mul_assoc, ← 𝓫               , mul_inv_cancel₀ hc_ne, map_one, one_mul, 𝔥                ]
      right_inv := fun P => by
        dsimp only
        rw [𝔔                    , 𝓳                  , 𝓸                , 𝔏                ,
          ← mul_assoc, ← 𝓫               , inv_mul_cancel₀ hc_ne, map_one, one_mul, 𝔥                ]
      map_mul' := fun _ _ => 𝓳                   _ _ _
      map_add' := fun _ _ => 𝕠                   }
  have heq : e ((monicizeIntPoly Ψ).map intPolyToRatFunc) =
      𝒜            (c ^ (Ψ.natDegree - 1)) * (Ψ.map intPolyToRatFunc) := by
    apply 𝕧                
    intro z
    simp only [e, RingEquiv.coe_mk, Equiv.coe_fn_mk, 𝕝                   , 𝓎                  ,
      𝓍                , 𝓨                ]
    exact monicizeIntPoly_eval intPolyToRatFunc hdeg z
  have hirr_rhs : Irreducible (𝒜            (c ^ (Ψ.natDegree - 1)) * (Ψ.map intPolyToRatFunc)) := by
    have hu : IsUnit (𝒜            (c ^ (Ψ.natDegree - 1)) : Polynomial K) :=
      isUnit_C.2 (isUnit_iff_ne_zero.2 (pow_ne_zero _ hc_ne))
    have hass : Associated (Ψ.map intPolyToRatFunc)
        (𝒜            (c ^ (Ψ.natDegree - 1)) * (Ψ.map intPolyToRatFunc)) :=
      ⟨hu.unit, by simp [mul_comm]⟩
    exact hass.irreducible hirr
  rw [← heq] at hirr_rhs
  exact (MulEquiv.irreducible_iff e.toMulEquiv).1 hirr_rhs

/-- Vieta's formula: evaluating `MvPolynomial.esymm (Fin r) ℤ (j + 1)` at the roots `β : Fin r → E`
of a monic polynomial `H.map φ = ∏ i, (X - C (β i))` gives `(-1)^(j + 1) * φ (H.coeff (r - (j + 1)))`. -/
private lemma aeval_esymm_eq_signed_coeff {E : Type*} [CommRing E] (φ : Polynomial ℤ →+* E)
    {H : Polynomial (Polynomial ℤ)} {r : ℕ} (_hr : H.natDegree = r)
    (β : Fin r → E) (hsplit : H.map φ = ∏ i : Fin r, (𝒢            - 𝒜            (β i)))
    (j : Fin r) :
    𝓇                  β (𝔲                  (Fin r) ℤ (j.1 + 1)) =
      (-1 : E) ^ (j.1 + 1) * φ (H.coeff (r - (j.1 + 1))) := by
  have hcoeff := congrArg (fun P => P.coeff (r - (j.1 + 1))) hsplit
  rw [𝒾                   ] at hcoeff
  rw [hcoeff]
  have hprod_ms : (∏ i : Fin r, (𝒢            - 𝒜            (β i))) =
      ((𝒲.val.map           β).map fun t => 𝒢            - 𝒜            t).prod := by
    rw [ę               ]; rfl
  rw [hprod_ms]
  have hcard : (𝒲.val.map           β).card = r := by simp
  have hprod := Ė                           (𝒲.val.map           β) (k := r - (j.1 + 1)) (by omega)
  have hsub : (𝒲.val.map           β).card - (r - (j.1 + 1)) = j.1 + 1 := by omega
  rw [hsub] at hprod
  rw [hprod, ← mul_assoc, ← mul_pow]
  have hm1 : (-1 : E) * (-1 : E) = 1 := by ring
  rw [hm1, one_pow, one_mul, 𝖏                                         ]

private lemma prod_fin_get {α β : Type*} [CommMonoid β] (L : List α) (f : α → β) :
    (∏ i : Fin L.length, f (L.get i)) = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t _ => simp [Fin.prod_univ_succ]

/-- Symmetric compound polynomial `P_k ∈ ℤ[u][z]` for degree-`k` factors (`1 ≤ k < r`) of a monic
irreducible `H ∈ ℤ[u][y]` over `ℚ(u)`. -/
private lemma exists_symmetric_compound (H : Polynomial (Polynomial ℤ))
    (hmonic : H.Monic) (_hr : 2 ≤ H.natDegree)
    (hirr : Irreducible (H.map intPolyToRatFunc))
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k < H.natDegree) :
    ∃ (P : Polynomial (Polynomial ℤ)) (t : ℕ),
      P.Monic ∧
      (∀ c : RatFunc ℚ, (P.map intPolyToRatFunc).eval c ≠ 0) ∧
      (∀ (u : ℤ) (g : Polynomial ℤ), g.Monic → g.natDegree = k →
        g ∣ H.map (𝒞                      u) →
        (P.map (𝒞                      u)).eval (∑ ℓ : Fin k, (t : ℤ) ^ ℓ.1 * g.coeff ℓ.1) = 0) := by
  set r := H.natDegree
  set K := RatFunc ℚ
  set HK : Polynomial K := H.map intPolyToRatFunc
  have hHK_monic : HK.Monic := hmonic.map intPolyToRatFunc
  have hHK_deg : HK.natDegree = r := hmonic.natDegree_map intPolyToRatFunc
  set F := HK.SplittingField
  -- Enumerate the `r` roots `α : Fin r → F` of `HK` in `F`
  have hF_splits : (HK.map (algebraMap K F)).Splits := Polynomial.SplittingField.splits HK
  have hF_card : (HK.map (algebraMap K F)).roots.card = r := by
    have := 𝓑                                         hF_splits
    rw [hHK_monic.natDegree_map, hHK_deg] at this
    exact this.symm
  let α : Fin r → F := fun i =>
    (HK.map (algebraMap K F)).roots.toList.get ⟨i.1, by rw [𝓆                     , hF_card]; exact i.2⟩
  have hHK_prod : HK.map (algebraMap K F) = ∏ i : Fin r, (𝒢            - 𝒜            (α i)) := by
    have h1 := hF_splits.eq_prod_roots_of_monic (hHK_monic.map (algebraMap K F))
    rw [h1]
    have hlist : (HK.map (algebraMap K F)).roots =
        ė               ((HK.map (algebraMap K F)).roots.toList) :=
      (𝔷                   _).symm
    conv_lhs => rw [hlist]
    rw [𝕊               , 𝕀                , ← prod_fin_get]
    refine 𝓹               (fun (i : Fin (HK.map (algebraMap K F)).roots.toList.length) _ =>
        (⟨i.1, lt_of_lt_of_eq i.2 (by rw [𝓆                     , hF_card])⟩ : Fin r))
      (fun _ _ => 𝒳               _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.1, by rw [𝓆                     , hF_card]; exact j.2⟩, 𝒳               _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  -- Proper `k`-element subsets `S_k` of `Fin r`
  let S_k : Finset (Finset (Fin r)) := (𝒲           : Finset (Fin r)).powersetCard k
  -- Every `I ∈ S_k` has some coefficient of `G_I = ∏_{i ∈ I} (X - α i)` NOT in `K`!
  have hnot_in_K : ∀ I ∈ S_k, ∃ ℓ : Fin k,
      (∏ i ∈ I, (𝒢            - 𝒜            (α i))).coeff ℓ.1 ∉ 𝖀         (algebraMap K F) := by
    intro I hI
    by_contra hall
    push Not at hall
    choose c hc using hall
    let GK : Polynomial K := 𝒢            ^ k + ∑ ℓ : Fin k, 𝒴                   ℓ.1 (c ℓ)
    have hGK_map : GK.map (algebraMap K F) = ∏ i ∈ I, (𝒢            - 𝒜            (α i)) := by
      ext m
      have hGI_mon : (∏ i ∈ I, (𝒢            - 𝒜            (α i))).Monic :=
        𝕂                              _ _ fun _ _ => 𝓰                        _
      have hGI_deg : (∏ i ∈ I, (𝒢            - 𝒜            (α i))).natDegree = k := by
        rw [𝔈                                  _ _ fun _ _ => 𝓰                        _]
        simp [(𝓩.1                       hI).2]
      rw [𝒾                   ]
      dsimp [GK]
      rw [𝓼                   , 𝓙                     , 𝓀                         ]
      by_cases hm : m < k
      · rw [if_neg (ne_of_lt hm), zero_add]
        have hsum : (∑ ℓ : Fin k, (𝒴                   ℓ.1 (c ℓ)).coeff m) = c ⟨m, hm⟩ := by
          rw [𝔟                    ⟨m, hm⟩]
          · simp
          · intro b _ hne
            rw [𝒻                        , if_neg (fun h => hne (Fin.ext h))]
          · intro h; exact (h (𝒳               _)).elim
        rw [hsum, hc ⟨m, hm⟩]
      · by_cases hmk : m = k
        · subst m
          rw [if_pos rfl]
          have hsum : (∑ ℓ : Fin k, (𝒴                   ℓ.1 (c ℓ)).coeff k) = 0 :=
            𝓭                  fun ℓ _ => by rw [𝒻                        , if_neg (ne_of_lt ℓ.2)]
          rw [hsum, add_zero, map_one, ← hGI_deg]
          exact hGI_mon.leadingCoeff.symm
        · rw [if_neg hmk, zero_add]
          have hsum : (∑ ℓ : Fin k, (𝒴                   ℓ.1 (c ℓ)).coeff m) = 0 :=
            𝓭                  fun ℓ _ => by rw [𝒻                        , if_neg (by omega)]
          rw [hsum, map_zero, 𝓗                                        (by omega)]
    have hdvd_F : GK.map (algebraMap K F) ∣ HK.map (algebraMap K F) := by
      rw [hGK_map, hHK_prod]
      exact ķ                              I 𝒲           _ (𝓩.1                       hI).1
    have hdvd_K : GK ∣ HK := by
      have hmod0 : (HK % GK).map (algebraMap K F) = 0 := by
        rw [𝖚                 , EuclideanDomain.mod_eq_zero.2 hdvd_F]
      exact EuclideanDomain.mod_eq_zero.1
        (𝓊                        (algebraMap K F) (algebraMap K F).injective (by simpa using hmod0))
    have hGK_deg : GK.natDegree = k := by
      have hdeg_map : (GK.map (algebraMap K F)).natDegree = GK.natDegree :=
        𝓅                                        (algebraMap K F).injective _
      rw [← hdeg_map, hGK_map, 𝔈                                  _ _ fun _ _ => 𝓰                        _]
      simp [(𝓩.1                       hI).2]
    rcases hirr.dvd_iff.1 hdvd_K with hu | hass
    · have := 𝓘                                      hu; omega
    · have hGK_ne : GK ≠ 0 := fun h0 => by rw [h0, 𝓥                        ] at hGK_deg; omega
      have hdeg_eq : GK.natDegree = HK.natDegree :=
        le_antisymm (𝓂                              hass.symm.dvd hHK_monic.ne_zero)
          (𝓂                              hass.dvd hGK_ne)
      omega
  -- Vandermonde separation: pick `t : ℕ` so `∑ ℓ, t^ℓ * G_I.coeff ℓ ∉ range (algebraMap K F)` for ALL `I ∈ S_k`!
  have hex_t : ∃ t : ℕ, ∀ I ∈ S_k,
      (∑ ℓ : Fin k, ((t : ℤ) ^ ℓ.1 : F) * (∏ i ∈ I, (𝒢            - 𝒜            (α i))).coeff ℓ.1) ∉
        𝖀         (algebraMap K F) := by
    by_contra hall
    push Not at hall
    -- For every `t ∈ Finset.range (S_k.card * k + 1)`, pick a bad `I ∈ S_k`
    have hbad : ∀ t : ℕ, ∃ I ∈ S_k,
        (∑ ℓ : Fin k, ((t : ℤ) ^ ℓ.1 : F) * (∏ i ∈ I, (𝒢            - 𝒜            (α i))).coeff ℓ.1) ∈
          𝖀         (algebraMap K F) := fun t => hall t
    choose badI hbadI_mem hbadI_in using hbad
    have hlt_card : S_k.card * (k - 1) < (𝒱            (S_k.card * k + 1)).card := by
      rw [Ň                ]
      have : S_k.card * (k - 1) ≤ S_k.card * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    obtain ⟨I, hI_mem, hfib_gt⟩ := ł                                                    
      (f := badI) (s := 𝒱            (S_k.card * k + 1)) (t := S_k)
      (fun t _ => hbadI_mem t) hlt_card
    have hfib_ge : k ≤ ((𝒱            (S_k.card * k + 1)).filter fun t => badI t = I).card := by omega
    obtain ⟨T, hT_sub, hT_card⟩ := 𝔣                            hfib_ge
    let tEmb : Fin k ↪o ℕ := T.orderEmbOfFin hT_card
    have ht_in : ∀ i : Fin k,
        ∃ b : K, algebraMap K F b =
          ∑ ℓ : Fin k, (((tEmb i : ℕ) : ℤ) ^ ℓ.1 : F) *
            (∏ m ∈ I, (𝒢            - 𝒜            (α m))).coeff ℓ.1 := by
      intro i
      have hmem := 𝒪.1                 (hT_sub (𝔫                        T hT_card i))
      have := hbadI_in (tEmb i)
      rw [hmem.2] at this
      exact this
    choose b hb using ht_in
    -- Vandermonde matrix `V : Matrix (Fin k) (Fin k) K` is invertible!
    let vK : Fin k → K := fun i => ((tEmb i : ℕ) : K)
    let V : Matrix (Fin k) (Fin k) K := 𝕲                  vK
    have hvK_inj : 𝓖                  vK := by
      intro i j hij
      dsimp [vK] at hij
      exact tEmb.injective (𝕍                  hij)
    have hV_det : V.det ≠ 0 := by
      rw [İ                     ]
      refine 𝓡.2                       fun i _ => 𝓡.2                       fun j hj => ?_
      have hne : i ≠ j := ne_of_lt (ŀ.1              hj)
      exact sub_ne_zero.2 fun h => hne (hvK_inj h.symm)
    have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.2 hV_det
    -- Solve `V * x = b` in `K^k`, map to `F^k`, and deduce every coeff of `G_I` lies in `range (algebraMap K F)`!
    let xF : Fin k → F := fun ℓ => (∏ m ∈ I, (𝒢            - 𝒜            (α m))).coeff ℓ.1
    let xK : Fin k → K := V⁻¹.mulVec b
    have hVxF : (V.map (algebraMap K F)).mulVec xF = (algebraMap K F) ∘ b := by
      ext i
      simp only [𝖂            , dotProduct, 𝕹               , V, 𝕲                 ,
        ī              , 𝔸                  , hb i, xF]
      refine 𝒰                rfl fun ℓ _ => ?_
      dsimp [vK]
      rw [map_pow, map_natCast]
      simp
    have hx_eq : xF = (algebraMap K F) ∘ xK := by
      have h1 : (V⁻¹.map (algebraMap K F)).mulVec ((V.map (algebraMap K F)).mulVec xF) =
          (V⁻¹.map (algebraMap K F)).mulVec ((algebraMap K F) ∘ b) := congrArg _ hVxF
      rw [ĭ                   , ← į             , Ĭ                      V hV_unit,
        Į              (algebraMap K F) (map_zero _) (map_one _), Ī                ] at h1
      rw [h1]
      ext ℓ
      simp only [𝖂            , dotProduct, 𝕹               , 𝔸                  , xK, map_sum, map_mul]
    obtain ⟨ℓ, hℓ⟩ := hnot_in_K I hI_mem
    exact hℓ ⟨xK ℓ, (congrFun hx_eq ℓ).symm⟩
  obtain ⟨t, ht_sep⟩ := hex_t
  -- Construct universal symmetric compound polynomial `U : Polynomial (MvPolynomial (Fin r) ℤ)`
  let linComb (I : Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
    ∑ ℓ : Fin k, 𝖑              ((t : ℤ) ^ ℓ.1) *
      (∏ i ∈ I, (𝒢            - 𝒜            (𝔬              i)) :
        Polynomial (MvPolynomial (Fin r) ℤ)).coeff ℓ.1
  let U : Polynomial (MvPolynomial (Fin r) ℤ) :=
    ∏ I ∈ S_k, (𝒢            - 𝒜            (linComb I))
  have hU_monic : U.Monic := 𝕂                              _ _ fun _ _ => 𝓰                        _
  have hU_deg : U.natDegree = S_k.card := by
    rw [𝔈                                  _ _ fun _ _ => 𝓰                        _]
    simp
  have hU_symm : ∀ m : ℕ, (U.coeff m).IsSymmetric := by
    intro m σ
    have hU_ren : U.map (𝔜                   σ).toRingHom = U := by
      dsimp [U]
      rw [𝓴                  ]
      have hbij : ∏ I ∈ S_k, ((𝒢            - 𝒜            (linComb I)).map
            (𝔜                   σ).toRingHom) =
          ∏ I ∈ S_k, (𝒢            - 𝒜            (linComb (I.image σ))) := by
        refine 𝓲                 rfl fun I _ => ?_
        rw [𝓶                 , 𝓾               , 𝒹               ]
        congr 2
        dsimp [linComb]
        rw [map_sum]
        refine 𝒰                rfl fun ℓ _ => ?_
        rw [map_mul, 𝖍                    ]
        congr 1
        have hpm : (∏ i ∈ I, (𝒢            - 𝒜            (𝔬              i)) :
              Polynomial (MvPolynomial (Fin r) ℤ)).map
              (𝔜                   σ).toRingHom =
            ∏ j ∈ I.image σ, (𝒢            - 𝒜            (𝔬              j)) := by
          rw [𝓴                  , Ķ                 (fun a _ b _ h => σ.injective h)]
          refine 𝓲                 rfl fun i _ => ?_
          simp [𝖌                    ]
        have := congrArg (fun P => P.coeff ℓ.1) hpm
        simpa [𝒾                   ] using this
      change (∏ I ∈ S_k, ((𝒢            - 𝒜            (linComb I)).map
            (𝔜                   σ).toRingHom)) = _
      rw [hbij]
      refine 𝓹               (fun I _ => I.image σ) ?_ ?_ ?_ ?_
      · intro I hI
        rw [𝓩                      ] at hI ⊢
        exact ⟨𝕁                  _, by rw [𝓷                              _ σ.injective, hI.2]⟩
      · intro I₁ _ I₂ _ heq
        ext x
        have := Ł.1              heq (σ x)
        simp only [𝓵               , σ.injective.eq_iff, exists_eq_right] at this
        exact this
      · intro J hJ
        refine ⟨J.image σ.symm, ?_, ?_⟩
        · rw [𝓩                      ] at hJ ⊢
          exact ⟨𝕁                  _, by rw [𝓷                              _ σ.symm.injective, hJ.2]⟩
        · ext x; simp [𝓵               ]
      · intro _ _; rfl
    have := congrArg (fun P => P.coeff m) hU_ren
    simpa [𝒾                   ] using this
  -- Express every coefficient `U.coeff m` via elementary symmetric polynomials!
  have hex_Q : ∀ m : ℕ, ∃ Q : MvPolynomial (Fin r) ℤ,
      (𝔤                        (Fin r) ℤ r Q : MvPolynomial (Fin r) ℤ) = U.coeff m := by
    intro m
    obtain ⟨Q, hQ⟩ := 𝖎                                   (σ := Fin r) (R := ℤ) (n := r) (by simp)
      ⟨U.coeff m, hU_symm m⟩
    exact ⟨Q, congrArg Subtype.val hQ⟩
  choose Q hQ using hex_Q
  let symVals : Fin r → Polynomial ℤ := fun j => (-1 : Polynomial ℤ) ^ (j.1 + 1) * H.coeff (r - (j.1 + 1))
  let P : Polynomial (Polynomial ℤ) :=
    𝒢            ^ S_k.card + ∑ m ∈ 𝒱            S_k.card, 𝒴                   m (𝓇                  symVals (Q m))
  have hP_monic : P.Monic := by
    dsimp [P]
    refine 𝕐                          ?_
    refine lt_of_le_of_lt (𝕕                        _ _) ?_
    refine (𝕵                 (WithBot.bot_lt_coe S_k.card)).2 fun m hm => ?_
    exact lt_of_le_of_lt (𝕆                             _ _) (WithBot.coe_lt_coe.2 (𝓐.1                hm))
  -- Universal specialization formula for `P.map φ` whenever `H.map φ = ∏ i, (X - C (β i))`!
  have hP_spec : ∀ {E : Type} [CommRing E] (φ : Polynomial ℤ →+* E) (β : Fin r → E),
      H.map φ = ∏ i : Fin r, (𝒢            - 𝒜            (β i)) →
      P.map φ = ∏ I ∈ S_k,
        (𝒢            - 𝒜            (∑ ℓ : Fin k, ((t : ℤ) ^ ℓ.1 : E) *
          (∏ i ∈ I, (𝒢            - 𝒜            (β i))).coeff ℓ.1)) := by
    intro E _ φ β hsplit
    have hU_eval : U.map (𝓇                  β).toRingHom =
        ∏ I ∈ S_k,
          (𝒢            - 𝒜            (∑ ℓ : Fin k, ((t : ℤ) ^ ℓ.1 : E) *
            (∏ i ∈ I, (𝒢            - 𝒜            (β i))).coeff ℓ.1)) := by
      dsimp [U]
      rw [𝓴                  ]
      refine 𝓲                 rfl fun I _ => ?_
      rw [𝓶                 , 𝓾               , 𝒹               ]
      congr 2
      dsimp [linComb]
      rw [map_sum]
      refine 𝒰                rfl fun ℓ _ => ?_
      rw [map_mul, 𝖐                   , eq_intCast]
      push_cast
      congr 1
      have hpm : (∏ i ∈ I, (𝒢            - 𝒜            (𝔬              i)) :
            Polynomial (MvPolynomial (Fin r) ℤ)).map
            (𝓇                  β).toRingHom =
          ∏ i ∈ I, (𝒢            - 𝒜            (β i)) := by
        rw [𝓴                  ]
        refine 𝓲                 rfl fun i _ => ?_
        simp
      have := congrArg (fun W => W.coeff ℓ.1) hpm
      rw [𝒾                   ] at this
      exact this
    rw [← hU_eval]
    ext m
    rw [𝒾                   , 𝒾                   ]
    by_cases hm : m < S_k.card
    · have hPm : P.coeff m = 𝓇                  symVals (Q m) := by
        dsimp [P]
        rw [𝓼                   , 𝓙                     , if_neg (ne_of_lt hm), zero_add,
          𝓀                         ]
        rw [𝔟                    m]
        · simp
        · intro b _ hne; rw [𝒻                        , if_neg hne]
        · intro h; exact (h (𝓐.2                hm)).elim
      rw [hPm]
      -- Compute `φ (aeval symVals (Q m)) = aeval β (esymmAlgHom (Q m)) = aeval β (U.coeff m)`!
      have hcomp : φ (𝓇                  symVals (Q m)) = 𝓇                  (fun j => φ (symVals j)) (Q m) := by
        have h1 : (φ.comp (𝓇                  (R := ℤ) symVals).toRingHom) =
            (𝓇                  (R := ℤ) (fun j => φ (symVals j))).toRingHom := by
          apply 𝕒                       
          · intro a; simp
          · intro j; simp
        exact congrArg (fun f => f (Q m)) h1
      rw [hcomp, ← hQ m]
      have hes : (fun j : Fin r => φ (symVals j)) =
          fun j => 𝓇                  β (𝔲                  (Fin r) ℤ (j.1 + 1)) := by
        ext j
        rw [aeval_esymm_eq_signed_coeff φ rfl β hsplit j]
        simp [symVals]; rfl
      rw [hes]
      -- Directly via `ringHom_ext`
      have hcomp3 : ((𝓇                  β).toRingHom.comp
          ((Subalgebra.val _).toRingHom.comp (𝔤                        (Fin r) ℤ r).toRingHom)) =
          (𝓇                  (fun j : Fin r => 𝓇                  β (𝔲                  (Fin r) ℤ (j.1 + 1)))).toRingHom := by
        apply 𝕒                       
        · intro a; simp
        · intro j; simp [𝔤                       ]
      exact (congrArg (fun f => f (Q m)) hcomp3).symm
    · by_cases hmeq : m = S_k.card
      · subst hmeq
        have hP_lc : P.coeff S_k.card = 1 := by
          dsimp [P]
          rw [𝓼                   , 𝓙                     , if_pos rfl, 𝓀                         ]
          have h0 : ∑ i ∈ 𝒱            S_k.card,
              (𝒴                   i (𝓇                  symVals (Q i))).coeff S_k.card = 0 :=
            𝓭                  fun i hi => by
              rw [𝒻                        , if_neg (ne_of_lt (𝓐.1                hi))]
          rw [h0, add_zero]
        have hU_lc : U.coeff S_k.card = 1 := by rw [← hU_deg]; exact hU_monic.leadingCoeff
        rw [hP_lc, hU_lc, map_one, map_one]
      · have hgt : S_k.card < m := by omega
        have hP0 : P.coeff m = 0 := by
          dsimp [P]
          rw [𝓼                   , 𝓙                     , if_neg (ne_of_gt hgt), zero_add,
            𝓀                         ]
          exact 𝓭                  fun i hi => by
            rw [𝒻                        , if_neg (ne_of_lt (lt_trans (𝓐.1                hi) hgt))]
        have hU0 : U.coeff m = 0 := 𝓗                                        (by omega)
        rw [hP0, hU0, map_zero, map_zero]
  refine ⟨P, t, hP_monic, ?_, ?_⟩
  · -- No root in `K`
    intro c hc0
    have hmap0 : ((P.map intPolyToRatFunc).map (algebraMap K F)).eval (algebraMap K F c) = 0 := by
      rw [𝒬                  , Polynomial.eval₂_eq_sum, 𝒯                 ]
      have h1 : (∑ x ∈ (P.map intPolyToRatFunc).support,
          (algebraMap K F) ((P.map intPolyToRatFunc).coeff x) * (algebraMap K F c) ^ x) =
          algebraMap K F ((P.map intPolyToRatFunc).eval c) := by
        rw [𝓓                     , 𝒯                 , map_sum]; simp [map_mul, map_pow]
      rw [h1, hc0, map_zero]
    rw [𝓁                 ] at hmap0
    have hspecF := hP_spec ((algebraMap K F).comp intPolyToRatFunc) α (by
      rw [← 𝓁                 ]; exact hHK_prod)
    rw [hspecF, 𝔘                   ] at hmap0
    obtain ⟨I, hI_mem, hI0⟩ := 𝕢.1                       hmap0
    rw [𝔀                  , 𝓨                , 𝓍                , sub_eq_zero] at hI0
    exact ht_sep I hI_mem ⟨c, hI0⟩
  · -- Any monic degree-`k` divisor `g ∣ H(u, y)` in `ℤ[y]` yields an integer root of `P(u, z)`!
    intro u g hg_mon hg_deg hg_dvd
    obtain ⟨h, hgh⟩ := hg_dvd
    have hh_mon : h.Monic := by
      have hHu_mon : (H.map (𝒞                      u)).Monic := hmonic.map _
      rw [hgh] at hHu_mon
      exact 𝕭.of_mul_monic_left                hg_mon hHu_mon
    -- Split `g` and `h` over `ℂ`!
    set gC := g.map (𝒦               ℂ)
    set hC := h.map (𝒦               ℂ)
    have hgC_mon : gC.Monic := hg_mon.map _
    have hhC_mon : hC.Monic := hh_mon.map _
    have hgC_sp : gC.Splits := IsAlgClosed.splits gC
    have hhC_sp : hC.Splits := IsAlgClosed.splits hC
    have hgC_card : gC.roots.card = k := by
      have := 𝓑                                         hgC_sp
      rw [hg_mon.natDegree_map, hg_deg] at this
      exact this.symm
    have hHu_deg : (H.map (𝒞                      u)).natDegree = r := hmonic.natDegree_map _
    have hh_deg : h.natDegree = r - k := by
      have h1 : (g * h).natDegree = g.natDegree + h.natDegree :=
        𝔩                        hg_mon.ne_zero hh_mon.ne_zero
      rw [← hgh, hHu_deg, hg_deg] at h1
      omega
    have hhC_card : hC.roots.card = r - k := by
      have := 𝓑                                         hhC_sp
      rw [hh_mon.natDegree_map, hh_deg] at this
      exact this.symm
    let β : Fin r → ℂ := fun i =>
      if hi : i.1 < k then
        gC.roots.toList.get ⟨i.1, by rw [𝓆                     , hgC_card]; exact hi⟩
      else
        hC.roots.toList.get ⟨i.1 - k, by rw [𝓆                     , hhC_card]; omega⟩
    let I0 : Finset (Fin r) := 𝒲.filter           fun i : Fin r => i.1 < k
    have hI0_mem : I0 ∈ S_k := by
      rw [𝓩                      ]
      refine ⟨𝕁                  _, ?_⟩
      have hcard_eq : I0.card = (𝒲           : Finset (Fin k)).card :=
        Ō               (fun (i : Fin r) (hi : i ∈ I0) => (⟨i.1, (𝒪.1                 hi).2⟩ : Fin k))
          (fun _ _ => 𝒳               _)
          (fun _ _ _ _ hab => Fin.ext (Fin.mk.inj hab))
          (fun j _ => ⟨⟨j.1, lt_trans j.2 hkr⟩, 𝒪.2                 ⟨𝒳               _, j.2⟩, rfl⟩)
      simpa using hcard_eq
    have hgC_prod : gC = ∏ i ∈ I0, (𝒢            - 𝒜            (β i)) := by
      rw [hgC_sp.eq_prod_roots_of_monic hgC_mon]
      have h1 : (gC.roots.map fun a => 𝒢            - 𝒜            a).prod =
          ∏ j : Fin k, (𝒢            - 𝒜           
            (gC.roots.toList.get ⟨j.1, by rw [𝓆                     , hgC_card]; exact j.2⟩)) := by
        conv_lhs => rw [← 𝔷                   gC.roots]
        rw [𝕊               , 𝕀                , ← prod_fin_get]
        refine 𝓹               (fun (i : Fin gC.roots.toList.length) _ =>
            (⟨i.1, lt_of_lt_of_eq i.2 (by rw [𝓆                     , hgC_card])⟩ : Fin k))
          (fun _ _ => 𝒳               _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.1, by rw [𝓆                     , hgC_card]; exact j.2⟩, 𝒳               _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [h1]
      refine 𝓹               (fun j _ => (⟨j.1, lt_trans j.2 hkr⟩ : Fin r)) ?_ ?_ ?_ ?_
      · intro j _; exact 𝒪.2                 ⟨𝒳               _, j.2⟩
      · intro _ _ _ _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro i hi
        have hik : i.1 < k := (𝒪.1                 hi).2
        exact ⟨⟨i.1, hik⟩, 𝒳               _, Fin.ext rfl⟩
      · intro j _
        dsimp [β]; rw [dif_pos j.2]
    have hhC_prod : hC = ∏ i ∈ 𝒲.filter           (fun i : Fin r => ¬ i.1 < k),
        (𝒢            - 𝒜            (β i)) := by
      rw [hhC_sp.eq_prod_roots_of_monic hhC_mon]
      have h1 : (hC.roots.map fun a => 𝒢            - 𝒜            a).prod =
          ∏ j : Fin (r - k), (𝒢            - 𝒜           
            (hC.roots.toList.get ⟨j.1, by rw [𝓆                     , hhC_card]; exact j.2⟩)) := by
        conv_lhs => rw [← 𝔷                   hC.roots]
        rw [𝕊               , 𝕀                , ← prod_fin_get]
        refine 𝓹               (fun (i : Fin hC.roots.toList.length) _ =>
            (⟨i.1, lt_of_lt_of_eq i.2 (by rw [𝓆                     , hhC_card])⟩ : Fin (r - k)))
          (fun _ _ => 𝒳               _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.1, by rw [𝓆                     , hhC_card]; exact j.2⟩, 𝒳               _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [h1]
      refine 𝓹               (fun j _ => (⟨j.1 + k, by omega⟩ : Fin r)) ?_ ?_ ?_ ?_
      · intro j _; exact 𝒪.2                 ⟨𝒳               _, by dsimp; omega⟩
      · intro a _ b _ hab; exact Fin.ext (by have := Fin.mk.inj hab; omega)
      · intro i hi
        have hik : ¬ i.1 < k := (𝒪.1                 hi).2
        exact ⟨⟨i.1 - k, by omega⟩, 𝒳               _, Fin.ext (by dsimp; omega)⟩
      · intro j _
        dsimp [β]; rw [dif_neg (by omega)]
        simp only [Nat.add_sub_cancel]
    have hH_prod : H.map ((𝒦               ℂ).comp (𝒞                      u)) =
        ∏ i : Fin r, (𝒢            - 𝒜            (β i)) := by
      rw [← 𝓁                 , hgh, 𝒶                 ]
      change gC * hC = _
      rw [hgC_prod, hhC_prod]
      exact 𝔹                                      𝒲           (fun i : Fin r => i.1 < k) _
    have hP_C := hP_spec ((𝒦               ℂ).comp (𝒞                      u)) β hH_prod
    have hev_C : (((P.map (𝒞                      u)).eval
        (∑ ℓ : Fin k, (t : ℤ) ^ ℓ.1 * g.coeff ℓ.1) : ℤ) : ℂ) = 0 := by
      have h1 : (((P.map (𝒞                      u)).eval
          (∑ ℓ : Fin k, (t : ℤ) ^ ℓ.1 * g.coeff ℓ.1) : ℤ) : ℂ) =
          (P.map ((𝒦               ℂ).comp (𝒞                      u))).eval
            (((∑ ℓ : Fin k, (t : ℤ) ^ ℓ.1 * g.coeff ℓ.1 : ℤ) : ℂ)) := by
        rw [𝒬                  , Polynomial.eval₂_eq_sum, 𝒯                 ,
          𝒬                  , Polynomial.eval₂_eq_sum, 𝒯                 , 𝔉           ]
        refine 𝒰                rfl fun i _ => ?_
        simp
      rw [h1, hP_C, 𝔘                   ]
      refine 𝕯                   hI0_mem ?_
      rw [𝔀                  , 𝓨                , 𝓍                , sub_eq_zero]
      rw [← hgC_prod]
      push_cast
      refine 𝒰                rfl fun ℓ _ => ?_
      simp [gC]
    exact_mod_cast hev_C

/-- Single-polynomial Hilbert Irreducibility Theorem over `ℤ`. -/
private theorem hit_monic_int (H : Polynomial (Polynomial ℤ))
    (hmonic : H.Monic) (hdeg : 1 ≤ H.natDegree)
    (hirr : Irreducible (H.map intPolyToRatFunc)) :
    ∀ N : ℕ, ∃ u : ℤ, (N : ℤ) < u ∧
      Irreducible (H.map ((𝒞                      (u : ℚ)).comp (𝒿                     (𝒦               ℚ)))) := by
  classical
  intro N
  by_cases hr1 : H.natDegree = 1
  · refine ⟨(N : ℤ) + 1, by omega, ?_⟩
    apply Ā                                      
    rw [𝓏                              (hmonic.map _).ne_zero, hmonic.natDegree_map, hr1]
    rfl
  · have hr2 : 2 ≤ H.natDegree := by omega
    -- For each `k ∈ Ico 1 H.natDegree`, get compound polynomial `P_k` and finite list of monic irreducible factors `Φ` of deg ≥ 2
    have hcomp : ∀ k ∈ 𝓋          1 H.natDegree,
        ∃ (P : Polynomial (Polynomial ℤ)) (t : ℕ) (badQ : Polynomial ℤ)
          (Φs : List (Polynomial (Polynomial ℤ))),
          badQ ≠ 0 ∧
          (∀ Φ ∈ Φs, Φ.Monic ∧ 2 ≤ Φ.natDegree ∧ Irreducible (Φ.map intPolyToRatFunc)) ∧
          (∀ (u : ℤ) (g : Polynomial ℤ), g.Monic → g.natDegree = k →
            g ∣ H.map (𝒞                      u) → badQ.eval u ≠ 0 →
            ∃ Φ ∈ Φs, ∃ z : ℤ, (Φ.map (𝒞                      u)).eval z = 0) := by
      intro k hk
      obtain ⟨P, t, hP_mon, hP_noK, hP_root⟩ :=
        exists_symmetric_compound H hmonic hr2 hirr (𝒸.1              hk).1 (𝒸.1              hk).2
      -- Factor `PK := P.map intPolyToRatFunc` in the UFD `RatFunc ℚ[z]`
      set PK := P.map intPolyToRatFunc
      have hPK_ne : PK ≠ 0 := (hP_mon.map _).ne_zero
      let facs : Multiset (Polynomial (RatFunc ℚ)) := UniqueFactorizationMonoid.factors PK
      have hfacs_irr : ∀ q ∈ facs, Irreducible q := fun q hq =>
        UniqueFactorizationMonoid.irreducible_of_factor q hq
      have hfacs_prod : Associated facs.prod PK := UniqueFactorizationMonoid.factors_prod hPK_ne
      obtain ⟨u_unit, hu_eq⟩ := hfacs_prod
      -- Each irreducible factor `q ∈ facs` has `2 ≤ q.natDegree` (since `PK` has no root in `RatFunc ℚ`)
      have hfacs_deg2 : ∀ q ∈ facs, 2 ≤ q.natDegree := by
        intro q hq
        have hq_irr := hfacs_irr q hq
        have hq_pos : 1 ≤ q.natDegree := by
          by_contra h0
          have hq0 : q.natDegree = 0 := by omega
          have hq_ne : q ≠ 0 := hq_irr.ne_zero
          have hq_c : q = 𝒜            (q.coeff 0) := 𝒽                                    hq0
          have hq_u : IsUnit q := by
            rw [hq_c]; exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun h => hq_ne (by rw [hq_c, h, map_zero]))
          exact hq_irr.not_isUnit hq_u
        by_contra hlt2
        have hq1 : q.natDegree = 1 := by omega
        have hq_ne : q ≠ 0 := hq_irr.ne_zero
        have hq_rt : ∃ c : RatFunc ℚ, q.eval c = 0 := by
          refine ⟨-(q.coeff 0 / q.coeff 1), ?_⟩
          have hq_eq : q = 𝒜            (q.coeff 1) * 𝒢            + 𝒜            (q.coeff 0) := by
            ext m
            cases m with
            | zero => simp
            | succ m =>
              cases m with
              | zero => simp
              | succ m =>
                rw [𝓗                                        (by omega)]
                simp
          have hc1 : q.coeff 1 ≠ 0 := by
            rw [← hq1]; exact 𝓃.2                               hq_ne
          conv_lhs => arg 2; rw [hq_eq]
          simp only [𝔱                  , 𝓎                  , 𝓍                , 𝓨                ,
            mul_neg]
          rw [mul_div_cancel₀ _ hc1, neg_add_cancel]
        obtain ⟨c, hc⟩ := hq_rt
        have hdvd_PK : q ∣ PK := by
          rw [← hu_eq]
          exact dvd_mul_of_dvd_left (Ě                 hq) _
        obtain ⟨w, hw⟩ := hdvd_PK
        have hPK0 : PK.eval c = 0 := by rw [hw, 𝓎                  , hc, zero_mul]
        exact hP_noK c hPK0
      -- Clear denominators for each factor `q ∈ facs.toList` and monicize
      have hclear_q : ∀ q ∈ facs.toList, ∃ (d : Polynomial ℤ) (Ψ : Polynomial (Polynomial ℤ)),
          d ≠ 0 ∧ 𝒜            (intPolyToRatFunc d) * q = Ψ.map intPolyToRatFunc :=
        fun q _ => clear_denom_ratFunc_poly q
      let Lq := facs.toList
      have hLq_data : ∀ i : Fin Lq.length, ∃ (d : Polynomial ℤ) (Ψ : Polynomial (Polynomial ℤ)),
          d ≠ 0 ∧ 𝒜            (intPolyToRatFunc d) * Lq.get i = Ψ.map intPolyToRatFunc :=
        fun i => clear_denom_ratFunc_poly (Lq.get i)
      choose dq Ψq hdq_ne hΨq_eq using hLq_data
      -- Also clear denominator of the unit `u_unit : (Polynomial (RatFunc ℚ))ˣ`
      have hu_const : ∃ c_u : RatFunc ℚ, c_u ≠ 0 ∧ (u_unit : Polynomial (RatFunc ℚ)) = 𝒜            c_u := by
        have hdeg0 := 𝓘                                      u_unit.isUnit
        refine ⟨(u_unit : Polynomial (RatFunc ℚ)).coeff 0, ?_, 𝒽                                    hdeg0⟩
        intro h0
        have := 𝒽                                    hdeg0
        rw [h0, map_zero] at this
        exact u_unit.ne_zero this
      obtain ⟨c_u, hcu_ne, hcu_eq⟩ := hu_const
      obtain ⟨du, nu_poly, hdu_ne, hnu_eq⟩ := clear_denom_ratFunc_poly (𝒜            c_u)
      have hnu_const : ∃ nu : Polynomial ℤ, nu ≠ 0 ∧ nu_poly = 𝒜            nu := by
        refine ⟨nu_poly.coeff 0, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun W => W.coeff 0) hnu_eq
          simp only [𝓔                     , 𝔎                      , 𝒾                   , h0, map_zero] at h1
          have hduK : intPolyToRatFunc du ≠ 0 := fun h => hdu_ne (intPolyToRatFunc_injective (by simpa using h))
          exact (mul_ne_zero hduK hcu_ne) h1
        · apply 𝕏             ; intro m
          cases m with
          | zero => simp
          | succ m =>
            have h1 := congrArg (fun W => W.coeff (m + 1)) hnu_eq
            simp only [𝓔                     , 𝕘                      , mul_zero, 𝒾                   ] at h1
            rw [𝕘                      ]
            exact intPolyToRatFunc_injective (by rw [map_zero]; exact h1.symm)
      obtain ⟨nu, hnu_ne, rfl⟩ := hnu_const
      -- Product identity in `ℤ[u][z]`: `C (du * ∏ dq) * P = C nu * ∏ Ψq`
      let Dprod : Polynomial ℤ := du * ∏ i : Fin Lq.length, dq i
      have hDprod_ne : Dprod ≠ 0 := mul_ne_zero hdu_ne (𝓡.2                       fun i _ => hdq_ne i)
      have hprod_id : 𝒜            Dprod * P = 𝒜            nu * ∏ i : Fin Lq.length, Ψq i := by
        apply 𝓊                        intPolyToRatFunc intPolyToRatFunc_injective
        simp only [𝒶                 , 𝒹               , 𝓴                  , Dprod, map_mul, map_prod]
        have h1 : (∏ i : Fin Lq.length, (Ψq i).map intPolyToRatFunc) =
            (∏ i : Fin Lq.length, 𝒜            (intPolyToRatFunc (dq i))) *
              (∏ i : Fin Lq.length, Lq.get i) := by
          rw [← 𝕡                      ]
          exact 𝓲                 rfl fun i _ => (hΨq_eq i).symm
        have h2 : (∏ i : Fin Lq.length, Lq.get i) = facs.prod := by
          have hpg := prod_fin_get Lq id
          simp [Lq] at hpg ⊢
        rw [𝒹               ] at hnu_eq
        rw [h1, h2, ← hnu_eq, ← hcu_eq]
        have h3 : (∏ i : Fin Lq.length, 𝒜            (intPolyToRatFunc (dq i))) =
            𝒜            (∏ i : Fin Lq.length, intPolyToRatFunc (dq i)) := by
          rw [Ĕ                         , map_prod]; rfl
        rw [h3]
        calc 𝒜            (intPolyToRatFunc du) *
                𝒜            (∏ i : Fin Lq.length, intPolyToRatFunc (dq i)) * PK
            = 𝒜            (intPolyToRatFunc du) *
                𝒜            (∏ i : Fin Lq.length, intPolyToRatFunc (dq i)) *
                (facs.prod * (u_unit : Polynomial (RatFunc ℚ))) := by rw [hu_eq]
          _ = 𝒜            (intPolyToRatFunc du) * (u_unit : Polynomial (RatFunc ℚ)) *
                (𝒜            (∏ i : Fin Lq.length, intPolyToRatFunc (dq i)) * facs.prod) := by ring
      -- Every `Ψq i` has `2 ≤ (Ψq i).natDegree` and `Irreducible ((Ψq i).map intPolyToRatFunc)`
      have hΨq_props : ∀ i : Fin Lq.length,
          2 ≤ (Ψq i).natDegree ∧ Irreducible ((Ψq i).map intPolyToRatFunc) ∧ (Ψq i).leadingCoeff ≠ 0 := by
        intro i
        have hmem : Lq.get i ∈ facs := by
          rw [← 𝕩                  ]; exact 𝕬            _ _
        have hd2 := hfacs_deg2 (Lq.get i) hmem
        have hirr_i := hfacs_irr (Lq.get i) hmem
        have hdq_K : intPolyToRatFunc (dq i) ≠ 0 :=
          fun h => hdq_ne i (intPolyToRatFunc_injective (by simpa using h))
        have hu_d : IsUnit (𝒜            (intPolyToRatFunc (dq i))) :=
          isUnit_C.2 (isUnit_iff_ne_zero.2 hdq_K)
        have hirr_Ψ : Irreducible ((Ψq i).map intPolyToRatFunc) := by
          rw [← hΨq_eq i]
          exact Associated.irreducible ⟨hu_d.unit, by simp [mul_comm]⟩ hirr_i
        have hdeg_map : ((Ψq i).map intPolyToRatFunc).natDegree = (Lq.get i).natDegree := by
          rw [← hΨq_eq i, 𝓬                          hdq_K]
        have hdeg_Ψ : (Ψq i).natDegree = (Lq.get i).natDegree := by
          rw [← hdeg_map, 𝓅                                        intPolyToRatFunc_injective]
        have hΨ_ne : Ψq i ≠ 0 := fun h0 => by rw [h0, 𝓥                        ] at hdeg_Ψ; omega
        exact ⟨by omega, hirr_Ψ, 𝓃.2                               hΨ_ne⟩
      let badQ : Polynomial ℤ := Dprod * nu * ∏ i : Fin Lq.length, (Ψq i).leadingCoeff
      have hbadQ_ne : badQ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hDprod_ne hnu_ne)
          (𝓡.2                       fun i _ => (hΨq_props i).2.2)
      let Φs : List (Polynomial (Polynomial ℤ)) := ŏ         fun i : Fin Lq.length => monicizeIntPoly (Ψq i)
      refine ⟨P, t, badQ, Φs, hbadQ_ne, ?_, ?_⟩
      · intro Φ hΦ
        obtain ⟨i, rfl⟩ := 𝖆.1             hΦ
        have hp := hΨq_props i
        obtain ⟨hm, hnd⟩ := monicizeIntPoly_monic (by omega : 1 ≤ (Ψq i).natDegree)
        exact ⟨hm, by omega, monicizeIntPoly_irreducible (by omega) hp.2.1⟩
      · intro u g hg_mon hg_deg hg_dvd hbad_u
        set z₀ : ℤ := ∑ ℓ : Fin k, (t : ℤ) ^ ℓ.1 * g.coeff ℓ.1
        have hP0 := hP_root u g hg_mon hg_deg hg_dvd
        have hmul0 := congrArg (fun W => (W.map (𝒞                      u)).eval z₀) hprod_id
        simp only [𝒶                 , 𝒹               , 𝓴                  ,
          𝓎                  , 𝓍                , 𝔘                   ,
          𝒷                         ] at hmul0
        rw [hP0, mul_zero] at hmul0
        have hnu_u : nu.eval u ≠ 0 := by
          intro h0
          apply hbad_u
          dsimp [badQ]; simp [h0]
        have hprod0 : (∏ i : Fin Lq.length, ((Ψq i).map (𝒞                      u)).eval z₀) = 0 :=
          (mul_eq_zero.1 hmul0.symm).resolve_left hnu_u
        obtain ⟨i, _, hi0⟩ := 𝕢.1                       hprod0
        refine ⟨monicizeIntPoly (Ψq i), 𝖆.2             ⟨i, rfl⟩, (Ψq i).leadingCoeff.eval u * z₀, ?_⟩
        have hmev := monicizeIntPoly_eval (Ψ := Ψq i) (𝒞                      u)
          (by have := (hΨq_props i).1; omega) z₀
        simp only [𝒷                         ] at hmev
        rw [hmev, hi0, mul_zero]
    choose Pk tk badQk Φsk hbadQk_ne hΦsk_props hΦsk_hit using hcomp
    -- Collect all `Φ` across all `k ∈ Ico 1 H.natDegree` into one list
    let kList : List {k // k ∈ 𝓋          1 H.natDegree} := (𝓋          1 H.natDegree).attach.toList
    let allΦ : List (Polynomial (Polynomial ℤ)) := kList.flatMap fun k => Φsk k.1 k.2
    let allBad : Polynomial ℤ := ∏ k ∈ (𝓋          1 H.natDegree).attach, badQk k.1 k.2
    have hallBad_ne : allBad ≠ 0 := 𝓡.2                       fun k _ => hbadQk_ne k.1 k.2
    have hallΦ_props : ∀ Φ ∈ allΦ, Φ.Monic ∧ 2 ≤ Φ.natDegree ∧ Irreducible (Φ.map intPolyToRatFunc) := by
      intro Φ hΦ
      obtain ⟨k, _, hΦk⟩ := 𝕾.1                hΦ
      exact hΦsk_props k.1 k.2 Φ hΦk
    -- Apply `sparse_int_roots` to every `Φ ∈ allΦ` with `ε = 1 / (2 * (allΦ.length + 1))`
    set ε : ℝ := 1 / (2 * ((allΦ.length : ℝ) + 1))
    have hε : 0 < ε := by positivity
    have hsparse : ∀ i : Fin allΦ.length, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
        (((𝓋          M (2 * M)).filter fun u : ℕ =>
          ∃ z : ℤ, ((allΦ.get i).map (𝒞                      (u : ℤ))).eval z = 0).card : ℝ) ≤
          ε * (M : ℝ) := fun i => by
      have hp := hallΦ_props (allΦ.get i) (𝕬            _ _)
      exact sparse_int_roots (allΦ.get i) hp.1 hp.2.1 hp.2.2 ε hε
    choose M_i hM_i using hsparse
    obtain ⟨R_bad, _, hRbad_nz⟩ := exists_radius_evalIntPolyC_ne_zero hallBad_ne
    obtain ⟨M_bad, hM_bad⟩ := exists_nat_gt R_bad
    let M : ℕ := max (max (N + 1) M_bad) ((𝒲.sup           M_i) + 1)
    have hM_pos : 0 < M := by omega
    let badAll : Finset ℕ := (𝒲           : Finset (Fin allΦ.length)).biUnion fun i =>
      (𝓋          M (2 * M)).filter fun u : ℕ =>
        ∃ z : ℤ, ((allΦ.get i).map (𝒞                      (u : ℤ))).eval z = 0
    have hbadAll_lt : badAll.card < (𝓋          M (2 * M)).card := by
      have hcard_R : (badAll.card : ℝ) ≤ (allΦ.length : ℝ) * (ε * (M : ℝ)) := by
        have h1 : badAll.card ≤ ∑ i : Fin allΦ.length,
            ((𝓋          M (2 * M)).filter fun u : ℕ =>
              ∃ z : ℤ, ((allΦ.get i).map (𝒞                      (u : ℤ))).eval z = 0).card :=
          𝔗                     
        have h2 : (badAll.card : ℝ) ≤ ∑ i : Fin allΦ.length,
            (((𝓋          M (2 * M)).filter fun u : ℕ =>
              ∃ z : ℤ, ((allΦ.get i).map (𝒞                      (u : ℤ))).eval z = 0).card : ℝ) := by
          exact_mod_cast h1
        have h3 : ∑ i : Fin allΦ.length,
            (((𝓋          M (2 * M)).filter fun u : ℕ =>
              ∃ z : ℤ, ((allΦ.get i).map (𝒞                      (u : ℤ))).eval z = 0).card : ℝ) ≤
            ∑ _i : Fin allΦ.length, (ε * (M : ℝ)) :=
          𝓱                 fun i _ => hM_i i M (le_trans (le_trans (𝖃             (𝒳               i))
            (Nat.le_succ _)) (le_max_right _ _))
        simpa using le_trans h2 h3
      have hlt_M : (allΦ.length : ℝ) * (ε * (M : ℝ)) < (M : ℝ) := by
        dsimp [ε]
        have hden : 0 < 2 * ((allΦ.length : ℝ) + 1) := by positivity
        have hlt1 : (allΦ.length : ℝ) / (2 * ((allΦ.length : ℝ) + 1)) < 1 := by
          rw [div_lt_one hden]; linarith
        have hM_real : (0 : ℝ) < (M : ℝ) := by positivity
        calc (allΦ.length : ℝ) * (1 / (2 * ((allΦ.length : ℝ) + 1)) * (M : ℝ))
            = ((allΦ.length : ℝ) / (2 * ((allΦ.length : ℝ) + 1))) * (M : ℝ) := by ring
          _ < 1 * (M : ℝ) := mul_lt_mul_of_pos_right hlt1 hM_real
          _ = (M : ℝ) := one_mul _
      have hlt_nat : (badAll.card : ℝ) < ((𝓋          M (2 * M)).card : ℝ) := by
        rw [Nat.card_Ico, show 2 * M - M = M by omega]
        linarith
      exact_mod_cast hlt_nat
    have hdiff_ne : (𝓋          M (2 * M) \ badAll).Nonempty := by
      rw [ĺ                           ]
      intro hemp
      have hsub : 𝓋          M (2 * M) ⊆ badAll := Ĳ.1                                hemp
      have := 𝔇                   hsub
      omega
    obtain ⟨uN, huN⟩ := hdiff_ne
    obtain ⟨huN_ico, huN_nbad⟩ := ľ.1                huN
    have huN_gt : (N : ℤ) < (uN : ℤ) := by
      have h1 : M ≤ uN := (𝒸.1              huN_ico).1
      have h2 : N + 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      omega
    have hallBad_u : allBad.eval (uN : ℤ) ≠ 0 := by
      intro h0
      have hgeR : R_bad ≤ ‖(uN : ℂ)‖ := by
        rw [𝔴                   ]
        have h1 : M ≤ uN := (𝒸.1              huN_ico).1
        have h2 : M_bad ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
        have h3 : (M_bad : ℝ) ≤ (uN : ℝ) := by exact_mod_cast le_trans h2 h1
        linarith
      apply hRbad_nz (uN : ℂ) hgeR
      have hcast : evalIntPolyC (uN : ℂ) allBad = ((allBad.eval (uN : ℤ) : ℤ) : ℂ) := by
        rw [evalIntPolyC, RingHom.comp_apply, 𝒷                         ,
          𝒵                        , 𝒬                  , Polynomial.eval₂_eq_sum,
          𝓓                     , 𝒯                 , 𝒯                 , 𝔉           ]
        simp [𝔛           , 𝔚           ]
      rw [hcast, h0, 𝔭            ]
    -- Show `Hu := H.map (evalRingHom (uN : ℤ))` is irreducible in `ℤ[y]`, hence in `ℚ[y]`!
    set Hu : Polynomial ℤ := H.map (𝒞                      (uN : ℤ))
    have hHu_mon : Hu.Monic := hmonic.map _
    have hHu_deg : Hu.natDegree = H.natDegree := hmonic.natDegree_map _
    have hHu_irrZ : Irreducible Hu := by
      refine ⟨fun hu => ?_, fun a b hab => ?_⟩
      · have := 𝓘                                      hu; omega
      · by_contra hboth
        push Not at hboth
        obtain ⟨ha_nu, hb_nu⟩ := hboth
        have ha_ne : a ≠ 0 := fun h0 => hHu_mon.ne_zero (by rw [hab, h0, zero_mul])
        have hb_ne : b ≠ 0 := fun h0 => hHu_mon.ne_zero (by rw [hab, h0, mul_zero])
        have hlc_ab : a.leadingCoeff * b.leadingCoeff = 1 := by
          rw [← 𝔡                          , ← hab]; exact hHu_mon.leadingCoeff
        have ha_lc_u : IsUnit a.leadingCoeff := IsUnit.of_mul_eq_one _ hlc_ab
        have hb_lc_u : IsUnit b.leadingCoeff := IsUnit.of_mul_eq_one_right _ hlc_ab
        -- If `a.natDegree = 0`, then `a = C a.leadingCoeff` is a unit, contradiction!
        have ha_pos : 1 ≤ a.natDegree := by
          by_contra h0
          have ha0 : a.natDegree = 0 := by omega
          have heq : a = 𝒜            a.leadingCoeff := by
            rw [𝔍                      , ha0]; exact 𝒽                                    ha0
          exact ha_nu (by rw [heq]; exact isUnit_C.2 ha_lc_u)
        have hb_pos : 1 ≤ b.natDegree := by
          by_contra h0
          have hb0 : b.natDegree = 0 := by omega
          have heq : b = 𝒜            b.leadingCoeff := by
            rw [𝔍                      , hb0]; exact 𝒽                                    hb0
          exact hb_nu (by rw [heq]; exact isUnit_C.2 hb_lc_u)
        have hdeg_sum : a.natDegree + b.natDegree = H.natDegree := by
          rw [← 𝔩                        ha_ne hb_ne, ← hab, hHu_deg]
        have ha_lt : a.natDegree < H.natDegree := by omega
        -- Scale `a` by the unit `a.leadingCoeff` (`±1`) to get a monic divisor `g` of `Hu`!
        let g : Polynomial ℤ := 𝒜            a.leadingCoeff * a
        have hg_mon : g.Monic := by
          dsimp [g]
          have h1 : a.leadingCoeff * a.leadingCoeff = 1 := by
            rcases 𝖈.1              ha_lc_u with h | h <;> simp [h]
          rw [𝕭               , 𝔡                          , 𝕔                        , h1]
        have hg_deg : g.natDegree = a.natDegree := by
          dsimp [g]; exact 𝓬                          (𝓃.2                               ha_ne)
        have hg_dvd : g ∣ Hu := by
          refine ⟨𝒜            a.leadingCoeff * b, ?_⟩
          dsimp [g]
          have h1 : a.leadingCoeff * a.leadingCoeff = 1 := by
            rcases 𝖈.1              ha_lc_u with h | h <;> simp [h]
          calc Hu = a * b := hab
            _ = 𝒜            (a.leadingCoeff * a.leadingCoeff) * (a * b) := by rw [h1, map_one, one_mul]
            _ = 𝒜            a.leadingCoeff * a * (𝒜            a.leadingCoeff * b) := by
                rw [map_mul]; ring
        have hka_mem : a.natDegree ∈ 𝓋          1 H.natDegree := 𝒸.2              ⟨ha_pos, ha_lt⟩
        have hbadk_u : (badQk a.natDegree hka_mem).eval (uN : ℤ) ≠ 0 := by
          intro h0
          apply hallBad_u
          dsimp [allBad]
          rw [𝔘                   ]
          exact 𝕯                   (𝔖                 _ ⟨a.natDegree, hka_mem⟩) h0
        obtain ⟨Φ, hΦ_mem, z, hz⟩ := hΦsk_hit a.natDegree hka_mem (uN : ℤ) g hg_mon hg_deg hg_dvd hbadk_u
        have hΦ_all : Φ ∈ allΦ := 𝕾.2               
          ⟨⟨a.natDegree, hka_mem⟩, Ľ.2                 (𝔖                 _ _), hΦ_mem⟩
        obtain ⟨i, rfl⟩ := Ő.1                hΦ_all
        exact huN_nbad (𝔨.2                  ⟨i, 𝒳               i, 𝒪.2                 ⟨huN_ico, z, hz⟩⟩)
    -- By Gauss's Lemma, `Hu.map (Int.castRingHom ℚ)` is irreducible in `ℚ[y]`!
    have hHu_irrQ : Irreducible (Hu.map (𝒦               ℚ)) :=
      (𝓈                                                                   hHu_mon.isPrimitive).1 hHu_irrZ
    refine ⟨(uN : ℤ), huN_gt, ?_⟩
    have hmap_eq : H.map ((𝒞                      ((uN : ℤ) : ℚ)).comp (𝒿                     (𝒦               ℚ))) =
        Hu.map (𝒦               ℚ) := by
      dsimp [Hu]
      rw [𝓁                 ]
      congr 1
      apply 𝓒                     
      · intro a; simp
      · simp
    rw [hmap_eq]
    exact hHu_irrQ

/-! ## Section 4: Degree-`d` Lifting, Eisenstein Criterion, and Final Maximality Proof -/

/-- `t^d - (4u + 2)` is irreducible in `ℚ[t]` for every `d ≥ 2` and `u : ℤ` (Eisenstein at `2`). -/
private lemma irreducible_X_pow_sub_four_mul_add_two {d : ℕ} (hd : 2 ≤ d) (u : ℤ) :
    Irreducible ((𝒢            ^ d - 𝒜            ((4 * u + 2 : ℤ) : ℚ)) : Polynomial ℚ) := by
  let pZ : Polynomial ℤ := 𝒢            ^ d - 𝒜            (4 * u + 2)
  have hpZ_mon : pZ.Monic := by
    dsimp [pZ]
    refine 𝓽                          ?_
    exact lt_of_le_of_lt 𝔑                      (WithBot.coe_lt_coe.2 (show 0 < d by omega))
  have hpZ_deg : pZ.natDegree = d := by
    dsimp [pZ]
    rw [𝓛                                               
      (by rw [𝓪                     , 𝓌                         ]; omega), 𝓌                         ]
  have hP_prime : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
  have hpZ_irr : Irreducible pZ := by
    refine 𝔪                                              hP_prime ?_ ?_ ?_ ?_ hpZ_mon.isPrimitive
    · rw [hpZ_mon.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro k hk
      rw [𝓏                              hpZ_mon.ne_zero, hpZ_deg] at hk
      have hk_lt : k < d := WithBot.coe_lt_coe.1 hk
      dsimp [pZ]
      rw [𝓻                   , 𝓙                     , if_neg (ne_of_lt hk_lt), zero_sub,
        𝔢                 ]
      split_ifs
      · rw [Ideal.mem_span_singleton]; refine ⟨-(2 * u + 1), by ring⟩
      · simp
    · rw [𝓏                              hpZ_mon.ne_zero, hpZ_deg]
      exact_mod_cast (show 0 < d by omega)
    · dsimp [pZ]
      rw [𝓻                   , 𝓙                     , if_neg (by omega), zero_sub,
        𝔎                      , Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro ⟨k, hk⟩
      omega
  have hpQ_irr : Irreducible (pZ.map (𝒦               ℚ)) :=
    (𝓈                                                                   hpZ_mon.isPrimitive).1 hpZ_irr
  have hmap_p : pZ.map (𝒦               ℚ) =
      𝒢            ^ d - 𝒜            ((4 * u + 2 : ℤ) : ℚ) := by
    dsimp [pZ]
    rw [𝓶                 , 𝔅                 , 𝓾               , 𝒹               ]
    rfl
  rwa [hmap_p] at hpQ_irr

/-- `T^d - RatFunc.X` is irreducible in `(RatFunc ℚ)[T]` for every `d ≥ 2` (Eisenstein at `X ∈ ℚ[s]`). -/
private lemma irreducible_X_pow_sub_RatFunc_X {d : ℕ} (hd : 2 ≤ d) :
    Irreducible ((𝒢            ^ d - 𝒜            (RatFunc.X : RatFunc ℚ)) : Polynomial (RatFunc ℚ)) := by
  let qP : Polynomial (Polynomial ℚ) := 𝒢            ^ d - 𝒜            𝒢           
  have hqP_mon : qP.Monic := by
    dsimp [qP]
    refine 𝓽                          ?_
    exact lt_of_le_of_lt 𝔑                      (WithBot.coe_lt_coe.2 (show 0 < d by omega))
  have hqP_deg : qP.natDegree = d := by
    dsimp [qP]
    rw [𝓛                                               
      (by rw [𝓪                     , 𝓌                         ]; omega), 𝓌                         ]
  have hP_prime : (Ideal.span ({(𝒢            : Polynomial ℚ)} : Set (Polynomial ℚ))).IsPrime :=
    (Ideal.span_singleton_prime đ                   ).2 𝖔                 
  have hqP_irr : Irreducible qP := by
    refine 𝔪                                              hP_prime ?_ ?_ ?_ ?_ hqP_mon.isPrimitive
    · rw [hqP_mon.leadingCoeff, Ideal.mem_span_singleton]
      intro ⟨r, hr⟩
      have := congrArg (fun p : Polynomial ℚ => p.eval 0) hr
      simp at this
    · intro k hk
      rw [𝓏                              hqP_mon.ne_zero, hqP_deg] at hk
      have hk_lt : k < d := WithBot.coe_lt_coe.1 hk
      dsimp [qP]
      rw [𝓻                   , 𝓙                     , if_neg (ne_of_lt hk_lt), zero_sub,
        𝔢                 ]
      split_ifs
      · rw [Ideal.mem_span_singleton]; exact ⟨-1, by ring⟩
      · simp
    · rw [𝓏                              hqP_mon.ne_zero, hqP_deg]
      exact_mod_cast (show 0 < d by omega)
    · dsimp [qP]
      rw [𝓻                   , 𝓙                     , if_neg (by omega), zero_sub,
        𝔎                      , Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro ⟨r, hr⟩
      have := congrArg (fun p : Polynomial ℚ => p.coeff 1) hr
      simp [pow_two, mul_assoc, č                     ] at this
  have hqK_irr : Irreducible (qP.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))) :=
    (𝓈                                                                   hqP_mon.isPrimitive).1 hqP_irr
  have hmap_eq : qP.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) =
      𝒢            ^ d - 𝒜            (RatFunc.X : RatFunc ℚ) := by
    dsimp [qP]
    rw [𝓶                 , 𝔅                 , 𝓾               , 𝒹               ,
      RatFunc.algebraMap_X]
  rwa [hmap_eq] at hqK_irr

/-- Homogenized evaluation of `H(t^d, A(t, x) / B(t))` as a polynomial in `ℚ[t][x]`. -/
private noncomputable def homogEval (H : Polynomial (Polynomial ℚ)) (d r : ℕ)
    (A : Polynomial (Polynomial ℚ)) (B : Polynomial ℚ) : Polynomial (Polynomial ℚ) :=
  ∑ j ∈ 𝒱            (r + 1),
    𝒜            (((H.coeff j).comp (𝒢            ^ d)) * B ^ (r - j)) * A ^ j

private lemma homogEval_eval {M : Type*} [Field M] [Algebra ℚ M]
    (H : Polynomial (Polynomial ℚ)) (d r : ℕ) (hr : H.natDegree ≤ r)
    (A : Polynomial (Polynomial ℚ)) (B : Polynomial ℚ)
    (α β : M) (hB : 𝒩                α B ≠ 0) :
    let ψ : Polynomial (Polynomial ℚ) →+* M :=
      Polynomial.eval₂RingHom (𝒩                α).toRingHom β
    ψ (homogEval H d r A B) =
      (𝒩                α B) ^ r *
        (H.map (𝒩                (α ^ d)).toRingHom).eval (ψ A / 𝒩                α B) := by
  intro ψ
  dsimp [homogEval]
  rw [map_sum]
  have hterm : ∀ j ∈ 𝒱            (r + 1),
      ψ (𝒜            (((H.coeff j).comp (𝒢            ^ d)) * B ^ (r - j)) * A ^ j) =
        (𝒩                α B) ^ r *
          ((𝒩                (α ^ d)) (H.coeff j) * (ψ A / 𝒩                α B) ^ j) := by
    intro j hj
    have hj_le : j ≤ r := 𝖄.1               (𝓐.1                hj)
    simp only [ψ, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ď                    , 𝔶                 ]
    rw [div_pow]
    have hpow : (𝒩                α B) ^ r =
        (𝒩                α B) ^ (r - j) * (𝒩                α B) ^ j := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [hB]
  rw [𝒰                rfl hterm, ← 𝕚             ]
  congr 1
  rw [𝒬                  ]
  exact (Polynomial.eval₂_eq_sum_range' (f := (𝒩                (α ^ d)).toRingHom)
    (x := ψ A / 𝒩                α B) (lt_of_le_of_lt hr (Nat.lt_succ_self r))).symm

/-- Clear denominators of a polynomial in `RatFunc ℚ[x]` to `ℚ[t][x]`. -/
private lemma clear_denom_ratFunc_polyQ (P : Polynomial (RatFunc ℚ)) :
    ∃ (q : Polynomial ℚ) (P₀ : Polynomial (Polynomial ℚ)),
      q ≠ 0 ∧ 𝒜            (algebraMap (Polynomial ℚ) (RatFunc ℚ) q) * P =
        P₀.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) := by
  obtain ⟨qZ, P0Z, hqZ, hEq⟩ := clear_denom_ratFunc_poly P
  refine ⟨qZ.map (𝒦               ℚ), P0Z.map (𝒿                     (𝒦               ℚ)), ?_, ?_⟩
  · intro h0
    exact hqZ (𝓊                        (𝒦               ℚ) 𝔓                  (by simpa using h0))
  · simpa [intPolyToRatFunc, 𝓁                 ] using hEq

/-- Clear rational denominators of `P : Polynomial (Polynomial ℚ)` to `Polynomial (Polynomial ℤ)`. -/
private lemma clear_rat_denom_poly2 (P : Polynomial (Polynomial ℚ)) :
    ∃ (m : ℕ) (PZ : Polynomial (Polynomial ℤ)),
      0 < m ∧ 𝒜            (𝒜            (m : ℚ)) * P =
        PZ.map (𝒿                     (𝒦               ℚ)) := by
  have hclear1 : ∀ r : Polynomial ℚ, ∃ (m : ℕ) (rZ : Polynomial ℤ),
      0 < m ∧ 𝒜            (m : ℚ) * r = rZ.map (𝒦               ℚ) := by
    intro r
    let m : ℕ := ∏ j ∈ r.support, (r.coeff j).den
    have hm_pos : 0 < m := 𝔯               fun j _ => (r.coeff j).pos
    let rZ : Polynomial ℤ :=
      ∑ j ∈ r.support, 𝒴                   j ((r.coeff j).num * ((m / (r.coeff j).den : ℕ) : ℤ))
    refine ⟨m, rZ, hm_pos, ?_⟩
    ext j
    simp only [𝓔                     , 𝒾                   , rZ, 𝓀                         ,
      𝒻                        , 𝔧                 , 𝓣                         ]
    split_ifs with hj
    · have hdvd : (r.coeff j).den ∣ m := 𝔮                      _ (𝓣.2                          hj)
      have hm_eq : (m : ℚ) = ((r.coeff j).den : ℚ) * ((m / (r.coeff j).den : ℕ) : ℚ) := by
        exact_mod_cast (𝕸                   hdvd).symm
      rw [hm_eq, mul_assoc, mul_comm ((m / (r.coeff j).den : ℕ) : ℚ), ← mul_assoc]
      have hmul : ((r.coeff j).den : ℚ) * r.coeff j = ((r.coeff j).num : ℚ) := by
        rw [mul_comm]; exact 𝕺                  (r.coeff j)
      rw [hmul]
      simp only [map_mul, eq_intCast, 𝕖               ]
    · push Not at hj; rw [hj, mul_zero, map_zero]
  choose m_i rZ_i hm_i hrZ_i using fun i => hclear1 (P.coeff i)
  let m : ℕ := ∏ i ∈ P.support, m_i i
  have hm_pos : 0 < m := 𝔯               fun i _ => hm_i i
  let PZ : Polynomial (Polynomial ℤ) :=
    ∑ i ∈ P.support, 𝒴                   i (𝒜            ((m / m_i i : ℕ) : ℤ) * rZ_i i)
  refine ⟨m, PZ, hm_pos, ?_⟩
  apply 𝕏             ; intro i
  rw [𝓔                     , 𝒾                   ]
  simp only [PZ, 𝓀                         , 𝒻                        , 𝔧                 ,
    𝓣                         ]
  split_ifs with hi
  · rw [𝒵                        , 𝒶                 , 𝒹               , ← hrZ_i i]
    have hdvd : m_i i ∣ m := 𝔮                      _ (𝓣.2                          hi)
    have hm_eq : (m : ℚ) = ((m / m_i i : ℕ) : ℚ) * (m_i i : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    rw [hm_eq, map_mul, mul_assoc]
    simp only [eq_intCast, 𝕖               ]
  · push Not at hi; rw [hi, mul_zero, map_zero]

/-- If `p ∈ ℚ[t]` is irreducible and `f mod p` is irreducible in `(AdjoinRoot p)[x]`,
then `Ideal.span {C p, f}` is a maximal ideal of `ℚ[t][x]`. -/
private lemma span_C_pair_isMaximal {p : Polynomial ℚ} (hp : Irreducible p)
    {f : Polynomial (Polynomial ℚ)} (hf_mod : Irreducible (f.map (AdjoinRoot.mk p))) :
    (Ideal.span ({𝒜            p, f} : Set (Polynomial (Polynomial ℚ)))).IsMaximal := by
  have : Fact (Irreducible p) := ⟨hp⟩
  let L := AdjoinRoot p
  let fL : Polynomial L := f.map (AdjoinRoot.mk p)
  have : Fact (Irreducible fL) := ⟨hf_mod⟩
  let ψ : Polynomial (Polynomial ℚ) →+* AdjoinRoot fL :=
    (AdjoinRoot.mk fL).comp (𝒿                     (AdjoinRoot.mk p))
  have hsurj : 𝕪                   ψ :=
    (AdjoinRoot.mk_surjective).comp (𝕓                         _ AdjoinRoot.mk_surjective)
  have hker : RingHom.ker ψ = Ideal.span ({𝒜            p, f} : Set (Polynomial (Polynomial ℚ))) := by
    apply le_antisymm
    · intro g hg
      rw [RingHom.mem_ker] at hg
      have hdvd : fL ∣ g.map (AdjoinRoot.mk p) := AdjoinRoot.mk_eq_zero.1 hg
      obtain ⟨qL, hqL⟩ := hdvd
      obtain ⟨q, hq⟩ := 𝕓                         _ AdjoinRoot.mk_surjective qL
      have hdiff0 : (g - f * q).map (AdjoinRoot.mk p) = 0 := by
        rw [𝓶                 , 𝒶                 , hq, hqL, sub_self]
      have hdvd_p : 𝒜            p ∣ g - f * q := by
        have hcoeff_dvd : ∀ i : ℕ, p ∣ (g - f * q).coeff i := by
          intro i
          have h1 := congrArg (fun W => W.coeff i) hdiff0
          rw [𝒾                   , 𝕜                    ] at h1
          exact AdjoinRoot.mk_eq_zero.1 h1
        choose r hr using hcoeff_dvd
        refine ⟨∑ i ∈ (g - f * q).support, 𝒴                   i (r i), ?_⟩
        apply 𝕏             ; intro i
        rw [𝓔                     , 𝓀                         ]
        simp only [𝒻                        , 𝔧                 , 𝓣                         ]
        split_ifs with hi
        · exact hr i
        · push Not at hi; rw [hi, mul_zero]
      obtain ⟨s, hs⟩ := hdvd_p
      have hg_eq : g = s * 𝒜            p + q * f := by linear_combination hs
      rw [hg_eq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ s (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rw [Ideal.span_le]
      rintro g (rfl | rfl)
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        dsimp [ψ]
        rw [𝒹               , AdjoinRoot.mk_self, map_zero, map_zero]
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        dsimp [ψ, fL]
        rw [AdjoinRoot.mk_self]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective ψ hsurj

/-- Degree-`d` primitive-element relation: given irreducible `f ∈ ℚ[t][x]` of `x`-degree `m > 0`
and `d ≥ 2`, there exist `H₀ ∈ ℚ[s][y]` irreducible over `ℚ(s)` of degree `d * m`, `A ∈ ℚ[t][x]`,
`B, Q ∈ ℚ[t] \ {0}`, and `R ∈ ℚ[t][x]` with `C Q * homogEval H₀ d (d * m) A B = f * R`. -/
private lemma exists_primitive_relation (f : Polynomial (Polynomial ℚ)) (hf_irr : Irreducible f)
    (hf_deg : 0 < f.natDegree) {d : ℕ} (hd2 : 2 ≤ d) :
    ∃ (H₀ A R : Polynomial (Polynomial ℚ)) (B Q : Polynomial ℚ),
      B ≠ 0 ∧ Q ≠ 0 ∧
      Irreducible (H₀.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))) ∧
      H₀.natDegree = d * f.natDegree ∧
      𝒜            Q * homogEval H₀ d (d * f.natDegree) A B = f * R := by
  set m : ℕ := f.natDegree
  set K := RatFunc ℚ
  let iK : Polynomial ℚ →+* K := algebraMap (Polynomial ℚ) K
  have hiK_inj : 𝓖                  iK := IsFractionRing.injective (Polynomial ℚ) K
  -- `f` is primitive in `ℚ[t][x]` since it is irreducible of positive `x`-degree
  have hf_prim : f.IsPrimitive := by
    rw [𝖟                                         ]
    intro r hr
    rcases hf_irr.dvd_iff.1 hr with hu | hass
    · exact 𝖞.1                   hu
    · have hCr_ne : 𝒜            r ≠ 0 := fun h0 => by
        rw [h0, zero_dvd_iff] at hr; exact hf_irr.ne_zero hr
      have h1 : (𝒜            r).natDegree = f.natDegree :=
        le_antisymm (𝓂                              hass.symm.dvd hf_irr.ne_zero)
          (𝓂                              hass.dvd hCr_ne)
      rw [𝓪                     ] at h1
      omega
  have hfK_irr : Irreducible (f.map iK) :=
    (𝓈                                                                   hf_prim).1 hf_irr
  have hfK_deg : (f.map iK).natDegree = m := 𝓅                                        hiK_inj f
  -- Build `K_t = AdjoinRoot (T^d - s)` and explicit ring equivalence `e_t : K_t ≃+* K` (`τ ↦ t, s ↦ t^d`)
  let q_d : Polynomial K := 𝒢            ^ d - 𝒜            RatFunc.X
  have hqd_irr : Irreducible q_d := irreducible_X_pow_sub_RatFunc_X hd2
  have : Fact (Irreducible q_d) := ⟨hqd_irr⟩
  let K_t := AdjoinRoot q_d
  have hqd_mon : q_d.Monic :=
    𝓽                          (lt_of_le_of_lt 𝔑                      (WithBot.coe_lt_coe.2 (show 0 < d by omega)))
  have hqd_deg : q_d.natDegree = d := by
    dsimp [q_d]
    rw [𝓛                                               
      (by rw [𝓪                     , 𝓌                         ]; omega), 𝓌                         ]
  -- Embedding `Φ_d : K →+* K` sending `s ↦ t^d`
  let φ_d : Polynomial ℚ →+* Polynomial ℚ :=
    Polynomial.eval₂RingHom 𝒜            (𝒢            ^ d)
  have hφd_comp : ∀ p : Polynomial ℚ, φ_d p = p.comp (𝒢            ^ d) := fun p => rfl
  have hφd_inj : 𝓖                  φ_d := by
    intro a b hab
    have h0 : (a - b).comp (𝒢            ^ d) = 0 := by
      rw [𝖓                  , ← hφd_comp, ← hφd_comp, hab, sub_self]
    by_contra hne
    have hsub_ne : a - b ≠ 0 := sub_ne_zero.2 hne
    have h1 := Ċ.1                           h0
    rcases h1 with hzero | ⟨_, hX_const⟩
    · exact hsub_ne hzero
    · have hdegX := congrArg 𝖙                    hX_const
      rw [𝓌                         , 𝓪                     ] at hdegX
      omega
  let Φ_d : K →+* K := IsFractionRing.lift (g := iK.comp φ_d) (hiK_inj.comp hφd_inj)
  have hΦd_apply : ∀ p : Polynomial ℚ, Φ_d (iK p) = iK (p.comp (𝒢            ^ d)) := fun p => by
    dsimp [Φ_d]
    exact IsFractionRing.lift_algebraMap _ p
  have hΦd_X : Φ_d RatFunc.X = RatFunc.X ^ d := by
    have h1 : (RatFunc.X : K) = iK 𝒢            := rfl
    rw [h1, hΦd_apply, 𝔏                , map_pow]
  let e_t_hom : K_t →+* K := AdjoinRoot.lift Φ_d RatFunc.X (by
    dsimp [q_d]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hΦd_X, sub_self])
  have he_t_surj : 𝕪                   e_t_hom := by
    intro z
    have hpoly_in : ∀ p : Polynomial ℚ, ∃ x : K_t, e_t_hom x = iK p := by
      intro p
      induction p using ā                        with
      | add p q hp hq =>
        obtain ⟨xp, hxp⟩ := hp
        obtain ⟨xq, hxq⟩ := hq
        exact ⟨xp + xq, by rw [map_add, hxp, hxq, map_add]⟩
      | monomial k c =>
        refine ⟨AdjoinRoot.of q_d (iK (𝒜            c)) * (AdjoinRoot.root q_d) ^ k, ?_⟩
        rw [map_mul, map_pow, AdjoinRoot.lift_of, AdjoinRoot.lift_root, hΦd_apply,
          𝓸                , show (RatFunc.X : K) = iK 𝒢            from rfl,
          ← map_pow, ← map_mul, ē                                 ]
    obtain ⟨xn, hxn⟩ := hpoly_in z.num
    obtain ⟨xd, hxd⟩ := hpoly_in z.denom
    refine ⟨xn / xd, ?_⟩
    rw [map_div₀, hxn, hxd]
    exact RatFunc.num_div_denom z
  let e_t : K_t ≃+* K := RingEquiv.ofBijective e_t_hom ⟨e_t_hom.injective, he_t_surj⟩
  have he_t_root : e_t (AdjoinRoot.root q_d) = RatFunc.X := by
    change e_t_hom (AdjoinRoot.root q_d) = RatFunc.X
    exact AdjoinRoot.lift_root _
  have he_t_of : ∀ x : K, e_t (AdjoinRoot.of q_d x) = Φ_d x := fun x => by
    change e_t_hom (AdjoinRoot.of q_d x) = Φ_d x
    exact AdjoinRoot.lift_of _
  -- Transport `f.map iK` to `K_t[x]` and adjoin its root `ξ` to form `E`
  let f_Kt : Polynomial K_t := (f.map iK).map e_t.symm.toRingHom
  have hfKt_irr : Irreducible f_Kt :=
    (MulEquiv.irreducible_iff (𝕟                   e_t.symm).toMulEquiv).2 hfK_irr
  have hfKt_deg : f_Kt.natDegree = m := by
    dsimp [f_Kt]
    rw [𝓅                                        e_t.symm.injective, hfK_deg]
  have : Fact (Irreducible f_Kt) := ⟨hfKt_irr⟩
  let E := AdjoinRoot f_Kt
  have hfin_Kt : Module.finrank K K_t = d := by
    rw [(AdjoinRoot.powerBasis' hqd_mon).finrank, AdjoinRoot.powerBasis'_dim, hqd_deg]
  have : FiniteDimensional K K_t := Module.finite_of_finrank_pos (by omega)
  have hfin_E_Kt : Module.finrank K_t E = m := by
    rw [(AdjoinRoot.powerBasis hfKt_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hfKt_deg]
  have : FiniteDimensional K_t E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional K E := FiniteDimensional.trans K K_t E
  have hfin_E : Module.finrank K E = d * m := by
    rw [← Module.finrank_mul_finrank K K_t E, hfin_Kt, hfin_E_Kt]
  -- Apply Primitive Element Theorem (`CharZero K` ⇒ `Algebra.IsSeparable K E`)
  obtain ⟨θ, hθ_top⟩ := Field.exists_primitive_element K E
  have hθ_int : IsIntegral K θ := 𝓯                             θ
  have hmin_irr : Irreducible (minpoly K θ) := minpoly.irreducible hθ_int
  have hmin_deg : (minpoly K θ).natDegree = d * m := by
    have h1 := IntermediateField.adjoin.finrank hθ_int
    rw [hθ_top, IntermediateField.finrank_top'] at h1
    omega
  -- Express `θ = eval_ξ(A) / B` with `A ∈ ℚ[t][x]` and `B ∈ ℚ[t] \ {0}`
  obtain ⟨P_θ, hPθ⟩ := AdjoinRoot.mk_surjective (g := f_Kt) θ
  obtain ⟨B, A, hB_ne, hAB⟩ := clear_denom_ratFunc_polyQ (P_θ.map e_t.toRingHom)
  have hθ_expr : (algebraMap K_t E (e_t.symm (iK B))) * θ =
      AdjoinRoot.mk f_Kt ((A.map iK).map e_t.symm.toRingHom) := by
    have h1 : 𝒜            (e_t.symm (iK B)) * P_θ = (A.map iK).map e_t.symm.toRingHom := by
      have h2 := congrArg (𝕱              e_t.symm.toRingHom) hAB
      simp only [𝒶                 , 𝒹               , 𝓁                 ] at h2
      have hcomp : e_t.symm.toRingHom.comp e_t.toRingHom = RingHom.id K_t := by
        apply RingHom.ext; intro x; exact e_t.symm_apply_apply x
      rw [hcomp, 𝖛                ] at h2
      simpa [𝓁                 ] using h2
    rw [← hPθ, ← h1, map_mul, AdjoinRoot.mk_C]
    rfl
  -- Clear denominators of `minpoly K θ` to get `H₀ : Polynomial (Polynomial ℚ)`
  obtain ⟨D_H, H₀, hDH_ne, hH₀_eq⟩ := clear_denom_ratFunc_polyQ (minpoly K θ)
  have hDH_K_ne : iK D_H ≠ 0 := fun h => hDH_ne (hiK_inj (by simpa using h))
  have hH₀_irr : Irreducible (H₀.map iK) := by
    rw [← hH₀_eq]
    have hu : IsUnit (𝒜            (iK D_H)) := isUnit_C.2 (isUnit_iff_ne_zero.2 hDH_K_ne)
    exact Associated.irreducible
      ⟨hu.unit, by change minpoly K θ * 𝒜            (iK D_H) = _; rw [mul_comm]⟩ hmin_irr
  have hH₀_deg : H₀.natDegree = d * m := by
    have h1 : (H₀.map iK).natDegree = H₀.natDegree := 𝓅                                        hiK_inj H₀
    rw [← h1, ← hH₀_eq, 𝓬                          hDH_K_ne, hmin_deg]
  -- Show `H_sub := homogEval H₀ d (d * m) A B` satisfies `C Q * H_sub = f * R` in `ℚ[t][x]`!
  let H_sub : Polynomial (Polynomial ℚ) := homogEval H₀ d (d * m) A B
  have hHsub_zero_E : AdjoinRoot.mk f_Kt ((H_sub.map iK).map e_t.symm.toRingHom) = 0 := by
    -- Evaluate `homogEval` in the field `E` at `α = algebraMap K_t E (AdjoinRoot.root q_d)` and `β = AdjoinRoot.root f_Kt`!
    let αE : E := algebraMap K_t E (AdjoinRoot.root q_d)
    let βE : E := AdjoinRoot.root f_Kt
    have hring_αE : (𝒩                αE).toRingHom =
        (algebraMap K_t E).comp (e_t.symm.toRingHom.comp iK) := by
      apply 𝓒                     
      · intro c
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, 𝕤                 ,
          RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
        have h1 : e_t (algebraMap K K_t (iK (𝒜            c))) = iK (𝒜            c) := by
          rw [show algebraMap K K_t = AdjoinRoot.of q_d from rfl, he_t_of, hΦd_apply, 𝓸                ]
        have h2 : e_t.symm (iK (𝒜            c)) = algebraMap K K_t (iK (𝒜            c)) := by
          apply e_t.injective; rw [e_t.apply_symm_apply, h1]
        rw [h2, IsScalarTower.algebraMap_apply ℚ K E, IsScalarTower.algebraMap_apply K K_t E,
          IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) K]
        rfl
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, 𝔶                 ,
          RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, αE]
        congr 1
        apply e_t.injective
        rw [e_t.apply_symm_apply, he_t_root]; rfl
    have hB_E : 𝒩                αE B = algebraMap K_t E (e_t.symm (iK B)) :=
      congrArg (fun g => g B) hring_αE
    have hB_E_ne : 𝒩                αE B ≠ 0 := by
      rw [hB_E]
      intro h0
      have h1 : e_t.symm (iK B) = 0 := (algebraMap K_t E).injective (by simpa using h0)
      have h2 : iK B = 0 := by
        have := congrArg e_t h1; simpa using this
      exact hB_ne (hiK_inj (by simpa using h2))
    have hψ_eq : Polynomial.eval₂RingHom (𝒩                αE).toRingHom βE =
        (AdjoinRoot.mk f_Kt).comp (𝒿                     (e_t.symm.toRingHom.comp iK)) := by
      apply 𝓒                     
      · intro p
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
          𝒵                        , 𝒹               , AdjoinRoot.mk_C]
        exact congrArg (fun g => g p) hring_αE
      · simp [βE, AdjoinRoot.mk_X]
    have hαd : αE ^ d = algebraMap K E RatFunc.X := by
      dsimp [αE]
      rw [← map_pow]
      have hrt : (AdjoinRoot.root q_d) ^ d = AdjoinRoot.of q_d RatFunc.X := by
        have h0 := AdjoinRoot.eval₂_root q_d
        dsimp [q_d] at h0
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
        exact sub_eq_zero.1 h0
      rw [hrt]; rfl
    have hev := homogEval_eval H₀ d (d * m) (le_of_eq hH₀_deg) A B αE βE hB_E_ne
    dsimp only at hev
    rw [hψ_eq] at hev
    simp only [RingHom.comp_apply, 𝒵                        , ← 𝓁                 ] at hev
    have harg_θ : AdjoinRoot.mk f_Kt ((A.map iK).map e_t.symm.toRingHom) / 𝒩                αE B = θ := by
      rw [← hθ_expr, hB_E, mul_div_cancel_left₀ _ (by rwa [← hB_E])]
    rw [hev, harg_θ]
    have hH₀_θ : (H₀.map (𝒩                (αE ^ d)).toRingHom).eval θ = 0 := by
      have hring : (𝒩                (αE ^ d)).toRingHom = (algebraMap K E).comp iK := by
        apply 𝓒                     
        · intro c
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, 𝕤                 , RingHom.comp_apply]
          rw [IsScalarTower.algebraMap_apply ℚ K E, IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) K]
          rfl
        · simp [hαd]; rfl
      rw [hring, ← 𝓁                 , ← hH₀_eq, 𝒶                 , 𝒹               ,
        𝓎                  , 𝓍                , 𝒬                  ]
      change _ * 𝒩                θ (minpoly K θ) = 0
      rw [minpoly.aeval, mul_zero]
    rw [hH₀_θ, mul_zero]
  have hfK_dvd_Hsub : f.map iK ∣ H_sub.map iK := by
    have hdvd_Kt : f_Kt ∣ (H_sub.map iK).map e_t.symm.toRingHom := AdjoinRoot.mk_eq_zero.1 hHsub_zero_E
    obtain ⟨W_Kt, hW⟩ := hdvd_Kt
    refine ⟨W_Kt.map e_t.toRingHom, ?_⟩
    have h1 := congrArg (𝕱              e_t.toRingHom) hW
    simp only [𝒶                 , 𝓁                 , f_Kt] at h1
    have hcomp : e_t.toRingHom.comp e_t.symm.toRingHom = RingHom.id K := by
      apply RingHom.ext; intro x; exact e_t.apply_symm_apply x
    rw [← RingHom.comp_assoc, hcomp, RingHom.id_comp] at h1
    exact h1
  obtain ⟨W_K, hWK⟩ := hfK_dvd_Hsub
  obtain ⟨Q, R, hQ_ne, hQR⟩ := clear_denom_ratFunc_polyQ W_K
  have hQ_Hsub : 𝒜            Q * H_sub = f * R := by
    apply 𝓊                        iK hiK_inj
    simp only [𝒶                 , 𝒹               ]
    rw [hWK, ← mul_assoc, mul_comm (𝒜            (iK Q)), mul_assoc, hQR]
  exact ⟨H₀, A, R, B, Q, hB_ne, hQ_ne, hH₀_irr, hH₀_deg, hQ_Hsub⟩

/-- Main theorem proving `OMA.S_mo_304388.main`. -/
private theorem main_proof (f : Polynomial (Polynomial ℚ)) (hf_irr : Irreducible f)
    (hf_deg : 0 < f.natDegree) (n : ℕ) :
    ∃ p : Polynomial ℚ, n < p.natDegree ∧
      (Ideal.span {𝒜            p, f}).IsMaximal := by
  set d : ℕ := max (n + 1) 2
  have hd2 : 2 ≤ d := le_max_right _ _
  have hdn : n < d := by omega
  set m : ℕ := f.natDegree
  set K := RatFunc ℚ
  let iK : Polynomial ℚ →+* K := algebraMap (Polynomial ℚ) K
  have hiK_inj : 𝓖                  iK := IsFractionRing.injective (Polynomial ℚ) K
  obtain ⟨H₀, A, R, B, Q, hB_ne, hQ_ne, hH₀_irr, hH₀_deg, hQ_Hsub⟩ :=
    exists_primitive_relation f hf_irr hf_deg hd2
  let H_sub : Polynomial (Polynomial ℚ) := homogEval H₀ d (d * m) A B
  -- Substitute `s = 4u + 2` in `H₀`, clear rational denominators, and monicize to `H₃ : Polynomial (Polynomial ℤ)`
  let shift4 : Polynomial ℚ →+* Polynomial ℚ :=
    Polynomial.eval₂RingHom 𝒜            (𝒜            (4 : ℚ) * 𝒢            + 𝒜            (2 : ℚ))
  let shift4_inv : Polynomial ℚ →+* Polynomial ℚ :=
    Polynomial.eval₂RingHom 𝒜            (𝒜            (1 / 4 : ℚ) * 𝒢            - 𝒜            (1 / 2 : ℚ))
  have hshift_eq : shift4.comp shift4_inv = RingHom.id _ ∧ shift4_inv.comp shift4 = RingHom.id _ := by
    constructor
    · apply 𝓒                     
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply, shift4, shift4_inv,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      · simp only [RingHom.comp_apply, RingHom.id_apply, shift4, shift4_inv,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_sub,
          Polynomial.eval₂_mul, Polynomial.eval₂_C]
        have h4 : 𝒜            (4 : ℚ) * 𝒜            (1 / 4 : ℚ) = 1 := by
          rw [← 𝓫               ]; norm_num
        have h2 : 𝒜            (1 / 4 : ℚ) * 𝒜            (2 : ℚ) = 𝒜            (1 / 2 : ℚ) := by
          rw [← 𝓫               ]; norm_num
        calc 𝒜            (1 / 4 : ℚ) * (𝒜            (4 : ℚ) * 𝒢            + 𝒜            (2 : ℚ)) -
              𝒜            (1 / 2 : ℚ)
            = (𝒜            (4 : ℚ) * 𝒜            (1 / 4 : ℚ)) * 𝒢            +
                (𝒜            (1 / 4 : ℚ) * 𝒜            (2 : ℚ) - 𝒜            (1 / 2 : ℚ)) := by ring
          _ = 𝒢            := by rw [h4, h2]; ring
    · apply 𝓒                     
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply, shift4, shift4_inv,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      · simp only [RingHom.comp_apply, RingHom.id_apply, shift4, shift4_inv,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_add,
          Polynomial.eval₂_mul, Polynomial.eval₂_C]
        have h4 : 𝒜            (4 : ℚ) * 𝒜            (1 / 4 : ℚ) = 1 := by
          rw [← 𝓫               ]; norm_num
        have h2 : 𝒜            (4 : ℚ) * 𝒜            (1 / 2 : ℚ) = 𝒜            (2 : ℚ) := by
          rw [← 𝓫               ]; norm_num
        calc 𝒜            (4 : ℚ) * (𝒜            (1 / 4 : ℚ) * 𝒢            - 𝒜            (1 / 2 : ℚ)) +
              𝒜            (2 : ℚ)
            = (𝒜            (4 : ℚ) * 𝒜            (1 / 4 : ℚ)) * 𝒢            -
                𝒜            (4 : ℚ) * 𝒜            (1 / 2 : ℚ) + 𝒜            (2 : ℚ) := by ring
          _ = 𝒢            := by rw [h4, h2]; ring
  let e_shift : Polynomial ℚ ≃+* Polynomial ℚ :=
    { toFun := shift4
      invFun := shift4_inv
      left_inv := fun p => congrArg (fun g => g p) hshift_eq.2
      right_inv := fun p => congrArg (fun g => g p) hshift_eq.1
      map_mul' := shift4.map_mul
      map_add' := shift4.map_add }
  have hshift_inj : 𝓖                  shift4 := e_shift.injective
  have hshift_inv_inj : 𝓖                  shift4_inv := e_shift.symm.injective
  let H₁ : Polynomial (Polynomial ℚ) := H₀.map shift4
  have hH₁_deg : H₁.natDegree = d * m := by
    dsimp [H₁]
    rw [𝓅                                        hshift_inj, hH₀_deg]
  -- Lift `e_shift` to `RatFunc ℚ ≃+* RatFunc ℚ` to preserve irreducibility
  let Φ_shift : K →+* K := IsFractionRing.lift (g := iK.comp shift4) (hiK_inj.comp hshift_inj)
  let Φ_shift_inv : K →+* K := IsFractionRing.lift (g := iK.comp shift4_inv) (hiK_inj.comp hshift_inv_inj)
  have hΦs_lr : Φ_shift.comp Φ_shift_inv = RingHom.id K ∧ Φ_shift_inv.comp Φ_shift = RingHom.id K := by
    constructor
    · apply IsFractionRing.ringHom_ext (A := Polynomial ℚ)
      intro p
      simp only [Φ_shift, Φ_shift_inv, RingHom.comp_apply, RingHom.id_apply]
      rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, IsFractionRing.lift_algebraMap,
        RingHom.comp_apply]
      exact congrArg iK (congrArg (fun g => g p) hshift_eq.1)
    · apply IsFractionRing.ringHom_ext (A := Polynomial ℚ)
      intro p
      simp only [Φ_shift, Φ_shift_inv, RingHom.comp_apply, RingHom.id_apply]
      rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, IsFractionRing.lift_algebraMap,
        RingHom.comp_apply]
      exact congrArg iK (congrArg (fun g => g p) hshift_eq.2)
  let eΦ_shift : K ≃+* K :=
    { toFun := Φ_shift
      invFun := Φ_shift_inv
      left_inv := fun x => congrArg (fun g => g x) hΦs_lr.2
      right_inv := fun x => congrArg (fun g => g x) hΦs_lr.1
      map_mul' := Φ_shift.map_mul
      map_add' := Φ_shift.map_add }
  have hH₁_irr : Irreducible (H₁.map iK) := by
    have h1 : H₁.map iK = (H₀.map iK).map eΦ_shift.toRingHom := by
      dsimp [H₁]
      rw [𝓁                 , 𝓁                 ]
      congr 1
      apply RingHom.ext; intro p
      simp only [RingHom.comp_apply]
      change iK (shift4 p) = Φ_shift (iK p)
      dsimp [Φ_shift]
      exact (IsFractionRing.lift_algebraMap (g := iK.comp shift4) (hiK_inj.comp hshift_inj) p).symm
    rw [h1]
    exact (MulEquiv.irreducible_iff (𝕟                   eΦ_shift).toMulEquiv).2 hH₀_irr
  obtain ⟨m_rat, H₂, hm_rat_pos, hH₂_eq⟩ := clear_rat_denom_poly2 H₁
  have hH₂_deg : H₂.natDegree = d * m := by
    have h1 : (H₂.map (𝒿                     (𝒦               ℚ))).natDegree = H₂.natDegree :=
      𝓅                                        (𝓊                        _ 𝔓                 ) H₂
    rw [← h1, ← hH₂_eq, 𝓬                          (𝔙.2                    (by positivity)), hH₁_deg]
  have hH₂_irr : Irreducible (H₂.map intPolyToRatFunc) := by
    have h1 : H₂.map intPolyToRatFunc = (H₂.map (𝒿                     (𝒦               ℚ))).map iK := by
      rw [𝓁                 ]; rfl
    rw [h1, ← hH₂_eq, 𝒶                 , 𝒹               ]
    have hu : IsUnit (𝒜            (iK (𝒜            (m_rat : ℚ)))) :=
      isUnit_C.2 (isUnit_iff_ne_zero.2 fun h => hm_rat_pos.ne' (by simpa [iK] using h))
    exact Associated.irreducible ⟨hu.unit, by simp [mul_comm]⟩ hH₁_irr
  let H₃ : Polynomial (Polynomial ℤ) := monicizeIntPoly H₂
  have hdm_pos : 1 ≤ H₂.natDegree := by rw [hH₂_deg]; exact 𝖊           (by omega) hf_deg
  obtain ⟨hH₃_mon, hH₃_deg⟩ := monicizeIntPoly_monic hdm_pos
  have hH₃_irr : Irreducible (H₃.map intPolyToRatFunc) := monicizeIntPoly_irreducible hdm_pos hH₂_irr
  -- Find a threshold `N_bad` above all `u : ℤ` where `H₂.leadingCoeff(u) = 0` OR `t^d - (4u+2)` divides `f.leadingCoeff * B * Q`!
  have hH₂_lc_ne : H₂.leadingCoeff ≠ 0 := 𝓃.2                               (by
    intro h0; rw [h0, 𝓥                        ] at hdm_pos; omega)
  obtain ⟨R_lc, _, hRlc_nz⟩ := exists_radius_evalIntPolyC_ne_zero hH₂_lc_ne
  obtain ⟨N_lc, hN_lc⟩ := exists_nat_gt R_lc
  -- Bound `u` for which `t^d - (4u + 2)` divides `G := f.leadingCoeff * B * Q`!
  let G : Polynomial ℚ := f.leadingCoeff * B * Q
  have hG_ne : G ≠ 0 := mul_ne_zero (mul_ne_zero (𝓃.2                               hf_irr.ne_zero) hB_ne) hQ_ne
  -- If `t^d - (4u + 2) ∣ G` in `ℚ[t]`, then `|4u + 2| ≤ R_G ^ d` where `R_G` bounds complex roots of `G`!
  obtain ⟨mG, GZ, hmG_pos, hGZ⟩ := clear_rat_denom_poly2 (𝒜            G)
  have hGZ_const : ∃ gZ : Polynomial ℤ, gZ ≠ 0 ∧ 𝒜            (mG : ℚ) * G = gZ.map (𝒦               ℚ) := by
    have h1 := congrArg (fun W => W.coeff 0) hGZ
    simp only [𝓔                     , 𝔎                      , 𝒾                   ,
      𝒵                        ] at h1
    refine ⟨GZ.coeff 0, ?_, h1⟩
    intro h0
    rw [h0, 𝕞                  ] at h1
    exact hG_ne ((mul_eq_zero.1 h1).resolve_left (𝔙.2                    (by positivity)))
  obtain ⟨gZ, hgZ_ne, hgZ_eq⟩ := hGZ_const
  obtain ⟨R_G, hRG_ge2, hRG_nz⟩ := exists_radius_evalIntPolyC_ne_zero hgZ_ne
  obtain ⟨N_G, hN_G⟩ := exists_nat_gt (R_G ^ d)
  -- Apply `hit_monic_int` with `N := max N_lc N_G`!
  obtain ⟨u, hu_gt, hH₃_u_irr⟩ := hit_monic_int H₃ hH₃_mon (by rw [hH₃_deg]; exact hdm_pos) hH₃_irr (max N_lc N_G)
  have hu_lc_gt : (N_lc : ℤ) < u := lt_of_le_of_lt (𝖋.2           (le_max_left _ _)) hu_gt
  have hu_G_gt : (N_G : ℤ) < u := lt_of_le_of_lt (𝖋.2           (le_max_right _ _)) hu_gt
  have hu_pos : (0 : ℤ) < u := by omega
  have hu_lc : H₂.leadingCoeff.eval u ≠ 0 := by
    intro h0
    have hgt : R_lc ≤ ‖((u : ℂ))‖ := by
      rw [𝔵                   , abs_of_pos (by exact_mod_cast hu_pos : (0 : ℝ) < (u : ℝ))]
      have h1 : (N_lc : ℝ) < (u : ℝ) := by exact_mod_cast hu_lc_gt
      linarith
    apply hRlc_nz (u : ℂ) hgt
    have hcast : evalIntPolyC (u : ℂ) H₂.leadingCoeff = ((H₂.leadingCoeff.eval u : ℤ) : ℂ) := by
      rw [evalIntPolyC, RingHom.comp_apply, 𝒷                         ,
        𝒵                        , 𝒬                  , Polynomial.eval₂_eq_sum,
        𝓓                     , 𝒯                 , 𝒯                 , 𝔉           ]
      simp [𝔛           , 𝔚           ]
    rw [hcast, h0, 𝔭            ]
  -- Deduce `H₀(4u + 2, y) ∈ ℚ[y]` is irreducible of degree `d * m`!
  let s₀ : ℚ := ((4 * u + 2 : ℤ) : ℚ)
  let H₀_s₀ : Polynomial ℚ := H₀.map (𝒞                      s₀)
  have hH₀_s₀_irr : Irreducible H₀_s₀ ∧ H₀_s₀.natDegree = d * m := by
    let φu : Polynomial ℤ →+* ℚ := (𝒞                      (u : ℚ)).comp (𝒿                     (𝒦               ℚ))
    have hc_ne : φu H₂.leadingCoeff ≠ 0 := by
      have h1 : φu H₂.leadingCoeff = ((H₂.leadingCoeff.eval u : ℤ) : ℚ) := by
        rw [RingHom.comp_apply, 𝒷                         , 𝒵                        ,
          𝒬                  , Polynomial.eval₂_eq_sum, 𝓓                     ,
          𝒯                 , 𝒯                 , 𝔉           ]
        simp [𝔛           , 𝔚           ]
      rw [h1]; exact_mod_cast hu_lc
    -- Scaling `y ↦ c * y` shows `H₂.map φu` is irreducible
    let eQ : Polynomial ℚ ≃+* Polynomial ℚ :=
      { toFun := fun P => P.comp (𝒜            (φu H₂.leadingCoeff) * 𝒢           )
        invFun := fun P => P.comp (𝒜            (φu H₂.leadingCoeff)⁻¹ * 𝒢           )
        left_inv := fun P => by
          dsimp only
          rw [𝔔                    , 𝓳                  , 𝓸                , 𝔏                ,
            ← mul_assoc, ← 𝓫               , mul_inv_cancel₀ hc_ne, map_one, one_mul, 𝔥                ]
        right_inv := fun P => by
          dsimp only
          rw [𝔔                    , 𝓳                  , 𝓸                , 𝔏                ,
            ← mul_assoc, ← 𝓫               , inv_mul_cancel₀ hc_ne, map_one, one_mul, 𝔥                ]
        map_mul' := fun P Q => 𝓳                   P Q _
        map_add' := fun _ _ => 𝕠                   }
    have heq_Q : eQ (H₃.map φu) = 𝒜            ((φu H₂.leadingCoeff) ^ (H₂.natDegree - 1)) * (H₂.map φu) := by
      apply 𝕧                
      intro z
      simp only [eQ, RingEquiv.coe_mk, Equiv.coe_fn_mk, 𝕝                   , 𝓎                  ,
        𝓍                , 𝓨                ]
      exact monicizeIntPoly_eval (Ψ := H₂) φu hdm_pos z
    have hH₂_u_irr : Irreducible (H₂.map φu) := by
      have h1 : Irreducible (eQ (H₃.map φu)) := (MulEquiv.irreducible_iff eQ.toMulEquiv).2 hH₃_u_irr
      rw [heq_Q] at h1
      have hu_c : IsUnit (𝒜            ((φu H₂.leadingCoeff) ^ (H₂.natDegree - 1))) :=
        isUnit_C.2 (isUnit_iff_ne_zero.2 (pow_ne_zero _ hc_ne))
      have hass : Associated (H₂.map φu)
          (𝒜            ((φu H₂.leadingCoeff) ^ (H₂.natDegree - 1)) * (H₂.map φu)) :=
        ⟨hu_c.unit, by simp [mul_comm]⟩
      exact hass.symm.irreducible h1
    have hH₂_eq_H₀ : H₂.map φu = 𝒜            (m_rat : ℚ) * H₀_s₀ := by
      have h1 : H₂.map φu = (H₂.map (𝒿                     (𝒦               ℚ))).map (𝒞                      (u : ℚ)) := by
        rw [𝓁                 ]
      rw [h1, ← hH₂_eq, 𝒶                 , 𝒹               ]
      simp only [𝒷                         , 𝓍                ]
      congr 1
      dsimp [H₁, H₀_s₀]
      rw [𝓁                 ]
      congr 1; apply 𝓒                     
      · intro c; simp [shift4]
      · simp [shift4, s₀]
    have hH₀_irr' : Irreducible H₀_s₀ := by
      rw [hH₂_eq_H₀] at hH₂_u_irr
      have hu_m : IsUnit (𝒜            (m_rat : ℚ)) :=
        isUnit_C.2 (isUnit_iff_ne_zero.2 (by positivity))
      have hass : Associated H₀_s₀ (𝒜            (m_rat : ℚ) * H₀_s₀) :=
        ⟨hu_m.unit, by simp [mul_comm]⟩
      exact hass.symm.irreducible hH₂_u_irr
    have hH₀_deg' : H₀_s₀.natDegree = d * m := by
      have h1 : (H₂.map φu).natDegree = H₂.natDegree :=
        𝔾.2                               (Or.inl hc_ne)
      rw [hH₂_deg, hH₂_eq_H₀, 𝓬                          (by positivity)] at h1
      exact h1
    exact ⟨hH₀_irr', hH₀_deg'⟩
  -- Define `p(t) := t^d - s₀` (`Irreducible`, `deg = d > n`), and show `p ∤ G`!
  let p : Polynomial ℚ := 𝒢            ^ d - 𝒜            s₀
  have hp_irr : Irreducible p := irreducible_X_pow_sub_four_mul_add_two hd2 u
  have hp_mon : p.Monic :=
    𝓽                          (lt_of_le_of_lt 𝔑                      (WithBot.coe_lt_coe.2 (show 0 < d by omega)))
  have hp_deg : p.natDegree = d := by
    dsimp [p]
    rw [𝓛                                               
      (by rw [𝓪                     , 𝓌                         ]; omega), 𝓌                         ]
  have hp_ndvd_G : ¬ p ∣ G := by
    intro hdvd
    -- Pick a complex root `w` of `p` (`w^d = 4u + 2`), so `‖w‖^d = 4u + 2 > R_G^d`, hence `‖w‖ > R_G`, contradicting `gZ(w) = 0`!
    have hpC_sp : (p.map (𝓉           ℂ)).Splits := IsAlgClosed.splits _
    have hpC_deg : (p.map (𝓉           ℂ)).natDegree = d := by rw [hp_mon.natDegree_map, hp_deg]
    have hpC_card : (p.map (𝓉           ℂ)).roots.card = d := by
      have := 𝓑                                         hpC_sp
      rw [hpC_deg] at this; exact this.symm
    have hpC_ne : (p.map (𝓉           ℂ)).roots ≠ 0 := by
      intro h0; rw [h0, 𝕮                 ] at hpC_card; omega
    obtain ⟨w, hw⟩ := 𝕌                              hpC_ne
    have hwp : (p.map (𝓉           ℂ)).eval w = 0 :=
      (𝓠                    (hp_mon.map _).ne_zero).1 hw
    have hwd : w ^ d = ((4 * u + 2 : ℤ) : ℂ) := by
      dsimp [p] at hwp
      rw [𝓶                 , 𝔅                 , 𝓾               , 𝒹               ,
        𝔀                  , 𝔞                  , 𝓨                , 𝓍                ] at hwp
      dsimp [s₀] at hwp
      simpa only [Rat.cast_intCast] using sub_eq_zero.1 hwp
    have hw_norm_ge : R_G ≤ ‖w‖ := by
      by_contra hlt
      push Not at hlt
      have h1 : ‖w‖ ^ d < R_G ^ d := pow_lt_pow_left₀ hlt (norm_nonneg w) (by omega)
      have h4u_pos : (0 : ℤ) < 4 * u + 2 := by omega
      have h2 : ‖w‖ ^ d = ((4 * u + 2 : ℤ) : ℝ) := by
        rw [← norm_pow, hwd, 𝔵                   ,
          abs_of_pos (by exact_mod_cast h4u_pos : (0 : ℝ) < ((4 * u + 2 : ℤ) : ℝ))]
      have h3 : (N_G : ℝ) < (u : ℝ) := by exact_mod_cast hu_G_gt
      have h4 : R_G ^ d < ((4 * u + 2 : ℤ) : ℝ) := by push_cast; linarith
      linarith
    have hgZ_w : evalIntPolyC w gZ = 0 := by
      obtain ⟨k_p, hk_p⟩ := hdvd
      have hGw : (G.map (𝓉           ℂ)).eval w = 0 := by
        rw [hk_p, 𝒶                 , 𝓎                  , hwp, zero_mul]
      have h1 := congrArg (fun W => (W.map (𝓉           ℂ)).eval w) hgZ_eq
      simp only [𝒶                 , 𝒹               , 𝓎                  , 𝓍                ,
        hGw, mul_zero] at h1
      have hcomp_ZC : (𝓉           ℂ).comp (𝒦               ℚ) = 𝒦               ℂ := by
        ext x; simp
      rw [𝓁                 , hcomp_ZC] at h1
      simpa [evalIntPolyC] using h1.symm
    exact hRG_nz w hw_norm_ge hgZ_w
  -- Deduce `fL := f.map (AdjoinRoot.mk p)` is irreducible in `(AdjoinRoot p)[x]`!
  have : Fact (Irreducible p) := ⟨hp_irr⟩
  let L := AdjoinRoot p
  let α : L := AdjoinRoot.root p
  let fL : Polynomial L := f.map (AdjoinRoot.mk p)
  have hG_mk : AdjoinRoot.mk p G ≠ 0 := fun h0 => hp_ndvd_G (AdjoinRoot.mk_eq_zero.1 h0)
  have hlc_mk : AdjoinRoot.mk p f.leadingCoeff ≠ 0 := fun h0 => hG_mk (by dsimp [G]; simp [h0])
  have hB_mk : AdjoinRoot.mk p B ≠ 0 := fun h0 => hG_mk (by dsimp [G]; simp [h0])
  have hQ_mk : AdjoinRoot.mk p Q ≠ 0 := fun h0 => hG_mk (by dsimp [G]; simp [h0])
  have hfL_deg : fL.natDegree = m := by
    dsimp [fL]
    rw [𝔾                              ]
    exact Or.inl hlc_mk
  have hfL_ne : fL ≠ 0 := by
    intro h0; rw [h0, 𝓥                        ] at hfL_deg; omega
  have hfL_irr : Irreducible fL := by
    -- Pick an irreducible factor `g` of `fL` in `L[x]` and show `g.natDegree = m` by degree counting!
    have hfL_nu : ¬ IsUnit fL := fun hu => by
      have := 𝓘                                      hu; omega
    obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hfL_nu hfL_ne
    have hg_pos : 0 < g.natDegree := by
      by_contra h0
      have hg0 : g.natDegree = 0 := by omega
      exact hg_irr.not_isUnit (by
        rw [𝒽                                    hg0]
        exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun hc =>
          hg_irr.ne_zero (by rw [𝒽                                    hg0, hc, map_zero])))
    have hg_le : g.natDegree ≤ m := by
      rw [← hfL_deg]; exact 𝓂                              hg_dvd hfL_ne
    have : Fact (Irreducible g) := ⟨hg_irr⟩
    let M := AdjoinRoot g
    have hfin_L : Module.finrank ℚ L = d := by
      rw [(AdjoinRoot.powerBasis' hp_mon).finrank, AdjoinRoot.powerBasis'_dim, hp_deg]
    have hfin_M_L : Module.finrank L M = g.natDegree := by
      rw [(AdjoinRoot.powerBasis hg_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    have : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional L M := Module.finite_of_finrank_pos (by rw [hfin_M_L]; exact hg_pos)
    have : FiniteDimensional ℚ M := FiniteDimensional.trans ℚ L M
    have hfin_M : Module.finrank ℚ M = d * g.natDegree := by
      rw [← Module.finrank_mul_finrank ℚ L M, hfin_L, hfin_M_L]
    -- Evaluate `C Q * H_sub = f * R` at `(α_M, β_M)` in `M`!
    let αM : M := algebraMap L M α
    let βM : M := AdjoinRoot.root g
    have hαM_aeval : (𝒩                αM).toRingHom = (algebraMap L M).comp (AdjoinRoot.mk p) := by
      apply 𝓒                     
      · intro c; simp; rfl
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, 𝔶                 ,
          RingHom.comp_apply, αM, α]; rfl
    have hB_M_ne : 𝒩                αM B ≠ 0 := by
      rw [show 𝒩                αM B = (𝒩                αM).toRingHom B from rfl, hαM_aeval]
      simp only [RingHom.comp_apply]
      intro h0
      exact hB_mk ((algebraMap L M).injective (by simpa using h0))
    have hQ_M_ne : 𝒩                αM Q ≠ 0 := by
      rw [show 𝒩                αM Q = (𝒩                αM).toRingHom Q from rfl, hαM_aeval]
      simp only [RingHom.comp_apply]
      intro h0
      exact hQ_mk ((algebraMap L M).injective (by simpa using h0))
    let ψM : Polynomial (Polynomial ℚ) →+* M :=
      Polynomial.eval₂RingHom (𝒩                αM).toRingHom βM
    have hf_M0 : ψM f = 0 := by
      have h1 : ψM f = (fL.map (algebraMap L M)).eval βM := by
        dsimp [ψM, fL]
        rw [𝒬                  , Polynomial.eval₂_map, ← AlgHom.toRingHom_eq_coe, hαM_aeval]
      rw [h1]
      obtain ⟨w, hw⟩ := hg_dvd
      rw [hw, 𝒶                 , 𝓎                  ]
      have hg0 : (g.map (algebraMap L M)).eval βM = 0 := by
        rw [𝒬                  ]; exact AdjoinRoot.eval₂_root g
      rw [hg0, zero_mul]
    have hHsub_M0 : ψM H_sub = 0 := by
      have h1 := congrArg ψM hQ_Hsub
      rw [map_mul, map_mul, hf_M0, zero_mul] at h1
      have hQ_eval : ψM (𝒜            Q) = 𝒩                αM Q := by
        dsimp [ψM]; rw [Polynomial.eval₂_C]; rfl
      rw [hQ_eval] at h1
      exact (mul_eq_zero.1 h1).resolve_left hQ_M_ne
    have hevM := homogEval_eval H₀ d (d * m) (le_of_eq hH₀_deg) A B αM βM hB_M_ne
    dsimp only at hevM
    rw [show Polynomial.eval₂RingHom (𝒩                αM).toRingHom βM = ψM from rfl, hHsub_M0] at hevM
    have hαd_M : αM ^ d = algebraMap ℚ M s₀ := by
      dsimp [αM, α]
      rw [← map_pow]
      have h0 := AdjoinRoot.eval₂_root p
      dsimp [p] at h0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
      rw [sub_eq_zero.1 h0]; rfl
    set θM : M := ψM A / 𝒩                αM B
    have hH₀_θM : 𝒩                θM H₀_s₀ = 0 := by
      have h1 : (H₀.map (𝒩                (αM ^ d)).toRingHom).eval θM = 0 :=
        (mul_eq_zero.1 hevM.symm).resolve_left (pow_ne_zero _ hB_M_ne)
      have hring : (𝒩                (αM ^ d)).toRingHom =
          (algebraMap ℚ M).comp (𝒞                      s₀) := by
        apply 𝓒                     
        · intro c; simp
        · simp [hαd_M]
      rw [hring, ← 𝓁                 , 𝒬                  ] at h1
      exact h1
    -- Since `H₀_s₀` is irreducible of degree `d * m` over `ℚ` and has root `θM ∈ M`, `d * m ∣ Module.finrank ℚ M`!
    have hmin_dvd : minpoly ℚ θM ∣ H₀_s₀ := minpoly.dvd ℚ θM hH₀_θM
    have hmin_eq_deg : (minpoly ℚ θM).natDegree = d * m := by
      rcases hH₀_s₀_irr.1.dvd_iff.1 hmin_dvd with hu | hass
      · exact ((minpoly.irreducible (𝓯                             θM)).not_isUnit hu).elim
      · have hmin_ne : minpoly ℚ θM ≠ 0 :=
          (minpoly.irreducible (𝓯                             θM)).ne_zero
        have hdeg_eq : (minpoly ℚ θM).natDegree = H₀_s₀.natDegree :=
          le_antisymm (𝓂                              hass.symm.dvd hH₀_s₀_irr.1.ne_zero)
            (𝓂                              hass.dvd hmin_ne)
        rw [hdeg_eq, hH₀_s₀_irr.2]
    have hdvd_fin : d * m ∣ Module.finrank ℚ M := by
      have h1 := IntermediateField.adjoin.finrank (𝓯                             (R := ℚ) θM)
      rw [hmin_eq_deg] at h1
      have h3 := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({θM} : Set M)) M
      exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({θM} : Set M)) M, by rw [← h1, h3]⟩
    have hdm_le : d * m ≤ d * g.natDegree := by
      rw [← hfin_M]
      exact Nat.le_of_dvd (by rw [hfin_M]; exact 𝖊           (by omega) hg_pos) hdvd_fin
    have hg_eq_m : g.natDegree = m := by
      have : m ≤ g.natDegree := Nat.le_of_mul_le_mul_left hdm_le (by omega)
      omega
    obtain ⟨w, hw⟩ := hg_dvd
    have hw_ne : w ≠ 0 := fun h0 => hfL_ne (by rw [hw, h0, mul_zero])
    have hw_deg : w.natDegree = 0 := by
      have h1 : fL.natDegree = g.natDegree + w.natDegree := by
        rw [hw, 𝔩                        hg_irr.ne_zero hw_ne]
      omega
    have hw_u : IsUnit w := by
      rw [𝒽                                    hw_deg]
      exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun h0 => hw_ne (by
        rw [𝒽                                    hw_deg, h0, map_zero]))
    exact Associated.irreducible ⟨hw_u.unit, hw.symm⟩ hg_irr
  exact ⟨p, by omega, span_C_pair_isMaximal hp_irr hfL_irr⟩

end MO304388Proof

theorem OMA.solution : type_of% @OMA.S_mo_304388.main :=
  MO304388Proof.main_proof

