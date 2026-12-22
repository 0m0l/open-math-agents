import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib
open Complex renaming exp → 𝒢,arg → 𝒪,exp_ofReal_mul_I_im → 𝒷,exp_add → 𝒸,measurableEquivRealProd → 𝒹,norm_exp_ofReal_mul_I → 𝒻,continuous_ofReal → 𝓁,normSq_apply → 𝓇,mem_slitPlane_iff_arg → 𝓈,mul_im → 𝓎,polarCoord → 𝓏,slitPlane → 𝓑,ofReal_re → 𝓒,ofReal_im → 𝓓,volume_preserving_equiv_real_prod → 𝓘,im_ofReal_mul → 𝓛,exp_ne_zero → 𝓢,exp_nat_mul → 𝓣,imCLM → 𝓦,re_le_norm → 𝓨,ofRealCLM → 𝓪,ext → 𝓰,exp_ofReal_mul_I_re → 𝓶,normSq → 𝓷,mul_re → 𝓸,add_re → 𝓹,add_im → 𝓺,I_re → 𝔁,I_im → 𝔂,continuous_exp → 𝔅,abs_im_le_norm → 𝔇,neg_pi_lt_arg → 𝔉,continuous_im → 𝔊,exp_pi_mul_I → 𝔏,re → 𝔔,basisOneI → 𝔘,arg_le_pi → 𝔙,norm_def → 𝔡,sq_norm → 𝔣,sin_ofReal_re → 𝖀,re_add_im → 𝖁,reCLM → 𝖂,one_re → 𝖃,one_im → 𝖄,ofReal_sin → 𝖅,ofReal_pow → 𝖆,ofReal_cos → 𝖇,norm_polarCoord_symm → 𝖈,norm_natCast → 𝖉,norm_mul_exp_arg_mul_I → 𝖊,norm_conj → 𝖋,normSq_eq_zero → 𝖌,normSq_add_mul_I → 𝖍,mem_slitPlane_iff → 𝖎,log_im → 𝖏,log → 𝖐,lintegral_comp_polarCoord_symm → 𝖑,isOpen_slitPlane → 𝖒,im_sum → 𝖓,im → 𝖔,exp_zero → 𝖕,exp_mul_I → 𝖖,cos_ofReal_re → 𝖗,continuous_normSq → 𝖘,continuousOn_arg → 𝖙,arg_eq_zero_iff → 𝖚,abs_re_le_norm → 𝖛
open ENNReal renaming ofReal → 𝒜,ofReal_add → 𝒲,ofReal_mul → 𝒵,ofReal_ne_top → 𝓚,measurable_ofReal → 𝓾,ofReal_le_ofReal → 𝓿,ofReal_natCast → 𝔄,ofReal_one → 𝔖,tsum_mul_left → 𝕸,tsum_add → 𝕹,ofReal_sum_of_nonneg → 𝕺,ofReal_lt_top → 𝕻,ofReal_le_ofReal_iff → 𝕼,ofReal_eq_zero → 𝕽,add_left_inj → 𝕾,add_le_add_iff_right → 𝕿
open Filter.Eventually renaming of_forall → 𝓃
open Finset renaming range → 𝒦,mem_range → 𝒳,sum_congr → 𝒶,sum_range_succ → 𝒿,sum_le_sum → 𝓫,mem_filter → 𝓬,sum_const → 𝓱,mul_sum → 𝓽,sum_range_succ' → 𝔈,sum_nonneg → 𝔟,mem_univ → 𝔦,sum_mul → 𝔨,univ → 𝖝,sum_ite_eq → 𝖞,sum_eq_zero → 𝖟,sum_cons → Ā,set_biUnion_insert → ā,range_add_one → Ă,prod_eq_zero_iff → ă,mem_coe → Ą,measurable_sum → ą,lt_inf'_iff → Ć,inf'_le → ć,fold_max_le → Ĉ,cons_induction → ĉ,card_univ → Ċ,card_range → ċ
open Function renaming Injective → 𝔓,onFun → 𝕶
open Int renaming floor → 𝔐,add_one_le_iff → 𝔥,floor_le → 𝔴,cast_lt → 𝕗,ceil → 𝕲
open List renaming ofFn → 𝔍,map_ofFn → 𝔱,sum_ofFn → ħ,prod_ofFn → Ĩ
open MeasureTheory renaming lintegral_add_right → 𝓂,lintegral_const → 𝓧,setLIntegral_mono_ae' → 𝔵,setLIntegral_congr_fun → 𝔶,setIntegral_const → 𝔷,setIntegral_congr_set → 𝔸,ofReal_integral_eq_lintegral_ofReal → 𝔹,measure_union → 𝔾,measure_preimage_add → 𝕀,measure_iUnion → 𝕁,measure_congr → 𝕂,measure_biUnion_finset → 𝕃,lintegral_tsum → 𝕄,lintegral_mono_set → 𝕆,lintegral_mono_ae → 𝕊,lintegral_lintegral_swap → 𝕌,lintegral_indicator → 𝕍,lintegral_add_right' → 𝕎,lintegral_add_left → 𝕏,integral_const_mul → 𝕐,integral_add → 𝕒,ae_iff → 𝕓,Ioo_ae_eq_Ioc → 𝕔,Ioo_ae_eq_Ico → 𝕕
open Nat renaming cast_pos → 𝓐,cast_nonneg → 𝓠,add_sub_of_le → 𝓴,descFactorial_pos → 𝔗,sub_add_cancel → 𝔤,cast_ne_zero → 𝔭,zero_le → 𝕖
open Polynomial renaming derivative → 𝒩,C → 𝓀,X → 𝓥,eval_eq_sum_range → 𝓭,leadingCoeff_mul → 𝓯,natDegree_C_mul → 𝓲,leadingCoeff_C → 𝓵,leadingCoeff → 𝓻,natDegree_sum_le → 𝕘,natDegree_le_iff_coeff_eq_zero → 𝕙,natDegree_comp → 𝕚,natDegree_X_add_C → 𝕛,natDegree_C_mul_X_pow_le → 𝕜,monic_X_add_C → 𝕝,mem_roots → 𝕞,leadingCoeff_comp → 𝕟,le_natDegree_of_ne_zero → 𝕠,finsetSum_coeff → 𝕡,finite_setOfPred_isRoot → 𝕢,eval_pow → 𝕣,eval_mul → 𝕤,eval_finsetSum → 𝕥,eval_comp → 𝕦,eval_X → 𝕧,eval_C → 𝕨,coeff_zero → 𝕩,coeff_iterate_derivative → 𝕪,coeff_eq_zero_of_natDegree_lt → 𝕫,coeff_C_mul_X_pow → 𝕬,coeff_C_mul → 𝕭,card_roots' → 𝕮,Monic → 𝕯,IsRoot → 𝕰
open Real renaming arcsin → 𝒥,arctan → 𝒬,sqrt → 𝒯,sin → 𝒰,continuous_arcsin → 𝒴,arcsin_nonneg → 𝒽,arctan_strictMono → 𝒾,hasDerivAt_arctan → 𝓅,sin_eq_zero_iff → 𝓋,volume_Ioo → 𝓍,sqrt_nonneg → 𝓖,arctan_zero → 𝓗,sq_sqrt → 𝓜,sqrt_pos → 𝓩,sqrt_sq → 𝔑,norm_of_nonneg → 𝔜,sin_arctan → 𝔫,sin_add_pi → 𝔬,cos → 𝔮,sqrt_div → 𝔰,pi_pos → 𝔳,volume_singleton → č,volume_real_Ioo_of_le → Ď,volume_preimage_mul_left → ď,volume_Ioc → Đ,sqrt_zero → đ,sqrt_lt_sqrt → Ē,sin_neg → ē,sin_nat_mul_pi → Ĕ,pi_gt_three → ĕ,neg_pi_div_two_lt_arctan → Ė,hasDerivAt_arcsin → ė,enorm_eq_ofReal → Ę,cos_neg → ę,cos_arctan → Ě,continuous_sqrt → ě,continuous_sin → Ĝ,continuous_arctan → ĝ,arctan_nonneg → Ğ,arctan_neg → ğ,arctan_lt_pi_div_two → Ġ,arcsin_zero → ġ,arcsin_sin → Ģ,arcsin_one → ģ,arcsin_nonpos → Ĥ,arcsin_neg → ĥ,abs_sin_le_one → Ħ
open Set renaming mem_ofPred_eq → 𝒱,disjoint_left → 𝓆,inter_subset_left → 𝓉,mem_preimage → 𝓊,mem_Ioo → 𝓌,Ioo_subset_Icc_self → 𝓙,ncard_le_ncard → 𝓮,ofPred_forall → 𝓳,mem_iUnion → 𝔀,ncard_eq_toFinset_card → 𝔃,indicator → 𝔎,indicator_of_notMem → 𝔒,mem_Ico → 𝔚,indicator_of_mem → 𝔛,indicator_apply → 𝔢,mem_inter_iff → 𝔧,range → 𝔩,InjOn → 𝔪,mem_image → 𝔲,univ → 𝕱
open Set.Finite renaming mem_toFinset → 𝓔


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
Reduction of Erdős Problem 114, step R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.

Step 1 of Lemma `lem:sampled-derivative` (Teng Zhang, arXiv:2611.12830) at target angle `ψ = 0`.
Let `P = (n!/(n-k)!)⁻¹ G^{(k)}`, `m = n - k`, and for a line `ℓ(θ, h) = e^{iθ}(ℝ + i h)` let
`N_k(θ, h)` count the real zeros `x` of `Im(e^{ikθ} P(e^{iθ}(x + i h)))` and `N_T(θ, h)` count
those zeros with `x^2 + h^2 ≤ T^2`, that is with `‖e^{iθ}(x + i h)‖ ≤ T`.

- `H1` (Crofton on the disk, area formula): `(1/2) ∫∫ N_T = W(T)`, the length of the zero
  set of `Im(e^{ikθ} P)` in the closed disk `|z| ≤ T`, written through `|V| P_k(k arg V - arg P)`.
- `H2` (tail count): `2 m T ≤ (1/2) ∫∫ (m - N_k) + (1/2) ∫∫ N_T + ε` for all large `T`.

The main theorem chains them with the bound `Λ_k ≤ c`: `2 m T ≤ c + W(T) + ε`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1

open Polynomial MeasureTheory Real
open scoped ENNReal

private lemma key {a c W e : ℝ} {L X : ℝ≥0∞} (hc : 0 ≤ c) (hW : 0 ≤ W) (he : 0 < e)
    (hL : L ≤ 𝒜              c) (hX : X = 𝒜              W)
    (h : 𝒜              a ≤ L + X + 𝒜              e) : a - W ≤ c + e := by
  subst hX
  have h' : 𝒜              a ≤ 𝒜              (c + W + e) := by
    rw [𝒲                  (by linarith) he.le, 𝒲                  hc hW]
    exact h.trans (by gcongr)
  have := (𝕼                            (by linarith)).1 h'
  linarith

/-- Crofton on the disk: the sampled slice count inside `|z| ≤ T` integrates to `W(T)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (𝔍         ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).roots →
      ∀ T : ℝ, 0 ≤ T →
        𝒜              (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
          𝒜              (({x : ℝ | (𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) *
            (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).eval
              (𝒢           ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) =
          𝒜              (1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
            (1 / (k : ℝ) * ∑ j : Fin k, |𝒰        (((k : ℝ) * 𝒪           (∑ i, (z - ξ i)⁻¹) -
              𝒪           (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)))

/-- Tail count: `2 m T` is at most the slice deficit plus the disk count, up to `ε`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (𝔍         ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).roots →
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        𝒜              (2 * ((n - k : ℕ) : ℝ) * T) ≤
          𝒜              (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
            𝒜              (((n - k : ℕ) : ℝ) -
              (({x : ℝ | (𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) *
                (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).eval
                  (𝒢           ((θ : ℂ) * Complex.I) *
                    ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) +
          𝒜              (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
            𝒜              (({x : ℝ | (𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) *
              (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).eval
                (𝒢           ((θ : ℂ) * Complex.I) *
                  ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) +
          𝒜              ε

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 n k hk hkn G hmon hdeg hcoef ξ hξ c hc hΛ ε hε
  obtain ⟨T₀, hT₀⟩ := h2 n k hk hkn G hmon hdeg hcoef ξ hξ ε hε
  refine ⟨max T₀ 0, fun T hT => ?_⟩
  have hB := hT₀ T (le_trans (le_max_left _ _) hT)
  have hW := h1 n k hk hkn G hmon hdeg hcoef ξ hξ T (le_trans (le_max_right _ _) hT)
  refine key hc ?_ hε hΛ hW hB
  refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_closedBall fun z _ => ?_)
  positivity

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1



/-!
Proof of `Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1`: the disk Crofton
(area) formula for the sampled slice count.

For `0 ≤ l ≤ k` the map `Phi l z = θ_l(z) + i Im(e^{-i θ_l(z)} z)`, with
`θ_l(z) = (l π - arg P(z)) / k`, is strictly differentiable where `P(z)` lies in the slit plane,
with Jacobian determinant `-(1/k) Im(e^{i θ_l} P'/P)`. A countable injective cover from the
inverse function theorem plus Mathlib's injective change of variables gives the area formula
with multiplicity. The fibres of the `Phi l` over `θ + i h` are exactly the zeros on the line,
and the set where `Im P = 0` is null, so the sum of the Jacobians is the stated integrand.
-/

open MeasureTheory Set Metric Topology Polynomial Real
open scoped ENNReal

namespace Erdos114CroftonDisk

theorem det_complex (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix 𝔘                , Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, 𝔘                ]

theorem im_exp_mul (t : ℝ) (w : ℂ) :
    (𝒢           (t * Complex.I) * w).im = ‖w‖ * 𝒰        (t + 𝒪           w) := by
  conv_lhs => rw [← 𝖊                              w]
  rw [show 𝒢           (t * Complex.I) * (‖w‖ * 𝒢           (𝒪           w * Complex.I)) =
      (‖w‖ : ℂ) * 𝒢           ((t + 𝒪           w : ℝ) * Complex.I) by
    push_cast
    rw [add_mul, 𝒸              ]
    ring]
  rw [𝓛                    , 𝒷                          ]

theorem volume_im_eq_zero : volume {y : ℂ | y.im = 0} = 0 := by
  have h := 𝓘.measure_preimage                                        
    (s := (univ : Set ℝ) ×ˢ ({0} : Set ℝ)) (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet
  have hpre : 𝒹                               ⁻¹' ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) =
      {y : ℂ | y.im = 0} := by
    ext y
    simp [𝒹                              ]
  rw [hpre] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, č                    , mul_zero]

theorem poly_facts {n k : ℕ} (hkn : k + 2 ≤ n)
    {G : ℂ[X]} (hG : G.Monic) (hdG : G.natDegree = n)
    {ξ : Fin (n - k) → ℂ}
    (hξ : (𝔍         ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).roots) :
    (∀ z, (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).eval z =
      ∏ i, (z - ξ i)) ∧
    (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).derivative ≠ 0 ∧
    (∀ z, (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).eval z ≠ 0 →
      (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).derivative.eval z /
        (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).eval z =
        ∑ i, (z - ξ i)⁻¹) := by
  set P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)
  have hkle : k ≤ n := by omega
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 :=
    𝔭.mpr                (𝔗.mpr                     hkle).ne'
  have htop : (𝒩                    ^[k] G).coeff (n - k) = (n.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, 𝔤                  hkle, ← hdG, hG.coeff_natDegree,
      nsmul_eq_mul, mul_one]
  have hdeg : P.natDegree = n - k := by
    dsimp [P]
    rw [natDegree_C_mul (inv_ne_zero hdf_ne)]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · simpa [hdG] using natDegree_iterate_derivative G k
    · rw [htop]; exact hdf_ne
  have hmonic : P.Monic := by
    change P.leadingCoeff = 1
    rw [← coeff_natDegree, hdeg]
    dsimp [P]
    rw [coeff_C_mul, htop, inv_mul_cancel₀ hdf_ne]
  have hcard : P.roots.card = n - k := by
    rw [← hdeg]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hprod : (P.roots.map fun a => X - C a).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic (by rw [hcard, hdeg])
  refine ⟨fun z => ?_, ?_, fun z hz => ?_⟩
  · rw [← hprod, eval_multiset_prod, Multiset.map_map, ← hξ]
    simp [𝔱            , Ĩ             ]
  · intro h0
    have := derivative_eq_zero.1 h0
    omega
  · rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hz, ← hξ]
    simp [𝔱            , ħ            ]


noncomputable def ang (Q : ℂ → ℂ) (k l : ℕ) (z : ℂ) : ℝ :=
  ((l : ℝ) * π - 𝒪           (Q z)) / k

noncomputable def Phi (Q : ℂ → ℂ) (k l : ℕ) (z : ℂ) : ℂ :=
  (ang Q k l z : ℂ) +
    ((𝒢           (-(ang Q k l z : ℂ) * Complex.I) * z).im : ℂ) * Complex.I

def U (Q : ℂ → ℂ) (k l : ℕ) : Set ℂ :=
  Q ⁻¹' (𝓑                 ∩ 𝒪           ⁻¹' Ioo ((l : ℝ) * π - k * π) ((l : ℝ) * π))

theorem re_mk (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

theorem im_mk (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

theorem Phi_eq_iff {Q : ℂ → ℂ} {k l : ℕ} {z : ℂ} {θ h : ℝ} :
    Phi Q k l z = (θ : ℂ) + (h : ℂ) * Complex.I ↔
      ang Q k l z = θ ∧ (𝒢           (-(θ : ℂ) * Complex.I) * z).im = h := by
  constructor
  · intro H
    have h1 := congrArg 𝔔          H
    have h2 := congrArg 𝖔          H
    simp only [Phi, re_mk, im_mk] at h1 h2
    refine ⟨h1, ?_⟩
    rw [← h1]
    exact h2
  · rintro ⟨h1, h2⟩
    simp only [Phi, h1, h2]

theorem fibre_disjoint {Q : ℂ → ℂ} {k : ℕ} (hk : 0 < k) (p : ℂ) {l l' : ℕ} (hll : l ≠ l') :
    Disjoint (Phi Q k l ⁻¹' {p}) (Phi Q k l' ⁻¹' {p}) := by
  rw [𝓆                ]
  intro z h1 h2
  have hkpos : (0 : ℝ) < k := 𝓐.2            hk
  have H := congrArg 𝔔          ((show Phi Q k l z = p from h1).trans
    (show Phi Q k l' z = p from h2).symm)
  simp only [Phi, re_mk, ang] at H
  have H2 := (div_left_inj' hkpos.ne').1 H
  have H3 : (l : ℝ) * π = l' * π := by linarith
  have H4 : (l : ℝ) = l' := mul_right_cancel₀ pi_ne_zero H3
  exact hll (by exact_mod_cast H4)

theorem encard_biUnion_range {α : Type*} (A : ℕ → Set α)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (N : ℕ) :
    (((⋃ l ∈ 𝒦            N, A l).encard : ℕ∞) : ℝ≥0∞) =
      ∑ l ∈ 𝒦            N, (((A l).encard : ℕ∞) : ℝ≥0∞) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [𝒿                    , ← ih, Ă                   , ā                        , union_comm,
      encard_union_eq, ENat.toENNReal_add]
    exact Set.disjoint_iUnion₂_left.2 fun l hl => hd l N (by
      rw [𝒳               ] at hl
      omega)

theorem mem_fibre_iff {Q : ℂ → ℂ} {k : ℕ} (hk : 0 < k) {T θ h : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hs : 𝒰        (k * θ) ≠ 0)
    (hzero : ∀ z, Q z = 0 → (𝒢           (-(θ : ℂ) * Complex.I) * z).im ≠ h) (z : ℂ) :
    (z ∈ closedBall (0 : ℂ) T ∧ (𝒢           (((k : ℝ) * θ : ℝ) * Complex.I) * Q z).im = 0 ∧
      (𝒢           (-(θ : ℂ) * Complex.I) * z).im = h) ↔
    ∃ l ∈ 𝒦            (k + 1), z ∈ Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I} ∩
      (closedBall (0 : ℂ) T ∩ U Q k l) := by
  have hkpos : (0 : ℝ) < k := 𝓐.2            hk
  constructor
  · rintro ⟨hzb, hzq, hzh⟩
    have hQ0 : Q z ≠ 0 := fun h0 => hzero z h0 hzh
    have him := im_exp_mul ((k : ℝ) * θ) (Q z)
    rw [hzq] at him
    have hsin : 𝒰        ((k : ℝ) * θ + 𝒪           (Q z)) = 0 := by
      have hn : ‖Q z‖ ≠ 0 := norm_ne_zero_iff.2 hQ0
      rcases mul_eq_zero.1 him.symm with h' | h'
      · exact absurd h' hn
      · exact h'
    have hslit : Q z ∈ 𝓑                 := by
      rw [𝓈                            ]
      refine ⟨fun hpi => ?_, hQ0⟩
      rw [hpi, 𝔬              ] at hsin
      exact hs (neg_eq_zero.1 hsin)
    have hlt : 𝒪           (Q z) < π :=
      lt_of_le_of_ne (𝔙                 _) (𝓈.1                             hslit).1
    have hgt := 𝔉                     (Q z)
    obtain ⟨n, hn⟩ := 𝓋.1                    hsin
    have hkθ0 : 0 < (k : ℝ) * θ := mul_pos hkpos hθ.1
    have hkθ1 : (k : ℝ) * θ < k * π := mul_lt_mul_of_pos_left hθ.2 hkpos
    have hn0 : (0 : ℤ) ≤ n := by
      have h1 : (-1 : ℝ) < n := by
        by_contra hc
        rw [not_lt] at hc
        have : (n : ℝ) * π ≤ -1 * π := mul_le_mul_of_nonneg_right hc pi_pos.le
        linarith
      have h2 : (-1 : ℤ) < n := by exact_mod_cast h1
      omega
    have hnk : n ≤ (k : ℤ) := by
      have h1 : (n : ℝ) < k + 1 := by
        by_contra hc
        rw [not_lt] at hc
        have : ((k : ℝ) + 1) * π ≤ n * π := mul_le_mul_of_nonneg_right hc pi_pos.le
        nlinarith
      have h2 : n < (k : ℤ) + 1 := by exact_mod_cast h1
      omega
    have hl : ((n.toNat : ℕ) : ℝ) = n := by
      have := Int.toNat_of_nonneg hn0
      exact_mod_cast this
    refine ⟨n.toNat, 𝒳.2                (by omega), ?_, hzb, hslit, ?_, ?_⟩
    · show Phi Q k n.toNat z = _
      rw [Phi_eq_iff]
      refine ⟨?_, hzh⟩
      rw [ang, hl, div_eq_iff hkpos.ne']
      have := mul_comm θ (k : ℝ)
      linarith
    · rw [hl]
      linarith
    · rw [hl]
      linarith
  · rintro ⟨l, -, hΦ, hzb, -, -, -⟩
    obtain ⟨hang, hh⟩ := Phi_eq_iff.1 hΦ
    refine ⟨hzb, ?_, hh⟩
    rw [im_exp_mul]
    have : (k : ℝ) * θ + 𝒪           (Q z) = l * π := by
      rw [← hang, ang]
      field_simp
      ring
    rw [this, Ĕ                  , mul_zero]

theorem line_count {Q : ℂ → ℂ} {k : ℕ} (hk : 0 < k) {T θ h : ℝ} (hT : 0 ≤ T)
    (hθ : θ ∈ Ioo 0 π) (hs : 𝒰        (k * θ) ≠ 0)
    (hzero : ∀ z, Q z = 0 → (𝒢           (-(θ : ℂ) * Complex.I) * z).im ≠ h)
    (hfin : ∑ l ∈ 𝒦            (k + 1), ((((Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I}) ∩
      (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) < ⊤) :
    𝒜              (({x : ℝ | (𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) *
      Q (𝒢           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧
        x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ) =
      ∑ l ∈ 𝒦            (k + 1), ((((Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I}) ∩
        (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) := by
  set A : ℕ → Set ℂ := fun l => (Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I}) ∩
    (closedBall (0 : ℂ) T ∩ U Q k l) with hA
  set Y : Set ℂ := {z : ℂ | z ∈ closedBall (0 : ℂ) T ∧
    (𝒢           (((k : ℝ) * θ : ℝ) * Complex.I) * Q z).im = 0 ∧
      (𝒢           (-(θ : ℂ) * Complex.I) * z).im = h} with hYdef
  have hY : Y = ⋃ l ∈ 𝒦            (k + 1), A l := by
    ext z
    simp only [mem_iUnion, exists_prop]
    exact mem_fibre_iff hk hθ hs hzero z
  have hYe : ((Y.encard : ℕ∞) : ℝ≥0∞) = ∑ l ∈ 𝒦            (k + 1), (((A l).encard : ℕ∞) : ℝ≥0∞) := by
    rw [hY]
    exact encard_biUnion_range A (fun i j hij =>
      (fibre_disjoint hk _ hij).mono inter_subset_left inter_subset_left) (k + 1)
  have hYfin : Y.Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    rw [hinf.encard_eq, ENat.toENNReal_top] at hYe
    rw [← hYe] at hfin
    exact lt_irrefl _ hfin
  have hexp1 : ∀ t : ℝ, 𝒢           ((t : ℂ) * Complex.I) * 𝒢           (-(t : ℂ) * Complex.I) = 1 := by
    intro t
    rw [← 𝒸              , show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring,
      𝖕               ]
  have hnorm : ∀ t : ℝ, ‖𝒢           (-(t : ℂ) * Complex.I)‖ = 1 := by
    intro t
    rw [show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact 𝒻                             _
  have hsq : ∀ x : ℝ, ‖(x : ℂ) + (h : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + h ^ 2 := by
    intro x
    rw [𝔣              , 𝖍                       ]
  have hk' : 𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) =
      𝒢           ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring_nf
  let φ : ℝ → ℂ := fun x => 𝒢           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : 𝔓                  φ := by
    intro x y hxy
    have h1 := mul_left_cancel₀ (𝓢                   _) hxy
    have h2 := congrArg 𝔔          h1
    simpa using h2
  have himg : φ '' {x : ℝ | (𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) *
      Q (𝒢           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧
        x ^ 2 + h ^ 2 ≤ T ^ 2} = Y := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, 𝒻                            , one_mul]
        have := hsq x
        nlinarith [norm_nonneg ((x : ℂ) + (h : ℂ) * Complex.I)]
      · rw [← hk']
        exact hx1
      · simp only [φ]
        rw [← mul_assoc, mul_comm (𝒢           (-(θ : ℂ) * Complex.I)), hexp1, one_mul]
        simp
    · rintro ⟨hzb, hzq, hzh⟩
      set w := 𝒢           (-(θ : ℂ) * Complex.I) * z with hwdef
      have hw : (w.re : ℂ) + (h : ℂ) * Complex.I = w := by
        rw [← hzh]
        exact 𝖁                 w
      have hφ : φ w.re = z := by
        simp only [φ]
        rw [hw, hwdef, ← mul_assoc, hexp1, one_mul]
      refine ⟨w.re, ⟨?_, ?_⟩, hφ⟩
      · change (𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) * Q (φ w.re)).im = 0
        rw [hφ, hk']
        exact hzq
      · rw [← hsq, hw, hwdef, norm_mul, hnorm, one_mul]
        rw [mem_closedBall_zero_iff] at hzb
        exact pow_le_pow_left₀ (norm_nonneg _) hzb 2
  rw [← ncard_image_of_injective _ hinj, himg, 𝔄                     , ← ENat.toENNReal_coe,
    hYfin.cast_ncard_eq, hYe]


theorem hasStrictFDerivAt_Phi {Q Q' : ℂ → ℂ} {k : ℕ} (l : ℕ) {z : ℂ}
    (hQ : HasStrictDerivAt Q (Q' z) z) (hz : Q z ∈ 𝓑                ) :
    ∃ D : ℂ →L[ℝ] ℂ, HasStrictFDerivAt (Phi Q k l) D z ∧
      D.det = -(1 / (k : ℝ)) *
        (𝒢           ((ang Q k l z : ℂ) * Complex.I) * (Q' z / Q z)).im := by
  have hA := ((hQ.clog hz).hasStrictFDerivAt).restrictScalars ℝ
  have hθ0 := (𝓦.hasStrictFDerivAt.comp             z hA)
  have hθ1 := (hθ0.const_mul (-(1 / (k : ℝ)))).const_add ((l : ℝ) * π / k)
  have hfun : ang Q k l = fun z => (l : ℝ) * π / k + -(1 / (k : ℝ)) * (𝖐           (Q z)).im := by
    funext w
    simp only [ang, 𝖏             ]
    ring
  have hθ : HasStrictFDerivAt (ang Q k l) (-(1 / (k : ℝ)) • (𝓦.comp            
      ((ContinuousLinearMap.toSpanSingleton ℂ (Q' z / Q z)).restrictScalars ℝ))) z := by
    rw [hfun]
    exact hθ1
  have hc := 𝓪.hasStrictFDerivAt.comp                 z hθ
  have he := ((hc.neg).mul_const Complex.I).cexp
  have hm := he.mul (hasStrictFDerivAt_id z)
  have hh := 𝓪.hasStrictFDerivAt.comp                 z (𝓦.hasStrictFDerivAt.comp             z hm)
  have hΦ := hc.add (hh.mul_const Complex.I)
  refine ⟨_, hΦ, ?_⟩
  rw [det_complex]
  have e3 : 𝒢           (-((ang Q k l z : ℂ) * Complex.I)) = ⟨𝔮        (ang Q k l z), -𝒰        (ang Q k l z)⟩ := by
    have : -((ang Q k l z : ℂ) * Complex.I) = ((-ang Q k l z : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]
    refine 𝓰           ?_ ?_
    · rw [𝓶                          , ę           ]
    · rw [𝒷                          , ē           ]
  have e3b : 𝒢           (-(ang Q k l z : ℂ) * Complex.I) = ⟨𝔮        (ang Q k l z), -𝒰        (ang Q k l z)⟩ := by
    rw [neg_mul, e3]
  have e2 : 𝒢           ((ang Q k l z : ℂ) * Complex.I) = ⟨𝔮        (ang Q k l z), 𝒰        (ang Q k l z)⟩ := by
    refine 𝓰           ?_ ?_
    · rw [𝓶                          ]
    · rw [𝒷                          ]
  simp [𝓸             , 𝓎             , e2, e3, 𝖗                    , 𝖀                    ]
  ring


theorem area_formula {f : ℂ → ℂ} {f' : ℂ → ℂ →L[ℝ] ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hst : ∀ x ∈ s, (f' x).det ≠ 0 → HasStrictFDerivAt f (f' x) x) :
    ∃ g : ℂ → ℝ≥0∞, Measurable g ∧ (∀ᵐ y, g y = ((f ⁻¹' {y} ∩ s).encard : ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in s, 𝒜              |(f' x).det| := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis ℂ
  have hbne : b.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hb.sUnion_eq
    rw [h, sUnion_empty] at this
    exact (empty_ne_univ this)
  obtain ⟨e, rfl⟩ := hbc.exists_eq_range hbne
  classical
  let W : ℕ → Set ℂ := fun n => if InjOn f (s ∩ e n) then e n else ∅
  let D := disjointed W
  have hWm : ∀ n, MeasurableSet (W n) := by
    intro n
    simp only [W]
    split_ifs
    · exact (hb.isOpen (mem_range_self n)).measurableSet
    · exact MeasurableSet.empty
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hWm
  have hDd : Pairwise (𝕶              Disjoint D) := disjoint_disjointed W
  have inj : ∀ n, InjOn f (s ∩ D n) := by
    intro n
    have hsub : D n ⊆ W n := disjointed_subset W n
    simp only [W] at hsub
    split_ifs at hsub with h
    · exact h.mono (inter_subset_inter_right _ hsub)
    · rw [subset_empty_iff] at hsub
      rw [hsub, inter_empty]
      exact injOn_empty f
  have cover : ∀ x ∈ s, (f' x).det ≠ 0 → x ∈ ⋃ n, D n := by
    intro x hx hdet
    rw [iUnion_disjointed]
    let L := LinearMap.equivOfDetNeZero (f' x : ℂ →ₗ[ℝ] ℂ) hdet
    let Lc : ℂ ≃L[ℝ] ℂ := L.toContinuousLinearEquiv
    have hL : (Lc : ℂ →L[ℝ] ℂ) = f' x := by
      ext v
      rfl
    have hst' : HasStrictFDerivAt f (Lc : ℂ →L[ℝ] ℂ) x := hL ▸ hst x hx hdet
    obtain ⟨v, ⟨n, rfl⟩, hxv, hvs⟩ := hb.exists_subset_of_mem_open
      hst'.mem_toOpenPartialHomeomorph_source (hst'.toOpenPartialHomeomorph f).open_source
    have hinj : InjOn f (s ∩ e n) := by
      have := (hst'.toOpenPartialHomeomorph f).injOn
      rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at this
      exact this.mono (inter_subset_right.trans hvs)
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [W, if_pos hinj]
    exact hxv
  let s0 := s \ ⋃ n, D n
  have hs0 : ∀ x ∈ s0, (f' x).det = 0 := by
    intro x hx
    by_contra h
    exact hx.2 (cover x hx.1 h)
  have hnull : volume (f '' s0) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hd x hx.1).mono sdiff_subset) hs0
  have himm : ∀ n, MeasurableSet (f '' (s ∩ D n)) := fun n =>
    measurable_image_of_fderivWithin (hs.inter (hDm n))
      (fun x hx => (hd x hx.1).mono inter_subset_left) (inj n)
  refine ⟨fun y => ∑' n, (f '' (s ∩ D n)).indicator 1 y, ?_, ?_, ?_⟩
  · exact Measurable.tsum fun n => measurable_one.indicator (himm n)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
    have hpiece : ∀ n, ((f ⁻¹' {y} ∩ (s ∩ D n)).encard : ℝ≥0∞) =
        (f '' (s ∩ D n)).indicator 1 y := by
      intro n
      by_cases hyn : y ∈ f '' (s ∩ D n)
      · obtain ⟨x, hx, rfl⟩ := hyn
        have : f ⁻¹' {f x} ∩ (s ∩ D n) = {x} := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
          constructor
          · rintro ⟨hz, hzs⟩
            exact inj n hzs hx hz
          · rintro rfl
            exact ⟨rfl, hx⟩
        rw [this, indicator_of_mem (mem_image_of_mem f hx)]
        simp
      · have : f ⁻¹' {y} ∩ (s ∩ D n) = ∅ := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          intro hz hzs hzD
          exact hyn ⟨z, ⟨hzs, hzD⟩, hz⟩
        rw [this, indicator_of_notMem hyn]
        simp
    have hfin : ∀ n, (f ⁻¹' {y} ∩ (s ∩ D n)).Finite := by
      intro n
      refine Set.Subsingleton.finite ?_
      intro a ha c hc
      exact inj n ha.2 hc.2 (ha.1.trans hc.1.symm)
    have hU : f ⁻¹' {y} ∩ s = ⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion]
      constructor
      · rintro ⟨hxy, hxs⟩
        by_cases hx : x ∈ ⋃ n, D n
        · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
          exact ⟨n, hxy, hxs, hn⟩
        · exact absurd ⟨x, ⟨hxs, hx⟩, hxy⟩ hy
      · rintro ⟨n, hxy, hxs, -⟩
        exact ⟨hxy, hxs⟩
    have hUm : MeasurableSet (⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n))) :=
      MeasurableSet.iUnion fun n => (hfin n).measurableSet
    rw [hU, ← Measure.count_apply hUm, measure_iUnion _ fun n => (hfin n).measurableSet]
    · refine tsum_congr fun n => ?_
      rw [Measure.count_apply (hfin n).measurableSet, hpiece]
    · intro i j hij
      exact (hDd hij).mono (fun z hz => hz.2.2) (fun z hz => hz.2.2)
  · rw [lintegral_tsum fun n => (measurable_one.indicator (himm n)).aemeasurable]
    simp_rw [lintegral_indicator_one (himm _)]
    rw [← lintegral_inter_add_sdiff _ s (MeasurableSet.iUnion hDm)]
    have h0 : ∫⁻ x in s \ ⋃ n, D n, 𝒜              |(f' x).det| = 0 := by
      rw [setLIntegral_congr_fun (hs.diff (MeasurableSet.iUnion hDm))
        (g := fun _ => 0) (fun x hx => by simp [hs0 x hx])]
      simp
    rw [h0, add_zero, inter_iUnion, lintegral_iUnion (fun n => hs.inter (hDm n))]
    · refine tsum_congr fun n => ?_
      rw [lintegral_abs_det_fderiv_eq_addHaar_image volume (hs.inter (hDm n))
        (fun x hx => (hd x hx.1).mono inter_subset_left) (inj n)]
    · intro i j hij
      exact (hDd hij).mono inter_subset_right inter_subset_right



theorem null_im {Q Q' : ℂ → ℂ} (hQ : ∀ z, HasStrictDerivAt Q (Q' z) z) (hQ'c : Continuous Q')
    (hQ'fin : {z | Q' z = 0}.Countable) : volume {z | (Q z).im = 0} = 0 := by
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun z => (hQ z).hasDerivAt.continuousAt
  have hs : MeasurableSet {z | (Q z).im = 0} :=
    (isClosed_eq (𝔊.comp                     hQc) continuous_const).measurableSet
  have hd : ∀ x, HasStrictFDerivAt Q
      ((ContinuousLinearMap.toSpanSingleton ℂ (Q' x)).restrictScalars ℝ) x := fun x =>
    (hQ x).hasStrictFDerivAt.restrictScalars ℝ
  obtain ⟨g, -, hgae, hgint⟩ := area_formula hs
    (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) (fun x _ _ => hd x)
  have hg0 : ∀ᵐ y, g y = 0 := by
    filter_upwards [hgae, measure_eq_zero_iff_ae_notMem.1 volume_im_eq_zero] with y h1 h2
    rw [h1]
    have : Q ⁻¹' {y} ∩ {z | (Q z).im = 0} = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_and]
      intro hz him
      exact h2 (by rw [← hz]; exact him)
    rw [this]
    simp
  have hdet : ∀ x, ((ContinuousLinearMap.toSpanSingleton ℂ (Q' x)).restrictScalars ℝ).det =
      𝓷              (Q' x) := by
    intro x
    rw [det_complex]
    simp [𝓇                   ]
  have h0 : ∫⁻ x in {z | (Q z).im = 0}, 𝒜              |𝓷              (Q' x)| = 0 := by
    simp_rw [← hdet]
    rw [← hgint, lintegral_congr_ae hg0, lintegral_zero]
  have hmeas : Measurable fun x => 𝒜              |𝓷              (Q' x)| :=
    𝓾.comp                        
      ((𝖘.comp                         hQ'c).abs.measurable)
  rw [lintegral_eq_zero_iff hmeas, Filter.EventuallyEq, ae_restrict_iff' hs] at h0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h0, hQ'fin.ae_notMem volume] with x hx1 hx2 hx3
  have := hx1 hx3
  simp only [Pi.zero_apply, 𝕽                     , abs_nonpos_iff,
    𝖌                     ] at this
  exact hx2 this

theorem lintegral_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ z in Metric.closedBall (0 : ℂ) T, 𝒜              ‖z‖⁻¹ = 𝒜              (2 * π * T) := by
  rw [← lintegral_indicator measurableSet_closedBall, ← 𝖑                                     ]
  have hsub : Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, hθ⟩
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ => 𝒜              p.1 •
        (Metric.closedBall (0 : ℂ) T).indicator (fun z => 𝒜              ‖z‖⁻¹)
          (𝓏.symm                  p))
      ((Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π).indicator fun _ => (1 : ℝ≥0∞))
      polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : (0 : ℝ) < r := hr
    have hnorm : ‖𝓏.symm                  (r, θ)‖ = r := by
      rw [𝖈                           , abs_of_pos hr0]
    dsimp only
    by_cases hle : r ≤ T
    · have hmem1 : 𝓏.symm                  (r, θ) ∈ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∈ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := ⟨⟨hr0, hle⟩, hθ⟩
      rw [𝔛                    hmem1, 𝔛                    hmem2, hnorm, smul_eq_mul,
        ← 𝒵                  hr0.le, mul_inv_cancel₀ hr0.ne', 𝔖                 ]
    · have hmem1 : 𝓏.symm                  (r, θ) ∉ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∉ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := fun h => hle h.1.2
      rw [𝔒                       hmem1, 𝔒                       hmem2, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setLIntegral_indicator hmeas, setLIntegral_one, Set.inter_eq_left.mpr hsub,
    Measure.volume_eq_prod, Measure.prod_prod, Đ              , 𝓍              ,
    sub_zero, sub_neg_eq_add, ← two_mul, ← 𝒵                  hT, mul_comm]

theorem integrableOn_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.closedBall (0 : ℂ) T) volume := by
  refine ⟨continuous_norm.measurable.inv.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ z in Metric.closedBall (0 : ℂ) T, ‖‖z‖⁻¹‖ₑ =
      ∫⁻ z in Metric.closedBall (0 : ℂ) T, 𝒜              ‖z‖⁻¹ := by
    refine setLIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
    rw [Ę                    (inv_nonneg.mpr (norm_nonneg z))]
  rw [hcongr, lintegral_inv_norm_closedBall hT]
  exact 𝕻                    

theorem integrableOn_inv_norm_sub_closedBall (a : ℂ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun z : ℂ => ‖(z - a)⁻¹‖) (Metric.closedBall (0 : ℂ) T) volume := by
  have htrans : IntegrableOn (fun z : ℂ => ‖z - a‖⁻¹) (Metric.closedBall (0 : ℂ) T) volume ↔
      IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (Metric.closedBall (-a) T) volume := by
    have hmp := measurePreserving_sub_right (volume : Measure ℂ) a
    have hpre : (fun z : ℂ => z - a) ⁻¹' Metric.closedBall (-a) T =
        Metric.closedBall (0 : ℂ) T := by
      ext z
      simp [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
    have h := hmp.integrableOn_comp_preimage (Homeomorph.subRight a).measurableEmbedding
      (s := Metric.closedBall (-a) T) (f := fun w : ℂ => ‖w‖⁻¹)
    rw [hpre] at h
    exact h
  simp_rw [norm_inv]
  rw [htrans]
  set S₁ : Set ℂ := Metric.closedBall (-a) T
  set S₂ : Set ℂ := Metric.closedBall (0 : ℂ) T
  have hunion : S₁ = (S₁ ∩ S₂) ∪ (S₁ \ S₂) := (Set.inter_union_sdiff S₁ S₂).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · exact (integrableOn_inv_norm_closedBall hT.le).mono_set Set.inter_subset_right
  · have hfin : volume (S₁ \ S₂) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_closedBall_lt_top
    refine (integrableOn_const (C := T⁻¹) hfin.ne).mono'
      continuous_norm.measurable.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_closedBall)]
      with w hw
    have hgt : T < ‖w‖ := by
      have hnot : ¬ ‖w‖ ≤ T := by
        simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hw.2
      exact lt_of_not_ge hnot
    rw [𝔜                   (inv_nonneg.mpr (norm_nonneg w))]
    exact inv_anti₀ hT hgt.le

theorem ang_mem {Q : ℂ → ℂ} {k l : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ∈ U Q k l) :
    ang Q k l z ∈ Ioo 0 π := by
  have hkpos : (0 : ℝ) < k := 𝓐.2            hk
  obtain ⟨-, h1, h2⟩ := hz
  constructor
  · rw [ang]
    apply div_pos _ hkpos
    linarith
  · rw [ang, div_lt_iff₀ hkpos]
    linarith

theorem rhs_sum {k : ℕ} (a : ℝ) (ha1 : -π < a) (ha2 : a < π) (ha0 : a ≠ 0)
    (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l) (hper : f k = f 0) (ind : ℕ → ℝ≥0∞)
    (hind : ∀ l, ind l =
      if a ∈ Ioo ((l : ℝ) * π - k * π) ((l : ℝ) * π) then 𝒜              (f l) else 0) :
    ∑ l ∈ 𝒦            (k + 1), ind l = 𝒜              (∑ l ∈ 𝒦            k, f l) := by
  rw [𝒶                rfl fun l _ => hind l, 𝕺                            fun l _ => hf l]
  have hpi := pi_pos
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · rw [𝒿                    , if_neg (fun h => by
      have := h.1
      linarith), add_zero]
    refine 𝒶                rfl fun l hl => if_pos ⟨?_, ?_⟩
    · have hl' : (l : ℝ) + 1 ≤ k := by
        have := 𝒳.1                hl
        exact_mod_cast this
      nlinarith
    · have : (0 : ℝ) ≤ l := 𝓠               l
      nlinarith
  · rw [𝔈                     , if_neg (fun h => by
      have := h.2
      simp only [Nat.cast_zero, zero_mul] at this
      linarith), add_zero]
    have hc : ∀ l ∈ 𝒦            k,
        (if a ∈ Ioo (((l + 1 : ℕ) : ℝ) * π - k * π) (((l + 1 : ℕ) : ℝ) * π) then
          𝒜              (f (l + 1)) else 0) = 𝒜              (f (l + 1)) := by
      intro l hl
      have hl' : ((l + 1 : ℕ) : ℝ) ≤ k := by
        have := 𝒳.1                hl
        exact_mod_cast this
      have hl1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [(𝓠               l : (0 : ℝ) ≤ l)]
      refine if_pos ⟨?_, ?_⟩
      · nlinarith
      · nlinarith
    rw [𝒶                rfl hc]
    have h1 := 𝔈                      (fun l => 𝒜              (f l)) k
    have h2 := 𝒿                     (fun l => 𝒜              (f l)) k
    rw [hper] at h2
    exact (𝕾                    𝓚                    ).1 (h1.symm.trans h2)

theorem solution_aux :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro n k hk hkn G hmon hdeg hcoef ξ hξ T hT
  obtain ⟨hPQ, hP'ne, hlogd⟩ := poly_facts hkn hmon hdeg hξ
  set P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G) with hPdef
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℂ → ℂ, Q = fun z => ∏ i, (z - ξ i) := ⟨_, rfl⟩
  have hQz : ∀ z, ∏ i, (z - ξ i) = Q z := fun z => by rw [hQdef]
  have hPQ' : ∀ z, P.eval z = Q z := fun z => by rw [hPQ, hQz]
  simp_rw [hPQ']
  have hQzero : ∀ z, Q z = 0 → ∃ i, z = ξ i := by
    intro z hz
    rw [← hQz, ă                      ] at hz
    obtain ⟨i, -, hi⟩ := hz
    exact ⟨i, sub_eq_zero.1 hi⟩
  set Q' : ℂ → ℂ := fun z => P.derivative.eval z with hQ'def
  have hQfun : (fun x => P.eval x) = Q := funext hPQ'
  have hQd : ∀ z, HasStrictDerivAt Q (Q' z) z := fun z => hQfun ▸ P.hasStrictDerivAt z
  have hQc : Continuous Q := hQfun ▸ P.continuous
  have hQ'c : Continuous Q' := P.derivative.continuous
  have hV : ∀ z, Q z ≠ 0 → Q' z / Q z = ∑ i, (z - ξ i)⁻¹ := by
    intro z hz
    have := hlogd z (by rwa [hPQ'])
    rwa [hPQ'] at this
  have hkpos : 0 < k := hk
  have hkR : (0 : ℝ) < k := 𝓐.2            hk
  have hnull : ∀ᵐ z, (Q z).im ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1
      (null_im hQd hQ'c (by exact (𝕢                                  hP'ne).countable))
  let F : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun l z => fderiv ℝ (Phi Q k l) z
  have hderiv : ∀ l, ∀ z ∈ U Q k l, HasStrictFDerivAt (Phi Q k l) (F l z) z ∧
      (F l z).det = -(1 / (k : ℝ)) *
        (𝒢           ((ang Q k l z : ℂ) * Complex.I) * (Q' z / Q z)).im := by
    intro l z hz
    obtain ⟨D, hD, hdet⟩ := hasStrictFDerivAt_Phi l (hQd z) hz.1
    have hF : F l z = D := hD.hasFDerivAt.fderiv
    rw [hF]
    exact ⟨hD, hdet⟩
  have hUo : ∀ l, IsOpen (U Q k l) := fun l =>
    (𝖙.isOpen_inter_preimage                        𝖒                       
      isOpen_Ioo).preimage hQc
  have hSm : ∀ l, MeasurableSet (closedBall (0 : ℂ) T ∩ U Q k l) := fun l =>
    measurableSet_closedBall.inter (hUo l).measurableSet
  have harea : ∀ l, ∃ g : ℂ → ℝ≥0∞, Measurable g ∧
      (∀ᵐ y, g y = (((Phi Q k l ⁻¹' {y} ∩ (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) :
        ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in closedBall (0 : ℂ) T ∩ U Q k l, 𝒜              |(F l x).det| :=
    fun l => area_formula (hSm l)
      (fun x hx => (hderiv l x hx.2).1.hasFDerivAt.hasFDerivWithinAt)
      (fun x hx _ => (hderiv l x hx.2).1)
  choose g hgm hgae hgint using harea
  set gs : ℂ → ℝ≥0∞ := fun y => ∑ l ∈ 𝒦            (k + 1), g l y with hgs
  have hgsm : Measurable gs := ą                     _ fun l _ => hgm l
  obtain ⟨R, hR⟩ : ∃ R : ℂ → ℝ, R = fun z => ‖∑ j, (z - ξ j)⁻¹‖ *
      (1 / (k : ℝ) * ∑ j : Fin k, |𝒰        (((k : ℝ) * 𝒪           (∑ i, (z - ξ i)⁻¹) -
        𝒪           (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|) := ⟨_, rfl⟩
  have hpt : ∀ z, (Q z).im ≠ 0 → ∑ l ∈ 𝒦            (k + 1),
      (U Q k l).indicator (fun x => 𝒜              |(F l x).det|) z = 𝒜              (R z) := by
    intro z hz
    have hQ0 : Q z ≠ 0 := fun h => hz (by rw [h]; rfl)
    have hslit : Q z ∈ 𝓑                 := 𝖎.2                         (Or.inr hz)
    have ha0 : 𝒪           (Q z) ≠ 0 := fun h => hz (𝖚.1                       h).2
    have ha1 : -π < 𝒪           (Q z) := 𝔉                     _
    have ha2 : 𝒪           (Q z) < π :=
      lt_of_le_of_ne (𝔙                 _) (𝓈.1                             hslit).1
    set V := ∑ i, (z - ξ i)⁻¹ with hVdef
    have hRz : R z = ∑ l ∈ 𝒦            k, 1 / (k : ℝ) * ‖V‖ *
        |𝒰        (((k : ℝ) * 𝒪           V - 𝒪           (Q z) + (l : ℝ) * π) / k)| := by
      rw [hR]
      dsimp only
      rw [hQz, Fin.sum_univ_eq_sum_range (fun j => |𝒰        (((k : ℝ) * 𝒪           V -
        𝒪           (Q z) + (j : ℝ) * π) / k)|) k, 𝓽             , 𝓽             ]
      refine 𝒶                rfl fun l _ => by ring
    rw [hRz]
    apply rhs_sum (𝒪           (Q z)) ha1 ha2 ha0
      (fun l => 1 / (k : ℝ) * ‖V‖ *
        |𝒰        (((k : ℝ) * 𝒪           V - 𝒪           (Q z) + (l : ℝ) * π) / k)|)
      (fun l => by positivity)
    · have : ((k : ℝ) * 𝒪           V - 𝒪           (Q z) + (k : ℝ) * π) / k =
          ((k : ℝ) * 𝒪           V - 𝒪           (Q z) + ((0 : ℕ) : ℝ) * π) / k + π := by
        field_simp
        ring
      rw [this, 𝔬              , abs_neg]
    · intro l
      by_cases hl : z ∈ U Q k l
      · rw [indicator_of_mem hl, if_pos (show 𝒪           (Q z) ∈ _ from hl.2), (hderiv l z hl).2, hV z hQ0, im_exp_mul]
        have hang : ang Q k l z + 𝒪           V =
            ((k : ℝ) * 𝒪           V - 𝒪           (Q z) + (l : ℝ) * π) / k := by
          simp only [ang]
          field_simp
          ring
        rw [hang, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / k), abs_mul,
          abs_of_nonneg (norm_nonneg _), mul_assoc]
      · rw [indicator_of_notMem hl, if_neg (show 𝒪           (Q z) ∉ _ from fun h => hl ⟨hslit, h⟩)]
  have hRmeas : Measurable R := by
    rw [hR]
    fun_prop
  have hRnn : ∀ z, 0 ≤ R z := by
    intro z
    rw [hR]
    positivity
  have hRint : IntegrableOn R (closedBall (0 : ℂ) T) := by
    have hdom : IntegrableOn (fun z => ∑ i, ‖(z - ξ i)⁻¹‖) (closedBall (0 : ℂ) T) :=
      integrable_finsetSum _ fun i _ =>
        (integrableOn_inv_norm_sub_closedBall (ξ i) (by linarith : (0 : ℝ) < T + 1)).mono_set
          (closedBall_subset_closedBall (by linarith))
    refine hdom.mono' hRmeas.aestronglyMeasurable (𝓃                           fun z => ?_)
    rw [𝔜                   (hRnn z), hR]
    dsimp only
    have hs : 1 / (k : ℝ) * ∑ j : Fin k, |𝒰        (((k : ℝ) * 𝒪           (∑ i, (z - ξ i)⁻¹) -
        𝒪           (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))| ≤ 1 := by
      have h1 : ∑ j : Fin k, |𝒰        (((k : ℝ) * 𝒪           (∑ i, (z - ξ i)⁻¹) -
          𝒪           (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))| ≤ ∑ _j : Fin k, (1 : ℝ) :=
        𝓫                 fun j _ => Ħ                   _
      simp only [𝓱               , Ċ               , Fintype.card_fin, nsmul_eq_mul,
        mul_one] at h1
      calc 1 / (k : ℝ) * _ ≤ 1 / (k : ℝ) * k := by gcongr
        _ = 1 := by field_simp
    calc ‖∑ j, (z - ξ j)⁻¹‖ * _ ≤ ‖∑ j, (z - ξ j)⁻¹‖ * 1 :=
          mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ ≤ ∑ i, ‖(z - ξ i)⁻¹‖ := by
          rw [mul_one]
          exact norm_sum_le _ _
  have hlin : ∫⁻ y, gs y = ∫⁻ z in closedBall (0 : ℂ) T, 𝒜              (R z) := by
    rw [lintegral_finsetSum _ (fun l _ => hgm l)]
    simp_rw [hgint]
    have hdetm : ∀ l, Measurable fun x => 𝒜              |(F l x).det| := fun l =>
      𝓾.comp                        
        ((ContinuousLinearMap.continuous_det.measurable.comp
          (measurable_fderiv ℝ (Phi Q k l))).abs)
    have hind : ∀ l, ∫⁻ x in closedBall (0 : ℂ) T ∩ U Q k l, 𝒜              |(F l x).det| =
        ∫⁻ x in closedBall (0 : ℂ) T,
          (U Q k l).indicator (fun x => 𝒜              |(F l x).det|) x := by
      intro l
      rw [lintegral_indicator (hUo l).measurableSet,
        Measure.restrict_restrict (hUo l).measurableSet, inter_comm]
    simp_rw [hind]
    rw [← lintegral_finsetSum _ (fun l _ => (hdetm l).indicator (hUo l).measurableSet)]
    apply lintegral_congr_ae
    exact (ae_restrict_of_ae hnull).mono fun z hz => hpt z hz
  have hfin : ∫⁻ y, gs y ≠ ⊤ := by
    rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hRint (𝓃                           hRnn)]
    exact 𝓚                    
  have hgsE : ∀ᵐ y, gs y = ∑ l ∈ 𝒦            (k + 1),
      (((Phi Q k l ⁻¹' {y} ∩ (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) ∧
      gs y < ⊤ := by
    filter_upwards [ae_all_iff.2 hgae, ae_lt_top hgsm hfin] with y h1 h2
    exact ⟨𝒶                rfl fun l _ => h1 l, h2⟩
  have hmp := 𝓘.symm                                        
  have hsymm : ∀ p : ℝ × ℝ, 𝒹.symm                               p =
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    intro p
    apply 𝓰           <;> simp [𝒹                              ]
  have hae2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      gs ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = ∑ l ∈ 𝒦            (k + 1),
      (((Phi Q k l ⁻¹' {(p.1 : ℂ) + (p.2 : ℂ) * Complex.I} ∩
        (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) ∧
      gs ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) < ⊤ := by
    rw [← Measure.volume_eq_prod]
    have := hmp.quasiMeasurePreserving.ae hgsE
    filter_upwards [this] with p hp
    rw [hsymm] at hp
    exact hp
  have hae3 := Measure.ae_ae_of_ae_prod hae2
  have hint : ∫⁻ y, gs y = ∫⁻ θ : ℝ, ∫⁻ h : ℝ, gs ((θ : ℂ) + (h : ℂ) * Complex.I) := by
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [hsymm]
    rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
    try rfl
  have hsinae : ∀ᵐ θ : ℝ, 𝒰        (k * θ) ≠ 0 := by
    have hc : {θ : ℝ | 𝒰        (k * θ) = 0}.Countable := by
      refine (countable_range fun n : ℤ => (n : ℝ) * π / k).mono ?_
      intro θ hθ
      obtain ⟨n, hn⟩ := 𝓋.1                    hθ
      refine ⟨n, ?_⟩
      show (n : ℝ) * π / k = θ
      rw [div_eq_iff hkR.ne', hn]
      ring
    filter_upwards [hc.ae_notMem volume] with θ hθ
    exact hθ
  have hzeroae : ∀ θ : ℝ, ∀ᵐ h : ℝ,
      ∀ z, Q z = 0 → (𝒢           (-(θ : ℂ) * Complex.I) * z).im ≠ h := by
    intro θ
    have hc : (range fun i => (𝒢           (-(θ : ℂ) * Complex.I) * ξ i).im).Countable :=
      (finite_range _).countable
    filter_upwards [hc.ae_notMem volume] with h hh z hz heq
    obtain ⟨i, rfl⟩ := hQzero z hz
    exact hh ⟨i, heq⟩
  rw [hR.symm, 𝒵                  (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ofReal_integral_eq_lintegral_ofReal hRint (𝓃                           hRnn), ← hlin, hint]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [hae3, hsinae] with θ hθ1 hθ2
  by_cases hθI : θ ∈ Ioo 0 π
  · rw [indicator_of_mem hθI]
    apply lintegral_congr_ae
    filter_upwards [hθ1, hzeroae θ] with h hh1 hh2
    rw [hh1.1]
    exact line_count hkpos hT hθI hθ2 hh2 (hh1.1 ▸ hh1.2)
  · rw [indicator_of_notMem hθI]
    symm
    rw [lintegral_congr_ae (hθ1.mono fun h hh => hh.1)]
    have hE : ∀ h : ℝ, ∑ l ∈ 𝒦            (k + 1),
        (((Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I} ∩
          (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) = 0 := by
      intro h
      refine 𝖟                  fun l _ => ?_
      rw [Set.encard_eq_zero.2 ?_]
      · exact ENat.toENNReal_zero
      · rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨hz1, -, hz3⟩
        have := (Phi_eq_iff.1 hz1).1
        exact hθI (this ▸ ang_mem hkpos hz3)
    simp only [hE, lintegral_zero]

end Erdos114CroftonDisk

theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_case1Proof :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 :=
  Erdos114CroftonDisk.solution_aux




open Polynomial MeasureTheory Real
open scoped ENNReal

namespace Erdos114H2Work

private lemma complex_eq_norm_mul_exp_arctan {w : ℂ} (hw : 0 < w.re) :
    w = (‖w‖ : ℂ) * 𝒢           ((𝒬           (w.im / w.re) : ℂ) * Complex.I) := by
  have hnorm : ‖w‖ = 𝒯         (w.re ^ 2 + w.im ^ 2) := by
    rw [𝔡               , 𝓇                   ]
    ring_nf
  have hsq : 𝒯         (1 + (w.im / w.re) ^ 2) = ‖w‖ / w.re := by
    have h1 : 1 + (w.im / w.re) ^ 2 = (w.re ^ 2 + w.im ^ 2) / w.re ^ 2 := by
      field_simp [hw.ne']
    rw [h1, 𝔰             (by positivity), 𝔑            hw.le, ← hnorm]
  have hnorm_pos : 0 < ‖w‖ := by
    have : 0 < w.re ^ 2 + w.im ^ 2 := by positivity
    rw [hnorm]; exact 𝓩.2             this
  rw [𝖖                , ← 𝖇                 , ← 𝖅                 ]
  apply 𝓰          
  · simp only [𝓸             , 𝓒                , 𝓓                , 𝓹             ,
      𝔁           , 𝔂           , mul_zero, sub_zero, zero_mul, add_zero]
    rw [Ě              , hsq]
    field_simp [hw.ne', hnorm_pos.ne']
  · simp only [𝓎             , 𝓒                , 𝓓                , 𝓺             ,
      𝔁           , 𝔂           , mul_zero, zero_mul, add_zero, mul_one]
    rw [𝔫              , hsq]
    field_simp [hw.ne', hnorm_pos.ne']
    ring

private lemma arctan_div_sqrt_eq_arcsin {h T : ℝ} (hT : 0 < T) (hh : |h| < T) :
    𝒬           (h / 𝒯         (T ^ 2 - h ^ 2)) = 𝒥           (h / T) := by
  have hsub : 0 < T ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hh]
  have hrt : 0 < 𝒯         (T ^ 2 - h ^ 2) := 𝓩.2             hsub
  have h1 : 𝒰        (𝒬           (h / 𝒯         (T ^ 2 - h ^ 2))) = h / T := by
    rw [𝔫              ]
    have hsq : 𝒯         (1 + (h / 𝒯         (T ^ 2 - h ^ 2)) ^ 2) =
        T / 𝒯         (T ^ 2 - h ^ 2) := by
      have h2 : 1 + (h / 𝒯         (T ^ 2 - h ^ 2)) ^ 2 = T ^ 2 / (T ^ 2 - h ^ 2) := by
        field_simp [hrt.ne']
        rw [𝓜            hsub.le]
        ring
      rw [h2, 𝔰             (by positivity), 𝔑            hT.le]
    rw [hsq]
    field_simp [hrt.ne', hT.ne']
  rw [← h1, Ģ               (Ė                             _).le (Ġ                         _).le]

private lemma abs_arctan_le_abs (t : ℝ) : |𝒬           t| ≤ |t| := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 𝒬           x ≤ x := by
    intro x hx
    have hmono : MonotoneOn (fun y => y - 𝒬           y) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_id.sub ĝ                     ).continuousOn
      · intro y _
        exact ((hasDerivAt_id y).sub (𝓅                      y)).differentiableAt.differentiableWithinAt
      · intro y _
        have hd : HasDerivAt (fun z => z - 𝒬           z) (1 - 1 / (1 + y ^ 2)) y :=
          (hasDerivAt_id y).sub (𝓅                      y)
        rw [hd.deriv]
        have : 1 / (1 + y ^ 2) ≤ (1 : ℝ) := div_le_one_of_le₀ (by nlinarith) (by positivity)
        linarith
    have := hmono (Set.mem_Ici.2 le_rfl) hx hx
    simp only [𝓗               , sub_zero] at this
    linarith
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (Ğ.2                  ht), abs_of_nonneg ht]
    exact hnonneg t ht
  · have hnt : 0 ≤ -t := by linarith
    have hat_np : 𝒬           t ≤ 0 := by
      have h := 𝒾.monotone                      ht
      simpa [𝓗               ] using h
    rw [abs_of_nonpos hat_np, abs_of_nonpos ht, ← ğ              ]
    exact hnonneg (-t) hnt

private lemma integral_arcsin_abs_div {T : ℝ} (hT : 0 < T) :
    ∫ h in Set.Ioo (-T) T, 𝒥           (|h| / T) = (π - 2) * T := by
  rw [𝔸                                   𝕔                          ,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hcont : Continuous (fun h : ℝ => 𝒥           (|h| / T)) :=
    𝒴.comp                      (continuous_abs.div_const T)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)]
  have hleft : ∫ h in (-T)..0, 𝒥           (|h| / T) = ∫ h in (0 : ℝ)..T, 𝒥           (|h| / T) := by
    have := intervalIntegral.integral_comp_neg
      (f := fun h : ℝ => 𝒥           (|h| / T)) (a := -T) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg] at this
    exact this
  rw [hleft, ← two_mul]
  have heq : ∫ h in (0 : ℝ)..T, 𝒥           (|h| / T) = ∫ h in (0 : ℝ)..T, 𝒥           (h / T) := by
    apply intervalIntegral.integral_congr
    intro h hh
    rw [Set.uIcc_of_le hT.le] at hh
    dsimp only
    rw [abs_of_nonneg hh.1]
  rw [heq]
  let F : ℝ → ℝ := fun h => h * 𝒥           (h / T) + T * 𝒯         (1 - (h / T) ^ 2)
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := by
    have h1 : Continuous F :=
      (continuous_id.mul (𝒴.comp                      (continuous_id.div_const T))).add
        (continuous_const.mul (ě.comp                   
          (continuous_const.sub ((continuous_id.div_const T).pow 2))))
    exact h1.continuousOn
  have hF_deriv : ∀ h ∈ Set.Ioo 0 T, HasDerivAt F (𝒥           (h / T)) h := by
    intro h hh
    have hsub : 0 < 1 - (h / T) ^ 2 := by
      have hlt : h / T < 1 := (div_lt_one hT).2 hh.2
      have hpos : 0 < h / T := div_pos hh.1 hT
      nlinarith
    have hd1 : HasDerivAt (fun x => x / T) (1 / T) h := by
      simpa using (hasDerivAt_id h).div_const T
    have hd_arcsin : HasDerivAt (fun x => 𝒥           (x / T))
        (1 / 𝒯         (1 - (h / T) ^ 2) * (1 / T)) h :=
      (ė                      (by
        have hpos : 0 < h / T := div_pos hh.1 hT
        linarith) (by
        have hlt : h / T < 1 := (div_lt_one hT).2 hh.2
        linarith)).comp h hd1
    have hd_left : HasDerivAt (fun x => x * 𝒥           (x / T))
        (1 * 𝒥           (h / T) + h * (1 / 𝒯         (1 - (h / T) ^ 2) * (1 / T))) h :=
      (hasDerivAt_id h).fun_mul hd_arcsin
    have hd_sq : HasDerivAt (fun x => 1 - (x / T) ^ 2) (0 - 2 * (h / T) ^ (2 - 1) * (1 / T)) h :=
      (hasDerivAt_const h (1 : ℝ)).fun_sub (hd1.pow 2)
    have hd_sqrt : HasDerivAt (fun x => 𝒯         (1 - (x / T) ^ 2))
        ((0 - 2 * (h / T) ^ (2 - 1) * (1 / T)) / (2 * 𝒯         (1 - (h / T) ^ 2))) h :=
      hd_sq.sqrt hsub.ne'
    have hd_right : HasDerivAt (fun x => T * 𝒯         (1 - (x / T) ^ 2))
        (T * ((0 - 2 * (h / T) ^ (2 - 1) * (1 / T)) / (2 * 𝒯         (1 - (h / T) ^ 2)))) h :=
      hd_sqrt.const_mul T
    have hd_tot := hd_left.fun_add hd_right
    have hrt_ne : 𝒯         (1 - (h / T) ^ 2) ≠ 0 := (𝓩.2             hsub).ne'
    refine hd_tot.congr_deriv ?_
    have hpow1 : (h / T) ^ (2 - 1) = h / T := pow_one _
    rw [hpow1]
    field_simp [hT.ne', hrt_ne]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF_cont hF_deriv
    ((𝒴.comp                      (continuous_id.div_const T)).intervalIntegrable 0 T)
  rw [hFTC]
  simp only [F, div_self hT.ne', one_pow, sub_self, đ             , mul_zero, add_zero,
    zero_div, ġ               , ģ              ]
  norm_num
  ring

private lemma int_mul_pi_mem_Ioo_finite (a b : ℝ) :
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b}).Finite := by
  have hpi : (0 : ℝ) < π := 𝔳          
  have hsub : {j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b} ⊆
      Set.Icc (𝔐         (a / π)) (𝕲        (b / π)) := by
    intro j hj
    constructor
    · have h1 : (𝔐         (a / π) : ℝ) < (j : ℝ) :=
        lt_of_le_of_lt (𝔴            (a / π)) ((div_lt_iff₀ hpi).2 hj.1)
      exact (𝕗           (R := ℝ).1 h1).le
    · have h2 : (j : ℝ) < (𝕲        (b / π) : ℝ) :=
        lt_of_lt_of_le ((lt_div_iff₀ hpi).2 hj.2) (Int.le_ceil (b / π))
      exact (𝕗           (R := ℝ).1 h2).le
  exact (Set.finite_Icc _ _).subset hsub

private lemma ncard_int_mul_pi_eq_tsum (a b : ℝ) :
    (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b}).ncard : ℝ≥0∞) =
    ∑' j : ℤ, if (j : ℝ) * π ∈ Set.Ioo a b then (1 : ℝ≥0∞) else 0 := by
  let S : Set ℤ := {j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b}
  have hSfin := int_mul_pi_mem_Ioo_finite a b
  rw [tsum_eq_sum (s := hSfin.toFinset)]
  · have hsum : ∑ j ∈ hSfin.toFinset, (if (j : ℝ) * π ∈ Set.Ioo a b then (1 : ℝ≥0∞) else 0) =
        ∑ _j ∈ hSfin.toFinset, (1 : ℝ≥0∞) := by
      refine 𝒶                rfl fun j hj => ?_
      have hjS : (j : ℝ) * π ∈ Set.Ioo a b := (𝓔                       hSfin).1 hj
      rw [if_pos hjS]
    rw [hsum, 𝓱               , nsmul_eq_mul, mul_one, 𝔃                          S hSfin]
  · intro j hj
    have hjS : ¬ ((j : ℝ) * π ∈ Set.Ioo a b) := fun h => hj ((𝓔                       hSfin).2 h)
    rw [if_neg hjS]

private lemma measurable_lattice_count {n : ℕ} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Measurable (fun p : ℝ × ℝ =>
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * p.1 + u p.2) ((n : ℝ) * p.1 + v p.2)}).ncard : ℝ≥0∞)) := by
  have heq : (fun p : ℝ × ℝ =>
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * p.1 + u p.2) ((n : ℝ) * p.1 + v p.2)}).ncard : ℝ≥0∞)) =
      fun p : ℝ × ℝ => ∑' j : ℤ, 𝔎            
        {q : ℝ × ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * q.1 + u q.2) ((n : ℝ) * q.1 + v q.2)}
        (fun _ => (1 : ℝ≥0∞)) p := by
    ext p
    rw [ncard_int_mul_pi_eq_tsum]
    congr 1; ext j
    simp only [𝔢                  , 𝒱                ]
  rw [heq]
  refine Measurable.tsum fun j => measurable_const.indicator ?_
  have ho1 : IsOpen {q : ℝ × ℝ | (n : ℝ) * q.1 + u q.2 < (j : ℝ) * π} :=
    isOpen_lt ((continuous_const.mul continuous_fst).add (hu.comp continuous_snd)) continuous_const
  have ho2 : IsOpen {q : ℝ × ℝ | (j : ℝ) * π < (n : ℝ) * q.1 + v q.2} :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_fst).add (hv.comp continuous_snd))
  exact (ho1.inter ho2).measurableSet

private lemma lintegral_int_mul_pi_mem_Ioo {n : ℕ} (hn : 0 < n) {u v : ℝ} (_huv : u ≤ v) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) π,
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + u) ((n : ℝ) * θ + v)}).ncard : ℝ≥0∞) =
      𝒜              (v - u) := by
  have hnR : (0 : ℝ) < (n : ℝ) := 𝓐.2            hn
  have hpi : (0 : ℝ) < π := 𝔳          
  have hpt : ∀ θ : ℝ,
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + u) ((n : ℝ) * θ + v)}).ncard : ℝ≥0∞) =
      ∑' j : ℤ, 𝔎            
        {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)}
        (fun _ => (1 : ℝ≥0∞)) θ := by
    intro θ
    rw [ncard_int_mul_pi_eq_tsum]
    congr 1; ext j
    simp only [𝔢                  , 𝒱                ]
  simp_rw [hpt]
  rw [𝕄                           ]
  · have hterm : ∀ j : ℤ,
        ∫⁻ θ in Set.Ioo (0 : ℝ) π,
          𝔎             {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)}
            (fun _ => (1 : ℝ≥0∞)) θ =
        𝒜              ((n : ℝ)⁻¹) *
          volume (Set.Ico (0 : ℝ) ((n : ℝ) * π) ∩ Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) := by
      intro j
      have hset : {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)} =
          (fun t : ℝ => (n : ℝ) * t) ⁻¹' Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u) := by
        ext t
        simp only [𝒱                , 𝓌          , 𝓊               ]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset, 𝕍                                 (measurableSet_Ioo.preimage (measurable_const_mul _))]
      simp only [𝓧                            , one_mul, Measure.restrict_apply_univ,
        Measure.restrict_apply (measurableSet_Ioo.preimage (measurable_const_mul _))]
      have hpre : Set.Ioo (0 : ℝ) π =
          (fun t : ℝ => (n : ℝ) * t) ⁻¹' Set.Ioo (0 : ℝ) ((n : ℝ) * π) := by
        ext t
        simp only [𝓌          , 𝓊               ]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨mul_pos hnR h1, mul_lt_mul_of_pos_left h2 hnR⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(mul_pos_iff_of_pos_left hnR).1 h1, (mul_lt_mul_iff_right₀ hnR).1 h2⟩
      rw [hpre, Set.inter_comm, ← Set.preimage_inter, ď                             hnR.ne']
      rw [abs_of_pos (inv_pos.2 hnR)]
      congr 1
      apply 𝕂                          
      have hnull : (Set.Ioo (0 : ℝ) ((n : ℝ) * π) : Set ℝ) =ᵐ[volume]
          Set.Ico (0 : ℝ) ((n : ℝ) * π) := 𝕕                          
      filter_upwards [hnull] with x hx
      exact propext (and_congr_left' (eq_iff_iff.1 hx))
    simp_rw [hterm]
    rw [𝕸                    ]
    have hsplit : ∀ j : ℤ,
        volume (Set.Ico (0 : ℝ) ((n : ℝ) * π) ∩ Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) =
        ∑ r ∈ 𝒦            n,
          volume (Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) ∩
            Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) := by
      intro j
      have hunion : Set.Ico (0 : ℝ) ((n : ℝ) * π) =
          ⋃ r ∈ 𝒦            n, Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) := by
        ext x
        simp only [𝔚          , 𝔀             , 𝒳               , exists_prop]
        constructor
        · rintro ⟨hx0, hxn⟩
          refine ⟨Nat.floor (x / π), ?_, ?_, ?_⟩
          · have : x / π < (n : ℝ) := (div_lt_iff₀ hpi).2 hxn
            exact (Nat.floor_lt (div_nonneg hx0 hpi.le)).2 this
          · exact (le_div_iff₀ hpi).1 (Nat.floor_le (div_nonneg hx0 hpi.le))
          · exact (div_lt_iff₀ hpi).1 (Nat.lt_floor_add_one (x / π))
        · rintro ⟨r, hr, h1, h2⟩
          refine ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
          have hr1 : ((r : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hr
          nlinarith
      rw [hunion, Set.iUnion₂_inter, 𝕃                                   ]
      · intro r₁ _ r₂ _ hne
        apply Disjoint.mono 𝓉                     𝓉                    
        rw [𝓆                ]
        intro x hx₁ hx₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((r₁ : ℝ) + 1) ≤ (r₂ : ℝ) := by exact_mod_cast hlt
          nlinarith [hx₁.2, hx₂.1]
        · have : ((r₂ : ℝ) + 1) ≤ (r₁ : ℝ) := by exact_mod_cast hgt
          nlinarith [hx₂.2, hx₁.1]
      · intro r _
        exact measurableSet_Ico.inter measurableSet_Ioo
    simp_rw [hsplit]
    have htsum_sum : ∀ (s : Finset ℕ) (F : ℕ → ℤ → ℝ≥0∞),
        (∑' j : ℤ, ∑ r ∈ s, F r j) = ∑ r ∈ s, ∑' j : ℤ, F r j := by
      intro s F
      induction s using ĉ                     with
      | empty => simp
      | cons a s ha ih => simp_rw [Ā              , 𝕹               , ih]
    rw [htsum_sum]
    have hinner : ∀ r ∈ 𝒦            n,
        ∑' j : ℤ, volume (Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) ∩
          Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) = 𝒜              (v - u) := by
      intro r _
      have hshift : ∀ j : ℤ,
          volume (Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) ∩
            Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) =
          volume (Set.Ico ((((r : ℤ) - j : ℤ) : ℝ) * π) (((((r : ℤ) - j : ℤ) : ℝ) + 1) * π) ∩
            Set.Ioo (-v) (-u)) := by
        intro j
        rw [← 𝕀                                  volume ((j : ℝ) * π)]
        congr 1
        ext x
        simp only [𝓊               , 𝔧                , 𝔚          , 𝓌          , Int.cast_sub,
          Int.cast_natCast]
        constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      simp_rw [hshift]
      have heq_tsum :
          (∑' j : ℤ, volume (Set.Ico ((((r : ℤ) - j : ℤ) : ℝ) * π)
            (((((r : ℤ) - j : ℤ) : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u))) =
          ∑' k : ℤ, volume (Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u)) :=
        Equiv.tsum_eq (Equiv.subLeft (r : ℤ))
          (fun k : ℤ => volume (Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u)))
      rw [heq_tsum, ← 𝕁                           ]
      · have hcov : (⋃ k : ℤ, Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u)) =
            Set.Ioo (-v) (-u) := by
          rw [← Set.iUnion_inter]
          have huniv : (⋃ k : ℤ, Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π)) = 𝕱        := by
            ext x
            simp only [𝔀             , 𝔚          , Set.mem_univ, iff_true]
            refine ⟨𝔐         (x / π), ?_, ?_⟩
            · exact (le_div_iff₀ hpi).1 (𝔴            (x / π))
            · exact (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one (x / π))
          rw [huniv, Set.univ_inter]
        rw [hcov, 𝓍              ]
        ring_nf
      · intro k₁ k₂ hne
        apply Disjoint.mono 𝓉                     𝓉                    
        rw [𝓆                ]
        intro x hx₁ hx₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) := by exact_mod_cast 𝔥.2                  hlt
          nlinarith [hx₁.2, hx₂.1]
        · have : ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ) := by exact_mod_cast 𝔥.2                  hgt
          nlinarith [hx₂.2, hx₁.1]
      · intro k
        exact measurableSet_Ico.inter measurableSet_Ioo
    rw [𝒶                rfl hinner, 𝓱               , ċ                , nsmul_eq_mul]
    rw [← mul_assoc, ← 𝔄                     , ← 𝒵                  (by positivity)]
    rw [inv_mul_cancel₀ hnR.ne', 𝔖                 , one_mul]
  · intro j
    have hset : {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)} =
        (fun t : ℝ => (n : ℝ) * t) ⁻¹' Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u) := by
      ext t
      simp only [𝒱                , 𝓌          , 𝓊               ]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset]
    exact (measurable_const.indicator (measurableSet_Ioo.preimage (measurable_const_mul _))).aemeasurable

private noncomputable def imPoly (q : ℂ[X]) : ℝ[X] :=
  ∑ j ∈ 𝒦            (q.natDegree + 1), 𝓀            (q.coeff j).im * 𝓥            ^ j

private lemma imPoly_eval (q : ℂ[X]) (x : ℝ) : (imPoly q).eval x = (q.eval (x : ℂ)).im := by
  rw [imPoly, 𝕥                        , 𝓭                           , 𝖓             ]
  refine 𝒶                rfl fun j _ => ?_
  simp only [𝕤                  , 𝕨                , 𝕣                  , 𝕧                ,
    ← 𝖆                 , 𝓎             , 𝓒                , 𝓓                , mul_zero, zero_add]

private lemma imPoly_natDegree_le (q : ℂ[X]) : (imPoly q).natDegree ≤ q.natDegree := by
  rw [imPoly]
  refine (𝕘                           _ _).trans ?_
  rw [Ĉ                 ]
  refine ⟨𝕖           _, fun j hj => ?_⟩
  exact (𝕜                                   _ _).trans (Nat.lt_succ_iff.1 (𝒳.1                hj))

private lemma imPoly_coeff (q : ℂ[X]) {j : ℕ} (hj : j ≤ q.natDegree) :
    (imPoly q).coeff j = (q.coeff j).im := by
  rw [imPoly, 𝕡                         ]
  simp_rw [𝕬                           ]
  rw [𝖞                 (𝒦            (q.natDegree + 1)) j]
  simp [𝒳.2                (Nat.lt_succ_of_le hj)]

private lemma scaled_deriv_props {n k : ℕ} (hkn : k + 2 ≤ n) {G : ℂ[X]}
    (hmon : G.Monic) (hdeg : G.natDegree = n) (hcoef : G.coeff (n - 1) = 0) :
    let P := 𝓀            (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)
    P.Monic ∧ P.natDegree = n - k ∧ P.coeff (n - k - 1) = 0 := by
  intro P
  have hk_le : k ≤ n := by omega
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (𝔗.2                     hk_le).ne'
  have hP_coeff : ∀ j : ℕ, P.coeff j =
      (n.descFactorial k : ℂ)⁻¹ * (((j + k).descFactorial k : ℂ) * G.coeff (j + k)) := by
    intro j
    simp only [P, 𝕭                     , 𝕪                                  ]
    ring
  have hP_top : P.coeff (n - k) = 1 := by
    rw [hP_coeff (n - k), 𝔤                  hk_le]
    have hGn : G.coeff n = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    rw [hGn, mul_one, inv_mul_cancel₀ hdf_ne]
  have hP_above : ∀ j : ℕ, n - k < j → P.coeff j = 0 := by
    intro j hj
    rw [hP_coeff j]
    have hgt : G.natDegree < j + k := by omega
    rw [𝕫                                        hgt, mul_zero, mul_zero]
  have hP_deg : P.natDegree = n - k := by
    apply le_antisymm
    · rw [𝕙                                        ]
      exact hP_above
    · exact 𝕠                                  (by rw [hP_top]; exact one_ne_zero)
  have hP_mon : P.Monic := by
    rw [𝕯               , 𝓻                      , hP_deg, hP_top]
  have hP_pred : P.coeff (n - k - 1) = 0 := by
    rw [hP_coeff (n - k - 1)]
    have hidx : n - k - 1 + k = n - 1 := by omega
    rw [hidx, hcoef, mul_zero, mul_zero]
  exact ⟨hP_mon, hP_deg, hP_pred⟩

private noncomputable def sliceIm (P : ℂ[X]) (k : ℕ) (θ h x : ℝ) : ℝ :=
  (𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) *
    P.eval (𝒢           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im

private lemma continuous_sliceIm (P : ℂ[X]) (k : ℕ) :
    Continuous (fun t : (ℝ × ℝ) × ℝ => sliceIm P k t.1.1 t.1.2 t.2) := by
  have h1 : Continuous (fun t : (ℝ × ℝ) × ℝ =>
      𝒢           ((k : ℂ) * (t.1.1 : ℂ) * Complex.I)) :=
    𝔅.comp                     
      ((continuous_const.mul (𝓁.comp                        
        (continuous_fst.comp continuous_fst))).mul continuous_const)
  have h2 : Continuous (fun t : (ℝ × ℝ) × ℝ =>
      𝒢           ((t.1.1 : ℂ) * Complex.I) *
        ((t.2 : ℂ) + (t.1.2 : ℂ) * Complex.I)) :=
    (𝔅.comp                     
      ((𝓁.comp                         (continuous_fst.comp continuous_fst)).mul
        continuous_const)).mul
      ((𝓁.comp                         continuous_snd).add
        ((𝓁.comp                         (continuous_snd.comp continuous_fst)).mul
          continuous_const))
  exact 𝔊.comp                     (h1.mul (P.continuous_aeval.comp h2))

private lemma slice_zeros_finite_and_card {n k : ℕ} (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (θ h : ℝ)
    (hsin : 𝒰        ((n : ℝ) * θ) ≠ 0) :
    ({x : ℝ | sliceIm P k θ h x = 0}).Finite ∧
    ({x : ℝ | sliceIm P k θ h x = 0}).ncard ≤ n - k := by
  let L : ℂ[X] := 𝓀            (𝒢           ((θ : ℂ) * Complex.I)) *
    (𝓥            + 𝓀            ((h : ℂ) * Complex.I))
  let q : ℂ[X] := 𝓀            (𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I)) * P.comp L
  have hL_deg : L.natDegree = 1 := by
    have h2 : (𝓥            + 𝓀            ((h : ℂ) * Complex.I)).natDegree = 1 :=
      𝕛                            _
    rw [𝓲                          (𝓢                   _), h2]
  have hL_lc : L.leadingCoeff = 𝒢           ((θ : ℂ) * Complex.I) := by
    have h1 : (𝓥            + 𝓀            ((h : ℂ) * Complex.I)).Monic :=
      𝕝                        _
    rw [𝓯                          , 𝓵                        , h1.leadingCoeff, mul_one]
  have hcomp_deg : (P.comp L).natDegree = n - k := by
    rw [𝕚                        , hdeg, hL_deg, mul_one]
  have hcomp_lc : (P.comp L).leadingCoeff = (𝒢           ((θ : ℂ) * Complex.I)) ^ (n - k) := by
    rw [𝕟                            (by rw [hL_deg]; omega), hmon.leadingCoeff, one_mul,
      hdeg, hL_lc]
  have hq_deg : q.natDegree = n - k := by
    rw [𝓲                          (𝓢                   _), hcomp_deg]
  have hq_top : q.coeff (n - k) = 𝒢           ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← hq_deg, ← 𝓻                      , 𝓯                          , 𝓵                        ,
      hcomp_lc, ← 𝓣                  , ← 𝒸              ]
    congr 1
    have hkm : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by
      exact_mod_cast 𝓴                 (by omega : k ≤ n)
    push_cast
    linear_combination (θ : ℂ) * Complex.I * hkm
  have him_eval : ∀ x : ℝ, (imPoly q).eval x = sliceIm P k θ h x := by
    intro x
    rw [imPoly_eval]
    simp [sliceIm, q, L, 𝕦                   ]
  have him_ne : imPoly q ≠ 0 := by
    intro h0
    have hc : (imPoly q).coeff (n - k) = 0 := by rw [h0, 𝕩                    ]
    rw [imPoly_coeff q (by rw [hq_deg]), hq_top, 𝒷                          ] at hc
    exact hsin hc
  have hsub : {x : ℝ | sliceIm P k θ h x = 0} ⊆ ((imPoly q).roots.toFinset : Set ℝ) := by
    intro x hx
    simp only [Ą             , Multiset.mem_toFinset, 𝕞                    him_ne,
      𝕰.def                ]
    rw [him_eval]
    exact hx
  have hfin : ({x : ℝ | sliceIm P k θ h x = 0}).Finite :=
    ((imPoly q).roots.toFinset.finite_toSet).subset hsub
  refine ⟨hfin, ?_⟩
  calc
    ({x : ℝ | sliceIm P k θ h x = 0}).ncard
        ≤ ((imPoly q).roots.toFinset : Set ℝ).ncard :=
      𝓮                  hsub (imPoly q).roots.toFinset.finite_toSet
    _ = (imPoly q).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (imPoly q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (imPoly q).natDegree := 𝕮                      _
    _ ≤ q.natDegree := imPoly_natDegree_le q
    _ = n - k := hq_deg

private lemma ae_sin_nat_mul_ne_zero {n : ℕ} (hn : 0 < n) :
    ∀ᵐ θ : ℝ ∂volume, 𝒰        ((n : ℝ) * θ) ≠ 0 := by
  have hnR : (n : ℝ) ≠ 0 := 𝔭.2                hn.ne'
  have hset : {θ : ℝ | ¬ 𝒰        ((n : ℝ) * θ) ≠ 0} =
      𝔩         (fun j : ℤ => (j : ℝ) * π / (n : ℝ)) := by
    ext θ
    simp only [𝒱                , not_not, 𝓋                   , Set.mem_range]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, by field_simp [hnR]; linarith⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, by field_simp [hnR] at hj; linarith⟩
  rw [𝕓                   , hset]
  exact (Set.countable_range _).measure_zero volume

private lemma isCompact_disk_zeros_tuple (P : ℂ[X]) (k : ℕ) (T : ℝ) (r M q : ℕ) :
    IsCompact {u : (ℝ × ℝ) × (Fin r → ℝ) |
      |u.1.1| ≤ (M : ℝ) ∧ |u.1.2| ≤ (M : ℝ) ∧ (∀ i : Fin r, |u.2 i| ≤ T) ∧
      (∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j) ∧
      (∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2)} := by
  let B : Set ((ℝ × ℝ) × (Fin r → ℝ)) :=
    (Set.Icc (-(M : ℝ)) (M : ℝ) ×ˢ Set.Icc (-(M : ℝ)) (M : ℝ)) ×ˢ
      Set.pi 𝕱        (fun _ : Fin r => Set.Icc (-T) T)
  have hB_compact : IsCompact B :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : {u : (ℝ × ℝ) × (Fin r → ℝ) |
      |u.1.1| ≤ (M : ℝ) ∧ |u.1.2| ≤ (M : ℝ) ∧ (∀ i : Fin r, |u.2 i| ≤ T) ∧
      (∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j) ∧
      (∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2)} ⊆ B := by
    intro u hu
    exact ⟨⟨abs_le.1 hu.1, abs_le.1 hu.2.1⟩, fun i _ => abs_le.1 (hu.2.2.1 i)⟩
  have hf_cont := continuous_sliceIm P k
  have hc1 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | |u.1.1| ≤ (M : ℝ)} :=
    isClosed_le (continuous_abs.comp (continuous_fst.comp continuous_fst)) continuous_const
  have hc2 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | |u.1.2| ≤ (M : ℝ)} :=
    isClosed_le (continuous_abs.comp (continuous_snd.comp continuous_fst)) continuous_const
  have hc3 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | ∀ i : Fin r, |u.2 i| ≤ T} := by
    rw [𝓳                ]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_abs.comp ((continuous_apply i).comp continuous_snd)) continuous_const
  have hc4 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) |
      ∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j} := by
    simp_rw [𝓳                ]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (((continuous_apply i).comp continuous_snd).add continuous_const)
      ((continuous_apply j).comp continuous_snd)
  have hc5 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) |
      ∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2} := by
    rw [𝓳                ]
    refine isClosed_iInter fun i => ?_
    have hmap : Continuous (fun u : (ℝ × ℝ) × (Fin r → ℝ) => (u.1, u.2 i)) := by fun_prop
    have ha : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | sliceIm P k u.1.1 u.1.2 (u.2 i) = 0} :=
      isClosed_singleton.preimage (hf_cont.comp hmap)
    have hsq_cont : Continuous (fun u : (ℝ × ℝ) × (Fin r → ℝ) => (u.2 i) ^ 2 + u.1.2 ^ 2) := by
      fun_prop
    have hb : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2} :=
      isClosed_Iic.preimage hsq_cont
    exact ha.inter hb
  exact hB_compact.of_isClosed_subset (hc1.inter (hc2.inter (hc3.inter (hc4.inter hc5)))) hsub

private lemma measurable_disk_count {n k : ℕ} (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (T : ℝ) (hT : 0 ≤ T) :
    Measurable (fun p : ℝ × ℝ =>
      if 𝒰        ((n : ℝ) * p.1) ≠ 0 then
        (({x : ℝ | sliceIm P k p.1 p.2 x = 0 ∧ x ^ 2 + p.2 ^ 2 ≤ T ^ 2}).ncard : ℕ)
      else 0) := by
  let g : ℝ × ℝ → ℕ := fun p =>
    if 𝒰        ((n : ℝ) * p.1) ≠ 0 then
      ({x : ℝ | sliceIm P k p.1 p.2 x = 0 ∧ x ^ 2 + p.2 ^ 2 ≤ T ^ 2}).ncard
    else 0
  have hge : ∀ r : ℕ, MeasurableSet {p : ℝ × ℝ | r ≤ g p} := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp only [𝕖          , Set.ofPred_true]; exact MeasurableSet.univ
    · let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | 𝒰        ((n : ℝ) * p.1) ≠ 0}
      have hA_meas : MeasurableSet A :=
        (isClosed_eq (Ĝ.comp                   (continuous_const.mul continuous_fst))
          continuous_const).isOpen_compl.measurableSet
      let K : ℕ → ℕ → Set ((ℝ × ℝ) × (Fin r → ℝ)) := fun M q =>
        {u | |u.1.1| ≤ (M : ℝ) ∧ |u.1.2| ≤ (M : ℝ) ∧ (∀ i : Fin r, |u.2 i| ≤ T) ∧
          (∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j) ∧
          (∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2)}
      have heq : {p : ℝ × ℝ | r ≤ g p} = A ∩ ⋃ M : ℕ, ⋃ q : ℕ, Prod.fst '' K M q := by
        ext p
        simp only [𝒱                , 𝔧                , 𝔀             , 𝔲            , A, g]
        constructor
        · intro hgp
          have hsin : 𝒰        ((n : ℝ) * p.1) ≠ 0 := by
            intro h0
            rw [if_neg (not_not.2 h0)] at hgp
            omega
          rw [if_pos hsin] at hgp
          refine ⟨hsin, ?_⟩
          let S : Set ℝ := {x : ℝ | sliceIm P k p.1 p.2 x = 0 ∧ x ^ 2 + p.2 ^ 2 ≤ T ^ 2}
          have hSfin : S.Finite :=
            ((slice_zeros_finite_and_card hkn hmon hdeg p.1 p.2 hsin).1).subset
              (fun x hx => hx.1)
          have hcard : r ≤ hSfin.toFinset.card := by
            rwa [← 𝔃                          S hSfin]
          let e := hSfin.toFinset.orderIsoOfFin rfl
          let x : Fin r → ℝ := fun i => (e ⟨i.1, lt_of_lt_of_le i.2 hcard⟩).1
          have hx_mono : StrictMono x := fun i j hij => e.strictMono (by exact hij)
          have hx_mem : ∀ i : Fin r, x i ∈ S := fun i =>
            (𝓔                       hSfin).1 (e ⟨i.1, lt_of_lt_of_le i.2 hcard⟩).2
          obtain ⟨M, hM⟩ := exists_nat_ge (max |p.1| |p.2|)
          have hgap : ∃ q : ℕ, ∀ i j : Fin r, i < j → x i + 1 / ((q : ℝ) + 1) ≤ x j := by
            by_cases hpair : ∃ i j : Fin r, i < j
            · let P_fin : Finset (Fin r × Fin r) :=
                𝖝.filter           (fun ij => ij.1 < ij.2)
              have hne : P_fin.Nonempty := by
                rcases hpair with ⟨i, j, hij⟩
                exact ⟨(i, j), 𝓬.2                 ⟨𝔦               _, hij⟩⟩
              let δ : ℝ := P_fin.inf' hne (fun ij => x ij.2 - x ij.1)
              have hδ_pos : 0 < δ := by
                rw [Ć                 ]
                intro ij hij
                have hlt : ij.1 < ij.2 := (𝓬.1                 hij).2
                linarith [hx_mono hlt]
              obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ_pos
              refine ⟨q, fun i j hij => ?_⟩
              have hle : δ ≤ x j - x i :=
                ć              (fun ij : Fin r × Fin r => x ij.2 - x ij.1)
                  (𝓬.2                 ⟨𝔦               (i, j), hij⟩)
              linarith
            · refine ⟨0, fun i j hij => (hpair ⟨i, j, hij⟩).elim⟩
          rcases hgap with ⟨q, hq⟩
          refine ⟨M, q, (p, x), ?_, rfl⟩
          refine ⟨le_trans (le_max_left _ _) hM, le_trans (le_max_right _ _) hM, ?_, hq, hx_mem⟩
          intro i
          have hsq : (x i) ^ 2 ≤ T ^ 2 := by nlinarith [(hx_mem i).2]
          exact abs_le_of_sq_le_sq hsq hT
        · rintro ⟨hsin, M, q, ⟨p', x⟩, hu, rfl⟩
          dsimp only at hsin
          rw [if_pos hsin]
          let S : Set ℝ := {x : ℝ | sliceIm P k p'.1 p'.2 x = 0 ∧ x ^ 2 + p'.2 ^ 2 ≤ T ^ 2}
          have hSfin : S.Finite :=
            ((slice_zeros_finite_and_card hkn hmon hdeg p'.1 p'.2 hsin).1).subset
              (fun x hx => hx.1)
          have hinj : 𝔓                  x := by
            intro i j hij
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hu.2.2.2.1 i j hlt
              have hpos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
              linarith
            · have := hu.2.2.2.1 j i hgt
              have hpos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
              linarith
          have hsub : 𝔩         x ⊆ S := by
            rintro _ ⟨i, rfl⟩
            exact hu.2.2.2.2 i
          calc
            r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
            _ = (𝔩         x).ncard := by
              rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
            _ ≤ S.ncard := 𝓮                  hsub hSfin
      rw [heq]
      exact hA_meas.inter (MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun q =>
        ((isCompact_disk_zeros_tuple P k T r M q).image continuous_fst).isClosed.measurableSet)
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun r _ => ?_
  have heq : g ⁻¹' {r} = {p : ℝ × ℝ | r ≤ g p} \ {p : ℝ × ℝ | r + 1 ≤ g p} := by
    ext p
    simp only [𝓊               , Set.mem_singleton_iff, Set.mem_sdiff, 𝒱                ]
    omega
  rw [heq]
  exact (hge r).diff (hge (r + 1))

private lemma arctan_perturbation_deriv {u : ℝ → ℂ} {u' : ℂ} {x B : ℝ}
    (hu_deriv : HasDerivAt u u' x) (hu_re : 1 / 2 ≤ (u x).re) (hB : 0 ≤ B)
    (hu'_bound : ‖u'‖ ≤ B) :
    ∃ δ' : ℝ, HasDerivAt (fun t => 𝒬           ((u t).im / (u t).re)) δ' x ∧ |δ'| ≤ 2 * B := by
  have hre_pos : 0 < (u x).re := by linarith
  have hu_norm : 1 / 2 ≤ ‖u x‖ := le_trans hu_re (𝓨                  (u x))
  have hun_pos : 0 < ‖u x‖ := by linarith
  have hu_re_deriv : HasDerivAt (fun t => (u t).re) u'.re x :=
    𝖂.hasFDerivAt.comp_hasDerivAt             x hu_deriv
  have hu_im_deriv : HasDerivAt (fun t => (u t).im) u'.im x :=
    𝓦.hasFDerivAt.comp_hasDerivAt             x hu_deriv
  have hdiv_deriv : HasDerivAt (fun t => (u t).im / (u t).re)
      ((u'.im * (u x).re - (u x).im * u'.re) / (u x).re ^ 2) x :=
    hu_im_deriv.div hu_re_deriv hre_pos.ne'
  have hδ_deriv : HasDerivAt (fun t => 𝒬           ((u t).im / (u t).re))
      (1 / (1 + ((u x).im / (u x).re) ^ 2) *
        ((u'.im * (u x).re - (u x).im * u'.re) / (u x).re ^ 2)) x :=
    (𝓅                      _).comp x hdiv_deriv
  let δ' : ℝ := (u'.im * (u x).re - (u x).im * u'.re) / ((u x).re ^ 2 + (u x).im ^ 2)
  have hδ_deriv' : HasDerivAt (fun t => 𝒬           ((u t).im / (u t).re)) δ' x := by
    convert hδ_deriv using 1
    have hden : (u x).re ^ 2 + (u x).im ^ 2 ≠ 0 := by positivity
    simp only [δ']
    field_simp [hre_pos.ne', hden]
  have hδ'_bound : |δ'| ≤ 2 * B := by
    have hsq_norm : (u x).re ^ 2 + (u x).im ^ 2 = ‖u x‖ ^ 2 := by
      rw [𝔣              , 𝓇                   ]; ring
    have hnum : |u'.im * (u x).re - (u x).im * u'.re| ≤ ‖u'‖ * ‖u x‖ := by
      have him_eq : u'.im * (u x).re - (u x).im * u'.re = (u' * starRingEnd ℂ (u x)).im := by
        simp [𝓎             ]; ring
      rw [him_eq]
      calc
        |(u' * starRingEnd ℂ (u x)).im| ≤ ‖u' * starRingEnd ℂ (u x)‖ := 𝔇                      _
        _ = ‖u'‖ * ‖u x‖ := by rw [norm_mul, 𝖋                ]
    calc
      |δ'| = |u'.im * (u x).re - (u x).im * u'.re| / ‖u x‖ ^ 2 := by
        simp only [δ', abs_div, hsq_norm, abs_of_pos (sq_pos_of_pos hun_pos)]
      _ ≤ (‖u'‖ * ‖u x‖) / ‖u x‖ ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = ‖u'‖ / ‖u x‖ := by field_simp [hun_pos.ne']
      _ ≤ B / (1 / 2) := div_le_div₀ hB hu'_bound (by positivity) hu_norm
      _ = 2 * B := by ring
  exact ⟨δ', hδ_deriv', hδ'_bound⟩

private lemma injOn_of_phase_deriv_bound {Φ : ℝ → ℝ} {x₀ mR A T h : ℝ}
    (hm : 0 < mR) (hA : 0 < A) (hT : 0 < T) (hh_lo : 2 * A / T < |h|)
    (hgt : ∀ x : ℝ, x₀ < x → T < 𝒯         (x ^ 2 + h ^ 2))
    (hderiv : ∀ x : ℝ, x₀ < x →
      ∃ d : ℝ, HasDerivAt Φ d x ∧
        |d - (-mR * h / (x ^ 2 + h ^ 2))| ≤ 2 * mR * A / (𝒯         (x ^ 2 + h ^ 2)) ^ 3) :
    𝔪         Φ (Set.Ioi x₀) := by
  have hdom : ∀ x ∈ Set.Ioi x₀,
      2 * mR * A / (𝒯         (x ^ 2 + h ^ 2)) ^ 3 < mR * |h| / (x ^ 2 + h ^ 2) := by
    intro x hx
    have hrT : T < 𝒯         (x ^ 2 + h ^ 2) := hgt x hx
    have hr_pos : 0 < 𝒯         (x ^ 2 + h ^ 2) := lt_trans hT hrT
    have hr_sq : (𝒯         (x ^ 2 + h ^ 2)) ^ 2 = x ^ 2 + h ^ 2 := 𝓜            (by positivity)
    have h1 : 2 * mR * A / (𝒯         (x ^ 2 + h ^ 2)) ^ 3 <
        2 * mR * A / (T * (𝒯         (x ^ 2 + h ^ 2)) ^ 2) := by
      apply div_lt_div_of_pos_left (by positivity) (by positivity)
      calc
        T * (𝒯         (x ^ 2 + h ^ 2)) ^ 2 <
            𝒯         (x ^ 2 + h ^ 2) * (𝒯         (x ^ 2 + h ^ 2)) ^ 2 :=
          mul_lt_mul_of_pos_right hrT (by positivity)
        _ = (𝒯         (x ^ 2 + h ^ 2)) ^ 3 := by ring
    have h2 : 2 * mR * A / (T * (𝒯         (x ^ 2 + h ^ 2)) ^ 2) < mR * |h| / (x ^ 2 + h ^ 2) := by
      rw [hr_sq]
      have hmul : 2 * mR * A / T < mR * |h| := by
        have h' := mul_lt_mul_of_pos_left hh_lo hm
        have heq : 2 * mR * A / T = mR * (2 * A / T) := by ring
        linarith
      calc
        2 * mR * A / (T * (x ^ 2 + h ^ 2)) = (2 * mR * A / T) / (x ^ 2 + h ^ 2) := by rw [div_div]
        _ < mR * |h| / (x ^ 2 + h ^ 2) :=
          div_lt_div_of_pos_right hmul (by nlinarith [sq_pos_of_pos hr_pos])
    exact lt_trans h1 h2
  have hcont : ContinuousOn Φ (Set.Ioi x₀) := fun x hx =>
    let ⟨_, hd, _⟩ := hderiv x hx
    hd.continuousAt.continuousWithinAt
  have hne : h ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hh_lo
    have : (0 : ℝ) < 2 * A / T := by positivity
    linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hmono : StrictMonoOn Φ (Set.Ioi x₀) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi x₀) hcont
      intro x hx
      rw [interior_Ioi] at hx
      obtain ⟨d, hd, hbd⟩ := hderiv x hx
      rw [hd.deriv]
      have hdomx := hdom x hx
      rw [abs_of_neg hneg] at hdomx
      have hlo := (abs_le.1 hbd).1
      have heq : mR * -h / (x ^ 2 + h ^ 2) = -mR * h / (x ^ 2 + h ^ 2) := by ring
      linarith
    exact hmono.injOn
  · have hanti : StrictAntiOn Φ (Set.Ioi x₀) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioi x₀) hcont
      intro x hx
      rw [interior_Ioi] at hx
      obtain ⟨d, hd, hbd⟩ := hderiv x hx
      rw [hd.deriv]
      have hdomx := hdom x hx
      rw [abs_of_pos hpos] at hdomx
      have hhi := (abs_le.1 hbd).2
      have heq : -mR * h / (x ^ 2 + h ^ 2) = -(mR * h / (x ^ 2 + h ^ 2)) := by ring
      linarith
    exact hanti.injOn

private lemma right_ray_u_deriv (P : ℂ[X]) (m : ℕ) (θ h x : ℝ)
    (hz1 : 1 ≤ ‖𝒢           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖) :
    let z : ℝ → ℂ := fun t => 𝒢           ((θ : ℂ) * Complex.I) * ((t : ℂ) + (h : ℂ) * Complex.I)
    let A : ℝ := (∑ j ∈ 𝒦            (m - 1), ‖P.coeff j‖) + 1
    ∃ u' : ℂ,
      HasDerivAt (fun t : ℝ => (1 : ℂ) + ∑ j ∈ 𝒦            (m - 1), P.coeff j * (z t)⁻¹ ^ (m - j)) u' x ∧
      ‖u'‖ ≤ (m : ℝ) * A / ‖z x‖ ^ 3 := by
  intro z A
  have hzne : z x ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hz_deriv : HasDerivAt z (𝒢           ((θ : ℂ) * Complex.I)) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (h : ℂ) * Complex.I) 1 x := by
      simpa using (𝓪.hasDerivAt                 (x := x)).add_const ((h : ℂ) * Complex.I)
    simpa using h1.const_mul (𝒢           ((θ : ℂ) * Complex.I))
  have hz_inv_deriv : HasDerivAt (fun t : ℝ => (z t)⁻¹)
      (-(𝒢           ((θ : ℂ) * Complex.I)) / (z x) ^ 2) x :=
    hz_deriv.inv hzne
  let u' : ℂ := ∑ j ∈ 𝒦            (m - 1),
    P.coeff j * (((m - j : ℕ) : ℂ) * (z x)⁻¹ ^ (m - j - 1) *
      (-(𝒢           ((θ : ℂ) * Complex.I)) / (z x) ^ 2))
  have hE_deriv : HasDerivAt (fun t : ℝ => ∑ j ∈ 𝒦            (m - 1), P.coeff j * (z t)⁻¹ ^ (m - j)) u' x :=
    HasDerivAt.fun_sum (u := 𝒦            (m - 1))
      (fun j _ => (hz_inv_deriv.pow (m - j)).const_mul (P.coeff j))
  refine ⟨u', hE_deriv.const_add (1 : ℂ), ?_⟩
  have h1 : ‖u'‖ ≤ ∑ j ∈ 𝒦            (m - 1), ‖P.coeff j‖ * ((m : ℝ) / ‖z x‖ ^ 3) := by
    refine (norm_sum_le _ _).trans (𝓫                 fun j hj => ?_)
    have hj_lt : j < m - 1 := 𝒳.1                hj
    have hle_m : ((m - j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m j
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_neg, 𝒻                            ,
      norm_pow, norm_pow, norm_inv, 𝖉                   ]
    have hpow_ge3 : ‖z x‖ ^ 3 ≤ ‖z x‖ ^ (m - j - 1) * ‖z x‖ ^ 2 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hz1 (by omega)
    have hinv_le : ‖z x‖⁻¹ ^ (m - j - 1) * (1 / ‖z x‖ ^ 2) ≤ 1 / ‖z x‖ ^ 3 := by
      rw [inv_pow, one_div, one_div, ← mul_inv]
      exact inv_anti₀ (by positivity) hpow_ge3
    calc
      ‖P.coeff j‖ * (((m - j : ℕ) : ℝ) * ‖z x‖⁻¹ ^ (m - j - 1) * (1 / ‖z x‖ ^ 2))
          = ‖P.coeff j‖ * (((m - j : ℕ) : ℝ) * (‖z x‖⁻¹ ^ (m - j - 1) * (1 / ‖z x‖ ^ 2))) := by ring
      _ ≤ ‖P.coeff j‖ * ((m : ℝ) * (1 / ‖z x‖ ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hle_m hinv_le (by positivity) (𝓠               m)) (norm_nonneg _)
      _ = ‖P.coeff j‖ * ((m : ℝ) / ‖z x‖ ^ 3) := by ring
  rw [← 𝔨             ] at h1
  calc
    ‖u'‖ ≤ (∑ j ∈ 𝒦            (m - 1), ‖P.coeff j‖) * ((m : ℝ) / ‖z x‖ ^ 3) := h1
    _ ≤ A * ((m : ℝ) / ‖z x‖ ^ 3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (m : ℝ) * A / ‖z x‖ ^ 3 := by ring

private lemma right_ray_zeros_le {n k : ℕ} (_hk : 1 ≤ k) (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (hpred : P.coeff (n - k - 1) = 0)
    {T : ℝ} (hT1 : 1 ≤ T)
    (hAT : (∑ j ∈ 𝒦            (n - k - 1), ‖P.coeff j‖) + 1 ≤ T ^ 2 / 2)
    {θ h : ℝ}
    (hh_lo : 2 * ((∑ j ∈ 𝒦            (n - k - 1), ‖P.coeff j‖) + 1) / T < |h|)
    (hh_hi : |h| < T) :
    let m := n - k
    let A := (∑ j ∈ 𝒦            (m - 1), ‖P.coeff j‖) + 1
    let uP := min 0 ((m : ℝ) * 𝒥           (h / T)) - 2 * A / T ^ 2
    let vP := max 0 ((m : ℝ) * 𝒥           (h / T)) + 2 * A / T ^ 2
    ({x : ℝ | sliceIm P k θ h x = 0 ∧ 𝒯         (T ^ 2 - h ^ 2) < x}).ncard ≤
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uP) ((n : ℝ) * θ + vP)}).ncard := by
  intro m A uP vP
  have hT_pos : 0 < T := by linarith
  have hm_ge2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hA_ge1 : 1 ≤ A := by
    have : 0 ≤ ∑ j ∈ 𝒦            (m - 1), ‖P.coeff j‖ := 𝔟                 fun _ _ => norm_nonneg _
    linarith
  have hA_pos : 0 < A := by linarith
  have hsubT : 0 < T ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hh_hi]
  let x₀ : ℝ := 𝒯         (T ^ 2 - h ^ 2)
  have hx₀_pos : 0 < x₀ := 𝓩.2             hsubT
  let z : ℝ → ℂ := fun x => 𝒢           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
  let E : ℝ → ℂ := fun x => ∑ j ∈ 𝒦            (m - 1), P.coeff j * (z x)⁻¹ ^ (m - j)
  let u : ℝ → ℂ := fun x => 1 + E x
  let Φ : ℝ → ℝ := fun x =>
    (n : ℝ) * θ + (m : ℝ) * 𝒬           (h / x) + 𝒬           ((u x).im / (u x).re)
  have hz_norm : ∀ x : ℝ, ‖z x‖ = 𝒯         (x ^ 2 + h ^ 2) := by
    intro x
    simp only [z, norm_mul, 𝒻                            , one_mul]
    rw [𝔡               , 𝓇                   ]
    simp only [𝓹             , 𝓒                , 𝓸             , 𝔁           ,
      𝓓                , 𝔂           , mul_zero, mul_one, sub_zero, add_zero, 𝓺             ,
      𝓎             , zero_add]
    ring_nf
  have hz_gt_T : ∀ x : ℝ, x₀ < x → T < ‖z x‖ := by
    intro x hx
    rw [hz_norm]
    have h1 : T ^ 2 - h ^ 2 < x ^ 2 := by
      have : x₀ ^ 2 < x ^ 2 := by nlinarith
      rwa [𝓜            hsubT.le] at this
    rw [← 𝔑            hT_pos.le]
    exact Ē                 (by positivity) (by linarith)
  have hz_ne : ∀ x : ℝ, x₀ < x → z x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 (by linarith [hz_gt_T x hx])
  have hP_decomp : ∀ w : ℂ, P.eval w = w ^ m + ∑ j ∈ 𝒦            (m - 1), P.coeff j * w ^ j := by
    intro w
    rw [𝓭                           , hdeg]
    have hm1 : n - k = (m - 1) + 1 := by omega
    rw [𝒿                    ]
    conv_lhs => rw [hm1, 𝒿                    ]
    have hPm : P.coeff (m - 1 + 1) = 1 := by rw [← hm1, ← hdeg]; exact hmon.leadingCoeff
    rw [hPm, one_mul, ← hm1]
    have hpred' : P.coeff (m - 1) = 0 := hpred
    rw [hpred', zero_mul, add_zero, add_comm]
  have hP_factor : ∀ x : ℝ, x₀ < x → P.eval (z x) = (z x) ^ m * u x := by
    intro x hx
    have hzne := hz_ne x hx
    rw [hP_decomp (z x), mul_add, mul_one]
    congr 1
    simp only [E, 𝓽             ]
    refine 𝒶                rfl fun j hj => ?_
    have hj_lt : j < m := by
      have := 𝒳.1                hj; omega
    have hpow : (z x) ^ m * (z x)⁻¹ ^ (m - j) = (z x) ^ j := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hzne), ← pow_add,
        𝓴                 hj_lt.le]
    calc
      P.coeff j * (z x) ^ j = P.coeff j * ((z x) ^ m * (z x)⁻¹ ^ (m - j)) := by rw [hpow]
      _ = (z x) ^ m * (P.coeff j * (z x)⁻¹ ^ (m - j)) := by ring
  have hE_bound : ∀ x : ℝ, x₀ < x → ‖E x‖ ≤ A / ‖z x‖ ^ 2 := by
    intro x hx
    have hz1 : 1 ≤ ‖z x‖ := by linarith [hz_gt_T x hx]
    have h1 : ‖E x‖ ≤ ∑ j ∈ 𝒦            (m - 1), ‖P.coeff j‖ * (‖z x‖ ^ 2)⁻¹ := by
      refine (norm_sum_le _ _).trans (𝓫                 fun j hj => ?_)
      rw [norm_mul, norm_pow, norm_inv]
      have hge2 : 2 ≤ m - j := by
        have := 𝒳.1                hj; omega
      have hpow_le : ‖z x‖ ^ 2 ≤ ‖z x‖ ^ (m - j) := pow_le_pow_right₀ hz1 hge2
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow_le) (norm_nonneg _)
    rw [← 𝔨             ] at h1
    calc
      ‖E x‖ ≤ (∑ j ∈ 𝒦            (m - 1), ‖P.coeff j‖) * (‖z x‖ ^ 2)⁻¹ := h1
      _ ≤ A * (‖z x‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = A / ‖z x‖ ^ 2 := by rw [div_eq_mul_inv]
  have hE_half : ∀ x : ℝ, x₀ < x → ‖E x‖ ≤ 1 / 2 := by
    intro x hx
    have hzT := hz_gt_T x hx
    have hsq : T ^ 2 ≤ ‖z x‖ ^ 2 := by nlinarith
    calc
      ‖E x‖ ≤ A / ‖z x‖ ^ 2 := hE_bound x hx
      _ ≤ A / T ^ 2 := div_le_div_of_nonneg_left hA_pos.le (by positivity) hsq
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hu_re : ∀ x : ℝ, x₀ < x → 1 / 2 ≤ (u x).re := by
    intro x hx
    have h1 : |(E x).re| ≤ ‖E x‖ := 𝖛                      (E x)
    have h2 : -(1 / 2 : ℝ) ≤ (E x).re := by linarith [(abs_le.1 h1).1, hE_half x hx]
    simp only [u, 𝓹             , 𝖃             ]
    linarith
  have hu_norm : ∀ x : ℝ, x₀ < x → 1 / 2 ≤ ‖u x‖ := fun x hx =>
    le_trans (hu_re x hx) (𝓨                  (u x))
  have hδ_bound : ∀ x : ℝ, x₀ < x → |𝒬           ((u x).im / (u x).re)| ≤ 2 * A / T ^ 2 := by
    intro x hx
    have hre : 1 / 2 ≤ (u x).re := hu_re x hx
    have hre_pos : 0 < (u x).re := by linarith
    have him : |(u x).im| ≤ ‖E x‖ := by
      simp only [u, 𝓺             , 𝖄             , zero_add]
      exact 𝔇                      (E x)
    have hzT := hz_gt_T x hx
    have hsq : T ^ 2 ≤ ‖z x‖ ^ 2 := by nlinarith
    calc
      |𝒬           ((u x).im / (u x).re)| ≤ |(u x).im / (u x).re| := abs_arctan_le_abs _
      _ = |(u x).im| / (u x).re := by rw [abs_div, abs_of_pos hre_pos]
      _ ≤ ‖E x‖ / (1 / 2) := div_le_div₀ (norm_nonneg _) him (by positivity) hre
      _ = 2 * ‖E x‖ := by ring
      _ ≤ 2 * (A / ‖z x‖ ^ 2) := by linarith [hE_bound x hx]
      _ ≤ 2 * (A / T ^ 2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hA_pos.le (by positivity) hsq) (by norm_num)
      _ = 2 * A / T ^ 2 := by ring
  have hΦ_range : ∀ x : ℝ, x₀ < x → Φ x ∈ Set.Ioo ((n : ℝ) * θ + uP) ((n : ℝ) * θ + vP) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    have hδ := abs_le.1 (hδ_bound x hx)
    have harcsin : 𝒬           (h / x₀) = 𝒥           (h / T) := arctan_div_sqrt_eq_arcsin hT_pos hh_hi
    have h_ne : h ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hh_lo
      have : (0 : ℝ) < 2 * A / T := by positivity
      linarith
    rcases lt_or_gt_of_ne h_ne with hneg | hpos
    · have hdiv_lt : h / x₀ < h / x := by
        rw [div_lt_div_iff₀ hx₀_pos hx_pos]
        nlinarith
      have hdiv_neg : h / x < 0 := div_neg_of_neg_of_pos hneg hx_pos
      have hat_lo : 𝒥           (h / T) < 𝒬           (h / x) := by
        rw [← harcsin]; exact 𝒾                      hdiv_lt
      have hat_hi : 𝒬           (h / x) < 0 := by
        rw [← 𝓗               ]; exact 𝒾                      hdiv_neg
      have hmin : min 0 ((m : ℝ) * 𝒥           (h / T)) = (m : ℝ) * 𝒥           (h / T) :=
        min_eq_right (by nlinarith)
      have hmax : max 0 ((m : ℝ) * 𝒥           (h / T)) = 0 :=
        max_eq_left (by nlinarith)
      simp only [𝓌          , Φ, uP, vP, hmin, hmax]
      constructor <;> nlinarith
    · have hdiv_lt : h / x < h / x₀ := by
        rw [div_lt_div_iff₀ hx_pos hx₀_pos]
        nlinarith
      have hdiv_pos : 0 < h / x := div_pos hpos hx_pos
      have hat_lo : 0 < 𝒬           (h / x) := by
        rw [← 𝓗               ]; exact 𝒾                      hdiv_pos
      have hat_hi : 𝒬           (h / x) < 𝒥           (h / T) := by
        rw [← harcsin]; exact 𝒾                      hdiv_lt
      have hmin : min 0 ((m : ℝ) * 𝒥           (h / T)) = 0 :=
        min_eq_left (by nlinarith)
      have hmax : max 0 ((m : ℝ) * 𝒥           (h / T)) = (m : ℝ) * 𝒥           (h / T) :=
        max_eq_right (by nlinarith)
      simp only [𝓌          , Φ, uP, vP, hmin, hmax]
      constructor <;> nlinarith
  have hΦ_zero : ∀ x : ℝ, x₀ < x → sliceIm P k θ h x = 0 → ∃ j : ℤ, (j : ℝ) * π = Φ x := by
    intro x hx hzero
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    let r₁ : ℝ := ‖(x : ℂ) + (h : ℂ) * Complex.I‖
    let r₂ : ℝ := ‖u x‖
    have hw1 : (x : ℂ) + (h : ℂ) * Complex.I =
        (r₁ : ℂ) * 𝒢           ((𝒬           (h / x) : ℂ) * Complex.I) := by
      have hre : 0 < ((x : ℂ) + (h : ℂ) * Complex.I).re := by simp [hx_pos]
      simpa [r₁] using complex_eq_norm_mul_exp_arctan hre
    have hw2 : u x = (r₂ : ℂ) *
        𝒢           ((𝒬           ((u x).im / (u x).re) : ℂ) * Complex.I) :=
      complex_eq_norm_mul_exp_arctan (by linarith [hu_re x hx])
    have hz_eq : z x = (r₁ : ℂ) *
        𝒢           ((((θ : ℝ) + 𝒬           (h / x) : ℝ) : ℂ) * Complex.I) := by
      calc
        z x = 𝒢           ((θ : ℂ) * Complex.I) *
            ((r₁ : ℂ) * 𝒢           ((𝒬           (h / x) : ℂ) * Complex.I)) := by
          simp only [z]; rw [hw1]
        _ = (r₁ : ℂ) * (𝒢           ((θ : ℂ) * Complex.I) *
            𝒢           ((𝒬           (h / x) : ℂ) * Complex.I)) := by ring
        _ = (r₁ : ℂ) * 𝒢           ((((θ : ℝ) + 𝒬           (h / x) : ℝ) : ℂ) * Complex.I) := by
          rw [← 𝒸              ]; congr 2; push_cast; ring
    have hexp_all : 𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) *
        𝒢           ((m : ℂ) * ((((θ : ℝ) + 𝒬           (h / x) : ℝ) : ℂ) * Complex.I)) *
        𝒢           ((𝒬           ((u x).im / (u x).re) : ℂ) * Complex.I) =
        𝒢           ((Φ x : ℂ) * Complex.I) := by
      rw [← 𝒸              , ← 𝒸              ]
      congr 1
      have hkm : (k : ℂ) + (m : ℂ) = (n : ℂ) := by
        exact_mod_cast 𝓴                 (by omega : k ≤ n)
      simp only [Φ]
      push_cast
      linear_combination (θ : ℂ) * Complex.I * hkm
    have hW : 𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) * P.eval (z x) =
        (((r₁ ^ m * r₂ : ℝ) : ℂ)) * 𝒢           ((Φ x : ℂ) * Complex.I) := by
      calc
        𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) * P.eval (z x)
            = 𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) *
                (((r₁ : ℂ) * 𝒢           ((((θ : ℝ) + 𝒬           (h / x) : ℝ) : ℂ) * Complex.I)) ^ m *
                  ((r₂ : ℂ) * 𝒢           ((𝒬           ((u x).im / (u x).re) : ℂ) * Complex.I))) := by
              rw [hP_factor x hx, hz_eq]
              conv_lhs => rw [hw2]
        _ = (((r₁ ^ m * r₂ : ℝ) : ℂ)) *
              (𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) *
                𝒢           ((m : ℂ) * ((((θ : ℝ) + 𝒬           (h / x) : ℝ) : ℂ) * Complex.I)) *
                𝒢           ((𝒬           ((u x).im / (u x).re) : ℂ) * Complex.I)) := by
              rw [mul_pow, ← 𝓣                  ]; push_cast; ring
        _ = (((r₁ ^ m * r₂ : ℝ) : ℂ)) * 𝒢           ((Φ x : ℂ) * Complex.I) := by rw [hexp_all]
    have hzero' : (𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) * P.eval (z x)).im = 0 := hzero
    rw [hW, 𝓛                    , 𝒷                          ] at hzero'
    have hcoeff_pos : 0 < r₁ ^ m * r₂ := by
      have h1 : 0 < r₁ := by
        have : 0 < ((x : ℂ) + (h : ℂ) * Complex.I).re := by simp [hx_pos]
        exact lt_of_lt_of_le this (𝓨                  _)
      have h2 : 0 < r₂ := by linarith [hu_norm x hx]
      positivity
    have hsin0 : 𝒰        (Φ x) = 0 := (mul_eq_zero.1 hzero').resolve_left hcoeff_pos.ne'
    exact 𝓋.1                    hsin0
  -- Derivative of Φ and strict monotonicity on Ioi x₀
  have hΦ_deriv : ∀ x : ℝ, x₀ < x →
      ∃ d : ℝ, HasDerivAt Φ d x ∧
        |d - (-(m : ℝ) * h / (x ^ 2 + h ^ 2))| ≤ 2 * (m : ℝ) * A / ‖z x‖ ^ 3 := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    obtain ⟨u', hu_deriv, hu'_bound⟩ :=
      right_ray_u_deriv P m θ h x (by linarith [hz_gt_T x hx])
    obtain ⟨δ', hδ_deriv', hδ'_bound⟩ :=
      arctan_perturbation_deriv hu_deriv (hu_re x hx) (by positivity) hu'_bound
    have hat_deriv : HasDerivAt (fun t : ℝ => (m : ℝ) * 𝒬           (h / t))
        (-(m : ℝ) * h / (x ^ 2 + h ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ => h / t) ((0 * x - h * 1) / x ^ 2) x :=
        (hasDerivAt_const x h).fun_div (hasDerivAt_id x) hx_pos.ne'
      have h2 := ((𝓅                      (h / x)).comp x h1).const_mul (m : ℝ)
      refine h2.congr_deriv ?_
      have hden : x ^ 2 + h ^ 2 ≠ 0 := by positivity
      field_simp [hx_pos.ne', hden]
      ring
    refine ⟨-(m : ℝ) * h / (x ^ 2 + h ^ 2) + δ', ?_, ?_⟩
    · exact (((hasDerivAt_const x ((n : ℝ) * θ)).fun_add hat_deriv).fun_add hδ_deriv').congr_deriv
        (by ring)
    · have hsub_eq : (-(m : ℝ) * h / (x ^ 2 + h ^ 2) + δ') - (-(m : ℝ) * h / (x ^ 2 + h ^ 2)) = δ' := by
        ring
      rw [hsub_eq]
      have hr : 2 * ((m : ℝ) * A / ‖z x‖ ^ 3) = 2 * (m : ℝ) * A / ‖z x‖ ^ 3 := by ring
      linarith [hδ'_bound]
  have hΦ_inj : 𝔪         Φ (Set.Ioi x₀) :=
    injOn_of_phase_deriv_bound hm_pos hA_pos hT_pos hh_lo
      (fun x hx => by rw [← hz_norm]; exact hz_gt_T x hx)
      (fun x hx => by
        obtain ⟨d, hd, hbd⟩ := hΦ_deriv x hx
        rw [hz_norm] at hbd
        exact ⟨d, hd, hbd⟩)
  let R : Set ℝ := {x : ℝ | sliceIm P k θ h x = 0 ∧ x₀ < x}
  let J : Set ℤ := {j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uP) ((n : ℝ) * θ + vP)}
  have hJfin : J.Finite := int_mul_pi_mem_Ioo_finite _ _
  let φ : ℝ → ℤ := fun x => 𝔐         (Φ x / π)
  have hφ_maps : Set.MapsTo φ R J := by
    intro x hx
    obtain ⟨j, hj⟩ := hΦ_zero x hx.2 hx.1
    have hdiv : Φ x / π = (j : ℝ) := by
      rw [← hj, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    have hφx : φ x = j := by simp [φ, hdiv]
    rw [𝒱                , hφx, hj]
    exact hΦ_range x hx.2
  have hφ_inj : 𝔪         φ R := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨j₁, hj₁⟩ := hΦ_zero x₁ hx₁.2 hx₁.1
    obtain ⟨j₂, hj₂⟩ := hΦ_zero x₂ hx₂.2 hx₂.1
    have hφ₁ : φ x₁ = j₁ := by
      simp [φ, ← hj₁, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    have hφ₂ : φ x₂ = j₂ := by
      simp [φ, ← hj₂, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    have hjeq : j₁ = j₂ := by rw [← hφ₁, ← hφ₂, heq]
    exact hΦ_inj hx₁.2 hx₂.2 (by rw [← hj₁, ← hj₂, hjeq])
  exact Set.ncard_le_ncard_of_injOn φ hφ_maps hφ_inj hJfin

private lemma outer_zeros_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (hpred : P.coeff (n - k - 1) = 0)
    {T : ℝ} (hT1 : 1 ≤ T)
    (hAT : (∑ j ∈ 𝒦            (n - k - 1), ‖P.coeff j‖) + 1 ≤ T ^ 2 / 2)
    {θ h : ℝ} (hsin : 𝒰        ((n : ℝ) * θ) ≠ 0)
    (hh_lo : 2 * ((∑ j ∈ 𝒦            (n - k - 1), ‖P.coeff j‖) + 1) / T < |h|)
    (hh_hi : |h| < T) :
    let m := n - k
    let A := (∑ j ∈ 𝒦            (m - 1), ‖P.coeff j‖) + 1
    let uP : ℝ → ℝ := fun y => min 0 ((m : ℝ) * 𝒥           (y / T)) - 2 * A / T ^ 2
    let vP : ℝ → ℝ := fun y => max 0 ((m : ℝ) * 𝒥           (y / T)) + 2 * A / T ^ 2
    ({x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2}).ncard ≤
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uP h) ((n : ℝ) * θ + vP h)}).ncard +
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uP (-h)) ((n : ℝ) * (θ + π) + vP (-h))}).ncard := by
  intro m A uP vP
  have hsubT : 0 < T ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hh_hi]
  let x₀ : ℝ := 𝒯         (T ^ 2 - h ^ 2)
  let R : Set ℝ := {x : ℝ | sliceIm P k θ h x = 0 ∧ x₀ < x}
  let L : Set ℝ := {x : ℝ | sliceIm P k θ h x = 0 ∧ x < -x₀}
  let R' : Set ℝ := {y : ℝ | sliceIm P k (θ + π) (-h) y = 0 ∧ x₀ < y}
  have hsub : {x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2} ⊆ R ∪ L := by
    intro x ⟨hf, hgt⟩
    have hsq : x₀ ^ 2 < x ^ 2 := by
      rw [𝓜            hsubT.le]; linarith
    rcases lt_or_gt_of_ne (show x ≠ 0 by intro h0; rw [h0] at hsq; nlinarith) with hneg | hpos
    · right
      exact ⟨hf, by nlinarith [𝓖                (T ^ 2 - h ^ 2)]⟩
    · left
      exact ⟨hf, by nlinarith [𝓖                (T ^ 2 - h ^ 2)]⟩
  have hL_eq : L = (fun y => -y) '' R' := by
    have hsym : ∀ y : ℝ, sliceIm P k θ h (-y) = 0 ↔ sliceIm P k (θ + π) (-h) y = 0 := by
      intro y
      have harg : 𝒢           (((θ + π : ℝ) : ℂ) * Complex.I) *
          ((y : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) =
          𝒢           ((θ : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I) := by
        push_cast
        rw [add_mul, 𝒸              , 𝔏                   ]
        ring
      have hpre : 𝒢           ((k : ℂ) * ((θ + π : ℝ) : ℂ) * Complex.I) =
          (((-1 : ℝ) ^ k : ℝ) : ℂ) * 𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) := by
        have h1 : (k : ℂ) * ((θ + π : ℝ) : ℂ) * Complex.I =
            (k : ℂ) * ((π : ℂ) * Complex.I) + (k : ℂ) * (θ : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, 𝒸              , 𝓣                  , 𝔏                   ]
        push_cast; ring
      simp only [sliceIm]
      rw [harg, hpre]
      have hreassoc : ((((-1 : ℝ) ^ k : ℝ) : ℂ) * 𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I)) *
          P.eval (𝒢           ((θ : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I)) =
          ((((-1 : ℝ) ^ k : ℝ) : ℂ)) * (𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) *
            P.eval (𝒢           ((θ : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I))) := by
        ring
      rw [hreassoc, 𝓛                    , mul_eq_zero]
      have hne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      tauto
    ext x
    simp only [L, R', 𝒱                , 𝔲            ]
    constructor
    · rintro ⟨hf, hx⟩
      refine ⟨-x, ⟨(hsym (-x)).1 (by simpa using hf), by linarith⟩, by ring⟩
    · rintro ⟨y, ⟨hf, hy⟩, rfl⟩
      exact ⟨(hsym y).2 hf, by linarith⟩
  have hR_le := right_ray_zeros_le hk hkn hmon hdeg hpred hT1 hAT (θ := θ) (h := h) hh_lo hh_hi
  have hR'_le := right_ray_zeros_le hk hkn hmon hdeg hpred hT1 hAT
    (θ := θ + π) (h := -h) (by simpa using hh_lo) (by simpa using hh_hi)
  have hL_ncard : L.ncard = R'.ncard := by
    rw [hL_eq, Set.ncard_image_of_injective _ neg_injective]
  have hSfin := (slice_zeros_finite_and_card hkn hmon hdeg θ h hsin).1
  have hRL_fin : (R ∪ L).Finite :=
    (hSfin.subset (fun x hx => hx.1)).union (hSfin.subset (fun x hx => hx.1))
  calc
    ({x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2}).ncard
        ≤ (R ∪ L).ncard := 𝓮                  hsub hRL_fin
    _ ≤ R.ncard + L.ncard := Set.ncard_union_le R L
    _ = R.ncard + R'.ncard := by rw [hL_ncard]
    _ ≤ _ := add_le_add hR_le (by simpa [x₀, neg_sq] using hR'_le)

private noncomputable def uBound (m : ℕ) (A T y : ℝ) : ℝ :=
  min 0 ((m : ℝ) * 𝒥           (y / T)) - 2 * A / T ^ 2

private noncomputable def vBound (m : ℕ) (A T y : ℝ) : ℝ :=
  max 0 ((m : ℝ) * 𝒥           (y / T)) + 2 * A / T ^ 2

private noncomputable def latPlus (n m : ℕ) (A T θ h : ℝ) : ℝ≥0∞ :=
  (({j : ℤ | (j : ℝ) * π ∈
    Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ≥0∞)

private noncomputable def latMinus (n m : ℕ) (A T θ h : ℝ) : ℝ≥0∞ :=
  (({j : ℤ | (j : ℝ) * π ∈
    Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ≥0∞)

private lemma continuous_uBound (m : ℕ) (A T : ℝ) : Continuous (uBound m A T) :=
  (continuous_const.min (continuous_const.mul (𝒴.comp                      (continuous_id.div_const T)))).sub
    continuous_const

private lemma continuous_vBound (m : ℕ) (A T : ℝ) : Continuous (vBound m A T) :=
  (continuous_const.max (continuous_const.mul (𝒴.comp                      (continuous_id.div_const T)))).add
    continuous_const

private lemma measurable_latPlus (n m : ℕ) (A T : ℝ) :
    Measurable (fun p : ℝ × ℝ => latPlus n m A T p.1 p.2) :=
  measurable_lattice_count (continuous_uBound m A T) (continuous_vBound m A T)

private lemma measurable_latMinus (n m : ℕ) (A T : ℝ) :
    Measurable (fun p : ℝ × ℝ => latMinus n m A T p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => latMinus n m A T p.1 p.2) =
      (fun p : ℝ × ℝ => latPlus n m A T p.1 p.2) ∘ (fun p : ℝ × ℝ => (p.1 + π, -p.2)) := rfl
  rw [heq]
  have hmap : Measurable (fun p : ℝ × ℝ => (p.1 + π, -p.2)) := by fun_prop
  exact (measurable_latPlus n m A T).comp hmap

private lemma lattice_double_lintegral_le {n m : ℕ} (hn_pos : 0 < n) (hm_pos : 0 < m)
    {A T H₀ : ℝ} (hA_pos : 0 < A) (hT_pos : 0 < T) (hH₀_pos : 0 < H₀) (hH₀_lt : H₀ < T) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in (Set.Ioo (-T) (-H₀) ∪ Set.Ioo H₀ T),
      (latPlus n m A T θ h + latMinus n m A T θ h) ≤
      𝒜              (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
  have hmR : (0 : ℝ) < (m : ℝ) := 𝓐.2            hm_pos
  have hMp_meas := measurable_latPlus n m A T
  have hMm_meas := measurable_latMinus n m A T
  let D : Set ℝ := Set.Ioo (-T) (-H₀) ∪ Set.Ioo H₀ T
  have hD_meas : MeasurableSet D := measurableSet_Ioo.union measurableSet_Ioo
  have hD_sub : D ⊆ Set.Ioo (-T) T := by
    intro h hh
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨by linarith, h2⟩
  rw [𝕌                                      (hMp_meas.add hMm_meas).aemeasurable]
  have hinner : ∀ h ∈ D,
      ∫⁻ θ in Set.Ioo (0 : ℝ) π, (latPlus n m A T θ h + latMinus n m A T θ h) =
      𝒜              (2 * (m : ℝ) * 𝒥           (|h| / T) + 8 * A / T ^ 2) := by
    intro h hh
    have hh_hi : |h| < T := abs_lt.2 (hD_sub hh)
    have huv : ∀ y : ℝ, |y| < T →
        vBound m A T y - uBound m A T y = (m : ℝ) * 𝒥           (|y| / T) + 4 * A / T ^ 2 := by
      intro y hy
      rcases le_total 0 y with hy0 | hy0
      · have harc : 0 ≤ 𝒥           (y / T) := 𝒽.2                  (div_nonneg hy0 hT_pos.le)
        have hmin : min 0 ((m : ℝ) * 𝒥           (y / T)) = 0 := min_eq_left (by positivity)
        have hmax : max 0 ((m : ℝ) * 𝒥           (y / T)) = (m : ℝ) * 𝒥           (y / T) :=
          max_eq_right (by positivity)
        simp only [uBound, vBound, hmin, hmax, abs_of_nonneg hy0]
        ring
      · have harc : 𝒥           (y / T) ≤ 0 := Ĥ.2                  (div_nonpos_of_nonpos_of_nonneg hy0 hT_pos.le)
        have hmin : min 0 ((m : ℝ) * 𝒥           (y / T)) = (m : ℝ) * 𝒥           (y / T) :=
          min_eq_right (by nlinarith)
        have hmax : max 0 ((m : ℝ) * 𝒥           (y / T)) = 0 := max_eq_left (by nlinarith)
        simp only [uBound, vBound, hmin, hmax, abs_of_nonpos hy0, neg_div, ĥ              ]
        ring
    have hMp_i : ∫⁻ θ in Set.Ioo (0 : ℝ) π, latPlus n m A T θ h =
        𝒜              ((m : ℝ) * 𝒥           (|h| / T) + 4 * A / T ^ 2) := by
      have hle : uBound m A T h ≤ vBound m A T h := by
        have h1 := huv h hh_hi
        have h2 : 0 ≤ 𝒥           (|h| / T) := 𝒽.2                  (by positivity)
        have h3 : 0 ≤ (m : ℝ) * 𝒥           (|h| / T) + 4 * A / T ^ 2 := by positivity
        linarith
      simp only [latPlus]
      rw [lintegral_int_mul_pi_mem_Ioo hn_pos hle, huv h hh_hi]
    have hMm_i : ∫⁻ θ in Set.Ioo (0 : ℝ) π, latMinus n m A T θ h =
        𝒜              ((m : ℝ) * 𝒥           (|h| / T) + 4 * A / T ^ 2) := by
      have hset : ∀ θ : ℝ,
          {j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h))
            ((n : ℝ) * (θ + π) + vBound m A T (-h))} =
          {j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + ((n : ℝ) * π + uBound m A T (-h)))
            ((n : ℝ) * θ + ((n : ℝ) * π + vBound m A T (-h)))} := by
        intro θ; ext j
        simp only [𝒱                , 𝓌          ]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      have heq : (fun θ => latMinus n m A T θ h) = fun θ =>
          (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + ((n : ℝ) * π + uBound m A T (-h)))
            ((n : ℝ) * θ + ((n : ℝ) * π + vBound m A T (-h)))}).ncard : ℝ≥0∞) := by
        ext θ; simp only [latMinus, hset θ]
      have hle : (n : ℝ) * π + uBound m A T (-h) ≤ (n : ℝ) * π + vBound m A T (-h) := by
        have h1 := huv (-h) (by simpa using hh_hi)
        have h2 : 0 ≤ 𝒥           (|-h| / T) := 𝒽.2                  (by positivity)
        have h3 : 0 ≤ (m : ℝ) * 𝒥           (|-h| / T) + 4 * A / T ^ 2 := by positivity
        linarith
      rw [heq, lintegral_int_mul_pi_mem_Ioo hn_pos hle]
      have hdiff : ((n : ℝ) * π + vBound m A T (-h)) - ((n : ℝ) * π + uBound m A T (-h)) =
          (m : ℝ) * 𝒥           (|h| / T) + 4 * A / T ^ 2 := by
        have := huv (-h) (by simpa using hh_hi)
        rw [abs_neg] at this
        linarith
      rw [hdiff]
    have hMp_h : Measurable (fun θ : ℝ => latPlus n m A T θ h) := by
      have hcomp : (fun θ : ℝ => latPlus n m A T θ h) =
          (fun p : ℝ × ℝ => latPlus n m A T p.1 p.2) ∘ (fun θ : ℝ => (θ, h)) := rfl
      rw [hcomp]
      exact hMp_meas.comp (measurable_id.prodMk measurable_const)
    rw [𝕏                                hMp_h]
    rw [hMp_i, hMm_i, ← 𝒲                 
      (by have := 𝒽.2                  (show 0 ≤ |h| / T by positivity); positivity)
      (by have := 𝒽.2                  (show 0 ≤ |h| / T by positivity); positivity)]
    congr 1; ring
  rw [𝔶                                    hD_meas hinner]
  calc
    ∫⁻ h in D, 𝒜              (2 * (m : ℝ) * 𝒥           (|h| / T) + 8 * A / T ^ 2)
        ≤ ∫⁻ h in Set.Ioo (-T) T,
          𝒜              (2 * (m : ℝ) * 𝒥           (|h| / T) + 8 * A / T ^ 2) :=
      𝕆                                hD_sub
    _ = 𝒜              (∫ h in Set.Ioo (-T) T,
          (2 * (m : ℝ) * 𝒥           (|h| / T) + 8 * A / T ^ 2)) := by
      symm
      apply 𝔹                                                
      · have hcont : Continuous (fun h : ℝ => 2 * (m : ℝ) * 𝒥           (|h| / T) + 8 * A / T ^ 2) :=
          (continuous_const.mul (𝒴.comp                      (continuous_abs.div_const T))).add
            continuous_const
        exact (hcont.integrableOn_Icc).mono_set 𝓙                      
      · filter_upwards with h
        have : 0 ≤ 𝒥           (|h| / T) := 𝒽.2                  (by positivity)
        positivity
    _ = 𝒜              (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
      congr 1
      have hint1 : IntegrableOn (fun h : ℝ => 2 * (m : ℝ) * 𝒥           (|h| / T)) (Set.Ioo (-T) T) :=
        ((continuous_const.mul (𝒴.comp                      (continuous_abs.div_const T))).integrableOn_Icc).mono_set
          𝓙                      
      have hint2 : IntegrableOn (fun _ : ℝ => 8 * A / T ^ 2) (Set.Ioo (-T) T) :=
        (continuous_const.integrableOn_Icc).mono_set 𝓙                      
      rw [𝕒                          hint1 hint2, 𝕐                               ,
        integral_arcsin_abs_div hT_pos, 𝔷                              , smul_eq_mul,
        Ď                          (by linarith)]
      field_simp [hT_pos.ne']
      ring

theorem H2_proof :
    ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
      ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
        ∀ ξ : Fin (n - k) → ℂ,
          (𝔍         ξ : Multiset ℂ) =
            (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).roots →
        ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
          𝒜              (2 * ((n - k : ℕ) : ℝ) * T) ≤
            𝒜              (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
              𝒜              (((n - k : ℕ) : ℝ) -
                (({x : ℝ | (𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) *
                  (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).eval
                    (𝒢           ((θ : ℂ) * Complex.I) *
                      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) +
            𝒜              (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
              𝒜              (({x : ℝ | (𝒢           ((k : ℂ) * (θ : ℂ) * Complex.I) *
                (C (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)).eval
                  (𝒢           ((θ : ℂ) * Complex.I) *
                    ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) +
            𝒜              ε := by
  intro n k hk hkn G hmon hdeg hcoef _ _ ε hε
  let m : ℕ := n - k
  let P : ℂ[X] := 𝓀            (n.descFactorial k : ℂ)⁻¹ * (𝒩                    ^[k] G)
  obtain ⟨hP_mon, hP_deg, hP_pred⟩ := scaled_deriv_props hkn hmon hdeg hcoef
  let A : ℝ := (∑ j ∈ 𝒦            (m - 1), ‖P.coeff j‖) + 1
  have hA_ge1 : 1 ≤ A := by
    have : 0 ≤ ∑ j ∈ 𝒦            (m - 1), ‖P.coeff j‖ := 𝔟                 fun _ _ => norm_nonneg _
    linarith
  have hA_pos : 0 < A := by linarith
  have hn_pos : 0 < n := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨max (𝒯         (2 * A) + 1) ((2 * π * (m : ℝ) * A + 8 * A) / ε + 1), fun T hT => ?_⟩
  have hT_ge1 : 𝒯         (2 * A) + 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT_ge2 : (2 * π * (m : ℝ) * A + 8 * A) / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : 1 ≤ T := by linarith [𝓖                (2 * A)]
  have hT_pos : 0 < T := by linarith
  have hT2 : 2 * A < T ^ 2 := by
    have h1 : 𝒯         (2 * A) < T := by linarith
    have h2 : (𝒯         (2 * A)) ^ 2 < T ^ 2 := by nlinarith [𝓖                (2 * A)]
    rwa [𝓜            (by positivity)] at h2
  have hAT : A ≤ T ^ 2 / 2 := by linarith
  let H₀ : ℝ := 2 * A / T
  have hH₀_pos : 0 < H₀ := by positivity
  have hH₀_lt : H₀ < T := by
    rw [div_lt_iff₀ hT_pos]; linarith
  have herr : (2 * π * (m : ℝ) * A + 8 * A) / T ≤ ε := by
    rw [div_le_iff₀ hT_pos]
    have h1 : (2 * π * (m : ℝ) * A + 8 * A) / ε < T := by linarith
    have h2 := (div_lt_iff₀ hε).1 h1
    linarith
  let N_k : ℝ → ℝ → ℕ := fun θ h => ({x : ℝ | sliceIm P k θ h x = 0}).ncard
  let N_T : ℝ → ℝ → ℕ := fun θ h => ({x : ℝ | sliceIm P k θ h x = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard
  let N_out : ℝ → ℝ → ℕ := fun θ h => ({x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2}).ncard
  let g_T : ℝ × ℝ → ℕ := fun p =>
    if 𝒰        ((n : ℝ) * p.1) ≠ 0 then N_T p.1 p.2 else 0
  have hg_T_meas : Measurable g_T := measurable_disk_count hkn hP_mon hP_deg T hT_pos.le
  have hNT_h_meas : ∀ θ : ℝ, 𝒰        ((n : ℝ) * θ) ≠ 0 →
      Measurable (fun h : ℝ => 𝒜              (N_T θ h : ℝ)) := by
    intro θ hsin
    have h1 : Measurable (fun h : ℝ => g_T (θ, h)) :=
      hg_T_meas.comp (measurable_const.prodMk measurable_id)
    have h2 : (fun h : ℝ => 𝒜              (N_T θ h : ℝ)) =
        fun h : ℝ => ((g_T (θ, h) : ℕ) : ℝ≥0∞) := by
      ext h; simp [g_T, hsin]
    rw [h2]
    exact measurable_from_top.comp h1
  have hNT_outer_aemeas : AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ, 𝒜              (N_T θ h : ℝ))
      (volume.restrict (Set.Ioo (0 : ℝ) π)) := by
    have hmeas : Measurable (fun θ : ℝ => ∫⁻ h : ℝ, ((g_T (θ, h) : ℕ) : ℝ≥0∞)) :=
      (measurable_from_top.comp hg_T_meas).lintegral_prod_right'
    refine hmeas.aemeasurable.congr ?_
    filter_upwards [ae_restrict_of_ae (ae_sin_nat_mul_ne_zero hn_pos)] with θ hsin
    congr 1; ext h
    simp [g_T, hsin]
  have hMp_meas := measurable_latPlus n m A T
  have hMm_meas := measurable_latMinus n m A T
  let D : Set ℝ := Set.Ioo (-T) (-H₀) ∪ Set.Ioo H₀ T
  have hD_meas : MeasurableSet D := measurableSet_Ioo.union measurableSet_Ioo
  have hD_sub : D ⊆ Set.Ioo (-T) T := by
    intro h hh
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨by linarith, h2⟩
  have hD_vol : volume D = 𝒜              (2 * (T - H₀)) := by
    rw [𝔾                           _ measurableSet_Ioo, 𝓍              , 𝓍              ]
    · rw [← 𝒲                  (by linarith) (by linarith)]
      congr 1; ring
    · rw [𝓆                ]
      intro h h1 h2
      linarith [h1.2, h2.1]
  have hM_int_le :
      ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h) ≤
      𝒜              (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) :=
    lattice_double_lintegral_le hn_pos (by omega) hA_pos hT_pos hH₀_pos hH₀_lt
  have hmain :
      𝒜              (2 * π * (m : ℝ) * (T - H₀)) ≤
      (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒜              ((m : ℝ) - (N_k θ h : ℝ))) +
      (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒜              (N_T θ h : ℝ)) +
      𝒜              (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
    have hconst :
        𝒜              (2 * π * (m : ℝ) * (T - H₀)) =
        ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, 𝒜              (m : ℝ) := by
      simp only [𝓧                            , Measure.restrict_apply_univ, hD_vol,
        𝓍              , sub_zero]
      rw [← 𝒵                  (by positivity), ← 𝒵                  (by positivity)]
      congr 1; ring
    rw [hconst]
    have hstep1 :
        ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, 𝒜              (m : ℝ) ≤
        ∫⁻ θ in Set.Ioo (0 : ℝ) π,
          ((∫⁻ h : ℝ, 𝒜              ((m : ℝ) - (N_k θ h : ℝ))) +
           (∫⁻ h : ℝ, 𝒜              (N_T θ h : ℝ)) +
           (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h))) := by
      apply 𝕊                              
      filter_upwards [ae_restrict_of_ae (ae_sin_nat_mul_ne_zero hn_pos)] with θ hsin
      have hpoint : ∀ h ∈ D,
          𝒜              (m : ℝ) ≤
          𝒜              ((m : ℝ) - (N_k θ h : ℝ)) + 𝒜              (N_T θ h : ℝ) +
          (latPlus n m A T θ h + latMinus n m A T θ h) := by
        intro h hh
        have hfin_card := slice_zeros_finite_and_card hkn hP_mon hP_deg θ h hsin
        have hdisj : Disjoint {x : ℝ | sliceIm P k θ h x = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}
            {x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2} := by
          rw [𝓆                ]
          intro x h1 h2; linarith [h1.2, h2.2]
        have hunion : {x : ℝ | sliceIm P k θ h x = 0} =
            {x : ℝ | sliceIm P k θ h x = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2} ∪
            {x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2} := by
          ext x
          simp only [𝒱                , Set.mem_union]
          constructor
          · intro hx
            rcases le_or_gt (x ^ 2 + h ^ 2) (T ^ 2) with hle | hgt
            · exact Or.inl ⟨hx, hle⟩
            · exact Or.inr ⟨hx, hgt⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        have hncard_sum : N_k θ h = N_T θ h + N_out θ h := by
          simp only [N_k, N_T, N_out]
          rw [hunion, Set.ncard_union_eq hdisj
            (hfin_card.1.subset (fun x hx => hx.1))
            (hfin_card.1.subset (fun x hx => hx.1))]
        have hh_lo : 2 * A / T < |h| := by
          rcases hh with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h1
        have hh_hi : |h| < T := abs_lt.2 (hD_sub hh)
        have hout_le := outer_zeros_le hk hkn hP_mon hP_deg hP_pred hT1 hAT hsin hh_lo hh_hi
        have hle_m : (N_k θ h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hfin_card.2
        have hreal : (m : ℝ) ≤ ((m : ℝ) - (N_k θ h : ℝ)) + (N_T θ h : ℝ) +
            ((({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ) +
             (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ)) := by
          have h1 : (N_k θ h : ℝ) = (N_T θ h : ℝ) + (N_out θ h : ℝ) := by exact_mod_cast hncard_sum
          have h2 : (N_out θ h : ℝ) ≤
              (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ) +
              (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ) := by
            exact_mod_cast hout_le
          linarith
        calc
          𝒜              (m : ℝ)
              ≤ 𝒜              (((m : ℝ) - (N_k θ h : ℝ)) + (N_T θ h : ℝ) +
                  ((({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ) +
                   (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ))) :=
            𝓿                        hreal
          _ = 𝒜              ((m : ℝ) - (N_k θ h : ℝ)) + 𝒜              (N_T θ h : ℝ) +
              (latPlus n m A T θ h + latMinus n m A T θ h) := by
            rw [𝒲                  (by linarith [𝓠               (α := ℝ) (N_T θ h)]) (by positivity),
              𝒲                  (by linarith) (by positivity),
              𝒲                  (by positivity) (by positivity)]
            simp [latPlus, latMinus]
      have hM_h_meas : Measurable (fun h : ℝ => latPlus n m A T θ h + latMinus n m A T θ h) := by
        have hp : Measurable (fun h : ℝ => latPlus n m A T θ h) := by
          have hcomp : (fun h : ℝ => latPlus n m A T θ h) =
              (fun p : ℝ × ℝ => latPlus n m A T p.1 p.2) ∘ (fun h : ℝ => (θ, h)) := rfl
          rw [hcomp]
          exact hMp_meas.comp (measurable_const.prodMk measurable_id)
        have hm : Measurable (fun h : ℝ => latMinus n m A T θ h) := by
          have hcomp : (fun h : ℝ => latMinus n m A T θ h) =
              (fun p : ℝ × ℝ => latMinus n m A T p.1 p.2) ∘ (fun h : ℝ => (θ, h)) := rfl
          rw [hcomp]
          exact hMm_meas.comp (measurable_const.prodMk measurable_id)
        exact hp.add hm
      calc
        ∫⁻ h in D, 𝒜              (m : ℝ)
            ≤ ∫⁻ h in D, (𝒜              ((m : ℝ) - (N_k θ h : ℝ)) + 𝒜              (N_T θ h : ℝ) +
                (latPlus n m A T θ h + latMinus n m A T θ h)) :=
          𝔵                                   hD_meas (ae_of_all _ hpoint)
        _ = (∫⁻ h in D, (𝒜              ((m : ℝ) - (N_k θ h : ℝ)) + 𝒜              (N_T θ h : ℝ))) +
            (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) :=
          𝓂                                 _ hM_h_meas
        _ = (∫⁻ h in D, 𝒜              ((m : ℝ) - (N_k θ h : ℝ))) +
            (∫⁻ h in D, 𝒜              (N_T θ h : ℝ)) +
            (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) := by
          rw [𝓂                                 _ (hNT_h_meas θ hsin)]
        _ ≤ (∫⁻ h : ℝ, 𝒜              ((m : ℝ) - (N_k θ h : ℝ))) +
            (∫⁻ h : ℝ, 𝒜              (N_T θ h : ℝ)) +
            (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) := by
          gcongr
          · exact Measure.restrict_le_self
          · exact Measure.restrict_le_self
    have hM_outer_meas : Measurable (fun θ : ℝ => ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) :=
      (hMp_meas.add hMm_meas).lintegral_prod_right'
    calc
      ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, 𝒜              (m : ℝ)
          ≤ ∫⁻ θ in Set.Ioo (0 : ℝ) π,
              ((∫⁻ h : ℝ, 𝒜              ((m : ℝ) - (N_k θ h : ℝ))) +
               (∫⁻ h : ℝ, 𝒜              (N_T θ h : ℝ)) +
               (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h))) := hstep1
      _ = (∫⁻ θ in Set.Ioo (0 : ℝ) π,
              ((∫⁻ h : ℝ, 𝒜              ((m : ℝ) - (N_k θ h : ℝ))) +
               (∫⁻ h : ℝ, 𝒜              (N_T θ h : ℝ)))) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) :=
        𝓂                                 _ hM_outer_meas
      _ = (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒜              ((m : ℝ) - (N_k θ h : ℝ))) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒜              (N_T θ h : ℝ)) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) := by
        rw [𝕎                                  _ hNT_outer_aemeas]
      _ ≤ (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒜              ((m : ℝ) - (N_k θ h : ℝ))) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒜              (N_T θ h : ℝ)) +
          𝒜              (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
        gcongr
  let S_int : ℝ≥0∞ :=
    (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒜              ((m : ℝ) - (N_k θ h : ℝ))) +
    (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒜              (N_T θ h : ℝ))
  let R_err : ℝ := 2 * (m : ℝ) * (π - 2) * T + 16 * A / T
  have hR_nn : 0 ≤ R_err := by
    have hpi2 : 0 ≤ π - 2 := by linarith [ĕ               ]
    positivity
  have hS_eps : 𝒜              (4 * (m : ℝ) * T) ≤ S_int + 𝒜              (2 * ε) := by
    have h1 : 𝒜              (4 * (m : ℝ) * T) + 𝒜              R_err ≤
        S_int + 𝒜              (2 * ε) + 𝒜              R_err := by
      have hle_lhs : 𝒜              (4 * (m : ℝ) * T) + 𝒜              R_err ≤
          𝒜              (2 * π * (m : ℝ) * (T - H₀)) + 𝒜              (2 * ε) := by
        have hsub_nn : 0 ≤ T - H₀ := by linarith
        rw [← 𝒲                  (by positivity) hR_nn,
          ← 𝒲                  (by positivity) (by positivity)]
        apply 𝓿                       
        have h2err : (4 * π * (m : ℝ) * A + 16 * A) / T ≤ 2 * ε := by
          have : (4 * π * (m : ℝ) * A + 16 * A) / T = 2 * ((2 * π * (m : ℝ) * A + 8 * A) / T) := by ring
          linarith
        have hid : 2 * π * (m : ℝ) * (T - H₀) + (4 * π * (m : ℝ) * A + 16 * A) / T =
            4 * (m : ℝ) * T + R_err := by
          simp only [H₀, R_err]
          field_simp [hT_pos.ne']
          ring
        linarith
      calc
        𝒜              (4 * (m : ℝ) * T) + 𝒜              R_err
            ≤ 𝒜              (2 * π * (m : ℝ) * (T - H₀)) + 𝒜              (2 * ε) := hle_lhs
        _ ≤ (S_int + 𝒜              R_err) + 𝒜              (2 * ε) := by gcongr
        _ = S_int + 𝒜              (2 * ε) + 𝒜              R_err := by ac_rfl
    exact (𝕿                            𝓚                    ).1 h1
  have hmul : 𝒜              (1 / 2) * 𝒜              (4 * (m : ℝ) * T) ≤
      𝒜              (1 / 2) * (S_int + 𝒜              (2 * ε)) := by gcongr
  rw [mul_add, ← 𝒵                  (by norm_num), ← 𝒵                  (by norm_num)] at hmul
  have hlhs : (1 / 2 : ℝ) * (4 * (m : ℝ) * T) = 2 * (m : ℝ) * T := by ring
  have hrhs : (1 / 2 : ℝ) * (2 * ε) = ε := by ring
  rw [hlhs, hrhs] at hmul
  simpa only [S_int, mul_add, N_k, N_T, sliceIm, P, m] using hmul

end Erdos114H2Work

theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_case2Proof :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 :=
  Erdos114H2Work.H2_proof


theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 :=
  OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.main Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_case1Proof Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_case2Proof
