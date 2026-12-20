import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib
open Complex renaming exp → 𝒞,arg → 𝒥,norm_exp_ofReal_mul_I → 𝒬,norm_real → 𝒲,measurableEquivRealProd → 𝒴,polarCoord → 𝒻,normSq_apply → 𝒾,exp_add → 𝓅,normSq_eq_norm_sq → 𝓇,continuous_ofReal → 𝓈,exp_nat_mul → 𝓉,norm_conj → 𝓍,volume_preserving_equiv_real_prod → 𝓏,norm_natCast → 𝓒,ofReal_re → 𝓓,measurable_arg → 𝓖,exp_ofReal_mul_I_im → 𝓗,ofReal_im → 𝓚,norm_mul_exp_arg_mul_I → 𝓠,ofReal_sin → 𝓣,ofReal_cos → 𝓥,exp_mul_I → 𝓨,lintegral_comp_polarCoord_symm → 𝓫,exp_ne_zero → 𝓯,re_le_norm → 𝓲,add_re → 𝓵,slitPlane → 𝓶,ofRealCLM → 𝓷,abs_re_le_norm → 𝓸,mem_slitPlane_iff_arg → 𝓽,norm_polarCoord_symm → 𝔁,mul_re → 𝔃,mul_im → 𝔄,ofReal_mul → 𝔅,I_re → 𝔔,I_im → 𝔖,continuous_exp → 𝔗,sq_norm → 𝔚,exp_neg → 𝔛,im_ofReal_mul → 𝔟,ext → 𝔡,conj_ofReal → 𝔧,imCLM → 𝔩,mul_conj → 𝔳,log → 𝔷,exp_ofReal_mul_I_re → 𝕊,sub_re → 𝕍,normSq → 𝕎,add_im → 𝕏,reCLM → 𝕕,exp_two_pi_mul_I → 𝕖,abs_im_le_norm → 𝕜,neg_pi_lt_arg → 𝕠,continuous_im → 𝕡,ofReal_ofNat → 𝕦,exp_pi_mul_I → 𝕧,arg_real_mul → 𝕨,reCLM_apply → 𝕬,ofReal_zero → 𝕭,re → 𝕰,basisOneI → 𝕴,arg_le_pi → 𝕵,norm_def → 𝕺,exp_zero → 𝕻,sub_im → 𝖁,one_re → 𝖂,one_im → 𝖃,zero_re → ŉ,volume_closedBall → Ŋ,sin_ofReal_re → ŋ,sin_neg → Ō,real_smul → ō,re_sum → Ŏ,re_add_im → ŏ,ofReal_pow → Ő,ofReal_one → ő,ofReal_neg → Œ,ofReal_inv → œ,ofReal_injective → Ŕ,ofReal_eq_zero → ŕ,ofReal_div → Ŗ,ofReal_add → ŗ,ofReal → Ř,norm_exp → ř,normSq_eq_zero → Ś,normSq_add_mul_I → ś,mem_slitPlane_iff → Ŝ,log_re → ŝ,log_im → Ş,isOpen_slitPlane → ş
open ENNReal renaming ofReal → 𝒢,ofReal_mul → 𝒶,ofReal_add → 𝓃,ofReal_le_ofReal → 𝓑,ofReal_ne_top → 𝓙,ofReal_lt_top → 𝓼,ofReal_one → 𝔭,ofReal_tsum_of_nonneg → 𝕀,measurable_ofReal → 𝕔,ofReal_natCast → 𝕛,add_right_inj → 𝕟,mul_lt_top → 𝕳,tsum_mul_left → Ľ,tsum_add → ľ,toReal_ofReal → Ŀ,ofReal_sum_of_nonneg → ŀ,ofReal_le_ofReal_iff → Ł,ofReal_eq_zero → ł,ofReal_eq_ofReal_iff → Ń,ofReal_coe_nnreal → ń,ofReal_add_le → Ņ,le_of_forall_pos_le_add → ņ,add_left_inj → Ň,add_le_add_iff_right → ň
open Filter.Eventually renaming of_forall → 𝓀
open Finset renaming range → 𝒰,sum_congr → 𝓊,mem_range → 𝓋,card_univ → 𝓌,sum_le_sum → 𝓔,sum_const → 𝓡,sum_range_succ → 𝓩,mul_sum → 𝓬,prod_const → 𝓺,sum_nonneg → 𝔐,mem_filter → 𝔰,univ → 𝕁,mem_univ → 𝕆,prod_mul_distrib → 𝕚,sum_range_succ' → 𝕝,sum_add_distrib → 𝕞,measurable_sum → 𝕥,prod_le_prod → 𝕲,sum_mul → 𝖇,sum_div → 𝖈
open Fintype renaming card_fin → 𝓆,sum_equiv → Ļ,card → ļ
open Function renaming Injective → 𝕫,Periodic → 𝕱,onFun → Ĺ,comp_def → ĺ
open Int renaming cast_natCast → 𝕌,negSucc → 𝕒,floor → 𝕩,floor_le → 𝕯,lt_floor_add_one → 𝕹,cast_injective → 𝕿,add_one_le_iff → 𝖀,cast_zero → 𝖗,cast_lt → Đ,ofNat → Ē,ceil → ĭ
open List renaming ofFn → 𝓾,sum_ofFn → 𝖒,map_ofFn → 𝖓
open MeasureTheory renaming lintegral_add_right → 𝓰,integral_const_mul → 𝓱,integral_Ioc_eq_integral_Ioo → 𝔊,lintegral_const → 𝔫,ae_eq_set → 𝔾,setLIntegral_mono_ae' → 𝖙,setLIntegral_congr_fun → 𝖚,setIntegral_measure_zero → 𝖛,setIntegral_const → 𝖜,setIntegral_congr_set → 𝖝,ofReal_integral_eq_lintegral_ofReal → 𝖞,measure_union → 𝖟,measure_preimage_add → Ā,measure_iUnion → ā,measure_congr → Ă,measure_biUnion_finset → ă,lintegral_tsum → Ą,lintegral_mono_set → ą,lintegral_mono_ae → Ć,lintegral_lintegral_swap → ć,lintegral_indicator → Ĉ,lintegral_add_right' → ĉ,lintegral_add_left → Ċ,integral_add → ċ,ae_iff → Č,Ioo_ae_eq_Ioc → č,Ioo_ae_eq_Ico → Ď
open Multiset renaming toFinset_card_le → Į,sum_cons → į,sum_coe → İ,prod_cons → ı,mem_toFinset → Ĳ,mem_map → ĳ,map_map → Ĵ,map_cons → ĵ,induction_on → Ķ,card_eq_zero → ķ,card_cons → ĸ
open Nat renaming cast_ne_zero → 𝒸,succ_pos → 𝓘,mod_eq_of_lt → 𝓢,one_le_pow → 𝓮,cast_pos → 𝔉,sub_add_cancel → 𝔏,add_sub_of_le → 𝔓,cast_nonneg → 𝔣,descFactorial_pos → 𝔦,cast_zero → 𝕤,mod_self → 𝕮,add_mod_right → 𝖆,zero_add → 𝖘,zero_le → ď,mod_lt → đ
open Polynomial renaming derivative → 𝒪,C → 𝓪,X → 𝔨,eval_eq_sum_range → 𝔱,leadingCoeff_mul → 𝔴,natDegree_C_mul → 𝔹,leadingCoeff_C → 𝕄,leadingCoeff → 𝕐,natDegree_sum_le → ē,natDegree_le_iff_coeff_eq_zero → Ĕ,natDegree_comp → ĕ,natDegree_X_add_C → Ė,natDegree_C_mul_X_pow_le → ė,monic_X_add_C → Ę,mem_roots → ę,leadingCoeff_comp → Ě,le_natDegree_of_ne_zero → ě,finsetSum_coeff → Ĝ,finite_setOfPred_isRoot → ĝ,eval_pow → Ğ,eval_mul → ğ,eval_finsetSum → Ġ,eval_comp → ġ,eval_X → Ģ,eval_C → ģ,coeff_zero → Ĥ,coeff_iterate_derivative → ĥ,coeff_eq_zero_of_natDegree_lt → Ħ,coeff_C_mul_X_pow → ħ,coeff_C_mul → Ĩ,card_roots' → ĩ,Monic → Ī,IsRoot → ī
open Real renaming sin → 𝒦,norm_of_nonneg → 𝒩,arcsin → 𝒯,sqrt → 𝒱,cos → 𝒳,arctan → 𝒵,continuous_arcsin → 𝓎,volume_Ioo → 𝓜,arcsin_nonneg → 𝓦,arctan_strictMono → 𝓧,tan → 𝓳,hasDerivAt_arctan → 𝓻,sin_eq_zero_iff → 𝔂,sq_sqrt → 𝔇,sin_add_int_mul_two_pi → 𝔈,pi_pos → 𝔑,sqrt_nonneg → 𝔘,arctan_zero → 𝔙,volume_Ioc → 𝔢,enorm_eq_ofReal → 𝔪,sqrt_pos → 𝔮,sin_neg → 𝔵,cos_neg → 𝔶,sqrt_le_sqrt → 𝔸,sin_add_pi → 𝕓,sqrt_sq → 𝕪,hasDerivAt_sin → 𝕸,norm_eq_abs → 𝖅,sin_arctan → 𝖋,sqrt_inv → 𝖏,sqrt_div → 𝖐,cos_zero → 𝖑,cos_sub → 𝖕,cos_add → 𝖖
open Set renaming indicator_of_mem → 𝒷,indicator_of_notMem → 𝒹,inter_subset_left → 𝒽,sdiff_subset → 𝓁,mem_ofPred_eq → 𝓂,inter_subset_right → 𝓐,disjoint_left → 𝓭,mem_Ioo → 𝓹,sdiff_union_inter → 𝓿,mem_preimage → 𝔀,uIcc_of_le → 𝔎,mem_inter_iff → 𝔒,uIcc → 𝔜,Ioo_subset_Icc_self → 𝔞,mem_singleton_iff → 𝔤,inter_union_sdiff → 𝔥,EqOn → 𝔬,mem_sdiff → 𝔯,ncard_le_ncard → 𝔲,ofPred_forall → 𝕂,inter_eq_left → 𝕃,mem_iUnion → 𝕗,inter_comm → 𝕘,ncard_eq_toFinset_card → 𝕙,mem_union → 𝕢,indicator → 𝕣,mem_Ico → 𝕷,indicator_apply → 𝕼,sdiff_eq_empty → 𝕾,mem_compl_iff → 𝖄,range → 𝖉,InjOn → 𝖊,uIoc → 𝖍,uIoc_of_le → 𝖎,mem_image → 𝖔,univ → Ĭ
open Set.Finite renaming mem_toFinset → 𝔍


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
Reduction of Erdős Problem 114, step R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.

Steps 1–3 of Lemma `lem:sampled-derivative` (Teng Zhang, arXiv:2611.12830) at target angle `ψ = 0`.
Let `P = (n!/(n-k)!)⁻¹ G^{(k)} = ∏ (X - ξ j)`, `m = n - k`, `V(z) = ∑ (z - ξ j)⁻¹ = P'/P`, and
`P_k(v) = k⁻¹ ∑_{j<k} |sin((v + jπ)/k)|`, a `π`-periodic function of `v`. For `T ≥ 0` put
`W(T) = (1/2) ∫_{|z| ≤ T} |V| P_k(k arg V - arg P)` and `M(T) = (1/π) ∫_{|z| ≤ T} |V|`.

- `H1` (Step 1, area formula / Crofton for the sampled slices): the sampled slice deficit
  `Λ_k = (1/2) ∫∫ (m - N_k)` is the limit of `2 m T - W(T)`; only the upper half is kept.
- `H2` (angular mean): the planar root energy `U` of `P` is the limit from below of
  `2 m T - M(T)`, by monotone convergence, `∑ |z - ξ j|⁻¹ - |V| = O(|z|⁻³)` (`P` centred), and
  `∫_{|z| ≤ T} |z - ξ|⁻¹ ≤ 2 π T` (circular rearrangement).
- `H3` (Steps 2 and 3, Fourier sampling): `W(T) - M(T) = (1/2) ∫_{|z| ≤ T} |V| (P_k - 2/π)` is at
  most `2 π m R α_k` on `|z| ≤ 2R` and, through the cosine series of `P_k` and the contour shift
  bound for the circular modes `C_q(r)`, at most `8 π m R β_k (95/117)^n / (2n - 1)` on the annulus.

The main theorem chains them: `U ≤ 2 m T - M(T) + ε ≤ 2 m T - W(T) + R E + ε ≤ c + R E + 2 ε`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

open Polynomial MeasureTheory Real
open scoped ENNReal

/-- Step 1: the sampled slice deficit is the limit of `2 m T - W(T)` (upper bound kept). -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (𝓾         ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).roots →
      ∀ c : ℝ, 0 ≤ c →
        𝒢              (1 / 2) * ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
          𝒢              (((n - k : ℕ) : ℝ) -
            (({x : ℝ | (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
              (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).eval
                (𝒞           ((θ : ℂ) * Complex.I) *
                  ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤
            𝒢              c →
        ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
          2 * ((n - k : ℕ) : ℝ) * T -
            1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
              (1 / (k : ℝ) * ∑ j : Fin k, |𝒦        (((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) -
                𝒥           (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)) ≤ c + ε

/-- Angular mean: the planar root energy is the limit from below of `2 m T - M(T)`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (𝓾         ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).roots →
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        𝒢              (1 / π) *
            ∫⁻ z : ℂ, 𝒢              ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
          𝒢              (2 * ((n - k : ℕ) : ℝ) * T -
            1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) + ε)

/-- Steps 2 and 3: `W(T) - M(T) ≤ R E_{n,k}` for every radius `T ≥ 0`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (𝓾         ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).roots →
      ∀ R : ℝ, (∀ i, ‖ξ i‖ ≤ R) → ∀ T : ℝ, 0 ≤ T →
        1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
            (1 / (k : ℝ) * ∑ j : Fin k, |𝒦        (((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) -
              𝒥           (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)) ≤
          1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) +
            R * (2 * π * ((n - k : ℕ) : ℝ) *
              (1 / ((k : ℝ) * sin (π / (2 * (k : ℝ)))) - 2 / π +
                4 * (2 / π - 1 / ((k : ℝ) * tan (π / (2 * (k : ℝ))))) /
                  (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n))

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 n k hn28 hn255 hk7 hkn G hmon hdeg hcoef ξ hξ R hR c hc hΛ
  refine ņ                               fun ε hε _ => ?_
  have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
  obtain ⟨T₁, hT₁⟩ := h1 n k (by omega) (by omega) G hmon hdeg hcoef ξ hξ c hc hΛ _ hε2
  obtain ⟨T₂, hT₂⟩ := h2 n k (by omega) (by omega) G hmon hdeg hcoef ξ hξ _ hε2
  have hA := hT₁ (max (max T₁ T₂) 0) (le_max_of_le_left (le_max_left _ _))
  have hB := hT₂ (max (max T₁ T₂) 0) (le_max_of_le_left (le_max_right _ _))
  have hC := h3 n k (by omega) (by omega) G hmon hdeg hcoef ξ hξ R hR (max (max T₁ T₂) 0)
    (le_max_right _ _)
  rw [← ń                        ]
  have key : ∀ a W M X e : ℝ, a - W ≤ c + e / 2 → W ≤ M + X → a - M + e / 2 ≤ c + X + e := by
    intro a W M X e h₁ h₂
    linarith
  refine hB.trans ((𝓑                        ?_).trans Ņ                    )
  exact key _ _ _ _ _ hA hC

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1


namespace OMACombCase1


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
    (hL : L ≤ 𝒢              c) (hX : X = 𝒢              W)
    (h : 𝒢              a ≤ L + X + 𝒢              e) : a - W ≤ c + e := by
  subst hX
  have h' : 𝒢              a ≤ 𝒢              (c + W + e) := by
    rw [𝓃                  (by linarith) he.le, 𝓃                  hc hW]
    exact h.trans (by gcongr)
  have := (Ł                            (by linarith)).1 h'
  linarith

/-- Crofton on the disk: the sampled slice count inside `|z| ≤ T` integrates to `W(T)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (𝓾         ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).roots →
      ∀ T : ℝ, 0 ≤ T →
        𝒢              (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
          𝒢              (({x : ℝ | (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
            (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).eval
              (𝒞           ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) =
          𝒢              (1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
            (1 / (k : ℝ) * ∑ j : Fin k, |𝒦        (((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) -
              𝒥           (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)))

/-- Tail count: `2 m T` is at most the slice deficit plus the disk count, up to `ε`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (𝓾         ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).roots →
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        𝒢              (2 * ((n - k : ℕ) : ℝ) * T) ≤
          𝒢              (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
            𝒢              (((n - k : ℕ) : ℝ) -
              (({x : ℝ | (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
                (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).eval
                  (𝒞           ((θ : ℂ) * Complex.I) *
                    ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) +
          𝒢              (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
            𝒢              (({x : ℝ | (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
              (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).eval
                (𝒞           ((θ : ℂ) * Complex.I) *
                  ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) +
          𝒢              ε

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
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix 𝕴                , Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, 𝕴                ]

theorem im_exp_mul (t : ℝ) (w : ℂ) :
    (𝒞           (t * Complex.I) * w).im = ‖w‖ * 𝒦        (t + 𝒥           w) := by
  conv_lhs => rw [← 𝓠                              w]
  rw [show 𝒞           (t * Complex.I) * (‖w‖ * 𝒞           (𝒥           w * Complex.I)) =
      (‖w‖ : ℂ) * 𝒞           ((t + 𝒥           w : ℝ) * Complex.I) by
    push_cast
    rw [add_mul, 𝓅              ]
    ring]
  rw [𝔟                    , 𝓗                          ]

theorem volume_im_eq_zero : volume {y : ℂ | y.im = 0} = 0 := by
  have h := 𝓏.measure_preimage                                        
    (s := (univ : Set ℝ) ×ˢ ({0} : Set ℝ)) (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet
  have hpre : 𝒴                               ⁻¹' ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) =
      {y : ℂ | y.im = 0} := by
    ext y
    simp [𝒴                              ]
  rw [hpre] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

theorem poly_facts {n k : ℕ} (hkn : k + 2 ≤ n)
    {G : ℂ[X]} (hG : G.Monic) (hdG : G.natDegree = n)
    {ξ : Fin (n - k) → ℂ}
    (hξ : (𝓾         ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).roots) :
    (∀ z, (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).eval z =
      ∏ i, (z - ξ i)) ∧
    (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).derivative ≠ 0 ∧
    (∀ z, (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).eval z ≠ 0 →
      (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).derivative.eval z /
        (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).eval z =
        ∑ i, (z - ξ i)⁻¹) := by
  set P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)
  have hkle : k ≤ n := by omega
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 :=
    𝒸.mpr                (𝔦.mpr                     hkle).ne'
  have htop : (𝒪                    ^[k] G).coeff (n - k) = (n.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, 𝔏                  hkle, ← hdG, hG.coeff_natDegree,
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
  · rw [← hprod, eval_multiset_prod, Ĵ               , ← hξ]
    simp [𝖓            , List.prod_ofFn]
  · intro h0
    have := derivative_eq_zero.1 h0
    omega
  · rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hz, ← hξ]
    simp [𝖓            , 𝖒            ]


noncomputable def ang (Q : ℂ → ℂ) (k l : ℕ) (z : ℂ) : ℝ :=
  ((l : ℝ) * π - 𝒥           (Q z)) / k

noncomputable def Phi (Q : ℂ → ℂ) (k l : ℕ) (z : ℂ) : ℂ :=
  (ang Q k l z : ℂ) +
    ((𝒞           (-(ang Q k l z : ℂ) * Complex.I) * z).im : ℂ) * Complex.I

def U (Q : ℂ → ℂ) (k l : ℕ) : Set ℂ :=
  Q ⁻¹' (𝓶                 ∩ 𝒥           ⁻¹' Ioo ((l : ℝ) * π - k * π) ((l : ℝ) * π))

theorem re_mk (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

theorem im_mk (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

theorem Phi_eq_iff {Q : ℂ → ℂ} {k l : ℕ} {z : ℂ} {θ h : ℝ} :
    Phi Q k l z = (θ : ℂ) + (h : ℂ) * Complex.I ↔
      ang Q k l z = θ ∧ (𝒞           (-(θ : ℂ) * Complex.I) * z).im = h := by
  constructor
  · intro H
    have h1 := congrArg 𝕰          H
    have h2 := congrArg Complex.im H
    simp only [Phi, re_mk, im_mk] at h1 h2
    refine ⟨h1, ?_⟩
    rw [← h1]
    exact h2
  · rintro ⟨h1, h2⟩
    simp only [Phi, h1, h2]

theorem fibre_disjoint {Q : ℂ → ℂ} {k : ℕ} (hk : 0 < k) (p : ℂ) {l l' : ℕ} (hll : l ≠ l') :
    Disjoint (Phi Q k l ⁻¹' {p}) (Phi Q k l' ⁻¹' {p}) := by
  rw [𝓭                ]
  intro z h1 h2
  have hkpos : (0 : ℝ) < k := 𝔉.2            hk
  have H := congrArg 𝕰          ((show Phi Q k l z = p from h1).trans
    (show Phi Q k l' z = p from h2).symm)
  simp only [Phi, re_mk, ang] at H
  have H2 := (div_left_inj' hkpos.ne').1 H
  have H3 : (l : ℝ) * π = l' * π := by linarith
  have H4 : (l : ℝ) = l' := mul_right_cancel₀ pi_ne_zero H3
  exact hll (by exact_mod_cast H4)

theorem encard_biUnion_range {α : Type*} (A : ℕ → Set α)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (N : ℕ) :
    (((⋃ l ∈ 𝒰            N, A l).encard : ℕ∞) : ℝ≥0∞) =
      ∑ l ∈ 𝒰            N, (((A l).encard : ℕ∞) : ℝ≥0∞) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [𝓩                    , ← ih, Finset.range_add_one, Finset.set_biUnion_insert, union_comm,
      encard_union_eq, ENat.toENNReal_add]
    exact Set.disjoint_iUnion₂_left.2 fun l hl => hd l N (by
      rw [𝓋               ] at hl
      omega)

theorem mem_fibre_iff {Q : ℂ → ℂ} {k : ℕ} (hk : 0 < k) {T θ h : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hs : 𝒦        (k * θ) ≠ 0)
    (hzero : ∀ z, Q z = 0 → (𝒞           (-(θ : ℂ) * Complex.I) * z).im ≠ h) (z : ℂ) :
    (z ∈ closedBall (0 : ℂ) T ∧ (𝒞           (((k : ℝ) * θ : ℝ) * Complex.I) * Q z).im = 0 ∧
      (𝒞           (-(θ : ℂ) * Complex.I) * z).im = h) ↔
    ∃ l ∈ 𝒰            (k + 1), z ∈ Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I} ∩
      (closedBall (0 : ℂ) T ∩ U Q k l) := by
  have hkpos : (0 : ℝ) < k := 𝔉.2            hk
  constructor
  · rintro ⟨hzb, hzq, hzh⟩
    have hQ0 : Q z ≠ 0 := fun h0 => hzero z h0 hzh
    have him := im_exp_mul ((k : ℝ) * θ) (Q z)
    rw [hzq] at him
    have hsin : 𝒦        ((k : ℝ) * θ + 𝒥           (Q z)) = 0 := by
      have hn : ‖Q z‖ ≠ 0 := norm_ne_zero_iff.2 hQ0
      rcases mul_eq_zero.1 him.symm with h' | h'
      · exact absurd h' hn
      · exact h'
    have hslit : Q z ∈ 𝓶                 := by
      rw [𝓽                            ]
      refine ⟨fun hpi => ?_, hQ0⟩
      rw [hpi, 𝕓              ] at hsin
      exact hs (neg_eq_zero.1 hsin)
    have hlt : 𝒥           (Q z) < π :=
      lt_of_le_of_ne (𝕵                 _) (𝓽.1                             hslit).1
    have hgt := 𝕠                     (Q z)
    obtain ⟨n, hn⟩ := 𝔂.1                    hsin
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
    refine ⟨n.toNat, 𝓋.2                (by omega), ?_, hzb, hslit, ?_, ?_⟩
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
    have : (k : ℝ) * θ + 𝒥           (Q z) = l * π := by
      rw [← hang, ang]
      field_simp
      ring
    rw [this, Real.sin_nat_mul_pi, mul_zero]

theorem line_count {Q : ℂ → ℂ} {k : ℕ} (hk : 0 < k) {T θ h : ℝ} (hT : 0 ≤ T)
    (hθ : θ ∈ Ioo 0 π) (hs : 𝒦        (k * θ) ≠ 0)
    (hzero : ∀ z, Q z = 0 → (𝒞           (-(θ : ℂ) * Complex.I) * z).im ≠ h)
    (hfin : ∑ l ∈ 𝒰            (k + 1), ((((Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I}) ∩
      (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) < ⊤) :
    𝒢              (({x : ℝ | (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
      Q (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧
        x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ) =
      ∑ l ∈ 𝒰            (k + 1), ((((Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I}) ∩
        (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) := by
  set A : ℕ → Set ℂ := fun l => (Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I}) ∩
    (closedBall (0 : ℂ) T ∩ U Q k l) with hA
  set Y : Set ℂ := {z : ℂ | z ∈ closedBall (0 : ℂ) T ∧
    (𝒞           (((k : ℝ) * θ : ℝ) * Complex.I) * Q z).im = 0 ∧
      (𝒞           (-(θ : ℂ) * Complex.I) * z).im = h} with hYdef
  have hY : Y = ⋃ l ∈ 𝒰            (k + 1), A l := by
    ext z
    simp only [mem_iUnion, exists_prop]
    exact mem_fibre_iff hk hθ hs hzero z
  have hYe : ((Y.encard : ℕ∞) : ℝ≥0∞) = ∑ l ∈ 𝒰            (k + 1), (((A l).encard : ℕ∞) : ℝ≥0∞) := by
    rw [hY]
    exact encard_biUnion_range A (fun i j hij =>
      (fibre_disjoint hk _ hij).mono inter_subset_left inter_subset_left) (k + 1)
  have hYfin : Y.Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    rw [hinf.encard_eq, ENat.toENNReal_top] at hYe
    rw [← hYe] at hfin
    exact lt_irrefl _ hfin
  have hexp1 : ∀ t : ℝ, 𝒞           ((t : ℂ) * Complex.I) * 𝒞           (-(t : ℂ) * Complex.I) = 1 := by
    intro t
    rw [← 𝓅              , show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring,
      𝕻               ]
  have hnorm : ∀ t : ℝ, ‖𝒞           (-(t : ℂ) * Complex.I)‖ = 1 := by
    intro t
    rw [show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact 𝒬                             _
  have hsq : ∀ x : ℝ, ‖(x : ℂ) + (h : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + h ^ 2 := by
    intro x
    rw [𝔚              , ś                       ]
  have hk' : 𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) =
      𝒞           ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring_nf
  let φ : ℝ → ℂ := fun x => 𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : 𝕫                  φ := by
    intro x y hxy
    have h1 := mul_left_cancel₀ (𝓯                   _) hxy
    have h2 := congrArg 𝕰          h1
    simpa using h2
  have himg : φ '' {x : ℝ | (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
      Q (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧
        x ^ 2 + h ^ 2 ≤ T ^ 2} = Y := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, 𝒬                            , one_mul]
        have := hsq x
        nlinarith [norm_nonneg ((x : ℂ) + (h : ℂ) * Complex.I)]
      · rw [← hk']
        exact hx1
      · simp only [φ]
        rw [← mul_assoc, mul_comm (𝒞           (-(θ : ℂ) * Complex.I)), hexp1, one_mul]
        simp
    · rintro ⟨hzb, hzq, hzh⟩
      set w := 𝒞           (-(θ : ℂ) * Complex.I) * z with hwdef
      have hw : (w.re : ℂ) + (h : ℂ) * Complex.I = w := by
        rw [← hzh]
        exact ŏ                 w
      have hφ : φ w.re = z := by
        simp only [φ]
        rw [hw, hwdef, ← mul_assoc, hexp1, one_mul]
      refine ⟨w.re, ⟨?_, ?_⟩, hφ⟩
      · change (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) * Q (φ w.re)).im = 0
        rw [hφ, hk']
        exact hzq
      · rw [← hsq, hw, hwdef, norm_mul, hnorm, one_mul]
        rw [mem_closedBall_zero_iff] at hzb
        exact pow_le_pow_left₀ (norm_nonneg _) hzb 2
  rw [← ncard_image_of_injective _ hinj, himg, 𝕛                     , ← ENat.toENNReal_coe,
    hYfin.cast_ncard_eq, hYe]


theorem hasStrictFDerivAt_Phi {Q Q' : ℂ → ℂ} {k : ℕ} (l : ℕ) {z : ℂ}
    (hQ : HasStrictDerivAt Q (Q' z) z) (hz : Q z ∈ 𝓶                ) :
    ∃ D : ℂ →L[ℝ] ℂ, HasStrictFDerivAt (Phi Q k l) D z ∧
      D.det = -(1 / (k : ℝ)) *
        (𝒞           ((ang Q k l z : ℂ) * Complex.I) * (Q' z / Q z)).im := by
  have hA := ((hQ.clog hz).hasStrictFDerivAt).restrictScalars ℝ
  have hθ0 := (𝔩.hasStrictFDerivAt.comp             z hA)
  have hθ1 := (hθ0.const_mul (-(1 / (k : ℝ)))).const_add ((l : ℝ) * π / k)
  have hfun : ang Q k l = fun z => (l : ℝ) * π / k + -(1 / (k : ℝ)) * (𝔷           (Q z)).im := by
    funext w
    simp only [ang, Ş             ]
    ring
  have hθ : HasStrictFDerivAt (ang Q k l) (-(1 / (k : ℝ)) • (𝔩.comp            
      ((ContinuousLinearMap.toSpanSingleton ℂ (Q' z / Q z)).restrictScalars ℝ))) z := by
    rw [hfun]
    exact hθ1
  have hc := 𝓷.hasStrictFDerivAt.comp                 z hθ
  have he := ((hc.neg).mul_const Complex.I).cexp
  have hm := he.mul (hasStrictFDerivAt_id z)
  have hh := 𝓷.hasStrictFDerivAt.comp                 z (𝔩.hasStrictFDerivAt.comp             z hm)
  have hΦ := hc.add (hh.mul_const Complex.I)
  refine ⟨_, hΦ, ?_⟩
  rw [det_complex]
  have e3 : 𝒞           (-((ang Q k l z : ℂ) * Complex.I)) = ⟨𝒳        (ang Q k l z), -𝒦        (ang Q k l z)⟩ := by
    have : -((ang Q k l z : ℂ) * Complex.I) = ((-ang Q k l z : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]
    refine 𝔡           ?_ ?_
    · rw [𝕊                          , 𝔶           ]
    · rw [𝓗                          , 𝔵           ]
  have e3b : 𝒞           (-(ang Q k l z : ℂ) * Complex.I) = ⟨𝒳        (ang Q k l z), -𝒦        (ang Q k l z)⟩ := by
    rw [neg_mul, e3]
  have e2 : 𝒞           ((ang Q k l z : ℂ) * Complex.I) = ⟨𝒳        (ang Q k l z), 𝒦        (ang Q k l z)⟩ := by
    refine 𝔡           ?_ ?_
    · rw [𝕊                          ]
    · rw [𝓗                          ]
  simp [𝔃             , 𝔄             , e2, e3, Complex.cos_ofReal_re, ŋ                    ]
  ring


theorem area_formula {f : ℂ → ℂ} {f' : ℂ → ℂ →L[ℝ] ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hst : ∀ x ∈ s, (f' x).det ≠ 0 → HasStrictFDerivAt f (f' x) x) :
    ∃ g : ℂ → ℝ≥0∞, Measurable g ∧ (∀ᵐ y, g y = ((f ⁻¹' {y} ∩ s).encard : ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in s, 𝒢              |(f' x).det| := by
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
  have hDd : Pairwise (Ĺ              Disjoint D) := disjoint_disjointed W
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
    have h0 : ∫⁻ x in s \ ⋃ n, D n, 𝒢              |(f' x).det| = 0 := by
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
    (isClosed_eq (𝕡.comp                     hQc) continuous_const).measurableSet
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
      𝕎              (Q' x) := by
    intro x
    rw [det_complex]
    simp [𝒾                   ]
  have h0 : ∫⁻ x in {z | (Q z).im = 0}, 𝒢              |𝕎              (Q' x)| = 0 := by
    simp_rw [← hdet]
    rw [← hgint, lintegral_congr_ae hg0, lintegral_zero]
  have hmeas : Measurable fun x => 𝒢              |𝕎              (Q' x)| :=
    𝕔.comp                        
      ((Complex.continuous_normSq.comp hQ'c).abs.measurable)
  rw [lintegral_eq_zero_iff hmeas, Filter.EventuallyEq, ae_restrict_iff' hs] at h0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h0, hQ'fin.ae_notMem volume] with x hx1 hx2 hx3
  have := hx1 hx3
  simp only [Pi.zero_apply, ł                     , abs_nonpos_iff,
    Ś                     ] at this
  exact hx2 this

theorem lintegral_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ z in Metric.closedBall (0 : ℂ) T, 𝒢              ‖z‖⁻¹ = 𝒢              (2 * π * T) := by
  rw [← lintegral_indicator measurableSet_closedBall, ← 𝓫                                     ]
  have hsub : Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, hθ⟩
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  have hcongr : 𝔬       
      (fun p : ℝ × ℝ => 𝒢              p.1 •
        (Metric.closedBall (0 : ℂ) T).indicator (fun z => 𝒢              ‖z‖⁻¹)
          (𝒻.symm                  p))
      ((Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π).indicator fun _ => (1 : ℝ≥0∞))
      polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : (0 : ℝ) < r := hr
    have hnorm : ‖𝒻.symm                  (r, θ)‖ = r := by
      rw [𝔁                           , abs_of_pos hr0]
    dsimp only
    by_cases hle : r ≤ T
    · have hmem1 : 𝒻.symm                  (r, θ) ∈ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∈ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := ⟨⟨hr0, hle⟩, hθ⟩
      rw [𝒷                    hmem1, 𝒷                    hmem2, hnorm, smul_eq_mul,
        ← 𝒶                  hr0.le, mul_inv_cancel₀ hr0.ne', 𝔭                 ]
    · have hmem1 : 𝒻.symm                  (r, θ) ∉ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∉ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := fun h => hle h.1.2
      rw [𝒹                       hmem1, 𝒹                       hmem2, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setLIntegral_indicator hmeas, setLIntegral_one, 𝕃.mpr                 hsub,
    Measure.volume_eq_prod, Measure.prod_prod, 𝔢              , 𝓜              ,
    sub_zero, sub_neg_eq_add, ← two_mul, ← 𝒶                  hT, mul_comm]

theorem integrableOn_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.closedBall (0 : ℂ) T) volume := by
  refine ⟨continuous_norm.measurable.inv.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ z in Metric.closedBall (0 : ℂ) T, ‖‖z‖⁻¹‖ₑ =
      ∫⁻ z in Metric.closedBall (0 : ℂ) T, 𝒢              ‖z‖⁻¹ := by
    refine setLIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
    rw [𝔪                    (inv_nonneg.mpr (norm_nonneg z))]
  rw [hcongr, lintegral_inv_norm_closedBall hT]
  exact 𝓼                    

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
  have hunion : S₁ = (S₁ ∩ S₂) ∪ (S₁ \ S₂) := (𝔥                     S₁ S₂).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · exact (integrableOn_inv_norm_closedBall hT.le).mono_set 𝓐                     
  · have hfin : volume (S₁ \ S₂) < ⊤ :=
      lt_of_le_of_lt (measure_mono 𝓁               ) measure_closedBall_lt_top
    refine (integrableOn_const (C := T⁻¹) hfin.ne).mono'
      continuous_norm.measurable.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_closedBall)]
      with w hw
    have hgt : T < ‖w‖ := by
      have hnot : ¬ ‖w‖ ≤ T := by
        simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hw.2
      exact lt_of_not_ge hnot
    rw [𝒩                   (inv_nonneg.mpr (norm_nonneg w))]
    exact inv_anti₀ hT hgt.le

theorem ang_mem {Q : ℂ → ℂ} {k l : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ∈ U Q k l) :
    ang Q k l z ∈ Ioo 0 π := by
  have hkpos : (0 : ℝ) < k := 𝔉.2            hk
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
      if a ∈ Ioo ((l : ℝ) * π - k * π) ((l : ℝ) * π) then 𝒢              (f l) else 0) :
    ∑ l ∈ 𝒰            (k + 1), ind l = 𝒢              (∑ l ∈ 𝒰            k, f l) := by
  rw [𝓊                rfl fun l _ => hind l, ŀ                            fun l _ => hf l]
  have hpi := pi_pos
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · rw [𝓩                    , if_neg (fun h => by
      have := h.1
      linarith), add_zero]
    refine 𝓊                rfl fun l hl => if_pos ⟨?_, ?_⟩
    · have hl' : (l : ℝ) + 1 ≤ k := by
        have := 𝓋.1                hl
        exact_mod_cast this
      nlinarith
    · have : (0 : ℝ) ≤ l := 𝔣               l
      nlinarith
  · rw [𝕝                     , if_neg (fun h => by
      have := h.2
      simp only [𝕤            , zero_mul] at this
      linarith), add_zero]
    have hc : ∀ l ∈ 𝒰            k,
        (if a ∈ Ioo (((l + 1 : ℕ) : ℝ) * π - k * π) (((l + 1 : ℕ) : ℝ) * π) then
          𝒢              (f (l + 1)) else 0) = 𝒢              (f (l + 1)) := by
      intro l hl
      have hl' : ((l + 1 : ℕ) : ℝ) ≤ k := by
        have := 𝓋.1                hl
        exact_mod_cast this
      have hl1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [(𝔣               l : (0 : ℝ) ≤ l)]
      refine if_pos ⟨?_, ?_⟩
      · nlinarith
      · nlinarith
    rw [𝓊                rfl hc]
    have h1 := 𝕝                      (fun l => 𝒢              (f l)) k
    have h2 := 𝓩                     (fun l => 𝒢              (f l)) k
    rw [hper] at h2
    exact (Ň                    𝓙                    ).1 (h1.symm.trans h2)

theorem solution_aux :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro n k hk hkn G hmon hdeg hcoef ξ hξ T hT
  obtain ⟨hPQ, hP'ne, hlogd⟩ := poly_facts hkn hmon hdeg hξ
  set P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G) with hPdef
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℂ → ℂ, Q = fun z => ∏ i, (z - ξ i) := ⟨_, rfl⟩
  have hQz : ∀ z, ∏ i, (z - ξ i) = Q z := fun z => by rw [hQdef]
  have hPQ' : ∀ z, P.eval z = Q z := fun z => by rw [hPQ, hQz]
  simp_rw [hPQ']
  have hQzero : ∀ z, Q z = 0 → ∃ i, z = ξ i := by
    intro z hz
    rw [← hQz, Finset.prod_eq_zero_iff] at hz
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
  have hkR : (0 : ℝ) < k := 𝔉.2            hk
  have hnull : ∀ᵐ z, (Q z).im ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1
      (null_im hQd hQ'c (by exact (ĝ                                  hP'ne).countable))
  let F : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun l z => fderiv ℝ (Phi Q k l) z
  have hderiv : ∀ l, ∀ z ∈ U Q k l, HasStrictFDerivAt (Phi Q k l) (F l z) z ∧
      (F l z).det = -(1 / (k : ℝ)) *
        (𝒞           ((ang Q k l z : ℂ) * Complex.I) * (Q' z / Q z)).im := by
    intro l z hz
    obtain ⟨D, hD, hdet⟩ := hasStrictFDerivAt_Phi l (hQd z) hz.1
    have hF : F l z = D := hD.hasFDerivAt.fderiv
    rw [hF]
    exact ⟨hD, hdet⟩
  have hUo : ∀ l, IsOpen (U Q k l) := fun l =>
    (Complex.continuousOn_arg.isOpen_inter_preimage ş                       
      isOpen_Ioo).preimage hQc
  have hSm : ∀ l, MeasurableSet (closedBall (0 : ℂ) T ∩ U Q k l) := fun l =>
    measurableSet_closedBall.inter (hUo l).measurableSet
  have harea : ∀ l, ∃ g : ℂ → ℝ≥0∞, Measurable g ∧
      (∀ᵐ y, g y = (((Phi Q k l ⁻¹' {y} ∩ (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) :
        ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in closedBall (0 : ℂ) T ∩ U Q k l, 𝒢              |(F l x).det| :=
    fun l => area_formula (hSm l)
      (fun x hx => (hderiv l x hx.2).1.hasFDerivAt.hasFDerivWithinAt)
      (fun x hx _ => (hderiv l x hx.2).1)
  choose g hgm hgae hgint using harea
  set gs : ℂ → ℝ≥0∞ := fun y => ∑ l ∈ 𝒰            (k + 1), g l y with hgs
  have hgsm : Measurable gs := 𝕥                     _ fun l _ => hgm l
  obtain ⟨R, hR⟩ : ∃ R : ℂ → ℝ, R = fun z => ‖∑ j, (z - ξ j)⁻¹‖ *
      (1 / (k : ℝ) * ∑ j : Fin k, |𝒦        (((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) -
        𝒥           (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|) := ⟨_, rfl⟩
  have hpt : ∀ z, (Q z).im ≠ 0 → ∑ l ∈ 𝒰            (k + 1),
      (U Q k l).indicator (fun x => 𝒢              |(F l x).det|) z = 𝒢              (R z) := by
    intro z hz
    have hQ0 : Q z ≠ 0 := fun h => hz (by rw [h]; rfl)
    have hslit : Q z ∈ 𝓶                 := Ŝ.2                         (Or.inr hz)
    have ha0 : 𝒥           (Q z) ≠ 0 := fun h => hz (Complex.arg_eq_zero_iff.1 h).2
    have ha1 : -π < 𝒥           (Q z) := 𝕠                     _
    have ha2 : 𝒥           (Q z) < π :=
      lt_of_le_of_ne (𝕵                 _) (𝓽.1                             hslit).1
    set V := ∑ i, (z - ξ i)⁻¹ with hVdef
    have hRz : R z = ∑ l ∈ 𝒰            k, 1 / (k : ℝ) * ‖V‖ *
        |𝒦        (((k : ℝ) * 𝒥           V - 𝒥           (Q z) + (l : ℝ) * π) / k)| := by
      rw [hR]
      dsimp only
      rw [hQz, Fin.sum_univ_eq_sum_range (fun j => |𝒦        (((k : ℝ) * 𝒥           V -
        𝒥           (Q z) + (j : ℝ) * π) / k)|) k, 𝓬             , 𝓬             ]
      refine 𝓊                rfl fun l _ => by ring
    rw [hRz]
    apply rhs_sum (𝒥           (Q z)) ha1 ha2 ha0
      (fun l => 1 / (k : ℝ) * ‖V‖ *
        |𝒦        (((k : ℝ) * 𝒥           V - 𝒥           (Q z) + (l : ℝ) * π) / k)|)
      (fun l => by positivity)
    · have : ((k : ℝ) * 𝒥           V - 𝒥           (Q z) + (k : ℝ) * π) / k =
          ((k : ℝ) * 𝒥           V - 𝒥           (Q z) + ((0 : ℕ) : ℝ) * π) / k + π := by
        field_simp
        ring
      rw [this, 𝕓              , abs_neg]
    · intro l
      by_cases hl : z ∈ U Q k l
      · rw [indicator_of_mem hl, if_pos (show 𝒥           (Q z) ∈ _ from hl.2), (hderiv l z hl).2, hV z hQ0, im_exp_mul]
        have hang : ang Q k l z + 𝒥           V =
            ((k : ℝ) * 𝒥           V - 𝒥           (Q z) + (l : ℝ) * π) / k := by
          simp only [ang]
          field_simp
          ring
        rw [hang, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / k), abs_mul,
          abs_of_nonneg (norm_nonneg _), mul_assoc]
      · rw [indicator_of_notMem hl, if_neg (show 𝒥           (Q z) ∉ _ from fun h => hl ⟨hslit, h⟩)]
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
    refine hdom.mono' hRmeas.aestronglyMeasurable (𝓀                           fun z => ?_)
    rw [𝒩                   (hRnn z), hR]
    dsimp only
    have hs : 1 / (k : ℝ) * ∑ j : Fin k, |𝒦        (((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) -
        𝒥           (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))| ≤ 1 := by
      have h1 : ∑ j : Fin k, |𝒦        (((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) -
          𝒥           (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))| ≤ ∑ _j : Fin k, (1 : ℝ) :=
        𝓔                 fun j _ => Real.abs_sin_le_one _
      simp only [𝓡               , 𝓌               , 𝓆               , nsmul_eq_mul,
        mul_one] at h1
      calc 1 / (k : ℝ) * _ ≤ 1 / (k : ℝ) * k := by gcongr
        _ = 1 := by field_simp
    calc ‖∑ j, (z - ξ j)⁻¹‖ * _ ≤ ‖∑ j, (z - ξ j)⁻¹‖ * 1 :=
          mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ ≤ ∑ i, ‖(z - ξ i)⁻¹‖ := by
          rw [mul_one]
          exact norm_sum_le _ _
  have hlin : ∫⁻ y, gs y = ∫⁻ z in closedBall (0 : ℂ) T, 𝒢              (R z) := by
    rw [lintegral_finsetSum _ (fun l _ => hgm l)]
    simp_rw [hgint]
    have hdetm : ∀ l, Measurable fun x => 𝒢              |(F l x).det| := fun l =>
      𝕔.comp                        
        ((ContinuousLinearMap.continuous_det.measurable.comp
          (measurable_fderiv ℝ (Phi Q k l))).abs)
    have hind : ∀ l, ∫⁻ x in closedBall (0 : ℂ) T ∩ U Q k l, 𝒢              |(F l x).det| =
        ∫⁻ x in closedBall (0 : ℂ) T,
          (U Q k l).indicator (fun x => 𝒢              |(F l x).det|) x := by
      intro l
      rw [lintegral_indicator (hUo l).measurableSet,
        Measure.restrict_restrict (hUo l).measurableSet, inter_comm]
    simp_rw [hind]
    rw [← lintegral_finsetSum _ (fun l _ => (hdetm l).indicator (hUo l).measurableSet)]
    apply lintegral_congr_ae
    exact (ae_restrict_of_ae hnull).mono fun z hz => hpt z hz
  have hfin : ∫⁻ y, gs y ≠ ⊤ := by
    rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hRint (𝓀                           hRnn)]
    exact 𝓙                    
  have hgsE : ∀ᵐ y, gs y = ∑ l ∈ 𝒰            (k + 1),
      (((Phi Q k l ⁻¹' {y} ∩ (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) ∧
      gs y < ⊤ := by
    filter_upwards [ae_all_iff.2 hgae, ae_lt_top hgsm hfin] with y h1 h2
    exact ⟨𝓊                rfl fun l _ => h1 l, h2⟩
  have hmp := 𝓏.symm                                        
  have hsymm : ∀ p : ℝ × ℝ, 𝒴.symm                               p =
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    intro p
    apply 𝔡           <;> simp [𝒴                              ]
  have hae2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      gs ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = ∑ l ∈ 𝒰            (k + 1),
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
  have hsinae : ∀ᵐ θ : ℝ, 𝒦        (k * θ) ≠ 0 := by
    have hc : {θ : ℝ | 𝒦        (k * θ) = 0}.Countable := by
      refine (countable_range fun n : ℤ => (n : ℝ) * π / k).mono ?_
      intro θ hθ
      obtain ⟨n, hn⟩ := 𝔂.1                    hθ
      refine ⟨n, ?_⟩
      show (n : ℝ) * π / k = θ
      rw [div_eq_iff hkR.ne', hn]
      ring
    filter_upwards [hc.ae_notMem volume] with θ hθ
    exact hθ
  have hzeroae : ∀ θ : ℝ, ∀ᵐ h : ℝ,
      ∀ z, Q z = 0 → (𝒞           (-(θ : ℂ) * Complex.I) * z).im ≠ h := by
    intro θ
    have hc : (range fun i => (𝒞           (-(θ : ℂ) * Complex.I) * ξ i).im).Countable :=
      (finite_range _).countable
    filter_upwards [hc.ae_notMem volume] with h hh z hz heq
    obtain ⟨i, rfl⟩ := hQzero z hz
    exact hh ⟨i, heq⟩
  rw [hR.symm, 𝒶                  (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ofReal_integral_eq_lintegral_ofReal hRint (𝓀                           hRnn), ← hlin, hint]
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
    have hE : ∀ h : ℝ, ∑ l ∈ 𝒰            (k + 1),
        (((Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I} ∩
          (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) = 0 := by
      intro h
      refine Finset.sum_eq_zero fun l _ => ?_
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
    w = (‖w‖ : ℂ) * 𝒞           ((𝒵           (w.im / w.re) : ℂ) * Complex.I) := by
  have hnorm : ‖w‖ = 𝒱         (w.re ^ 2 + w.im ^ 2) := by
    rw [𝕺               , 𝒾                   ]
    ring_nf
  have hsq : 𝒱         (1 + (w.im / w.re) ^ 2) = ‖w‖ / w.re := by
    have h1 : 1 + (w.im / w.re) ^ 2 = (w.re ^ 2 + w.im ^ 2) / w.re ^ 2 := by
      field_simp [hw.ne']
    rw [h1, 𝖐             (by positivity), 𝕪            hw.le, ← hnorm]
  have hnorm_pos : 0 < ‖w‖ := by
    have : 0 < w.re ^ 2 + w.im ^ 2 := by positivity
    rw [hnorm]; exact 𝔮.2             this
  rw [𝓨                , ← 𝓥                 , ← 𝓣                 ]
  apply 𝔡          
  · simp only [𝔃             , 𝓓                , 𝓚                , 𝓵             ,
      𝔔           , 𝔖           , mul_zero, sub_zero, zero_mul, add_zero]
    rw [Real.cos_arctan, hsq]
    field_simp [hw.ne', hnorm_pos.ne']
  · simp only [𝔄             , 𝓓                , 𝓚                , 𝕏             ,
      𝔔           , 𝔖           , mul_zero, zero_mul, add_zero, mul_one]
    rw [𝖋              , hsq]
    field_simp [hw.ne', hnorm_pos.ne']
    ring

private lemma arctan_div_sqrt_eq_arcsin {h T : ℝ} (hT : 0 < T) (hh : |h| < T) :
    𝒵           (h / 𝒱         (T ^ 2 - h ^ 2)) = 𝒯           (h / T) := by
  have hsub : 0 < T ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hh]
  have hrt : 0 < 𝒱         (T ^ 2 - h ^ 2) := 𝔮.2             hsub
  have h1 : 𝒦        (𝒵           (h / 𝒱         (T ^ 2 - h ^ 2))) = h / T := by
    rw [𝖋              ]
    have hsq : 𝒱         (1 + (h / 𝒱         (T ^ 2 - h ^ 2)) ^ 2) =
        T / 𝒱         (T ^ 2 - h ^ 2) := by
      have h2 : 1 + (h / 𝒱         (T ^ 2 - h ^ 2)) ^ 2 = T ^ 2 / (T ^ 2 - h ^ 2) := by
        field_simp [hrt.ne']
        rw [𝔇            hsub.le]
        ring
      rw [h2, 𝖐             (by positivity), 𝕪            hT.le]
    rw [hsq]
    field_simp [hrt.ne', hT.ne']
  rw [← h1, Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan _).le (Real.arctan_lt_pi_div_two _).le]

private lemma abs_arctan_le_abs (t : ℝ) : |𝒵           t| ≤ |t| := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 𝒵           x ≤ x := by
    intro x hx
    have hmono : MonotoneOn (fun y => y - 𝒵           y) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_id.sub Real.continuous_arctan).continuousOn
      · intro y _
        exact ((hasDerivAt_id y).sub (𝓻                      y)).differentiableAt.differentiableWithinAt
      · intro y _
        have hd : HasDerivAt (fun z => z - 𝒵           z) (1 - 1 / (1 + y ^ 2)) y :=
          (hasDerivAt_id y).sub (𝓻                      y)
        rw [hd.deriv]
        have : 1 / (1 + y ^ 2) ≤ (1 : ℝ) := div_le_one_of_le₀ (by nlinarith) (by positivity)
        linarith
    have := hmono (Set.mem_Ici.2 le_rfl) hx hx
    simp only [𝔙               , sub_zero] at this
    linarith
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (Real.arctan_nonneg.2 ht), abs_of_nonneg ht]
    exact hnonneg t ht
  · have hnt : 0 ≤ -t := by linarith
    have hat_np : 𝒵           t ≤ 0 := by
      have h := 𝓧.monotone                      ht
      simpa [𝔙               ] using h
    rw [abs_of_nonpos hat_np, abs_of_nonpos ht, ← Real.arctan_neg]
    exact hnonneg (-t) hnt

private lemma integral_arcsin_abs_div {T : ℝ} (hT : 0 < T) :
    ∫ h in Set.Ioo (-T) T, 𝒯           (|h| / T) = (π - 2) * T := by
  rw [𝖝                                   č                          ,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hcont : Continuous (fun h : ℝ => 𝒯           (|h| / T)) :=
    𝓎.comp                      (continuous_abs.div_const T)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)]
  have hleft : ∫ h in (-T)..0, 𝒯           (|h| / T) = ∫ h in (0 : ℝ)..T, 𝒯           (|h| / T) := by
    have := intervalIntegral.integral_comp_neg
      (f := fun h : ℝ => 𝒯           (|h| / T)) (a := -T) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg] at this
    exact this
  rw [hleft, ← two_mul]
  have heq : ∫ h in (0 : ℝ)..T, 𝒯           (|h| / T) = ∫ h in (0 : ℝ)..T, 𝒯           (h / T) := by
    apply intervalIntegral.integral_congr
    intro h hh
    rw [𝔎              hT.le] at hh
    dsimp only
    rw [abs_of_nonneg hh.1]
  rw [heq]
  let F : ℝ → ℝ := fun h => h * 𝒯           (h / T) + T * 𝒱         (1 - (h / T) ^ 2)
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := by
    have h1 : Continuous F :=
      (continuous_id.mul (𝓎.comp                      (continuous_id.div_const T))).add
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.sub ((continuous_id.div_const T).pow 2))))
    exact h1.continuousOn
  have hF_deriv : ∀ h ∈ Set.Ioo 0 T, HasDerivAt F (𝒯           (h / T)) h := by
    intro h hh
    have hsub : 0 < 1 - (h / T) ^ 2 := by
      have hlt : h / T < 1 := (div_lt_one hT).2 hh.2
      have hpos : 0 < h / T := div_pos hh.1 hT
      nlinarith
    have hd1 : HasDerivAt (fun x => x / T) (1 / T) h := by
      simpa using (hasDerivAt_id h).div_const T
    have hd_arcsin : HasDerivAt (fun x => 𝒯           (x / T))
        (1 / 𝒱         (1 - (h / T) ^ 2) * (1 / T)) h :=
      (Real.hasDerivAt_arcsin (by
        have hpos : 0 < h / T := div_pos hh.1 hT
        linarith) (by
        have hlt : h / T < 1 := (div_lt_one hT).2 hh.2
        linarith)).comp h hd1
    have hd_left : HasDerivAt (fun x => x * 𝒯           (x / T))
        (1 * 𝒯           (h / T) + h * (1 / 𝒱         (1 - (h / T) ^ 2) * (1 / T))) h :=
      (hasDerivAt_id h).fun_mul hd_arcsin
    have hd_sq : HasDerivAt (fun x => 1 - (x / T) ^ 2) (0 - 2 * (h / T) ^ (2 - 1) * (1 / T)) h :=
      (hasDerivAt_const h (1 : ℝ)).fun_sub (hd1.pow 2)
    have hd_sqrt : HasDerivAt (fun x => 𝒱         (1 - (x / T) ^ 2))
        ((0 - 2 * (h / T) ^ (2 - 1) * (1 / T)) / (2 * 𝒱         (1 - (h / T) ^ 2))) h :=
      hd_sq.sqrt hsub.ne'
    have hd_right : HasDerivAt (fun x => T * 𝒱         (1 - (x / T) ^ 2))
        (T * ((0 - 2 * (h / T) ^ (2 - 1) * (1 / T)) / (2 * 𝒱         (1 - (h / T) ^ 2)))) h :=
      hd_sqrt.const_mul T
    have hd_tot := hd_left.fun_add hd_right
    have hrt_ne : 𝒱         (1 - (h / T) ^ 2) ≠ 0 := (𝔮.2             hsub).ne'
    refine hd_tot.congr_deriv ?_
    have hpow1 : (h / T) ^ (2 - 1) = h / T := pow_one _
    rw [hpow1]
    field_simp [hT.ne', hrt_ne]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF_cont hF_deriv
    ((𝓎.comp                      (continuous_id.div_const T)).intervalIntegrable 0 T)
  rw [hFTC]
  simp only [F, div_self hT.ne', one_pow, sub_self, Real.sqrt_zero, mul_zero, add_zero,
    zero_div, Real.arcsin_zero, Real.arcsin_one]
  norm_num
  ring

private lemma int_mul_pi_mem_Ioo_finite (a b : ℝ) :
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b}).Finite := by
  have hpi : (0 : ℝ) < π := 𝔑          
  have hsub : {j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b} ⊆
      Set.Icc (𝕩         (a / π)) (ĭ        (b / π)) := by
    intro j hj
    constructor
    · have h1 : (𝕩         (a / π) : ℝ) < (j : ℝ) :=
        lt_of_le_of_lt (𝕯            (a / π)) ((div_lt_iff₀ hpi).2 hj.1)
      exact (Đ           (R := ℝ).1 h1).le
    · have h2 : (j : ℝ) < (ĭ        (b / π) : ℝ) :=
        lt_of_lt_of_le ((lt_div_iff₀ hpi).2 hj.2) (Int.le_ceil (b / π))
      exact (Đ           (R := ℝ).1 h2).le
  exact (Set.finite_Icc _ _).subset hsub

private lemma ncard_int_mul_pi_eq_tsum (a b : ℝ) :
    (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b}).ncard : ℝ≥0∞) =
    ∑' j : ℤ, if (j : ℝ) * π ∈ Set.Ioo a b then (1 : ℝ≥0∞) else 0 := by
  let S : Set ℤ := {j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b}
  have hSfin := int_mul_pi_mem_Ioo_finite a b
  rw [tsum_eq_sum (s := hSfin.toFinset)]
  · have hsum : ∑ j ∈ hSfin.toFinset, (if (j : ℝ) * π ∈ Set.Ioo a b then (1 : ℝ≥0∞) else 0) =
        ∑ _j ∈ hSfin.toFinset, (1 : ℝ≥0∞) := by
      refine 𝓊                rfl fun j hj => ?_
      have hjS : (j : ℝ) * π ∈ Set.Ioo a b := (𝔍                       hSfin).1 hj
      rw [if_pos hjS]
    rw [hsum, 𝓡               , nsmul_eq_mul, mul_one, 𝕙                          S hSfin]
  · intro j hj
    have hjS : ¬ ((j : ℝ) * π ∈ Set.Ioo a b) := fun h => hj ((𝔍                       hSfin).2 h)
    rw [if_neg hjS]

private lemma measurable_lattice_count {n : ℕ} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Measurable (fun p : ℝ × ℝ =>
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * p.1 + u p.2) ((n : ℝ) * p.1 + v p.2)}).ncard : ℝ≥0∞)) := by
  have heq : (fun p : ℝ × ℝ =>
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * p.1 + u p.2) ((n : ℝ) * p.1 + v p.2)}).ncard : ℝ≥0∞)) =
      fun p : ℝ × ℝ => ∑' j : ℤ, 𝕣            
        {q : ℝ × ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * q.1 + u q.2) ((n : ℝ) * q.1 + v q.2)}
        (fun _ => (1 : ℝ≥0∞)) p := by
    ext p
    rw [ncard_int_mul_pi_eq_tsum]
    congr 1; ext j
    simp only [𝕼                  , 𝓂                ]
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
      𝒢              (v - u) := by
  have hnR : (0 : ℝ) < (n : ℝ) := 𝔉.2            hn
  have hpi : (0 : ℝ) < π := 𝔑          
  have hpt : ∀ θ : ℝ,
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + u) ((n : ℝ) * θ + v)}).ncard : ℝ≥0∞) =
      ∑' j : ℤ, 𝕣            
        {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)}
        (fun _ => (1 : ℝ≥0∞)) θ := by
    intro θ
    rw [ncard_int_mul_pi_eq_tsum]
    congr 1; ext j
    simp only [𝕼                  , 𝓂                ]
  simp_rw [hpt]
  rw [Ą                           ]
  · have hterm : ∀ j : ℤ,
        ∫⁻ θ in Set.Ioo (0 : ℝ) π,
          𝕣             {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)}
            (fun _ => (1 : ℝ≥0∞)) θ =
        𝒢              ((n : ℝ)⁻¹) *
          volume (Set.Ico (0 : ℝ) ((n : ℝ) * π) ∩ Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) := by
      intro j
      have hset : {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)} =
          (fun t : ℝ => (n : ℝ) * t) ⁻¹' Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u) := by
        ext t
        simp only [𝓂                , 𝓹          , 𝔀               ]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset, Ĉ                                 (measurableSet_Ioo.preimage (measurable_const_mul _))]
      simp only [𝔫                            , one_mul, Measure.restrict_apply_univ,
        Measure.restrict_apply (measurableSet_Ioo.preimage (measurable_const_mul _))]
      have hpre : Set.Ioo (0 : ℝ) π =
          (fun t : ℝ => (n : ℝ) * t) ⁻¹' Set.Ioo (0 : ℝ) ((n : ℝ) * π) := by
        ext t
        simp only [𝓹          , 𝔀               ]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨mul_pos hnR h1, mul_lt_mul_of_pos_left h2 hnR⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(mul_pos_iff_of_pos_left hnR).1 h1, (mul_lt_mul_iff_right₀ hnR).1 h2⟩
      rw [hpre, 𝕘             , ← Set.preimage_inter, Real.volume_preimage_mul_left hnR.ne']
      rw [abs_of_pos (inv_pos.2 hnR)]
      congr 1
      apply Ă                          
      have hnull : (Set.Ioo (0 : ℝ) ((n : ℝ) * π) : Set ℝ) =ᵐ[volume]
          Set.Ico (0 : ℝ) ((n : ℝ) * π) := Ď                          
      filter_upwards [hnull] with x hx
      exact propext (and_congr_left' (eq_iff_iff.1 hx))
    simp_rw [hterm]
    rw [Ľ                    ]
    have hsplit : ∀ j : ℤ,
        volume (Set.Ico (0 : ℝ) ((n : ℝ) * π) ∩ Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) =
        ∑ r ∈ 𝒰            n,
          volume (Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) ∩
            Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) := by
      intro j
      have hunion : Set.Ico (0 : ℝ) ((n : ℝ) * π) =
          ⋃ r ∈ 𝒰            n, Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) := by
        ext x
        simp only [𝕷          , 𝕗             , 𝓋               , exists_prop]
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
      rw [hunion, Set.iUnion₂_inter, ă                                   ]
      · intro r₁ _ r₂ _ hne
        apply Disjoint.mono 𝒽                     𝒽                    
        rw [𝓭                ]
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
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp_rw [Finset.sum_cons, ľ               , ih]
    rw [htsum_sum]
    have hinner : ∀ r ∈ 𝒰            n,
        ∑' j : ℤ, volume (Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) ∩
          Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) = 𝒢              (v - u) := by
      intro r _
      have hshift : ∀ j : ℤ,
          volume (Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) ∩
            Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) =
          volume (Set.Ico ((((r : ℤ) - j : ℤ) : ℝ) * π) (((((r : ℤ) - j : ℤ) : ℝ) + 1) * π) ∩
            Set.Ioo (-v) (-u)) := by
        intro j
        rw [← Ā                                  volume ((j : ℝ) * π)]
        congr 1
        ext x
        simp only [𝔀               , 𝔒                , 𝕷          , 𝓹          , Int.cast_sub,
          𝕌               ]
        constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      simp_rw [hshift]
      have heq_tsum :
          (∑' j : ℤ, volume (Set.Ico ((((r : ℤ) - j : ℤ) : ℝ) * π)
            (((((r : ℤ) - j : ℤ) : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u))) =
          ∑' k : ℤ, volume (Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u)) :=
        Equiv.tsum_eq (Equiv.subLeft (r : ℤ))
          (fun k : ℤ => volume (Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u)))
      rw [heq_tsum, ← ā                           ]
      · have hcov : (⋃ k : ℤ, Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u)) =
            Set.Ioo (-v) (-u) := by
          rw [← Set.iUnion_inter]
          have huniv : (⋃ k : ℤ, Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π)) = Ĭ        := by
            ext x
            simp only [𝕗             , 𝕷          , Set.mem_univ, iff_true]
            refine ⟨𝕩         (x / π), ?_, ?_⟩
            · exact (le_div_iff₀ hpi).1 (𝕯            (x / π))
            · exact (div_lt_iff₀ hpi).1 (𝕹                    (x / π))
          rw [huniv, Set.univ_inter]
        rw [hcov, 𝓜              ]
        ring_nf
      · intro k₁ k₂ hne
        apply Disjoint.mono 𝒽                     𝒽                    
        rw [𝓭                ]
        intro x hx₁ hx₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) := by exact_mod_cast 𝖀.2                  hlt
          nlinarith [hx₁.2, hx₂.1]
        · have : ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ) := by exact_mod_cast 𝖀.2                  hgt
          nlinarith [hx₂.2, hx₁.1]
      · intro k
        exact measurableSet_Ico.inter measurableSet_Ioo
    rw [𝓊                rfl hinner, 𝓡               , Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc, ← 𝕛                     , ← 𝒶                  (by positivity)]
    rw [inv_mul_cancel₀ hnR.ne', 𝔭                 , one_mul]
  · intro j
    have hset : {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)} =
        (fun t : ℝ => (n : ℝ) * t) ⁻¹' Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u) := by
      ext t
      simp only [𝓂                , 𝓹          , 𝔀               ]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset]
    exact (measurable_const.indicator (measurableSet_Ioo.preimage (measurable_const_mul _))).aemeasurable

private noncomputable def imPoly (q : ℂ[X]) : ℝ[X] :=
  ∑ j ∈ 𝒰            (q.natDegree + 1), 𝓪            (q.coeff j).im * 𝔨            ^ j

private lemma imPoly_eval (q : ℂ[X]) (x : ℝ) : (imPoly q).eval x = (q.eval (x : ℂ)).im := by
  rw [imPoly, Ġ                        , 𝔱                           , Complex.im_sum]
  refine 𝓊                rfl fun j _ => ?_
  simp only [ğ                  , ģ                , Ğ                  , Ģ                ,
    ← Ő                 , 𝔄             , 𝓓                , 𝓚                , mul_zero, zero_add]

private lemma imPoly_natDegree_le (q : ℂ[X]) : (imPoly q).natDegree ≤ q.natDegree := by
  rw [imPoly]
  refine (ē                           _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨ď           _, fun j hj => ?_⟩
  exact (ė                                   _ _).trans (Nat.lt_succ_iff.1 (𝓋.1                hj))

private lemma imPoly_coeff (q : ℂ[X]) {j : ℕ} (hj : j ≤ q.natDegree) :
    (imPoly q).coeff j = (q.coeff j).im := by
  rw [imPoly, Ĝ                         ]
  simp_rw [ħ                           ]
  rw [Finset.sum_ite_eq (𝒰            (q.natDegree + 1)) j]
  simp [𝓋.2                (Nat.lt_succ_of_le hj)]

private lemma scaled_deriv_props {n k : ℕ} (hkn : k + 2 ≤ n) {G : ℂ[X]}
    (hmon : G.Monic) (hdeg : G.natDegree = n) (hcoef : G.coeff (n - 1) = 0) :
    let P := 𝓪            (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)
    P.Monic ∧ P.natDegree = n - k ∧ P.coeff (n - k - 1) = 0 := by
  intro P
  have hk_le : k ≤ n := by omega
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (𝔦.2                     hk_le).ne'
  have hP_coeff : ∀ j : ℕ, P.coeff j =
      (n.descFactorial k : ℂ)⁻¹ * (((j + k).descFactorial k : ℂ) * G.coeff (j + k)) := by
    intro j
    simp only [P, Ĩ                     , ĥ                                  ]
    ring
  have hP_top : P.coeff (n - k) = 1 := by
    rw [hP_coeff (n - k), 𝔏                  hk_le]
    have hGn : G.coeff n = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    rw [hGn, mul_one, inv_mul_cancel₀ hdf_ne]
  have hP_above : ∀ j : ℕ, n - k < j → P.coeff j = 0 := by
    intro j hj
    rw [hP_coeff j]
    have hgt : G.natDegree < j + k := by omega
    rw [Ħ                                        hgt, mul_zero, mul_zero]
  have hP_deg : P.natDegree = n - k := by
    apply le_antisymm
    · rw [Ĕ                                        ]
      exact hP_above
    · exact ě                                  (by rw [hP_top]; exact one_ne_zero)
  have hP_mon : P.Monic := by
    rw [Ī               , 𝕐                      , hP_deg, hP_top]
  have hP_pred : P.coeff (n - k - 1) = 0 := by
    rw [hP_coeff (n - k - 1)]
    have hidx : n - k - 1 + k = n - 1 := by omega
    rw [hidx, hcoef, mul_zero, mul_zero]
  exact ⟨hP_mon, hP_deg, hP_pred⟩

private noncomputable def sliceIm (P : ℂ[X]) (k : ℕ) (θ h x : ℝ) : ℝ :=
  (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
    P.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im

private lemma continuous_sliceIm (P : ℂ[X]) (k : ℕ) :
    Continuous (fun t : (ℝ × ℝ) × ℝ => sliceIm P k t.1.1 t.1.2 t.2) := by
  have h1 : Continuous (fun t : (ℝ × ℝ) × ℝ =>
      𝒞           ((k : ℂ) * (t.1.1 : ℂ) * Complex.I)) :=
    𝔗.comp                     
      ((continuous_const.mul (𝓈.comp                        
        (continuous_fst.comp continuous_fst))).mul continuous_const)
  have h2 : Continuous (fun t : (ℝ × ℝ) × ℝ =>
      𝒞           ((t.1.1 : ℂ) * Complex.I) *
        ((t.2 : ℂ) + (t.1.2 : ℂ) * Complex.I)) :=
    (𝔗.comp                     
      ((𝓈.comp                         (continuous_fst.comp continuous_fst)).mul
        continuous_const)).mul
      ((𝓈.comp                         continuous_snd).add
        ((𝓈.comp                         (continuous_snd.comp continuous_fst)).mul
          continuous_const))
  exact 𝕡.comp                     (h1.mul (P.continuous_aeval.comp h2))

private lemma slice_zeros_finite_and_card {n k : ℕ} (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (θ h : ℝ)
    (hsin : 𝒦        ((n : ℝ) * θ) ≠ 0) :
    ({x : ℝ | sliceIm P k θ h x = 0}).Finite ∧
    ({x : ℝ | sliceIm P k θ h x = 0}).ncard ≤ n - k := by
  let L : ℂ[X] := 𝓪            (𝒞           ((θ : ℂ) * Complex.I)) *
    (𝔨            + 𝓪            ((h : ℂ) * Complex.I))
  let q : ℂ[X] := 𝓪            (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I)) * P.comp L
  have hL_deg : L.natDegree = 1 := by
    have h2 : (𝔨            + 𝓪            ((h : ℂ) * Complex.I)).natDegree = 1 :=
      Ė                            _
    rw [𝔹                          (𝓯                   _), h2]
  have hL_lc : L.leadingCoeff = 𝒞           ((θ : ℂ) * Complex.I) := by
    have h1 : (𝔨            + 𝓪            ((h : ℂ) * Complex.I)).Monic :=
      Ę                        _
    rw [𝔴                          , 𝕄                        , h1.leadingCoeff, mul_one]
  have hcomp_deg : (P.comp L).natDegree = n - k := by
    rw [ĕ                        , hdeg, hL_deg, mul_one]
  have hcomp_lc : (P.comp L).leadingCoeff = (𝒞           ((θ : ℂ) * Complex.I)) ^ (n - k) := by
    rw [Ě                            (by rw [hL_deg]; omega), hmon.leadingCoeff, one_mul,
      hdeg, hL_lc]
  have hq_deg : q.natDegree = n - k := by
    rw [𝔹                          (𝓯                   _), hcomp_deg]
  have hq_top : q.coeff (n - k) = 𝒞           ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← hq_deg, ← 𝕐                      , 𝔴                          , 𝕄                        ,
      hcomp_lc, ← 𝓉                  , ← 𝓅              ]
    congr 1
    have hkm : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by
      exact_mod_cast 𝔓                 (by omega : k ≤ n)
    push_cast
    linear_combination (θ : ℂ) * Complex.I * hkm
  have him_eval : ∀ x : ℝ, (imPoly q).eval x = sliceIm P k θ h x := by
    intro x
    rw [imPoly_eval]
    simp [sliceIm, q, L, ġ                   ]
  have him_ne : imPoly q ≠ 0 := by
    intro h0
    have hc : (imPoly q).coeff (n - k) = 0 := by rw [h0, Ĥ                    ]
    rw [imPoly_coeff q (by rw [hq_deg]), hq_top, 𝓗                          ] at hc
    exact hsin hc
  have hsub : {x : ℝ | sliceIm P k θ h x = 0} ⊆ ((imPoly q).roots.toFinset : Set ℝ) := by
    intro x hx
    simp only [Finset.mem_coe, Ĳ                    , ę                    him_ne,
      ī.def                ]
    rw [him_eval]
    exact hx
  have hfin : ({x : ℝ | sliceIm P k θ h x = 0}).Finite :=
    ((imPoly q).roots.toFinset.finite_toSet).subset hsub
  refine ⟨hfin, ?_⟩
  calc
    ({x : ℝ | sliceIm P k θ h x = 0}).ncard
        ≤ ((imPoly q).roots.toFinset : Set ℝ).ncard :=
      𝔲                  hsub (imPoly q).roots.toFinset.finite_toSet
    _ = (imPoly q).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (imPoly q).roots.card := Į                         _
    _ ≤ (imPoly q).natDegree := ĩ                      _
    _ ≤ q.natDegree := imPoly_natDegree_le q
    _ = n - k := hq_deg

private lemma ae_sin_nat_mul_ne_zero {n : ℕ} (hn : 0 < n) :
    ∀ᵐ θ : ℝ ∂volume, 𝒦        ((n : ℝ) * θ) ≠ 0 := by
  have hnR : (n : ℝ) ≠ 0 := 𝒸.2                hn.ne'
  have hset : {θ : ℝ | ¬ 𝒦        ((n : ℝ) * θ) ≠ 0} =
      𝖉         (fun j : ℤ => (j : ℝ) * π / (n : ℝ)) := by
    ext θ
    simp only [𝓂                , not_not, 𝔂                   , Set.mem_range]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, by field_simp [hnR]; linarith⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, by field_simp [hnR] at hj; linarith⟩
  rw [Č                   , hset]
  exact (Set.countable_range _).measure_zero volume

private lemma isCompact_disk_zeros_tuple (P : ℂ[X]) (k : ℕ) (T : ℝ) (r M q : ℕ) :
    IsCompact {u : (ℝ × ℝ) × (Fin r → ℝ) |
      |u.1.1| ≤ (M : ℝ) ∧ |u.1.2| ≤ (M : ℝ) ∧ (∀ i : Fin r, |u.2 i| ≤ T) ∧
      (∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j) ∧
      (∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2)} := by
  let B : Set ((ℝ × ℝ) × (Fin r → ℝ)) :=
    (Set.Icc (-(M : ℝ)) (M : ℝ) ×ˢ Set.Icc (-(M : ℝ)) (M : ℝ)) ×ˢ
      Set.pi Ĭ        (fun _ : Fin r => Set.Icc (-T) T)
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
    rw [𝕂                ]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_abs.comp ((continuous_apply i).comp continuous_snd)) continuous_const
  have hc4 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) |
      ∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j} := by
    simp_rw [𝕂                ]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (((continuous_apply i).comp continuous_snd).add continuous_const)
      ((continuous_apply j).comp continuous_snd)
  have hc5 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) |
      ∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2} := by
    rw [𝕂                ]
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
      if 𝒦        ((n : ℝ) * p.1) ≠ 0 then
        (({x : ℝ | sliceIm P k p.1 p.2 x = 0 ∧ x ^ 2 + p.2 ^ 2 ≤ T ^ 2}).ncard : ℕ)
      else 0) := by
  let g : ℝ × ℝ → ℕ := fun p =>
    if 𝒦        ((n : ℝ) * p.1) ≠ 0 then
      ({x : ℝ | sliceIm P k p.1 p.2 x = 0 ∧ x ^ 2 + p.2 ^ 2 ≤ T ^ 2}).ncard
    else 0
  have hge : ∀ r : ℕ, MeasurableSet {p : ℝ × ℝ | r ≤ g p} := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp only [ď          , Set.ofPred_true]; exact MeasurableSet.univ
    · let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | 𝒦        ((n : ℝ) * p.1) ≠ 0}
      have hA_meas : MeasurableSet A :=
        (isClosed_eq (Real.continuous_sin.comp (continuous_const.mul continuous_fst))
          continuous_const).isOpen_compl.measurableSet
      let K : ℕ → ℕ → Set ((ℝ × ℝ) × (Fin r → ℝ)) := fun M q =>
        {u | |u.1.1| ≤ (M : ℝ) ∧ |u.1.2| ≤ (M : ℝ) ∧ (∀ i : Fin r, |u.2 i| ≤ T) ∧
          (∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j) ∧
          (∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2)}
      have heq : {p : ℝ × ℝ | r ≤ g p} = A ∩ ⋃ M : ℕ, ⋃ q : ℕ, Prod.fst '' K M q := by
        ext p
        simp only [𝓂                , 𝔒                , 𝕗             , 𝖔            , A, g]
        constructor
        · intro hgp
          have hsin : 𝒦        ((n : ℝ) * p.1) ≠ 0 := by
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
            rwa [← 𝕙                          S hSfin]
          let e := hSfin.toFinset.orderIsoOfFin rfl
          let x : Fin r → ℝ := fun i => (e ⟨i.1, lt_of_lt_of_le i.2 hcard⟩).1
          have hx_mono : StrictMono x := fun i j hij => e.strictMono (by exact hij)
          have hx_mem : ∀ i : Fin r, x i ∈ S := fun i =>
            (𝔍                       hSfin).1 (e ⟨i.1, lt_of_lt_of_le i.2 hcard⟩).2
          obtain ⟨M, hM⟩ := exists_nat_ge (max |p.1| |p.2|)
          have hgap : ∃ q : ℕ, ∀ i j : Fin r, i < j → x i + 1 / ((q : ℝ) + 1) ≤ x j := by
            by_cases hpair : ∃ i j : Fin r, i < j
            · let P_fin : Finset (Fin r × Fin r) :=
                𝕁.filter           (fun ij => ij.1 < ij.2)
              have hne : P_fin.Nonempty := by
                rcases hpair with ⟨i, j, hij⟩
                exact ⟨(i, j), 𝔰.2                 ⟨𝕆               _, hij⟩⟩
              let δ : ℝ := P_fin.inf' hne (fun ij => x ij.2 - x ij.1)
              have hδ_pos : 0 < δ := by
                rw [Finset.lt_inf'_iff]
                intro ij hij
                have hlt : ij.1 < ij.2 := (𝔰.1                 hij).2
                linarith [hx_mono hlt]
              obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ_pos
              refine ⟨q, fun i j hij => ?_⟩
              have hle : δ ≤ x j - x i :=
                Finset.inf'_le (fun ij : Fin r × Fin r => x ij.2 - x ij.1)
                  (𝔰.2                 ⟨𝕆               (i, j), hij⟩)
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
          have hinj : 𝕫                  x := by
            intro i j hij
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hu.2.2.2.1 i j hlt
              have hpos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
              linarith
            · have := hu.2.2.2.1 j i hgt
              have hpos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
              linarith
          have hsub : 𝖉         x ⊆ S := by
            rintro _ ⟨i, rfl⟩
            exact hu.2.2.2.2 i
          calc
            r = ļ            (Fin r) := (𝓆                r).symm
            _ = (𝖉         x).ncard := by
              rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
            _ ≤ S.ncard := 𝔲                  hsub hSfin
      rw [heq]
      exact hA_meas.inter (MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun q =>
        ((isCompact_disk_zeros_tuple P k T r M q).image continuous_fst).isClosed.measurableSet)
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun r _ => ?_
  have heq : g ⁻¹' {r} = {p : ℝ × ℝ | r ≤ g p} \ {p : ℝ × ℝ | r + 1 ≤ g p} := by
    ext p
    simp only [𝔀               , 𝔤                    , 𝔯            , 𝓂                ]
    omega
  rw [heq]
  exact (hge r).diff (hge (r + 1))

private lemma arctan_perturbation_deriv {u : ℝ → ℂ} {u' : ℂ} {x B : ℝ}
    (hu_deriv : HasDerivAt u u' x) (hu_re : 1 / 2 ≤ (u x).re) (hB : 0 ≤ B)
    (hu'_bound : ‖u'‖ ≤ B) :
    ∃ δ' : ℝ, HasDerivAt (fun t => 𝒵           ((u t).im / (u t).re)) δ' x ∧ |δ'| ≤ 2 * B := by
  have hre_pos : 0 < (u x).re := by linarith
  have hu_norm : 1 / 2 ≤ ‖u x‖ := le_trans hu_re (𝓲                  (u x))
  have hun_pos : 0 < ‖u x‖ := by linarith
  have hu_re_deriv : HasDerivAt (fun t => (u t).re) u'.re x :=
    𝕕.hasFDerivAt.comp_hasDerivAt             x hu_deriv
  have hu_im_deriv : HasDerivAt (fun t => (u t).im) u'.im x :=
    𝔩.hasFDerivAt.comp_hasDerivAt             x hu_deriv
  have hdiv_deriv : HasDerivAt (fun t => (u t).im / (u t).re)
      ((u'.im * (u x).re - (u x).im * u'.re) / (u x).re ^ 2) x :=
    hu_im_deriv.div hu_re_deriv hre_pos.ne'
  have hδ_deriv : HasDerivAt (fun t => 𝒵           ((u t).im / (u t).re))
      (1 / (1 + ((u x).im / (u x).re) ^ 2) *
        ((u'.im * (u x).re - (u x).im * u'.re) / (u x).re ^ 2)) x :=
    (𝓻                      _).comp x hdiv_deriv
  let δ' : ℝ := (u'.im * (u x).re - (u x).im * u'.re) / ((u x).re ^ 2 + (u x).im ^ 2)
  have hδ_deriv' : HasDerivAt (fun t => 𝒵           ((u t).im / (u t).re)) δ' x := by
    convert hδ_deriv using 1
    have hden : (u x).re ^ 2 + (u x).im ^ 2 ≠ 0 := by positivity
    simp only [δ']
    field_simp [hre_pos.ne', hden]
  have hδ'_bound : |δ'| ≤ 2 * B := by
    have hsq_norm : (u x).re ^ 2 + (u x).im ^ 2 = ‖u x‖ ^ 2 := by
      rw [𝔚              , 𝒾                   ]; ring
    have hnum : |u'.im * (u x).re - (u x).im * u'.re| ≤ ‖u'‖ * ‖u x‖ := by
      have him_eq : u'.im * (u x).re - (u x).im * u'.re = (u' * starRingEnd ℂ (u x)).im := by
        simp [𝔄             ]; ring
      rw [him_eq]
      calc
        |(u' * starRingEnd ℂ (u x)).im| ≤ ‖u' * starRingEnd ℂ (u x)‖ := 𝕜                      _
        _ = ‖u'‖ * ‖u x‖ := by rw [norm_mul, 𝓍                ]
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
    (hgt : ∀ x : ℝ, x₀ < x → T < 𝒱         (x ^ 2 + h ^ 2))
    (hderiv : ∀ x : ℝ, x₀ < x →
      ∃ d : ℝ, HasDerivAt Φ d x ∧
        |d - (-mR * h / (x ^ 2 + h ^ 2))| ≤ 2 * mR * A / (𝒱         (x ^ 2 + h ^ 2)) ^ 3) :
    𝖊         Φ (Set.Ioi x₀) := by
  have hdom : ∀ x ∈ Set.Ioi x₀,
      2 * mR * A / (𝒱         (x ^ 2 + h ^ 2)) ^ 3 < mR * |h| / (x ^ 2 + h ^ 2) := by
    intro x hx
    have hrT : T < 𝒱         (x ^ 2 + h ^ 2) := hgt x hx
    have hr_pos : 0 < 𝒱         (x ^ 2 + h ^ 2) := lt_trans hT hrT
    have hr_sq : (𝒱         (x ^ 2 + h ^ 2)) ^ 2 = x ^ 2 + h ^ 2 := 𝔇            (by positivity)
    have h1 : 2 * mR * A / (𝒱         (x ^ 2 + h ^ 2)) ^ 3 <
        2 * mR * A / (T * (𝒱         (x ^ 2 + h ^ 2)) ^ 2) := by
      apply div_lt_div_of_pos_left (by positivity) (by positivity)
      calc
        T * (𝒱         (x ^ 2 + h ^ 2)) ^ 2 <
            𝒱         (x ^ 2 + h ^ 2) * (𝒱         (x ^ 2 + h ^ 2)) ^ 2 :=
          mul_lt_mul_of_pos_right hrT (by positivity)
        _ = (𝒱         (x ^ 2 + h ^ 2)) ^ 3 := by ring
    have h2 : 2 * mR * A / (T * (𝒱         (x ^ 2 + h ^ 2)) ^ 2) < mR * |h| / (x ^ 2 + h ^ 2) := by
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
    (hz1 : 1 ≤ ‖𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖) :
    let z : ℝ → ℂ := fun t => 𝒞           ((θ : ℂ) * Complex.I) * ((t : ℂ) + (h : ℂ) * Complex.I)
    let A : ℝ := (∑ j ∈ 𝒰            (m - 1), ‖P.coeff j‖) + 1
    ∃ u' : ℂ,
      HasDerivAt (fun t : ℝ => (1 : ℂ) + ∑ j ∈ 𝒰            (m - 1), P.coeff j * (z t)⁻¹ ^ (m - j)) u' x ∧
      ‖u'‖ ≤ (m : ℝ) * A / ‖z x‖ ^ 3 := by
  intro z A
  have hzne : z x ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hz_deriv : HasDerivAt z (𝒞           ((θ : ℂ) * Complex.I)) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (h : ℂ) * Complex.I) 1 x := by
      simpa using (𝓷.hasDerivAt                 (x := x)).add_const ((h : ℂ) * Complex.I)
    simpa using h1.const_mul (𝒞           ((θ : ℂ) * Complex.I))
  have hz_inv_deriv : HasDerivAt (fun t : ℝ => (z t)⁻¹)
      (-(𝒞           ((θ : ℂ) * Complex.I)) / (z x) ^ 2) x :=
    hz_deriv.inv hzne
  let u' : ℂ := ∑ j ∈ 𝒰            (m - 1),
    P.coeff j * (((m - j : ℕ) : ℂ) * (z x)⁻¹ ^ (m - j - 1) *
      (-(𝒞           ((θ : ℂ) * Complex.I)) / (z x) ^ 2))
  have hE_deriv : HasDerivAt (fun t : ℝ => ∑ j ∈ 𝒰            (m - 1), P.coeff j * (z t)⁻¹ ^ (m - j)) u' x :=
    HasDerivAt.fun_sum (u := 𝒰            (m - 1))
      (fun j _ => (hz_inv_deriv.pow (m - j)).const_mul (P.coeff j))
  refine ⟨u', hE_deriv.const_add (1 : ℂ), ?_⟩
  have h1 : ‖u'‖ ≤ ∑ j ∈ 𝒰            (m - 1), ‖P.coeff j‖ * ((m : ℝ) / ‖z x‖ ^ 3) := by
    refine (norm_sum_le _ _).trans (𝓔                 fun j hj => ?_)
    have hj_lt : j < m - 1 := 𝓋.1                hj
    have hle_m : ((m - j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m j
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_neg, 𝒬                            ,
      norm_pow, norm_pow, norm_inv, 𝓒                   ]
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
        mul_le_mul_of_nonneg_left (mul_le_mul hle_m hinv_le (by positivity) (𝔣               m)) (norm_nonneg _)
      _ = ‖P.coeff j‖ * ((m : ℝ) / ‖z x‖ ^ 3) := by ring
  rw [← 𝖇             ] at h1
  calc
    ‖u'‖ ≤ (∑ j ∈ 𝒰            (m - 1), ‖P.coeff j‖) * ((m : ℝ) / ‖z x‖ ^ 3) := h1
    _ ≤ A * ((m : ℝ) / ‖z x‖ ^ 3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (m : ℝ) * A / ‖z x‖ ^ 3 := by ring

private lemma right_ray_zeros_le {n k : ℕ} (_hk : 1 ≤ k) (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (hpred : P.coeff (n - k - 1) = 0)
    {T : ℝ} (hT1 : 1 ≤ T)
    (hAT : (∑ j ∈ 𝒰            (n - k - 1), ‖P.coeff j‖) + 1 ≤ T ^ 2 / 2)
    {θ h : ℝ}
    (hh_lo : 2 * ((∑ j ∈ 𝒰            (n - k - 1), ‖P.coeff j‖) + 1) / T < |h|)
    (hh_hi : |h| < T) :
    let m := n - k
    let A := (∑ j ∈ 𝒰            (m - 1), ‖P.coeff j‖) + 1
    let uP := min 0 ((m : ℝ) * 𝒯           (h / T)) - 2 * A / T ^ 2
    let vP := max 0 ((m : ℝ) * 𝒯           (h / T)) + 2 * A / T ^ 2
    ({x : ℝ | sliceIm P k θ h x = 0 ∧ 𝒱         (T ^ 2 - h ^ 2) < x}).ncard ≤
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uP) ((n : ℝ) * θ + vP)}).ncard := by
  intro m A uP vP
  have hT_pos : 0 < T := by linarith
  have hm_ge2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hA_ge1 : 1 ≤ A := by
    have : 0 ≤ ∑ j ∈ 𝒰            (m - 1), ‖P.coeff j‖ := 𝔐                 fun _ _ => norm_nonneg _
    linarith
  have hA_pos : 0 < A := by linarith
  have hsubT : 0 < T ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hh_hi]
  let x₀ : ℝ := 𝒱         (T ^ 2 - h ^ 2)
  have hx₀_pos : 0 < x₀ := 𝔮.2             hsubT
  let z : ℝ → ℂ := fun x => 𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
  let E : ℝ → ℂ := fun x => ∑ j ∈ 𝒰            (m - 1), P.coeff j * (z x)⁻¹ ^ (m - j)
  let u : ℝ → ℂ := fun x => 1 + E x
  let Φ : ℝ → ℝ := fun x =>
    (n : ℝ) * θ + (m : ℝ) * 𝒵           (h / x) + 𝒵           ((u x).im / (u x).re)
  have hz_norm : ∀ x : ℝ, ‖z x‖ = 𝒱         (x ^ 2 + h ^ 2) := by
    intro x
    simp only [z, norm_mul, 𝒬                            , one_mul]
    rw [𝕺               , 𝒾                   ]
    simp only [𝓵             , 𝓓                , 𝔃             , 𝔔           ,
      𝓚                , 𝔖           , mul_zero, mul_one, sub_zero, add_zero, 𝕏             ,
      𝔄             , zero_add]
    ring_nf
  have hz_gt_T : ∀ x : ℝ, x₀ < x → T < ‖z x‖ := by
    intro x hx
    rw [hz_norm]
    have h1 : T ^ 2 - h ^ 2 < x ^ 2 := by
      have : x₀ ^ 2 < x ^ 2 := by nlinarith
      rwa [𝔇            hsubT.le] at this
    rw [← 𝕪            hT_pos.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hz_ne : ∀ x : ℝ, x₀ < x → z x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 (by linarith [hz_gt_T x hx])
  have hP_decomp : ∀ w : ℂ, P.eval w = w ^ m + ∑ j ∈ 𝒰            (m - 1), P.coeff j * w ^ j := by
    intro w
    rw [𝔱                           , hdeg]
    have hm1 : n - k = (m - 1) + 1 := by omega
    rw [𝓩                    ]
    conv_lhs => rw [hm1, 𝓩                    ]
    have hPm : P.coeff (m - 1 + 1) = 1 := by rw [← hm1, ← hdeg]; exact hmon.leadingCoeff
    rw [hPm, one_mul, ← hm1]
    have hpred' : P.coeff (m - 1) = 0 := hpred
    rw [hpred', zero_mul, add_zero, add_comm]
  have hP_factor : ∀ x : ℝ, x₀ < x → P.eval (z x) = (z x) ^ m * u x := by
    intro x hx
    have hzne := hz_ne x hx
    rw [hP_decomp (z x), mul_add, mul_one]
    congr 1
    simp only [E, 𝓬             ]
    refine 𝓊                rfl fun j hj => ?_
    have hj_lt : j < m := by
      have := 𝓋.1                hj; omega
    have hpow : (z x) ^ m * (z x)⁻¹ ^ (m - j) = (z x) ^ j := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hzne), ← pow_add,
        𝔓                 hj_lt.le]
    calc
      P.coeff j * (z x) ^ j = P.coeff j * ((z x) ^ m * (z x)⁻¹ ^ (m - j)) := by rw [hpow]
      _ = (z x) ^ m * (P.coeff j * (z x)⁻¹ ^ (m - j)) := by ring
  have hE_bound : ∀ x : ℝ, x₀ < x → ‖E x‖ ≤ A / ‖z x‖ ^ 2 := by
    intro x hx
    have hz1 : 1 ≤ ‖z x‖ := by linarith [hz_gt_T x hx]
    have h1 : ‖E x‖ ≤ ∑ j ∈ 𝒰            (m - 1), ‖P.coeff j‖ * (‖z x‖ ^ 2)⁻¹ := by
      refine (norm_sum_le _ _).trans (𝓔                 fun j hj => ?_)
      rw [norm_mul, norm_pow, norm_inv]
      have hge2 : 2 ≤ m - j := by
        have := 𝓋.1                hj; omega
      have hpow_le : ‖z x‖ ^ 2 ≤ ‖z x‖ ^ (m - j) := pow_le_pow_right₀ hz1 hge2
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow_le) (norm_nonneg _)
    rw [← 𝖇             ] at h1
    calc
      ‖E x‖ ≤ (∑ j ∈ 𝒰            (m - 1), ‖P.coeff j‖) * (‖z x‖ ^ 2)⁻¹ := h1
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
    have h1 : |(E x).re| ≤ ‖E x‖ := 𝓸                      (E x)
    have h2 : -(1 / 2 : ℝ) ≤ (E x).re := by linarith [(abs_le.1 h1).1, hE_half x hx]
    simp only [u, 𝓵             , 𝖂             ]
    linarith
  have hu_norm : ∀ x : ℝ, x₀ < x → 1 / 2 ≤ ‖u x‖ := fun x hx =>
    le_trans (hu_re x hx) (𝓲                  (u x))
  have hδ_bound : ∀ x : ℝ, x₀ < x → |𝒵           ((u x).im / (u x).re)| ≤ 2 * A / T ^ 2 := by
    intro x hx
    have hre : 1 / 2 ≤ (u x).re := hu_re x hx
    have hre_pos : 0 < (u x).re := by linarith
    have him : |(u x).im| ≤ ‖E x‖ := by
      simp only [u, 𝕏             , 𝖃             , zero_add]
      exact 𝕜                      (E x)
    have hzT := hz_gt_T x hx
    have hsq : T ^ 2 ≤ ‖z x‖ ^ 2 := by nlinarith
    calc
      |𝒵           ((u x).im / (u x).re)| ≤ |(u x).im / (u x).re| := abs_arctan_le_abs _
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
    have harcsin : 𝒵           (h / x₀) = 𝒯           (h / T) := arctan_div_sqrt_eq_arcsin hT_pos hh_hi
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
      have hat_lo : 𝒯           (h / T) < 𝒵           (h / x) := by
        rw [← harcsin]; exact 𝓧                      hdiv_lt
      have hat_hi : 𝒵           (h / x) < 0 := by
        rw [← 𝔙               ]; exact 𝓧                      hdiv_neg
      have hmin : min 0 ((m : ℝ) * 𝒯           (h / T)) = (m : ℝ) * 𝒯           (h / T) :=
        min_eq_right (by nlinarith)
      have hmax : max 0 ((m : ℝ) * 𝒯           (h / T)) = 0 :=
        max_eq_left (by nlinarith)
      simp only [𝓹          , Φ, uP, vP, hmin, hmax]
      constructor <;> nlinarith
    · have hdiv_lt : h / x < h / x₀ := by
        rw [div_lt_div_iff₀ hx_pos hx₀_pos]
        nlinarith
      have hdiv_pos : 0 < h / x := div_pos hpos hx_pos
      have hat_lo : 0 < 𝒵           (h / x) := by
        rw [← 𝔙               ]; exact 𝓧                      hdiv_pos
      have hat_hi : 𝒵           (h / x) < 𝒯           (h / T) := by
        rw [← harcsin]; exact 𝓧                      hdiv_lt
      have hmin : min 0 ((m : ℝ) * 𝒯           (h / T)) = 0 :=
        min_eq_left (by nlinarith)
      have hmax : max 0 ((m : ℝ) * 𝒯           (h / T)) = (m : ℝ) * 𝒯           (h / T) :=
        max_eq_right (by nlinarith)
      simp only [𝓹          , Φ, uP, vP, hmin, hmax]
      constructor <;> nlinarith
  have hΦ_zero : ∀ x : ℝ, x₀ < x → sliceIm P k θ h x = 0 → ∃ j : ℤ, (j : ℝ) * π = Φ x := by
    intro x hx hzero
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    let r₁ : ℝ := ‖(x : ℂ) + (h : ℂ) * Complex.I‖
    let r₂ : ℝ := ‖u x‖
    have hw1 : (x : ℂ) + (h : ℂ) * Complex.I =
        (r₁ : ℂ) * 𝒞           ((𝒵           (h / x) : ℂ) * Complex.I) := by
      have hre : 0 < ((x : ℂ) + (h : ℂ) * Complex.I).re := by simp [hx_pos]
      simpa [r₁] using complex_eq_norm_mul_exp_arctan hre
    have hw2 : u x = (r₂ : ℂ) *
        𝒞           ((𝒵           ((u x).im / (u x).re) : ℂ) * Complex.I) :=
      complex_eq_norm_mul_exp_arctan (by linarith [hu_re x hx])
    have hz_eq : z x = (r₁ : ℂ) *
        𝒞           ((((θ : ℝ) + 𝒵           (h / x) : ℝ) : ℂ) * Complex.I) := by
      calc
        z x = 𝒞           ((θ : ℂ) * Complex.I) *
            ((r₁ : ℂ) * 𝒞           ((𝒵           (h / x) : ℂ) * Complex.I)) := by
          simp only [z]; rw [hw1]
        _ = (r₁ : ℂ) * (𝒞           ((θ : ℂ) * Complex.I) *
            𝒞           ((𝒵           (h / x) : ℂ) * Complex.I)) := by ring
        _ = (r₁ : ℂ) * 𝒞           ((((θ : ℝ) + 𝒵           (h / x) : ℝ) : ℂ) * Complex.I) := by
          rw [← 𝓅              ]; congr 2; push_cast; ring
    have hexp_all : 𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
        𝒞           ((m : ℂ) * ((((θ : ℝ) + 𝒵           (h / x) : ℝ) : ℂ) * Complex.I)) *
        𝒞           ((𝒵           ((u x).im / (u x).re) : ℂ) * Complex.I) =
        𝒞           ((Φ x : ℂ) * Complex.I) := by
      rw [← 𝓅              , ← 𝓅              ]
      congr 1
      have hkm : (k : ℂ) + (m : ℂ) = (n : ℂ) := by
        exact_mod_cast 𝔓                 (by omega : k ≤ n)
      simp only [Φ]
      push_cast
      linear_combination (θ : ℂ) * Complex.I * hkm
    have hW : 𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) * P.eval (z x) =
        (((r₁ ^ m * r₂ : ℝ) : ℂ)) * 𝒞           ((Φ x : ℂ) * Complex.I) := by
      calc
        𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) * P.eval (z x)
            = 𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
                (((r₁ : ℂ) * 𝒞           ((((θ : ℝ) + 𝒵           (h / x) : ℝ) : ℂ) * Complex.I)) ^ m *
                  ((r₂ : ℂ) * 𝒞           ((𝒵           ((u x).im / (u x).re) : ℂ) * Complex.I))) := by
              rw [hP_factor x hx, hz_eq]
              conv_lhs => rw [hw2]
        _ = (((r₁ ^ m * r₂ : ℝ) : ℂ)) *
              (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
                𝒞           ((m : ℂ) * ((((θ : ℝ) + 𝒵           (h / x) : ℝ) : ℂ) * Complex.I)) *
                𝒞           ((𝒵           ((u x).im / (u x).re) : ℂ) * Complex.I)) := by
              rw [mul_pow, ← 𝓉                  ]; push_cast; ring
        _ = (((r₁ ^ m * r₂ : ℝ) : ℂ)) * 𝒞           ((Φ x : ℂ) * Complex.I) := by rw [hexp_all]
    have hzero' : (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) * P.eval (z x)).im = 0 := hzero
    rw [hW, 𝔟                    , 𝓗                          ] at hzero'
    have hcoeff_pos : 0 < r₁ ^ m * r₂ := by
      have h1 : 0 < r₁ := by
        have : 0 < ((x : ℂ) + (h : ℂ) * Complex.I).re := by simp [hx_pos]
        exact lt_of_lt_of_le this (𝓲                  _)
      have h2 : 0 < r₂ := by linarith [hu_norm x hx]
      positivity
    have hsin0 : 𝒦        (Φ x) = 0 := (mul_eq_zero.1 hzero').resolve_left hcoeff_pos.ne'
    exact 𝔂.1                    hsin0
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
    have hat_deriv : HasDerivAt (fun t : ℝ => (m : ℝ) * 𝒵           (h / t))
        (-(m : ℝ) * h / (x ^ 2 + h ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ => h / t) ((0 * x - h * 1) / x ^ 2) x :=
        (hasDerivAt_const x h).fun_div (hasDerivAt_id x) hx_pos.ne'
      have h2 := ((𝓻                      (h / x)).comp x h1).const_mul (m : ℝ)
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
  have hΦ_inj : 𝖊         Φ (Set.Ioi x₀) :=
    injOn_of_phase_deriv_bound hm_pos hA_pos hT_pos hh_lo
      (fun x hx => by rw [← hz_norm]; exact hz_gt_T x hx)
      (fun x hx => by
        obtain ⟨d, hd, hbd⟩ := hΦ_deriv x hx
        rw [hz_norm] at hbd
        exact ⟨d, hd, hbd⟩)
  let R : Set ℝ := {x : ℝ | sliceIm P k θ h x = 0 ∧ x₀ < x}
  let J : Set ℤ := {j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uP) ((n : ℝ) * θ + vP)}
  have hJfin : J.Finite := int_mul_pi_mem_Ioo_finite _ _
  let φ : ℝ → ℤ := fun x => 𝕩         (Φ x / π)
  have hφ_maps : Set.MapsTo φ R J := by
    intro x hx
    obtain ⟨j, hj⟩ := hΦ_zero x hx.2 hx.1
    have hdiv : Φ x / π = (j : ℝ) := by
      rw [← hj, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    have hφx : φ x = j := by simp [φ, hdiv]
    rw [𝓂                , hφx, hj]
    exact hΦ_range x hx.2
  have hφ_inj : 𝖊         φ R := by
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
    (hAT : (∑ j ∈ 𝒰            (n - k - 1), ‖P.coeff j‖) + 1 ≤ T ^ 2 / 2)
    {θ h : ℝ} (hsin : 𝒦        ((n : ℝ) * θ) ≠ 0)
    (hh_lo : 2 * ((∑ j ∈ 𝒰            (n - k - 1), ‖P.coeff j‖) + 1) / T < |h|)
    (hh_hi : |h| < T) :
    let m := n - k
    let A := (∑ j ∈ 𝒰            (m - 1), ‖P.coeff j‖) + 1
    let uP : ℝ → ℝ := fun y => min 0 ((m : ℝ) * 𝒯           (y / T)) - 2 * A / T ^ 2
    let vP : ℝ → ℝ := fun y => max 0 ((m : ℝ) * 𝒯           (y / T)) + 2 * A / T ^ 2
    ({x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2}).ncard ≤
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uP h) ((n : ℝ) * θ + vP h)}).ncard +
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uP (-h)) ((n : ℝ) * (θ + π) + vP (-h))}).ncard := by
  intro m A uP vP
  have hsubT : 0 < T ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hh_hi]
  let x₀ : ℝ := 𝒱         (T ^ 2 - h ^ 2)
  let R : Set ℝ := {x : ℝ | sliceIm P k θ h x = 0 ∧ x₀ < x}
  let L : Set ℝ := {x : ℝ | sliceIm P k θ h x = 0 ∧ x < -x₀}
  let R' : Set ℝ := {y : ℝ | sliceIm P k (θ + π) (-h) y = 0 ∧ x₀ < y}
  have hsub : {x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2} ⊆ R ∪ L := by
    intro x ⟨hf, hgt⟩
    have hsq : x₀ ^ 2 < x ^ 2 := by
      rw [𝔇            hsubT.le]; linarith
    rcases lt_or_gt_of_ne (show x ≠ 0 by intro h0; rw [h0] at hsq; nlinarith) with hneg | hpos
    · right
      exact ⟨hf, by nlinarith [𝔘                (T ^ 2 - h ^ 2)]⟩
    · left
      exact ⟨hf, by nlinarith [𝔘                (T ^ 2 - h ^ 2)]⟩
  have hL_eq : L = (fun y => -y) '' R' := by
    have hsym : ∀ y : ℝ, sliceIm P k θ h (-y) = 0 ↔ sliceIm P k (θ + π) (-h) y = 0 := by
      intro y
      have harg : 𝒞           (((θ + π : ℝ) : ℂ) * Complex.I) *
          ((y : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) =
          𝒞           ((θ : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I) := by
        push_cast
        rw [add_mul, 𝓅              , 𝕧                   ]
        ring
      have hpre : 𝒞           ((k : ℂ) * ((θ + π : ℝ) : ℂ) * Complex.I) =
          (((-1 : ℝ) ^ k : ℝ) : ℂ) * 𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) := by
        have h1 : (k : ℂ) * ((θ + π : ℝ) : ℂ) * Complex.I =
            (k : ℂ) * ((π : ℂ) * Complex.I) + (k : ℂ) * (θ : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, 𝓅              , 𝓉                  , 𝕧                   ]
        push_cast; ring
      simp only [sliceIm]
      rw [harg, hpre]
      have hreassoc : ((((-1 : ℝ) ^ k : ℝ) : ℂ) * 𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I)) *
          P.eval (𝒞           ((θ : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I)) =
          ((((-1 : ℝ) ^ k : ℝ) : ℂ)) * (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
            P.eval (𝒞           ((θ : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I))) := by
        ring
      rw [hreassoc, 𝔟                    , mul_eq_zero]
      have hne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      tauto
    ext x
    simp only [L, R', 𝓂                , 𝖔            ]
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
        ≤ (R ∪ L).ncard := 𝔲                  hsub hRL_fin
    _ ≤ R.ncard + L.ncard := Set.ncard_union_le R L
    _ = R.ncard + R'.ncard := by rw [hL_ncard]
    _ ≤ _ := add_le_add hR_le (by simpa [x₀, neg_sq] using hR'_le)

private noncomputable def uBound (m : ℕ) (A T y : ℝ) : ℝ :=
  min 0 ((m : ℝ) * 𝒯           (y / T)) - 2 * A / T ^ 2

private noncomputable def vBound (m : ℕ) (A T y : ℝ) : ℝ :=
  max 0 ((m : ℝ) * 𝒯           (y / T)) + 2 * A / T ^ 2

private noncomputable def latPlus (n m : ℕ) (A T θ h : ℝ) : ℝ≥0∞ :=
  (({j : ℤ | (j : ℝ) * π ∈
    Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ≥0∞)

private noncomputable def latMinus (n m : ℕ) (A T θ h : ℝ) : ℝ≥0∞ :=
  (({j : ℤ | (j : ℝ) * π ∈
    Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ≥0∞)

private lemma continuous_uBound (m : ℕ) (A T : ℝ) : Continuous (uBound m A T) :=
  (continuous_const.min (continuous_const.mul (𝓎.comp                      (continuous_id.div_const T)))).sub
    continuous_const

private lemma continuous_vBound (m : ℕ) (A T : ℝ) : Continuous (vBound m A T) :=
  (continuous_const.max (continuous_const.mul (𝓎.comp                      (continuous_id.div_const T)))).add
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
      𝒢              (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
  have hmR : (0 : ℝ) < (m : ℝ) := 𝔉.2            hm_pos
  have hMp_meas := measurable_latPlus n m A T
  have hMm_meas := measurable_latMinus n m A T
  let D : Set ℝ := Set.Ioo (-T) (-H₀) ∪ Set.Ioo H₀ T
  have hD_meas : MeasurableSet D := measurableSet_Ioo.union measurableSet_Ioo
  have hD_sub : D ⊆ Set.Ioo (-T) T := by
    intro h hh
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨by linarith, h2⟩
  rw [ć                                      (hMp_meas.add hMm_meas).aemeasurable]
  have hinner : ∀ h ∈ D,
      ∫⁻ θ in Set.Ioo (0 : ℝ) π, (latPlus n m A T θ h + latMinus n m A T θ h) =
      𝒢              (2 * (m : ℝ) * 𝒯           (|h| / T) + 8 * A / T ^ 2) := by
    intro h hh
    have hh_hi : |h| < T := abs_lt.2 (hD_sub hh)
    have huv : ∀ y : ℝ, |y| < T →
        vBound m A T y - uBound m A T y = (m : ℝ) * 𝒯           (|y| / T) + 4 * A / T ^ 2 := by
      intro y hy
      rcases le_total 0 y with hy0 | hy0
      · have harc : 0 ≤ 𝒯           (y / T) := 𝓦.2                  (div_nonneg hy0 hT_pos.le)
        have hmin : min 0 ((m : ℝ) * 𝒯           (y / T)) = 0 := min_eq_left (by positivity)
        have hmax : max 0 ((m : ℝ) * 𝒯           (y / T)) = (m : ℝ) * 𝒯           (y / T) :=
          max_eq_right (by positivity)
        simp only [uBound, vBound, hmin, hmax, abs_of_nonneg hy0]
        ring
      · have harc : 𝒯           (y / T) ≤ 0 := Real.arcsin_nonpos.2 (div_nonpos_of_nonpos_of_nonneg hy0 hT_pos.le)
        have hmin : min 0 ((m : ℝ) * 𝒯           (y / T)) = (m : ℝ) * 𝒯           (y / T) :=
          min_eq_right (by nlinarith)
        have hmax : max 0 ((m : ℝ) * 𝒯           (y / T)) = 0 := max_eq_left (by nlinarith)
        simp only [uBound, vBound, hmin, hmax, abs_of_nonpos hy0, neg_div, Real.arcsin_neg]
        ring
    have hMp_i : ∫⁻ θ in Set.Ioo (0 : ℝ) π, latPlus n m A T θ h =
        𝒢              ((m : ℝ) * 𝒯           (|h| / T) + 4 * A / T ^ 2) := by
      have hle : uBound m A T h ≤ vBound m A T h := by
        have h1 := huv h hh_hi
        have h2 : 0 ≤ 𝒯           (|h| / T) := 𝓦.2                  (by positivity)
        have h3 : 0 ≤ (m : ℝ) * 𝒯           (|h| / T) + 4 * A / T ^ 2 := by positivity
        linarith
      simp only [latPlus]
      rw [lintegral_int_mul_pi_mem_Ioo hn_pos hle, huv h hh_hi]
    have hMm_i : ∫⁻ θ in Set.Ioo (0 : ℝ) π, latMinus n m A T θ h =
        𝒢              ((m : ℝ) * 𝒯           (|h| / T) + 4 * A / T ^ 2) := by
      have hset : ∀ θ : ℝ,
          {j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h))
            ((n : ℝ) * (θ + π) + vBound m A T (-h))} =
          {j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + ((n : ℝ) * π + uBound m A T (-h)))
            ((n : ℝ) * θ + ((n : ℝ) * π + vBound m A T (-h)))} := by
        intro θ; ext j
        simp only [𝓂                , 𝓹          ]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      have heq : (fun θ => latMinus n m A T θ h) = fun θ =>
          (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + ((n : ℝ) * π + uBound m A T (-h)))
            ((n : ℝ) * θ + ((n : ℝ) * π + vBound m A T (-h)))}).ncard : ℝ≥0∞) := by
        ext θ; simp only [latMinus, hset θ]
      have hle : (n : ℝ) * π + uBound m A T (-h) ≤ (n : ℝ) * π + vBound m A T (-h) := by
        have h1 := huv (-h) (by simpa using hh_hi)
        have h2 : 0 ≤ 𝒯           (|-h| / T) := 𝓦.2                  (by positivity)
        have h3 : 0 ≤ (m : ℝ) * 𝒯           (|-h| / T) + 4 * A / T ^ 2 := by positivity
        linarith
      rw [heq, lintegral_int_mul_pi_mem_Ioo hn_pos hle]
      have hdiff : ((n : ℝ) * π + vBound m A T (-h)) - ((n : ℝ) * π + uBound m A T (-h)) =
          (m : ℝ) * 𝒯           (|h| / T) + 4 * A / T ^ 2 := by
        have := huv (-h) (by simpa using hh_hi)
        rw [abs_neg] at this
        linarith
      rw [hdiff]
    have hMp_h : Measurable (fun θ : ℝ => latPlus n m A T θ h) := by
      have hcomp : (fun θ : ℝ => latPlus n m A T θ h) =
          (fun p : ℝ × ℝ => latPlus n m A T p.1 p.2) ∘ (fun θ : ℝ => (θ, h)) := rfl
      rw [hcomp]
      exact hMp_meas.comp (measurable_id.prodMk measurable_const)
    rw [Ċ                                hMp_h]
    rw [hMp_i, hMm_i, ← 𝓃                 
      (by have := 𝓦.2                  (show 0 ≤ |h| / T by positivity); positivity)
      (by have := 𝓦.2                  (show 0 ≤ |h| / T by positivity); positivity)]
    congr 1; ring
  rw [𝖚                                    hD_meas hinner]
  calc
    ∫⁻ h in D, 𝒢              (2 * (m : ℝ) * 𝒯           (|h| / T) + 8 * A / T ^ 2)
        ≤ ∫⁻ h in Set.Ioo (-T) T,
          𝒢              (2 * (m : ℝ) * 𝒯           (|h| / T) + 8 * A / T ^ 2) :=
      ą                                hD_sub
    _ = 𝒢              (∫ h in Set.Ioo (-T) T,
          (2 * (m : ℝ) * 𝒯           (|h| / T) + 8 * A / T ^ 2)) := by
      symm
      apply 𝖞                                                
      · have hcont : Continuous (fun h : ℝ => 2 * (m : ℝ) * 𝒯           (|h| / T) + 8 * A / T ^ 2) :=
          (continuous_const.mul (𝓎.comp                      (continuous_abs.div_const T))).add
            continuous_const
        exact (hcont.integrableOn_Icc).mono_set 𝔞                      
      · filter_upwards with h
        have : 0 ≤ 𝒯           (|h| / T) := 𝓦.2                  (by positivity)
        positivity
    _ = 𝒢              (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
      congr 1
      have hint1 : IntegrableOn (fun h : ℝ => 2 * (m : ℝ) * 𝒯           (|h| / T)) (Set.Ioo (-T) T) :=
        ((continuous_const.mul (𝓎.comp                      (continuous_abs.div_const T))).integrableOn_Icc).mono_set
          𝔞                      
      have hint2 : IntegrableOn (fun _ : ℝ => 8 * A / T ^ 2) (Set.Ioo (-T) T) :=
        (continuous_const.integrableOn_Icc).mono_set 𝔞                      
      rw [ċ                          hint1 hint2, 𝓱                               ,
        integral_arcsin_abs_div hT_pos, 𝖜                              , smul_eq_mul,
        Real.volume_real_Ioo_of_le (by linarith)]
      field_simp [hT_pos.ne']
      ring

theorem H2_proof :
    ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
      ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
        ∀ ξ : Fin (n - k) → ℂ,
          (𝓾         ξ : Multiset ℂ) =
            (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).roots →
        ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
          𝒢              (2 * ((n - k : ℕ) : ℝ) * T) ≤
            𝒢              (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
              𝒢              (((n - k : ℕ) : ℝ) -
                (({x : ℝ | (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
                  (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).eval
                    (𝒞           ((θ : ℂ) * Complex.I) *
                      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) +
            𝒢              (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
              𝒢              (({x : ℝ | (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
                (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).eval
                  (𝒞           ((θ : ℂ) * Complex.I) *
                    ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) +
            𝒢              ε := by
  intro n k hk hkn G hmon hdeg hcoef _ _ ε hε
  let m : ℕ := n - k
  let P : ℂ[X] := 𝓪            (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)
  obtain ⟨hP_mon, hP_deg, hP_pred⟩ := scaled_deriv_props hkn hmon hdeg hcoef
  let A : ℝ := (∑ j ∈ 𝒰            (m - 1), ‖P.coeff j‖) + 1
  have hA_ge1 : 1 ≤ A := by
    have : 0 ≤ ∑ j ∈ 𝒰            (m - 1), ‖P.coeff j‖ := 𝔐                 fun _ _ => norm_nonneg _
    linarith
  have hA_pos : 0 < A := by linarith
  have hn_pos : 0 < n := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨max (𝒱         (2 * A) + 1) ((2 * π * (m : ℝ) * A + 8 * A) / ε + 1), fun T hT => ?_⟩
  have hT_ge1 : 𝒱         (2 * A) + 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT_ge2 : (2 * π * (m : ℝ) * A + 8 * A) / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : 1 ≤ T := by linarith [𝔘                (2 * A)]
  have hT_pos : 0 < T := by linarith
  have hT2 : 2 * A < T ^ 2 := by
    have h1 : 𝒱         (2 * A) < T := by linarith
    have h2 : (𝒱         (2 * A)) ^ 2 < T ^ 2 := by nlinarith [𝔘                (2 * A)]
    rwa [𝔇            (by positivity)] at h2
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
    if 𝒦        ((n : ℝ) * p.1) ≠ 0 then N_T p.1 p.2 else 0
  have hg_T_meas : Measurable g_T := measurable_disk_count hkn hP_mon hP_deg T hT_pos.le
  have hNT_h_meas : ∀ θ : ℝ, 𝒦        ((n : ℝ) * θ) ≠ 0 →
      Measurable (fun h : ℝ => 𝒢              (N_T θ h : ℝ)) := by
    intro θ hsin
    have h1 : Measurable (fun h : ℝ => g_T (θ, h)) :=
      hg_T_meas.comp (measurable_const.prodMk measurable_id)
    have h2 : (fun h : ℝ => 𝒢              (N_T θ h : ℝ)) =
        fun h : ℝ => ((g_T (θ, h) : ℕ) : ℝ≥0∞) := by
      ext h; simp [g_T, hsin]
    rw [h2]
    exact measurable_from_top.comp h1
  have hNT_outer_aemeas : AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ, 𝒢              (N_T θ h : ℝ))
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
  have hD_vol : volume D = 𝒢              (2 * (T - H₀)) := by
    rw [𝖟                           _ measurableSet_Ioo, 𝓜              , 𝓜              ]
    · rw [← 𝓃                  (by linarith) (by linarith)]
      congr 1; ring
    · rw [𝓭                ]
      intro h h1 h2
      linarith [h1.2, h2.1]
  have hM_int_le :
      ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h) ≤
      𝒢              (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) :=
    lattice_double_lintegral_le hn_pos (by omega) hA_pos hT_pos hH₀_pos hH₀_lt
  have hmain :
      𝒢              (2 * π * (m : ℝ) * (T - H₀)) ≤
      (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒢              ((m : ℝ) - (N_k θ h : ℝ))) +
      (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒢              (N_T θ h : ℝ)) +
      𝒢              (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
    have hconst :
        𝒢              (2 * π * (m : ℝ) * (T - H₀)) =
        ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, 𝒢              (m : ℝ) := by
      simp only [𝔫                            , Measure.restrict_apply_univ, hD_vol,
        𝓜              , sub_zero]
      rw [← 𝒶                  (by positivity), ← 𝒶                  (by positivity)]
      congr 1; ring
    rw [hconst]
    have hstep1 :
        ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, 𝒢              (m : ℝ) ≤
        ∫⁻ θ in Set.Ioo (0 : ℝ) π,
          ((∫⁻ h : ℝ, 𝒢              ((m : ℝ) - (N_k θ h : ℝ))) +
           (∫⁻ h : ℝ, 𝒢              (N_T θ h : ℝ)) +
           (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h))) := by
      apply Ć                              
      filter_upwards [ae_restrict_of_ae (ae_sin_nat_mul_ne_zero hn_pos)] with θ hsin
      have hpoint : ∀ h ∈ D,
          𝒢              (m : ℝ) ≤
          𝒢              ((m : ℝ) - (N_k θ h : ℝ)) + 𝒢              (N_T θ h : ℝ) +
          (latPlus n m A T θ h + latMinus n m A T θ h) := by
        intro h hh
        have hfin_card := slice_zeros_finite_and_card hkn hP_mon hP_deg θ h hsin
        have hdisj : Disjoint {x : ℝ | sliceIm P k θ h x = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}
            {x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2} := by
          rw [𝓭                ]
          intro x h1 h2; linarith [h1.2, h2.2]
        have hunion : {x : ℝ | sliceIm P k θ h x = 0} =
            {x : ℝ | sliceIm P k θ h x = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2} ∪
            {x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2} := by
          ext x
          simp only [𝓂                , 𝕢            ]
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
          𝒢              (m : ℝ)
              ≤ 𝒢              (((m : ℝ) - (N_k θ h : ℝ)) + (N_T θ h : ℝ) +
                  ((({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ) +
                   (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ))) :=
            𝓑                        hreal
          _ = 𝒢              ((m : ℝ) - (N_k θ h : ℝ)) + 𝒢              (N_T θ h : ℝ) +
              (latPlus n m A T θ h + latMinus n m A T θ h) := by
            rw [𝓃                  (by linarith [𝔣               (α := ℝ) (N_T θ h)]) (by positivity),
              𝓃                  (by linarith) (by positivity),
              𝓃                  (by positivity) (by positivity)]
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
        ∫⁻ h in D, 𝒢              (m : ℝ)
            ≤ ∫⁻ h in D, (𝒢              ((m : ℝ) - (N_k θ h : ℝ)) + 𝒢              (N_T θ h : ℝ) +
                (latPlus n m A T θ h + latMinus n m A T θ h)) :=
          𝖙                                   hD_meas (ae_of_all _ hpoint)
        _ = (∫⁻ h in D, (𝒢              ((m : ℝ) - (N_k θ h : ℝ)) + 𝒢              (N_T θ h : ℝ))) +
            (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) :=
          𝓰                                 _ hM_h_meas
        _ = (∫⁻ h in D, 𝒢              ((m : ℝ) - (N_k θ h : ℝ))) +
            (∫⁻ h in D, 𝒢              (N_T θ h : ℝ)) +
            (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) := by
          rw [𝓰                                 _ (hNT_h_meas θ hsin)]
        _ ≤ (∫⁻ h : ℝ, 𝒢              ((m : ℝ) - (N_k θ h : ℝ))) +
            (∫⁻ h : ℝ, 𝒢              (N_T θ h : ℝ)) +
            (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) := by
          gcongr
          · exact Measure.restrict_le_self
          · exact Measure.restrict_le_self
    have hM_outer_meas : Measurable (fun θ : ℝ => ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) :=
      (hMp_meas.add hMm_meas).lintegral_prod_right'
    calc
      ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, 𝒢              (m : ℝ)
          ≤ ∫⁻ θ in Set.Ioo (0 : ℝ) π,
              ((∫⁻ h : ℝ, 𝒢              ((m : ℝ) - (N_k θ h : ℝ))) +
               (∫⁻ h : ℝ, 𝒢              (N_T θ h : ℝ)) +
               (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h))) := hstep1
      _ = (∫⁻ θ in Set.Ioo (0 : ℝ) π,
              ((∫⁻ h : ℝ, 𝒢              ((m : ℝ) - (N_k θ h : ℝ))) +
               (∫⁻ h : ℝ, 𝒢              (N_T θ h : ℝ)))) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) :=
        𝓰                                 _ hM_outer_meas
      _ = (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒢              ((m : ℝ) - (N_k θ h : ℝ))) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒢              (N_T θ h : ℝ)) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) := by
        rw [ĉ                                  _ hNT_outer_aemeas]
      _ ≤ (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒢              ((m : ℝ) - (N_k θ h : ℝ))) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒢              (N_T θ h : ℝ)) +
          𝒢              (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
        gcongr
  let S_int : ℝ≥0∞ :=
    (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒢              ((m : ℝ) - (N_k θ h : ℝ))) +
    (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, 𝒢              (N_T θ h : ℝ))
  let R_err : ℝ := 2 * (m : ℝ) * (π - 2) * T + 16 * A / T
  have hR_nn : 0 ≤ R_err := by
    have hpi2 : 0 ≤ π - 2 := by linarith [Real.pi_gt_three]
    positivity
  have hS_eps : 𝒢              (4 * (m : ℝ) * T) ≤ S_int + 𝒢              (2 * ε) := by
    have h1 : 𝒢              (4 * (m : ℝ) * T) + 𝒢              R_err ≤
        S_int + 𝒢              (2 * ε) + 𝒢              R_err := by
      have hle_lhs : 𝒢              (4 * (m : ℝ) * T) + 𝒢              R_err ≤
          𝒢              (2 * π * (m : ℝ) * (T - H₀)) + 𝒢              (2 * ε) := by
        have hsub_nn : 0 ≤ T - H₀ := by linarith
        rw [← 𝓃                  (by positivity) hR_nn,
          ← 𝓃                  (by positivity) (by positivity)]
        apply 𝓑                       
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
        𝒢              (4 * (m : ℝ) * T) + 𝒢              R_err
            ≤ 𝒢              (2 * π * (m : ℝ) * (T - H₀)) + 𝒢              (2 * ε) := hle_lhs
        _ ≤ (S_int + 𝒢              R_err) + 𝒢              (2 * ε) := by gcongr
        _ = S_int + 𝒢              (2 * ε) + 𝒢              R_err := by ac_rfl
    exact (ň                            𝓙                    ).1 h1
  have hmul : 𝒢              (1 / 2) * 𝒢              (4 * (m : ℝ) * T) ≤
      𝒢              (1 / 2) * (S_int + 𝒢              (2 * ε)) := by gcongr
  rw [mul_add, ← 𝒶                  (by norm_num), ← 𝒶                  (by norm_num)] at hmul
  have hlhs : (1 / 2 : ℝ) * (4 * (m : ℝ) * T) = 2 * (m : ℝ) * T := by ring
  have hrhs : (1 / 2 : ℝ) * (2 * ε) = ε := by ring
  rw [hlhs, hrhs] at hmul
  simpa only [S_int, mul_add, N_k, N_T, sliceIm, P, m] using hmul

end Erdos114H2Work

theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_case2Proof :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 :=
  Erdos114H2Work.H2_proof


theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_case1Proof : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 :=
  OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.main Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_case1Proof Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_case2Proof

end OMACombCase1


namespace OMACombCase2


/-!
Proof of `Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H2`: angular mean and circular
rearrangement bound for the planar root energy.
-/

open Polynomial MeasureTheory Real
open scoped ENNReal

private lemma coeff_sub_one_prod_X_sub_C (s : Multiset ℂ) (hs : s ≠ 0) :
    (s.map fun a => X - C a).prod.coeff (s.card - 1) = -s.sum := by
  induction s using Ķ                     with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      simp
    · have hcard : 1 ≤ s.card := Nat.one_le_iff_ne_zero.mpr (mt ķ.mp                     hs0)
      have hmon : (s.map fun b => X - C b).prod.Monic :=
        monic_multiset_prod_of_monic _ _ fun b _ => monic_X_sub_C b
      have hdeg : (s.map fun b => X - C b).prod.natDegree = s.card := by
        rw [natDegree_multiset_prod_of_monic _ fun p hp => by
          rcases ĳ.mp                hp with ⟨b, _, rfl⟩
          exact monic_X_sub_C b]
        simp
      have hX : (X * (s.map fun b => X - C b).prod).coeff s.card =
          (s.map fun b => X - C b).prod.coeff (s.card - 1) := by
        conv_lhs => rw [← 𝔏                  hcard]
        exact coeff_X_mul _ _
      have htop : (s.map fun b => X - C b).prod.coeff s.card = 1 := by
        rw [← hdeg]
        exact hmon.coeff_natDegree
      rw [ĵ                , ı                 , į                , ĸ                 ,
        Nat.add_sub_cancel, sub_mul, coeff_sub, hX, coeff_C_mul, htop, ih hs0]
      ring

private lemma sum_roots_eq_zero {n k : ℕ} (hkn : k + 2 ≤ n)
    {G : ℂ[X]} (hG : G.Monic) (hdG : G.natDegree = n) (hcG : G.coeff (n - 1) = 0)
    {ξ : Fin (n - k) → ℂ}
    (hξ : (𝓾         ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).roots) :
    ∑ i, ξ i = 0 := by
  set P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)
  have hkle : k ≤ n := by omega
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 :=
    𝒸.mpr                (𝔦.mpr                     hkle).ne'
  have htop : (𝒪                    ^[k] G).coeff (n - k) = (n.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, 𝔏                  hkle, ← hdG, hG.coeff_natDegree,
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
  have hcent : P.coeff (n - k - 1) = 0 := by
    dsimp [P]
    rw [coeff_C_mul, coeff_iterate_derivative, show n - k - 1 + k = n - 1 by omega,
      hcG, smul_zero, mul_zero]
  have hcard : P.roots.card = n - k := by
    rw [← hdeg]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hsum : ∑ i, ξ i = P.roots.sum := by
    rw [← hξ, İ               , 𝖒            ]
  rw [hsum]
  have hprod : (P.roots.map fun a => X - C a).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic (by rw [hcard, hdeg])
  have hne : P.roots ≠ 0 := by
    intro h0
    have : P.roots.card = 0 := by rw [h0]; rfl
    omega
  have hcoeff := coeff_sub_one_prod_X_sub_C P.roots hne
  rw [hprod, hcard, hcent] at hcoeff
  exact neg_eq_zero.mp hcoeff.symm

private lemma lintegral_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ z in Metric.closedBall (0 : ℂ) T, 𝒢              ‖z‖⁻¹ = 𝒢              (2 * π * T) := by
  rw [← lintegral_indicator measurableSet_closedBall, ← 𝓫                                     ]
  have hsub : Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, hθ⟩
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  have hcongr : 𝔬       
      (fun p : ℝ × ℝ => 𝒢              p.1 •
        (Metric.closedBall (0 : ℂ) T).indicator (fun z => 𝒢              ‖z‖⁻¹)
          (𝒻.symm                  p))
      ((Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π).indicator fun _ => (1 : ℝ≥0∞))
      polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : (0 : ℝ) < r := hr
    have hnorm : ‖𝒻.symm                  (r, θ)‖ = r := by
      rw [𝔁                           , abs_of_pos hr0]
    dsimp only
    by_cases hle : r ≤ T
    · have hmem1 : 𝒻.symm                  (r, θ) ∈ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∈ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := ⟨⟨hr0, hle⟩, hθ⟩
      rw [𝒷                    hmem1, 𝒷                    hmem2, hnorm, smul_eq_mul,
        ← 𝒶                  hr0.le, mul_inv_cancel₀ hr0.ne', 𝔭                 ]
    · have hmem1 : 𝒻.symm                  (r, θ) ∉ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∉ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := fun h => hle h.1.2
      rw [𝒹                       hmem1, 𝒹                       hmem2, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setLIntegral_indicator hmeas, setLIntegral_one, 𝕃.mpr                 hsub,
    Measure.volume_eq_prod, Measure.prod_prod, 𝔢              , 𝓜              ,
    sub_zero, sub_neg_eq_add, ← two_mul, ← 𝒶                  hT, mul_comm]

private lemma integrableOn_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.closedBall (0 : ℂ) T) volume := by
  refine ⟨continuous_norm.measurable.inv.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ z in Metric.closedBall (0 : ℂ) T, ‖‖z‖⁻¹‖ₑ =
      ∫⁻ z in Metric.closedBall (0 : ℂ) T, 𝒢              ‖z‖⁻¹ := by
    refine setLIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
    rw [𝔪                    (inv_nonneg.mpr (norm_nonneg z))]
  rw [hcongr, lintegral_inv_norm_closedBall hT]
  exact 𝓼                    

private lemma integral_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    ∫ z in Metric.closedBall (0 : ℂ) T, ‖z‖⁻¹ = 2 * π * T := by
  have hint := integrableOn_inv_norm_closedBall hT
  have hnonneg : 0 ≤ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) T)] fun z : ℂ => ‖z‖⁻¹ :=
    𝓀                           fun z => inv_nonneg.mpr (norm_nonneg z)
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  rw [lintegral_inv_norm_closedBall hT] at h1
  have h2 : 0 ≤ ∫ z in Metric.closedBall (0 : ℂ) T, ‖z‖⁻¹ :=
    integral_nonneg fun z => inv_nonneg.mpr (norm_nonneg z)
  have h3 : 0 ≤ 2 * π * T := by positivity
  exact (Ń                            h2 h3).mp h1

private lemma integrableOn_inv_norm_sub_closedBall (a : ℂ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun z : ℂ => ‖(z - a)⁻¹‖) (Metric.closedBall (0 : ℂ) T) volume := by
  have htrans : IntegrableOn (fun z : ℂ => ‖z - a‖⁻¹) (Metric.closedBall (0 : ℂ) T) volume ↔
      IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (Metric.closedBall (-a) T) volume := by
    have hmp := measurePreserving_sub_right (volume : Measure ℂ) a
    have hpre : (fun z : ℂ => z - a) ⁻¹' Metric.closedBall (-a) T = Metric.closedBall (0 : ℂ) T := by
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
  have hunion : S₁ = (S₁ ∩ S₂) ∪ (S₁ \ S₂) := (𝔥                     S₁ S₂).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · exact (integrableOn_inv_norm_closedBall hT.le).mono_set 𝓐                     
  · have hfin : volume (S₁ \ S₂) < ⊤ :=
      lt_of_le_of_lt (measure_mono 𝓁               ) measure_closedBall_lt_top
    refine (integrableOn_const (C := T⁻¹) hfin.ne).mono'
      continuous_norm.measurable.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_closedBall)] with w hw
    have hgt : T < ‖w‖ := by
      have hnot : ¬ ‖w‖ ≤ T := by simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hw.2
      exact lt_of_not_ge hnot
    rw [𝒩                   (inv_nonneg.mpr (norm_nonneg w))]
    exact inv_anti₀ hT hgt.le

private lemma integral_inv_norm_sub_closedBall_le (a : ℂ) {T : ℝ} (hT : 0 < T) :
    ∫ z in Metric.closedBall (0 : ℂ) T, ‖(z - a)⁻¹‖ ≤ 2 * π * T := by
  simp_rw [norm_inv]
  have hmp := measurePreserving_sub_right (volume : Measure ℂ) a
  have hpre : (fun z : ℂ => z - a) ⁻¹' Metric.closedBall (-a) T = Metric.closedBall (0 : ℂ) T := by
    ext z
    simp [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
  have hshift : ∫ z in Metric.closedBall (0 : ℂ) T, ‖z - a‖⁻¹ =
      ∫ w in Metric.closedBall (-a) T, ‖w‖⁻¹ := by
    simpa [hpre] using
      (hmp.setIntegral_preimage_emb (Homeomorph.subRight a).measurableEmbedding
        (fun w : ℂ => ‖w‖⁻¹) (Metric.closedBall (-a) T))
  rw [hshift]
  set S₁ : Set ℂ := Metric.closedBall (-a) T
  set S₂ : Set ℂ := Metric.closedBall (0 : ℂ) T
  set I : Set ℂ := S₁ ∩ S₂
  set D₁ : Set ℂ := S₁ \ S₂
  set D₂ : Set ℂ := S₂ \ S₁
  have hmeasD₁ : MeasurableSet D₁ := measurableSet_closedBall.diff measurableSet_closedBall
  have hmeasD₂ : MeasurableSet D₂ := measurableSet_closedBall.diff measurableSet_closedBall
  have hdisj₁ : Disjoint I D₁ :=
    Disjoint.mono_left 𝓐                      disjoint_sdiff_self_right
  have hdisj₂ : Disjoint I D₂ :=
    Disjoint.mono_left 𝒽                     disjoint_sdiff_self_right
  have hunion₁ : I ∪ D₁ = S₁ := 𝔥                     S₁ S₂
  have hunion₂ : I ∪ D₂ = S₂ := by
    ext x
    simp only [I, D₂, 𝕢            , 𝔒                , 𝔯            ]
    tauto
  have hintS₁ : IntegrableOn (fun w : ℂ => ‖w‖⁻¹) S₁ volume := by
    have h1 := integrableOn_inv_norm_sub_closedBall a hT
    simp_rw [norm_inv] at h1
    have h2 := hmp.integrableOn_comp_preimage (Homeomorph.subRight a).measurableEmbedding
      (s := S₁) (f := fun w : ℂ => ‖w‖⁻¹)
    rw [hpre] at h2
    exact h2.mp h1
  have hintS₂ : IntegrableOn (fun w : ℂ => ‖w‖⁻¹) S₂ volume :=
    integrableOn_inv_norm_closedBall hT.le
  have hvol_eq : volume S₁ = volume S₂ := by
    have hmap := hmp.measure_preimage (s := S₁) measurableSet_closedBall.nullMeasurableSet
    rw [hpre] at hmap; exact hmap.symm
  have hvol_fin : volume I ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono 𝓐                     ) measure_closedBall_lt_top).ne
  have hvol_D : volume D₁ = volume D₂ := by
    have h1 : volume S₁ = volume I + volume D₁ := by
      rw [← measure_union hdisj₁ hmeasD₁, hunion₁]
    have h2 : volume S₂ = volume I + volume D₂ := by
      rw [← measure_union hdisj₂ hmeasD₂, hunion₂]
    have h3 : volume I + volume D₁ = volume I + volume D₂ := by rw [← h1, ← h2, hvol_eq]
    exact (𝕟                     hvol_fin).mp h3
  have hsplit₁ : ∫ w in S₁, ‖w‖⁻¹ = (∫ w in I, ‖w‖⁻¹) + (∫ w in D₁, ‖w‖⁻¹) := by
    rw [← setIntegral_union hdisj₁ hmeasD₁
      (hintS₁.mono_set 𝒽                    ) (hintS₁.mono_set 𝓁               ), hunion₁]
  have hsplit₂ : ∫ w in S₂, ‖w‖⁻¹ = (∫ w in I, ‖w‖⁻¹) + (∫ w in D₂, ‖w‖⁻¹) := by
    rw [← setIntegral_union hdisj₂ hmeasD₂
      (hintS₂.mono_set 𝓐                     ) (hintS₂.mono_set 𝓁               ), hunion₂]
  have hfinD₁ : volume D₁ < ⊤ :=
    lt_of_le_of_lt (measure_mono 𝓁               ) measure_closedBall_lt_top
  have hfinD₂ : volume D₂ < ⊤ := by rwa [← hvol_D]
  have hD₁ : ∫ w in D₁, ‖w‖⁻¹ ≤ ∫ _ in D₁, T⁻¹ := by
    refine setIntegral_mono_on (hintS₁.mono_set 𝓁               )
      (integrableOn_const hfinD₁.ne) hmeasD₁ fun w hw => ?_
    have hgt : T < ‖w‖ := by
      have hnot : ¬ ‖w‖ ≤ T := by simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hw.2
      exact lt_of_not_ge hnot
    exact inv_anti₀ hT hgt.le
  have hD₂ : ∫ _ in D₂, T⁻¹ ≤ ∫ w in D₂, ‖w‖⁻¹ := by
    refine setIntegral_mono_ae_restrict (integrableOn_const hfinD₂.ne)
      (hintS₂.mono_set 𝓁               ) ?_
    have hne0 : ∀ᵐ w : ℂ ∂volume, w ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_of_ae hne0, ae_restrict_mem hmeasD₂] with w hw0 hw
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hle : ‖w‖ ≤ T := by simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hw.1
    exact inv_anti₀ hpos hle
  have hconst : (∫ _ in D₁, T⁻¹) = ∫ _ in D₂, T⁻¹ := by
    rw [setIntegral_const, setIntegral_const, Measure.real, Measure.real, hvol_D]
  rw [hsplit₁, ← integral_inv_norm_closedBall hT.le, hsplit₂]
  linarith

private lemma lintegral_inv_norm_cube_compl {T : ℝ} (hT : 0 < T) :
    ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, 𝒢              ((‖z‖ ^ 3)⁻¹) =
      𝒢              (2 * π / T) := by
  rw [← lintegral_indicator measurableSet_closedBall.compl, ← 𝓫                                     ]
  have hsub : Set.Ioi T ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hT.trans hr, hθ⟩
  have hmeas : MeasurableSet (Set.Ioi T ×ˢ Set.Ioo (-π) π) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hcongr : 𝔬       
      (fun p : ℝ × ℝ => 𝒢              p.1 •
        (Metric.closedBall (0 : ℂ) T)ᶜ.indicator (fun z => 𝒢              ((‖z‖ ^ 3)⁻¹))
          (𝒻.symm                  p))
      ((Set.Ioi T ×ˢ Set.Ioo (-π) π).indicator fun p => 𝒢              ((p.1 ^ 2)⁻¹))
      polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : (0 : ℝ) < r := hr
    have hnorm : ‖𝒻.symm                  (r, θ)‖ = r := by
      rw [𝔁                           , abs_of_pos hr0]
    dsimp only
    by_cases hgt : T < r
    · have hmem1 : 𝒻.symm                  (r, θ) ∈ (Metric.closedBall (0 : ℂ) T)ᶜ := by
        rw [𝖄                , Metric.mem_closedBall, dist_zero_right, hnorm, not_le]
        exact hgt
      have hmem2 : (r, θ) ∈ Set.Ioi T ×ˢ Set.Ioo (-π) π := ⟨hgt, hθ⟩
      rw [𝒷                    hmem1, 𝒷                    hmem2, hnorm, smul_eq_mul,
        ← 𝒶                  hr0.le]
      congr 1
      have hrne : r ≠ 0 := hr0.ne'
      field_simp
    · have hmem1 : 𝒻.symm                  (r, θ) ∉ (Metric.closedBall (0 : ℂ) T)ᶜ := by
        rw [𝖄                , Metric.mem_closedBall, dist_zero_right, hnorm, not_le]
        exact hgt
      have hmem2 : (r, θ) ∉ Set.Ioi T ×ˢ Set.Ioo (-π) π := fun h => hgt h.1
      rw [𝒹                       hmem1, 𝒹                       hmem2, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setLIntegral_indicator hmeas, 𝕃.mpr                 hsub,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ => 𝒢              ((p.1 ^ 2)⁻¹)) (by fun_prop)]
  simp_rw [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ (by fun_prop)]
  have hint_r : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Set.Ioi T) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have hval_r : ∫ r in Set.Ioi T, r ^ (-2 : ℝ) = T⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hT]
    have hpow : T ^ ((-2 : ℝ) + 1) = T⁻¹ := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow]
    ring
  have hr_eq : ∫⁻ r in Set.Ioi T, 𝒢              ((r ^ 2)⁻¹) = 𝒢              T⁻¹ := by
    have hcongr_r : 𝔬        (fun r : ℝ => 𝒢              ((r ^ 2)⁻¹))
        (fun r : ℝ => 𝒢              (r ^ (-2 : ℝ))) (Set.Ioi T) := by
      intro r hr
      have hr0 : 0 < r := hT.trans hr
      dsimp only
      congr 1
      rw [Real.rpow_neg hr0.le, Real.rpow_two]
    have hnonneg_r : 0 ≤ᵐ[volume.restrict (Set.Ioi T)] fun r : ℝ => r ^ (-2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact Real.rpow_nonneg (hT.trans hr).le _
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_r,
      ← ofReal_integral_eq_lintegral_ofReal hint_r hnonneg_r, hval_r]
  rw [hr_eq, 𝓜              , sub_neg_eq_add, ← two_mul,
    ← 𝒶                  (inv_nonneg.mpr hT.le), inv_mul_eq_div]

private lemma norm_one_add_le {w : ℂ} (hre : (1 : ℝ) / 2 ≤ 1 + w.re) :
    ‖(1 : ℂ) + w‖ ≤ 1 + w.re + ‖w‖ ^ 2 := by
  have hrhs : 0 ≤ 1 + w.re + ‖w‖ ^ 2 := by positivity
  have hsq : ‖(1 : ℂ) + w‖ ^ 2 ≤ (1 + w.re + ‖w‖ ^ 2) ^ 2 := by
    have h1 : ‖(1 : ℂ) + w‖ ^ 2 = (1 + w.re) ^ 2 + w.im ^ 2 := by
      rw [𝔚              , 𝒾                   ]
      simp [sq]
    have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [𝔚              , 𝒾                   ]
      simp [sq]
    have him : w.im ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg w.re]
    nlinarith [sq_nonneg (‖w‖ ^ 2)]
  nlinarith [norm_nonneg ((1 : ℂ) + w)]

private lemma tail_pointwise_bound {m : ℕ} {ξ : Fin m → ℂ} (hsum : ∑ j, ξ j = 0)
    {z : ℂ} (hz : 3 * (∑ j, ‖ξ j‖) + 1 ≤ ‖z‖) :
    (∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖ ≤
      8 * (m : ℝ) * (∑ j, ‖ξ j‖) ^ 2 * (‖z‖ ^ 3)⁻¹ := by
  set R : ℝ := ∑ j, ‖ξ j‖
  have hR : 0 ≤ R := 𝔐                 fun j _ => norm_nonneg (ξ j)
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hzne : z ≠ 0 := norm_pos_iff.mp hzpos
  have hξle : ∀ j, ‖ξ j‖ ≤ R := fun j =>
    Finset.single_le_sum (fun i _ => norm_nonneg (ξ i)) (𝕆               j)
  have hsub_ge : ∀ j, ‖z‖ / 2 ≤ ‖z - ξ j‖ := fun j => by
    have h1 : ‖z‖ - ‖ξ j‖ ≤ ‖z - ξ j‖ := norm_sub_norm_le z (ξ j)
    have h2 := hξle j
    linarith
  have hsub_pos : ∀ j, 0 < ‖z - ξ j‖ := fun j => by linarith [hsub_ge j]
  have hsub_ne : ∀ j, z - ξ j ≠ 0 := fun j => norm_pos_iff.mp (hsub_pos j)
  have hupper_j : ∀ j, ‖(z - ξ j)⁻¹‖ ≤
      ‖z‖⁻¹ * (1 + (ξ j / z).re + 6 * R ^ 2 * (‖z‖ ^ 2)⁻¹) := by
    intro j
    set w : ℂ := ξ j / (z - ξ j)
    have hfac : (z - ξ j)⁻¹ = z⁻¹ * (1 + w) := by
      dsimp [w]
      have h1 := hzne
      have h2 := hsub_ne j
      field_simp
      ring
    have hw_le : ‖w‖ ≤ 1 / 2 := by
      dsimp [w]
      rw [norm_div]
      have hden : 2 * R ≤ ‖z - ξ j‖ := by
        have h1 : ‖z‖ - ‖ξ j‖ ≤ ‖z - ξ j‖ := norm_sub_norm_le z (ξ j)
        linarith [hξle j]
      rw [div_le_iff₀ (hsub_pos j)]
      linarith [hξle j]
    have hre : (1 : ℝ) / 2 ≤ 1 + w.re := by
      have h1 : -‖w‖ ≤ w.re := (abs_le.mp (𝓸                      w)).1
      linarith
    have hw_split : w = ξ j / z + (ξ j) ^ 2 / (z * (z - ξ j)) := by
      dsimp [w]
      have h1 := hzne
      have h2 := hsub_ne j
      field_simp
      ring
    have hterm1 : ((ξ j) ^ 2 / (z * (z - ξ j))).re ≤ 2 * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by
      calc ((ξ j) ^ 2 / (z * (z - ξ j))).re
          ≤ ‖(ξ j) ^ 2 / (z * (z - ξ j))‖ := 𝓲                  _
        _ = ‖ξ j‖ ^ 2 / (‖z‖ * ‖z - ξ j‖) := by rw [norm_div, norm_pow, norm_mul]
        _ ≤ R ^ 2 / (‖z‖ * (‖z‖ / 2)) := by
            gcongr
            exact hξle j
            exact hsub_ge j
        _ = 2 * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by field_simp
    have hterm2 : ‖w‖ ^ 2 ≤ 4 * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by
      dsimp [w]
      rw [norm_div, div_pow]
      calc ‖ξ j‖ ^ 2 / ‖z - ξ j‖ ^ 2
          ≤ R ^ 2 / (‖z‖ / 2) ^ 2 := by
            gcongr
            exact hξle j
            exact hsub_ge j
        _ = 4 * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by field_simp; ring
    have hw_re : w.re = (ξ j / z).re + ((ξ j) ^ 2 / (z * (z - ξ j))).re := by
      rw [hw_split, 𝓵             ]
    rw [hfac, norm_mul, norm_inv]
    gcongr
    have h1 := norm_one_add_le hre
    linarith
  have hsum_re : ∑ j : Fin m, (ξ j / z).re = 0 := by
    have h1 : ∑ j : Fin m, (ξ j / z).re = (∑ j : Fin m, ξ j / z).re := by
      rw [Ŏ             ]
    rw [h1, ← 𝖈             , hsum, zero_div, ŉ              ]
  have hupper : ∑ j : Fin m, ‖(z - ξ j)⁻¹‖ ≤
      (m : ℝ) * ‖z‖⁻¹ + 6 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
    calc ∑ j : Fin m, ‖(z - ξ j)⁻¹‖
        ≤ ∑ j : Fin m, ‖z‖⁻¹ * (1 + (ξ j / z).re + 6 * R ^ 2 * (‖z‖ ^ 2)⁻¹) :=
          𝓔                 fun j _ => hupper_j j
      _ = ‖z‖⁻¹ * ∑ j : Fin m, (1 + (ξ j / z).re + 6 * R ^ 2 * (‖z‖ ^ 2)⁻¹) := by
          rw [← 𝓬             ]
      _ = ‖z‖⁻¹ * ((m : ℝ) + 0 + (m : ℝ) * (6 * R ^ 2 * (‖z‖ ^ 2)⁻¹)) := by
          simp [𝕞                     , hsum_re]
      _ = (m : ℝ) * ‖z‖⁻¹ + 6 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
          have hz0 : ‖z‖ ≠ 0 := hzpos.ne'
          field_simp
          ring
  have hident : ∑ j : Fin m, (z - ξ j)⁻¹ =
      (m : ℂ) * z⁻¹ + ∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j)) := by
    have hj : ∀ j : Fin m, (z - ξ j)⁻¹ = z⁻¹ + ξ j / z ^ 2 + (ξ j) ^ 2 / (z ^ 2 * (z - ξ j)) := by
      intro j
      have h1 := hzne
      have h2 := hsub_ne j
      field_simp
      ring
    simp_rw [hj, 𝕞                     , ← 𝖈             , hsum, zero_div, add_zero]
    simp
  have herr : ‖∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖ ≤
      2 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
    calc ‖∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖
        ≤ ∑ j : Fin m, ‖(ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, 2 * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
          refine 𝓔                 fun j _ => ?_
          rw [norm_div, norm_pow, norm_mul, norm_pow]
          calc ‖ξ j‖ ^ 2 / (‖z‖ ^ 2 * ‖z - ξ j‖)
              ≤ R ^ 2 / (‖z‖ ^ 2 * (‖z‖ / 2)) := by
                gcongr
                exact hξle j
                exact hsub_ge j
            _ = 2 * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
                have hz0 : ‖z‖ ≠ 0 := hzpos.ne'
                field_simp
      _ = 2 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
          simp
          ring
  have hlower : (m : ℝ) * ‖z‖⁻¹ - 2 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ ≤
      ‖∑ j : Fin m, (z - ξ j)⁻¹‖ := by
    have htri : ‖(m : ℂ) * z⁻¹‖ - ‖∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖ ≤
        ‖(m : ℂ) * z⁻¹ + ∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖ := by
      have h := norm_add_le ((m : ℂ) * z⁻¹ + ∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j)))
        (-(∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))))
      rw [add_neg_cancel_right, norm_neg] at h
      linarith
    rw [← hident, norm_mul, 𝓒                   , norm_inv] at htri
    linarith
  linarith

theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_case2Proof :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro n k _ hkn G hG hdG hcG ξ hξ ε hε
  have hsum : ∑ j : Fin (n - k), ξ j = 0 := sum_roots_eq_zero hkn hG hdG hcG hξ
  set R : ℝ := ∑ j : Fin (n - k), ‖ξ j‖
  have hR : 0 ≤ R := 𝔐                 fun j _ => norm_nonneg (ξ j)
  set T₀ : ℝ := max (3 * R + 1) (16 * ((n - k : ℕ) : ℝ) * R ^ 2 / ε + 1)
  refine ⟨T₀, fun T hT => ?_⟩
  have hT_R : 3 * R + 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT_ε : 16 * ((n - k : ℕ) : ℝ) * R ^ 2 / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT_pos : 0 < T := by linarith
  let f : ℂ → ℝ := fun z => (∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖
  have hf_nonneg : ∀ z : ℂ, 0 ≤ f z := fun z => sub_nonneg.mpr (norm_sum_le _ _)
  have hint_sum : IntegrableOn (fun z : ℂ => ∑ j, ‖(z - ξ j)⁻¹‖)
      (Metric.closedBall (0 : ℂ) T) volume :=
    integrable_finsetSum 𝕁           fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) hT_pos
  have hmeas_V : Measurable (fun z : ℂ => ∑ j, (z - ξ j)⁻¹) :=
    𝕥                     𝕁           fun j _ => (measurable_id.sub measurable_const).inv
  have hint_V : IntegrableOn (fun z : ℂ => ‖∑ j, (z - ξ j)⁻¹‖)
      (Metric.closedBall (0 : ℂ) T) volume := by
    refine hint_sum.mono' hmeas_V.norm.aestronglyMeasurable ?_
    exact 𝓀                           fun z => by
      rw [𝒩                   (norm_nonneg _)]
      exact norm_sum_le _ _
  have hint_f : IntegrableOn f (Metric.closedBall (0 : ℂ) T) volume :=
    hint_sum.sub hint_V
  have hball_int : ∫ z in Metric.closedBall (0 : ℂ) T, f z ≤
      2 * π * ((n - k : ℕ) : ℝ) * T - ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ := by
    have hsub_int : ∫ z in Metric.closedBall (0 : ℂ) T, f z =
        (∫ z in Metric.closedBall (0 : ℂ) T, ∑ j, ‖(z - ξ j)⁻¹‖) -
          ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ :=
      integral_sub hint_sum hint_V
    have hsum_int : ∫ z in Metric.closedBall (0 : ℂ) T, ∑ j, ‖(z - ξ j)⁻¹‖ =
        ∑ j, ∫ z in Metric.closedBall (0 : ℂ) T, ‖(z - ξ j)⁻¹‖ :=
      integral_finsetSum 𝕁           fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) hT_pos
    have hsum_le : ∑ j, ∫ z in Metric.closedBall (0 : ℂ) T, ‖(z - ξ j)⁻¹‖ ≤
        2 * π * ((n - k : ℕ) : ℝ) * T := by
      calc ∑ j, ∫ z in Metric.closedBall (0 : ℂ) T, ‖(z - ξ j)⁻¹‖
          ≤ ∑ _ : Fin (n - k), (2 * π * T) :=
            𝓔                 fun j _ => integral_inv_norm_sub_closedBall_le (ξ j) hT_pos
        _ = 2 * π * ((n - k : ℕ) : ℝ) * T := by simp; ring
    linarith
  have hball_nonneg : 0 ≤ 2 * ((n - k : ℕ) : ℝ) * T -
      1 / π * ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ := by
    have h1 : 0 ≤ ∫ z in Metric.closedBall (0 : ℂ) T, f z := integral_nonneg hf_nonneg
    have h2 : 0 ≤ (1 / π) * (2 * π * ((n - k : ℕ) : ℝ) * T -
        ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) := by
      have hpi : 0 < 1 / π := one_div_pos.mpr 𝔑          
      nlinarith
    have h3 : (1 / π) * (2 * π * ((n - k : ℕ) : ℝ) * T -
        ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) =
        2 * ((n - k : ℕ) : ℝ) * T -
          1 / π * ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ := by
      have hpi : π ≠ 0 := Real.pi_ne_zero
      field_simp
    linarith
  have hball_lint : 𝒢              (1 / π) *
      ∫⁻ z in Metric.closedBall (0 : ℂ) T, 𝒢              (f z) ≤
      𝒢              (2 * ((n - k : ℕ) : ℝ) * T -
        1 / π * ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_f (𝓀                           hf_nonneg),
      ← 𝒶                  (one_div_nonneg.mpr 𝔑.le          )]
    refine 𝓑                        ?_
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hpi_pos : 0 < 1 / π := one_div_pos.mpr 𝔑          
    have hmul : 1 / π * (2 * π * ((n - k : ℕ) : ℝ) * T -
        ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) =
        2 * ((n - k : ℕ) : ℝ) * T -
          1 / π * ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ := by
      field_simp
    nlinarith
  have htail_lint : 𝒢              (1 / π) *
      ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, 𝒢              (f z) ≤ 𝒢              ε := by
    have hle1 : ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, 𝒢              (f z) ≤
        ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ,
          𝒢              (8 * ((n - k : ℕ) : ℝ) * R ^ 2) * 𝒢              ((‖z‖ ^ 3)⁻¹) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
      have hgt : T < ‖z‖ := by
        have hnot : ¬ ‖z‖ ≤ T := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        exact lt_of_not_ge hnot
      rw [← 𝒶                  (by positivity)]
      exact 𝓑                        (tail_pointwise_bound hsum (by linarith))
    have hle2 : ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ,
          𝒢              (8 * ((n - k : ℕ) : ℝ) * R ^ 2) * 𝒢              ((‖z‖ ^ 3)⁻¹) =
        𝒢              (8 * ((n - k : ℕ) : ℝ) * R ^ 2) * 𝒢              (2 * π / T) := by
      rw [lintegral_const_mul' _ _ 𝓙                    , lintegral_inv_norm_cube_compl hT_pos]
    calc 𝒢              (1 / π) *
            ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, 𝒢              (f z)
        ≤ 𝒢              (1 / π) *
            (𝒢              (8 * ((n - k : ℕ) : ℝ) * R ^ 2) * 𝒢              (2 * π / T)) := by
          gcongr
          exact hle1.trans_eq hle2
      _ = 𝒢              (16 * ((n - k : ℕ) : ℝ) * R ^ 2 / T) := by
          rw [← 𝒶                  (by positivity),
            ← 𝒶                  (one_div_nonneg.mpr 𝔑.le          )]
          congr 1
          have hpi : π ≠ 0 := Real.pi_ne_zero
          field_simp
          ring
      _ ≤ 𝒢              ε := by
          refine 𝓑                        ?_
          rw [div_le_iff₀ hT_pos]
          have h1 : 16 * ((n - k : ℕ) : ℝ) * R ^ 2 / ε ≤ T := by linarith
          have h2 := (div_le_iff₀ hε).mp h1
          linarith
  change 𝒢              (1 / π) * ∫⁻ z : ℂ, 𝒢              (f z) ≤ _
  have hsplit : ∫⁻ z : ℂ, 𝒢              (f z) =
      (∫⁻ z in Metric.closedBall (0 : ℂ) T, 𝒢              (f z)) +
        ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, 𝒢              (f z) :=
    (lintegral_add_compl (fun z => 𝒢              (f z)) measurableSet_closedBall).symm
  rw [hsplit, mul_add, 𝓃                  hball_nonneg hε.le]
  exact add_le_add hball_lint htail_lint

end OMACombCase2


namespace OMACombCase3


/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3`
(Steps 2 and 3 of `lem:sampled-derivative`: Fourier cosine expansion of `P_k`,
circular rearrangement on `|z| ≤ 2 R`, and contour-shift bound on `2 R < |z| ≤ T`).
-/

open Polynomial MeasureTheory Real
open scoped ENNReal

namespace Erdos114H3

/- Module 1: `Pk` properties and Fourier cosine series -/

noncomputable def Pk (k : ℕ) (v : ℝ) : ℝ :=
  1 / (k : ℝ) * ∑ j : Fin k, |𝒦        ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))|

lemma Pk_periodic (k : ℕ) (hk : 1 ≤ k) : 𝕱                 (Pk k) π := by
  intro v
  unfold Pk
  congr 1
  have hk0 : (k : ℝ) ≠ 0 := 𝒸.mpr                (by omega)
  let e : Fin k ≃ Fin k :=
    { toFun := fun j => ⟨(j.1 + 1) % k, đ          _ (by omega)⟩
      invFun := fun j => ⟨(j.1 + k - 1) % k, đ          _ (by omega)⟩
      left_inv := fun j => by
        ext
        dsimp only
        by_cases hj : j.1 + 1 < k
        · rw [𝓢                hj, show j.1 + 1 + k - 1 = j.1 + k by omega,
            𝖆                , 𝓢                j.2]
        · have hj1 : j.1 + 1 = k := by omega
          rw [hj1, 𝕮           , 𝖘           , 𝓢                (by omega)]
          omega
      right_inv := fun j => by
        ext
        dsimp only
        by_cases hj : j.1 = 0
        · rw [hj, 𝖘           ]
          have hmod : (k - 1) % k = k - 1 := 𝓢                (by omega)
          rw [hmod, show k - 1 + 1 = k by omega, 𝕮           ]
        · have hsub : j.1 + k - 1 = (j.1 - 1) + k := by omega
          have hmod : (j.1 - 1) % k = j.1 - 1 := 𝓢                (by omega)
          rw [hsub, 𝖆                , hmod, show j.1 - 1 + 1 = j.1 by omega,
            𝓢                j.2] }
  refine Ļ                 e _ _ (fun j => ?_)
  dsimp [e]
  by_cases hj : j.1 + 1 < k
  · rw [𝓢                hj]
    congr 2
    push_cast
    ring
  · have hj1 : j.1 + 1 = k := by omega
    rw [hj1, 𝕮           ]
    have harg : (v + π + (j.1 : ℝ) * π) / (k : ℝ) = (v + ((0 : ℕ) : ℝ) * π) / (k : ℝ) + π := by
      have hjr : (j.1 : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hj1
      simp only [𝕤            , zero_mul, add_zero]
      field_simp [hk0]
      linear_combination π * hjr
    rw [harg, 𝕓              , abs_neg]

lemma Pk_continuous (k : ℕ) : Continuous (Pk k) := by
  unfold Pk
  fun_prop

lemma Pk_nonneg (k : ℕ) (v : ℝ) : 0 ≤ Pk k v := by
  unfold Pk
  positivity

lemma sin_pi_div_two_k_pos (k : ℕ) (hk : 1 ≤ k) : 0 < 𝒦        (π / (2 * (k : ℝ))) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2k : (2 : ℝ) ≤ 2 * (k : ℝ) := by linarith
    calc π / (2 * (k : ℝ)) ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le (by positivity) h2k
      _ < π := by linarith [pi_pos]

lemma Pk_eq_cos_div (k : ℕ) (hk : 1 ≤ k) {v : ℝ} (hv0 : 0 ≤ v) (hvπ : v ≤ π) :
    Pk k v = 𝒳        ((v - π / 2) / (k : ℝ)) / ((k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))) := by
  have hk0 : (k : ℝ) ≠ 0 := 𝒸.mpr                (by omega)
  have hsin_pos : 0 < 𝒦        (π / (2 * (k : ℝ))) := sin_pi_div_two_k_pos k hk
  have hden : (k : ℝ) * 𝒦        (π / (2 * (k : ℝ))) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  unfold Pk
  have habs : ∀ j : Fin k, |𝒦        ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))| =
      𝒦        ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ)) := by
    intro j
    apply abs_of_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < k)]
      have hj : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.2
      nlinarith [pi_pos]
  simp_rw [habs]
  have htel : 2 * 𝒦        (π / (2 * (k : ℝ))) *
      ∑ j : Fin k, 𝒦        ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ)) =
      2 * 𝒳        ((v - π / 2) / (k : ℝ)) := by
    rw [𝓬             ]
    have hterm : ∀ j : ℕ, 2 * 𝒦        (π / (2 * (k : ℝ))) *
        𝒦        ((v + (j : ℝ) * π) / (k : ℝ)) =
        𝒳        ((v + ((j : ℝ) - 1 / 2) * π) / (k : ℝ)) -
        𝒳        ((v + (((j + 1 : ℕ) : ℝ) - 1 / 2) * π) / (k : ℝ)) := by
      intro j
      have h1 : (v + ((j : ℝ) - 1 / 2) * π) / (k : ℝ) =
          (v + (j : ℝ) * π) / (k : ℝ) - π / (2 * (k : ℝ)) := by
        field_simp [hk0]; ring
      have h2 : (v + (((j + 1 : ℕ) : ℝ) - 1 / 2) * π) / (k : ℝ) =
          (v + (j : ℝ) * π) / (k : ℝ) + π / (2 * (k : ℝ)) := by
        push_cast; field_simp [hk0]; ring
      rw [h1, h2, 𝖕           , 𝖖           ]
      ring
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 * 𝒦        (π / (2 * (k : ℝ))) *
        𝒦        ((v + (j : ℝ) * π) / (k : ℝ)))]
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun j => 𝒳        ((v + ((j : ℝ) - 1 / 2) * π) / (k : ℝ))) k]
    have hlast : (v + ((k : ℝ) - 1 / 2) * π) / (k : ℝ) = (v - π / 2) / (k : ℝ) + π := by
      field_simp [hk0]; ring
    have hfirst : (v + (((0 : ℕ) : ℝ) - 1 / 2) * π) / (k : ℝ) = (v - π / 2) / (k : ℝ) := by
      simp only [𝕤            ]; ring
    rw [hlast, hfirst, Real.cos_add_pi]
    ring
  calc 1 / (k : ℝ) * (∑ j : Fin k, 𝒦        ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))) *
        ((k : ℝ) * 𝒦        (π / (2 * (k : ℝ))))
      = (2 * 𝒦        (π / (2 * (k : ℝ))) *
          ∑ j : Fin k, 𝒦        ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))) / 2 := by
        have : (1 / (k : ℝ)) * (k : ℝ) = 1 := one_div_mul_cancel hk0
        linear_combination (∑ j : Fin k, 𝒦        ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))) *
          𝒦        (π / (2 * (k : ℝ))) * this
    _ = (2 * 𝒳        ((v - π / 2) / (k : ℝ))) / 2 := by rw [htel]
    _ = 𝒳        ((v - π / 2) / (k : ℝ)) := by ring

lemma Pk_le_max (k : ℕ) (hk : 1 ≤ k) (v : ℝ) :
    Pk k v ≤ 1 / ((k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))) := by
  obtain ⟨n, hn0, hnπ⟩ : ∃ n : ℤ, 0 ≤ v - n * π ∧ v - n * π < π := by
    refine ⟨⌊v / π⌋, ?_, ?_⟩
    · have := 𝕯            (v / π)
      have := (le_div_iff₀ pi_pos).mp this
      linarith
    · have := 𝕹                    (v / π)
      have := (div_lt_iff₀ pi_pos).mp this
      linarith
  have hper : Pk k v = Pk k (v - n * π) := by
    have := (Pk_periodic k hk).int_mul (-n) v
    simpa [sub_eq_add_neg, neg_mul] using this.symm
  rw [hper, Pk_eq_cos_div k hk hn0 hnπ.le]
  have hden : 0 < (k : ℝ) * 𝒦        (π / (2 * (k : ℝ))) := by
    have := sin_pi_div_two_k_pos k hk
    positivity
  exact div_le_div_of_nonneg_right (Real.cos_le_one _) hden.le

lemma Pk_zero (k : ℕ) (hk : 1 ≤ k) :
    Pk k 0 = 1 / ((k : ℝ) * 𝓳        (π / (2 * (k : ℝ)))) := by
  rw [Pk_eq_cos_div k hk le_rfl pi_pos.le]
  have h1 : (0 - π / 2) / (k : ℝ) = -(π / (2 * (k : ℝ))) := by ring
  rw [h1, 𝔶           , Real.tan_eq_sin_div_cos]
  have hk0 : (k : ℝ) ≠ 0 := 𝒸.mpr                (by omega)
  have hsin : 𝒦        (π / (2 * (k : ℝ))) ≠ 0 := (sin_pi_div_two_k_pos k hk).ne'
  field_simp [hk0, hsin]

lemma alpha_nonneg (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ 1 / ((k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))) - 2 / π := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hsin_pos : 0 < 𝒦        (π / (2 * (k : ℝ))) := sin_pi_div_two_k_pos k hk
  have hsin_le : 𝒦        (π / (2 * (k : ℝ))) ≤ π / (2 * (k : ℝ)) :=
    Real.sin_le (by positivity)
  have hmul : (k : ℝ) * 𝒦        (π / (2 * (k : ℝ))) ≤ π / 2 := by
    calc (k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))
        ≤ (k : ℝ) * (π / (2 * (k : ℝ))) := by gcongr
      _ = π / 2 := by field_simp [hkpos.ne']
  have hdiv : 2 / π ≤ 1 / ((k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))) := by
    rw [div_le_div_iff₀ pi_pos (by positivity)]
    linarith
  linarith

lemma integral_cos_mul_cos_Icc (k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    ∫ v in (0 : ℝ)..π, 𝒳        ((v - π / 2) / (k : ℝ)) * 𝒳        (2 * (m : ℝ) * v) =
      -(2 * (k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))) /
        (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) := by
  have hk0 : (k : ℝ) ≠ 0 := 𝒸.mpr                (by omega)
  have hden : 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1 ≠ 0 := by
    by_cases hm : m = 0
    · simp [hm]
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ m ^ 2 := by rcases lt_or_gt_of_ne hm with h | h <;> nlinarith
        exact_mod_cast this
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
        exact_mod_cast this
      nlinarith
  have ha : 2 * (m : ℝ) + 1 / (k : ℝ) ≠ 0 := by
    intro h
    have h1 : 2 * (k : ℝ) * (m : ℝ) = -1 := by
      have := congr_arg (fun x => x * (k : ℝ)) h
      field_simp [hk0] at this
      linarith
    have h2 : (2 * ((k : ℤ) * m) : ℤ) = -1 := by
      have : ((2 * ((k : ℤ) * m) : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      exact 𝕿                  this
    omega
  have hb : 2 * (m : ℝ) - 1 / (k : ℝ) ≠ 0 := by
    intro h
    have h1 : 2 * (k : ℝ) * (m : ℝ) = 1 := by
      have := congr_arg (fun x => x * (k : ℝ)) h
      field_simp [hk0] at this
      linarith
    have h2 : (2 * ((k : ℤ) * m) : ℤ) = 1 := by
      have : ((2 * ((k : ℤ) * m) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact 𝕿                  this
    omega
  let F : ℝ → ℝ := fun v =>
    (1 / 2) * (𝒦        ((2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ))) /
        (2 * (m : ℝ) + 1 / (k : ℝ)) +
      𝒦        ((2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ))) /
        (2 * (m : ℝ) - 1 / (k : ℝ)))
  have hderiv : ∀ v ∈ 𝔜        (0 : ℝ) π,
      HasDerivAt F (𝒳        ((v - π / 2) / (k : ℝ)) * 𝒳        (2 * (m : ℝ) * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun v => (2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ)))
        (2 * (m : ℝ) + 1 / (k : ℝ)) v := by
      simpa using ((hasDerivAt_id v).const_mul (2 * (m : ℝ) + 1 / (k : ℝ))).sub_const
        (π / (2 * (k : ℝ)))
    have h2 : HasDerivAt (fun v => (2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ)))
        (2 * (m : ℝ) - 1 / (k : ℝ)) v := by
      simpa using ((hasDerivAt_id v).const_mul (2 * (m : ℝ) - 1 / (k : ℝ))).add_const
        (π / (2 * (k : ℝ)))
    have hs1 := (𝕸                   _).comp v h1
    have hs2 := (𝕸                   _).comp v h2
    have hd1 : HasDerivAt
        (fun v => 𝒦        ((2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ))) /
          (2 * (m : ℝ) + 1 / (k : ℝ)))
        (𝒳        ((2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ)))) v := by
      have h := hs1.div_const (2 * (m : ℝ) + 1 / (k : ℝ))
      rwa [mul_div_cancel_right₀ _ ha] at h
    have hd2 : HasDerivAt
        (fun v => 𝒦        ((2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ))) /
          (2 * (m : ℝ) - 1 / (k : ℝ)))
        (𝒳        ((2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ)))) v := by
      have h := hs2.div_const (2 * (m : ℝ) - 1 / (k : ℝ))
      rwa [mul_div_cancel_right₀ _ hb] at h
    have hsum := (hd1.add hd2).const_mul (1 / 2)
    have hval : 1 / 2 * (𝒳        ((2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ))) +
        𝒳        ((2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ)))) =
        𝒳        ((v - π / 2) / (k : ℝ)) * 𝒳        (2 * (m : ℝ) * v) := by
      have heq1 : (2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ)) =
          2 * (m : ℝ) * v + (v - π / 2) / (k : ℝ) := by field_simp [hk0]; ring
      have heq2 : (2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ)) =
          2 * (m : ℝ) * v - (v - π / 2) / (k : ℝ) := by field_simp [hk0]; ring
      rw [heq1, heq2, 𝖖           , 𝖕           ]
      ring
    rw [hval] at hsum
    exact hsum
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [F]
  have hs1 : 𝒦        ((2 * (m : ℝ) + 1 / (k : ℝ)) * π - π / (2 * (k : ℝ))) =
      𝒦        (π / (2 * (k : ℝ))) := by
    have : (2 * (m : ℝ) + 1 / (k : ℝ)) * π - π / (2 * (k : ℝ)) =
        π / (2 * (k : ℝ)) + (m : ℝ) * (2 * π) := by field_simp [hk0]; ring
    rw [this, 𝔈                          ]
  have hs2 : 𝒦        ((2 * (m : ℝ) - 1 / (k : ℝ)) * π + π / (2 * (k : ℝ))) =
      -𝒦        (π / (2 * (k : ℝ))) := by
    have : (2 * (m : ℝ) - 1 / (k : ℝ)) * π + π / (2 * (k : ℝ)) =
        -(π / (2 * (k : ℝ))) + (m : ℝ) * (2 * π) := by field_simp [hk0]; ring
    rw [this, 𝔈                          , 𝔵           ]
  rw [hs1, hs2]
  simp only [mul_zero, zero_sub, zero_add, 𝔵           ]
  have ha1 : 2 * (k : ℝ) * (m : ℝ) + 1 ≠ 0 := by
    intro h; apply ha; field_simp [hk0]; linarith
  have hb1 : 2 * (k : ℝ) * (m : ℝ) - 1 ≠ 0 := by
    intro h; apply hb; field_simp [hk0]; linarith
  have h1 : 1 / (2 * (m : ℝ) + 1 / (k : ℝ)) - 1 / (2 * (m : ℝ) - 1 / (k : ℝ)) =
      -(2 * (k : ℝ)) / (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) := by
    have hfa : 2 * (m : ℝ) + 1 / (k : ℝ) = (2 * (k : ℝ) * (m : ℝ) + 1) / (k : ℝ) := by
      field_simp [hk0]
    have hfb : 2 * (m : ℝ) - 1 / (k : ℝ) = (2 * (k : ℝ) * (m : ℝ) - 1) / (k : ℝ) := by
      field_simp [hk0]
    have hfac : 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1 =
        (2 * (k : ℝ) * (m : ℝ) + 1) * (2 * (k : ℝ) * (m : ℝ) - 1) := by ring
    rw [hfa, hfb, hfac]
    field_simp [hk0, ha1, hb1]
    ring
  calc 1 / 2 * (𝒦        (π / (2 * (k : ℝ))) / (2 * (m : ℝ) + 1 / (k : ℝ)) +
          -𝒦        (π / (2 * (k : ℝ))) / (2 * (m : ℝ) - 1 / (k : ℝ))) -
        1 / 2 * (-𝒦        (π / (2 * (k : ℝ))) / (2 * (m : ℝ) + 1 / (k : ℝ)) +
          𝒦        (π / (2 * (k : ℝ))) / (2 * (m : ℝ) - 1 / (k : ℝ)))
      = 𝒦        (π / (2 * (k : ℝ))) *
          (1 / (2 * (m : ℝ) + 1 / (k : ℝ)) - 1 / (2 * (m : ℝ) - 1 / (k : ℝ))) := by ring
    _ = 𝒦        (π / (2 * (k : ℝ))) * (-(2 * (k : ℝ)) / (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1)) := by
        rw [h1]
    _ = -(2 * (k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))) / (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) := by
        ring

lemma integral_cos_mul_sin_Icc (k : ℕ) (m : ℤ) :
    ∫ v in (0 : ℝ)..π, 𝒳        ((v - π / 2) / (k : ℝ)) * 𝒦        (2 * (m : ℝ) * v) = 0 := by
  have hsym : ∫ v in (0 : ℝ)..π, 𝒳        ((v - π / 2) / (k : ℝ)) * 𝒦        (2 * (m : ℝ) * v) =
      ∫ v in (0 : ℝ)..π, 𝒳        (((π - v) - π / 2) / (k : ℝ)) *
        𝒦        (2 * (m : ℝ) * (π - v)) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun v => 𝒳        ((v - π / 2) / (k : ℝ)) * 𝒦        (2 * (m : ℝ) * v)) π (a := 0) (b := π)
    simpa using this.symm
  have hneg : ∀ v : ℝ, 𝒳        (((π - v) - π / 2) / (k : ℝ)) * 𝒦        (2 * (m : ℝ) * (π - v)) =
      -(𝒳        ((v - π / 2) / (k : ℝ)) * 𝒦        (2 * (m : ℝ) * v)) := by
    intro v
    have h1 : ((π - v) - π / 2) / (k : ℝ) = -((v - π / 2) / (k : ℝ)) := by ring
    have h2 : 2 * (m : ℝ) * (π - v) = -(2 * (m : ℝ) * v) + (m : ℝ) * (2 * π) := by ring
    rw [h1, h2, 𝔶           , 𝔈                          , 𝔵           ]
    ring
  simp_rw [hneg, intervalIntegral.integral_neg] at hsym
  linarith

lemma integral_Pk_zero_pi (k : ℕ) (hk : 1 ≤ k) :
    ∫ v in (0 : ℝ)..π, Pk k v = 2 := by
  have hEq : 𝔬        (Pk k)
      (fun v => 𝒳        ((v - π / 2) / (k : ℝ)) / ((k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))))
      (𝔜        0 π) := by
    intro v hv
    rw [𝔎              pi_pos.le] at hv
    exact Pk_eq_cos_div k hk hv.1 hv.2
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_div]
  have h0 := integral_cos_mul_cos_Icc k hk 0
  simp only [𝖗            , mul_zero, zero_mul, 𝖑            , mul_one, zero_pow two_ne_zero,
    zero_sub, div_neg, div_one, neg_neg] at h0
  rw [h0]
  have hk0 : (k : ℝ) ≠ 0 := 𝒸.mpr                (by omega)
  have hsin : 𝒦        (π / (2 * (k : ℝ))) ≠ 0 := (sin_pi_div_two_k_pos k hk).ne'
  field_simp [hk0, hsin]

lemma hasSum_int_even {f : ℤ → ℝ} {s : ℝ} (hs : HasSum f s) (heven : ∀ m : ℤ, f (-m) = f m) :
    HasSum (fun q : ℕ => 2 * f (q + 1 : ℕ)) (s - f 0) := by
  have hpos : Summable (fun q : ℕ => f (q + 1 : ℕ)) :=
    hs.summable.comp_injective (fun a b h => by omega)
  have hneg : Summable (fun q : ℕ => f (-(q + 1 : ℕ))) :=
    hs.summable.comp_injective (fun a b h => by omega)
  have htsum : s = f 0 + (∑' q : ℕ, f (q + 1 : ℕ)) + (∑' q : ℕ, f (-(q + 1 : ℕ))) := by
    have hpart : HasSum f (f 0 + (∑' q : ℕ, f (q + 1 : ℕ)) + (∑' q : ℕ, f (-(q + 1 : ℕ)))) := by
      have h1 : HasSum (fun n : ℕ => f (n : ℤ)) (f 0 + ∑' q : ℕ, f (q + 1 : ℕ)) := by
        rw [← hasSum_nat_add_iff' 1]
        simpa using hpos.hasSum
      have h2 : HasSum (fun n : ℕ => f (𝕒           n)) (∑' q : ℕ, f (-(q + 1 : ℕ))) := by
        simpa [Int.negSucc_eq] using hneg.hasSum
      have hsum_sum : HasSum (Sum.elim (fun n : ℕ => f (n : ℤ)) (fun n : ℕ => f (𝕒           n)))
          ((f 0 + ∑' q : ℕ, f (q + 1 : ℕ)) + ∑' q : ℕ, f (-(q + 1 : ℕ))) :=
        h1.sum h2
      let e : ℕ ⊕ ℕ ≃ ℤ :=
        { toFun := Sum.elim Ē         𝕒          
          invFun := fun z => match z with
            | Ē         n => Sum.inl n
            | 𝕒           n => Sum.inr n
          left_inv := fun x => by cases x <;> rfl
          right_inv := fun z => by cases z <;> rfl }
      rw [← e.hasSum_iff]
      convert hsum_sum using 1
      ext x
      cases x <;> rfl
    exact hs.unique hpart
  have heq : (∑' q : ℕ, f (-(q + 1 : ℕ))) = ∑' q : ℕ, f (q + 1 : ℕ) := by
    congr 1; ext q; exact heven (q + 1 : ℕ)
  have h2 : HasSum (fun q : ℕ => 2 * f (q + 1 : ℕ)) (2 * ∑' q : ℕ, f (q + 1 : ℕ)) :=
    hpos.hasSum.mul_left 2
  convert h2 using 1
  linarith

lemma Pk_hasSum_fourier (k : ℕ) (hk : 1 ≤ k) (v : ℝ) :
    HasSum (fun q : ℕ => -(4 / π) *
      (𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v) /
        (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))
      (Pk k v - 2 / π) := by
  have : Fact (0 < π) := ⟨pi_pos⟩
  let g : C(AddCircle π, ℂ) :=
    ⟨((Pk_periodic k hk).comp (Ř              : ℝ → ℂ)).lift,
      continuous_quot_lift _ (𝓈.comp                         (Pk_continuous k))⟩
  have hg_apply : ∀ x : ℝ, g (x : AddCircle π) = (Pk k x : ℂ) := fun _ => rfl
  have hfc : ∀ m : ℤ, fourierCoeff g m =
      ((-2 / (π * (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral g m 0, zero_add]
    have hEq : 𝔬        (fun x : ℝ => (fourier (-m)) (x : AddCircle π) • g (x : AddCircle π))
        (fun x : ℝ => ((Pk k x * 𝒳        (2 * (m : ℝ) * x) : ℝ) : ℂ) -
          ((Pk k x * 𝒦        (2 * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I)
        (𝔜        0 π) := by
      intro x _
      dsimp only
      rw [hg_apply, fourier_coe_apply]
      have harg : 2 * (π : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / (π : ℂ) =
          (-(2 * (m : ℝ) * x) : ℝ) * Complex.I := by
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
        push_cast
        field_simp [hpi]
      rw [harg, 𝓨                ]
      simp only [smul_eq_mul, Œ                 , Complex.cos_neg, Ō              ,
        𝓥                 , 𝓣                 , 𝔅                 ]
      ring
    rw [intervalIntegral.integral_congr hEq]
    have hEq2 : 𝔬       
        (fun x : ℝ => ((Pk k x * 𝒳        (2 * (m : ℝ) * x) : ℝ) : ℂ) -
          ((Pk k x * 𝒦        (2 * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I)
        (fun x : ℝ => (((𝒳        ((x - π / 2) / (k : ℝ)) * 𝒳        (2 * (m : ℝ) * x)) /
            ((k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))) : ℝ) : ℂ) -
          (((𝒳        ((x - π / 2) / (k : ℝ)) * 𝒦        (2 * (m : ℝ) * x)) /
            ((k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))) : ℝ) : ℂ) * Complex.I)
        (𝔜        0 π) := by
      intro x hx
      dsimp only
      rw [𝔎              pi_pos.le] at hx
      rw [Pk_eq_cos_div k hk hx.1 hx.2]
      simp only [div_mul_eq_mul_div]
    rw [intervalIntegral.integral_congr hEq2]
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_div]
    rw [integral_cos_mul_cos_Icc k hk m, integral_cos_mul_sin_Icc k m]
    simp only [zero_div, 𝕭                  , zero_mul, sub_zero]
    rw [ō                , ← 𝔅                 ]
    congr 1
    have hk0 : (k : ℝ) ≠ 0 := 𝒸.mpr                (by omega)
    have hsin : 𝒦        (π / (2 * (k : ℝ))) ≠ 0 := (sin_pi_div_two_k_pos k hk).ne'
    have hpi : π ≠ 0 := pi_pos.ne'
    field_simp [hk0, hsin, hpi]
  have hsumm : Summable (fourierCoeff g) := by
    have hnorm : Summable (fun m : ℤ => ‖fourierCoeff g m‖) := by
      have h1 : Summable (fun m : ℤ => (2 / π) / ((m : ℝ) ^ 2)) := by
        have := Real.summable_one_div_int_pow.mpr (show 1 < (2 : ℕ) by norm_num)
        simpa [div_eq_mul_inv] using this.mul_left (2 / π)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
        (h1.add (summable_of_ne_finset_zero (s := {0})
          (f := fun m : ℤ => if m = 0 then 2 / π else 0)
          (fun m hm => by simp at hm; simp [hm])))
      intro m
      rw [hfc m, 𝒲                , 𝖅               ]
      by_cases hm : m = 0
      · subst hm
        simp only [𝖗            , ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, zero_sub, mul_neg, mul_one, div_neg, neg_div, neg_neg, div_zero, ↓reduceIte,
          zero_add]
        rw [abs_of_pos (by positivity)]
      · simp only [hm, ↓reduceIte, add_zero]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ m ^ 2 := by rcases lt_or_gt_of_ne hm with h | h <;> nlinarith
          exact_mod_cast this
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
          exact_mod_cast this
        have hpos : 0 < 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1 := by nlinarith
        have hle : (m : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1 := by nlinarith
        rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos (mul_pos pi_pos hpos)]
        rw [div_div, div_le_div_iff₀ (mul_pos pi_pos hpos) (mul_pos pi_pos (by positivity))]
        have hmul_le : π * (m : ℝ) ^ 2 ≤ π * (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) := by
          nlinarith [pi_pos]
        linarith
    exact hnorm.of_norm
  have hsumC : HasSum (fun m : ℤ => fourierCoeff g m • fourier m (v : AddCircle π))
      (g (v : AddCircle π)) := by
    have := hasSum_fourier_series_of_summable hsumm
    exact (ContinuousMap.evalCLM ℂ (v : AddCircle π)).hasSum this
  have hsumR : HasSum (fun m : ℤ => (fourierCoeff g m • fourier m (v : AddCircle π)).re)
      (Pk k v) := by
    simpa [hg_apply] using 𝕕.hasSum             hsumC
  have htermR : ∀ m : ℤ, (fourierCoeff g m • fourier m (v : AddCircle π)).re =
      (-2 / (π * (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1))) * 𝒳        (2 * (m : ℝ) * v) := by
    intro m
    rw [hfc m, fourier_coe_apply]
    have harg : 2 * (π : ℂ) * Complex.I * (m : ℂ) * (v : ℂ) / (π : ℂ) =
        ((2 * (m : ℝ) * v : ℝ) : ℂ) * Complex.I := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
      push_cast; field_simp [hpi]
    rw [harg, 𝓨                , ← 𝓥                 , ← 𝓣                 ]
    simp only [smul_eq_mul, 𝔃             , 𝓵             , 𝓓                , 𝓚                ,
      𝔔           , 𝔖           , mul_zero, zero_mul, add_zero, sub_zero, mul_one]
  simp_rw [htermR] at hsumR
  have heven : ∀ m : ℤ,
      (-2 / (π * (4 * (k : ℝ) ^ 2 * ((-m : ℤ) : ℝ) ^ 2 - 1))) * 𝒳        (2 * ((-m : ℤ) : ℝ) * v) =
      (-2 / (π * (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1))) * 𝒳        (2 * (m : ℝ) * v) := by
    intro m
    push_cast
    rw [neg_sq, show 2 * -(m : ℝ) * v = -(2 * (m : ℝ) * v) by ring, 𝔶           ]
  have hnat := hasSum_int_even hsumR heven
  have h0 : (-2 / (π * (4 * (k : ℝ) ^ 2 * ((0 : ℤ) : ℝ) ^ 2 - 1))) *
      𝒳        (2 * ((0 : ℤ) : ℝ) * v) = 2 / π := by
    simp [neg_div, div_neg]
  rw [h0] at hnat
  refine hnat.congr_fun fun q => ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
    exact_mod_cast this
  have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℕ) ≤ (q + 1) ^ 2 := 𝓮              _ _ (𝓘            q)
    exact_mod_cast this
  have hden : 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hpi : π ≠ 0 := pi_pos.ne'
  simp only [𝕌               ]
  field_simp [hden, hpi]
  ring

lemma beta_hasSum (k : ℕ) (hk : 1 ≤ k) :
    HasSum (fun q : ℕ => (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))
      (2 / π - 1 / ((k : ℝ) * 𝓳        (π / (2 * (k : ℝ))))) := by
  have h := (Pk_hasSum_fourier k hk 0).neg
  rw [Pk_zero k hk] at h
  have hsum : -(1 / ((k : ℝ) * 𝓳        (π / (2 * (k : ℝ)))) - 2 / π) =
      2 / π - 1 / ((k : ℝ) * 𝓳        (π / (2 * (k : ℝ)))) := by ring
  rw [hsum] at h
  refine h.congr_fun fun q => ?_
  simp only [mul_zero, 𝖑            , neg_mul, neg_neg, one_div]
  ring

lemma beta_nonneg (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ 2 / π - 1 / ((k : ℝ) * 𝓳        (π / (2 * (k : ℝ)))) := by
  rw [← (beta_hasSum k hk).tsum_eq]
  apply tsum_nonneg
  intro q
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
    exact_mod_cast this
  have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℕ) ≤ (q + 1) ^ 2 := 𝓮              _ _ (𝓘            q)
    exact_mod_cast this
  have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
  positivity

/- Module 2: Polar coordinates on ℂ and Circular Rearrangement -/

lemma polar_symm_eq_exp (p : ℝ × ℝ) :
    𝒴.symm                               (polarCoord.symm p) =
      (p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I) := by
  apply 𝔡          
  · simp [polarCoord_symm_apply, 𝓨                , ← 𝓥                 , ← 𝓣                 ]
  · simp [polarCoord_symm_apply, 𝓨                , ← 𝓥                 , ← 𝓣                 ]

lemma integral_complex_polar (f : ℂ → ℝ) :
    ∫ z : ℂ, f z =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        p.1 * f ((p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)) := by
  have h1 : ∫ z : ℂ, f z = ∫ p : ℝ × ℝ, f (𝒴.symm                               p) := by
    have hmp := 𝓏.symm                                        
    exact (hmp.integral_comp 𝒴.symm.measurableEmbedding                               f).symm
  rw [h1, ← integral_comp_polarCoord_symm]
  simp_rw [polarCoord_target, smul_eq_mul, polar_symm_eq_exp]

lemma hasFiniteIntegral_complex_polar (f : ℂ → ℝ) :
    HasFiniteIntegral f volume ↔
      HasFiniteIntegral (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)))
        (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π)) := by
  have h1 : ∫⁻ z : ℂ, ‖f z‖ₑ =
      ∫⁻ p : ℝ × ℝ, ‖f (𝒴.symm                               p)‖ₑ := by
    have hmp := 𝓏.symm                                        
    exact (hmp.lintegral_comp_emb 𝒴.symm.measurableEmbedding                              
      (fun z => ‖f z‖ₑ)).symm
  have h2 := lintegral_comp_polarCoord_symm (fun p : ℝ × ℝ => ‖f (𝒴.symm                               p)‖ₑ)
  rw [HasFiniteIntegral, HasFiniteIntegral, h1, ← h2, polarCoord_target]
  have heq : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        𝒢              p.1 • ‖f (𝒴.symm                               (polarCoord.symm p))‖ₑ =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        ‖p.1 * f ((p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I))‖ₑ := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp => ?_)
    rw [polar_symm_eq_exp, enorm_mul, 𝔪                    hp.1.le, smul_eq_mul]
  rw [heq]

lemma setIntegral_annulus_polar (f : ℂ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hfm : Measurable f)
    (hf : IntegrableOn f {z : ℂ | a < ‖z‖ ∧ ‖z‖ ≤ b} volume) :
    ∫ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ ≤ b}, f z =
      ∫ r in a..b, r * ∫ θ in (-π)..π, f ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)) := by
  let S : Set ℂ := {z : ℂ | a < ‖z‖ ∧ ‖z‖ ≤ b}
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  rw [← integral_indicator hSm, integral_complex_polar]
  have hind : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
      p.1 * S.indicator f ((p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)) =
        (Set.Ioc a b ×ˢ Set.Ioo (-π) π).indicator
          (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I))) p := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    have hnorm : ‖(p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
      rw [norm_mul, 𝒲                , 𝒩                   hr.le, 𝒬                            ,
        mul_one]
    by_cases hmem : p ∈ Set.Ioc a b ×ˢ Set.Ioo (-π) π
    · have hS : (p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I) ∈ S := by
        change a < ‖(p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)‖ ∧
          ‖(p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)‖ ≤ b
        rw [hnorm]; exact hmem.1
      rw [𝒷                    hS, 𝒷                    hmem]
    · have hS : (p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I) ∉ S := by
        intro h
        apply hmem
        change a < ‖(p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)‖ ∧
          ‖(p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)‖ ≤ b at h
        rw [hnorm] at h
        exact ⟨h, hp.2⟩
      rw [𝒹                       hS, 𝒹                       hmem, mul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hind]
  rw [setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
  have hinter : (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π) ∩ (Set.Ioc a b ×ˢ Set.Ioo (-π) π) =
      Set.Ioc a b ×ˢ Set.Ioo (-π) π := by
    ext ⟨r, θ⟩
    simp only [𝔒                , Set.mem_prod, Set.mem_Ioi, 𝓹          , Set.mem_Ioc]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨⟨lt_of_le_of_lt ha h.1.1, h.2⟩, h⟩
  rw [hinter]
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)))
      (Set.Ioc a b ×ˢ Set.Ioo (-π) π) volume := by
    have hfin1 : HasFiniteIntegral (S.indicator f) volume :=
      (hf.integrable_indicator hSm).2
    have hfin2 : HasFiniteIntegral
        (fun p : ℝ × ℝ => p.1 * S.indicator f ((p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)))
        (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π)) :=
      (hasFiniteIntegral_complex_polar (S.indicator f)).mp hfin1
    have hfin3 : HasFiniteIntegral
        (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)))
        (volume.restrict (Set.Ioc a b ×ˢ Set.Ioo (-π) π)) := by
      have hmono : HasFiniteIntegral
          (fun p : ℝ × ℝ => p.1 * S.indicator f ((p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)))
          (volume.restrict (Set.Ioc a b ×ˢ Set.Ioo (-π) π)) :=
        hfin2.mono_measure (Measure.restrict_mono (fun ⟨r, θ⟩ h => ⟨lt_of_le_of_lt ha h.1.1, h.2⟩) le_rfl)
      refine hmono.congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
      have hr : 0 < p.1 := lt_of_le_of_lt ha hp.1.1
      have hnorm : ‖(p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
        rw [norm_mul, 𝒲                , 𝒩                   hr.le, 𝒬                            ,
          mul_one]
      have hS : (p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I) ∈ S := by
        change a < ‖(p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)‖ ∧
          ‖(p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)‖ ≤ b
        rw [hnorm]; exact hp.1
      rw [𝒷                    hS]
    refine ⟨?_, hfin3⟩
    have hmeas : Measurable (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I))) :=
      measurable_fst.mul (hfm.comp (by fun_prop))
    exact hmeas.aestronglyMeasurable
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r _ => ?_)
  dsimp only
  rw [𝓱                               ]
  congr 1
  rw [← 𝔊                                         ,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]

lemma integrableOn_inv_norm_closedBall {S : ℝ} (_hS : 0 ≤ S) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.closedBall (0 : ℂ) S) volume := by
  have hmeas : Measurable ((Metric.closedBall (0 : ℂ) S).indicator (fun z : ℂ => ‖z‖⁻¹)) :=
    (continuous_norm.measurable.inv).indicator measurableSet_closedBall
  rw [← integrable_indicator_iff measurableSet_closedBall]
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_complex_polar]
  have h1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Set.Ioc 0 S ×ˢ Set.Ioo (-π) π) volume := by
    refine integrableOn_const (hs := ?_)
    rw [Measure.volume_eq_prod, Measure.prod_prod, 𝔢              , 𝓜              ]
    exact (𝕳                  𝓼                     𝓼                    ).ne
  have hfin : HasFiniteIntegral
      ((Set.Ioc 0 S ×ˢ Set.Ioo (-π) π).indicator (fun _ : ℝ × ℝ => (1 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π)) :=
    (h1.integrable_indicator (measurableSet_Ioc.prod measurableSet_Ioo)).integrableOn.2
  refine hfin.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  have hr : 0 < p.1 := hp.1
  have hnorm : ‖(p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
    rw [norm_mul, 𝒲                , 𝒩                   hr.le, 𝒬                            ,
      mul_one]
  by_cases hle : p.1 ≤ S
  · have hm1 : p ∈ Set.Ioc 0 S ×ˢ Set.Ioo (-π) π := ⟨⟨hr, hle⟩, hp.2⟩
    have hm2 : (p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) S := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hle
    rw [𝒷                    hm1, 𝒷                    hm2, hnorm, mul_inv_cancel₀ hr.ne']
  · have hm1 : p ∉ Set.Ioc 0 S ×ˢ Set.Ioo (-π) π := fun h => hle h.1.2
    have hm2 : (p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I) ∉ Metric.closedBall (0 : ℂ) S := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hle
    rw [𝒹                       hm1, 𝒹                       hm2, mul_zero]

lemma integral_inv_norm_closedBall {S : ℝ} (hS : 0 ≤ S) :
    ∫ z in Metric.closedBall (0 : ℂ) S, ‖z‖⁻¹ = 2 * π * S := by
  have hae : (Metric.closedBall (0 : ℂ) S : Set ℂ) =ᵐ[volume] {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ S} := by
    have hdiff : (Metric.closedBall (0 : ℂ) S \ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ S}) ⊆ {(0 : ℂ)} := by
      intro z hz
      rw [𝔯            , Metric.mem_closedBall, dist_zero_right] at hz
      have h0 : ‖z‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hne)
        exact hz.2 ⟨hpos, hz.1⟩
      exact 𝔤.mpr                     (norm_eq_zero.mp h0)
    have hsub : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ S} ⊆ Metric.closedBall (0 : ℂ) S := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz.2
    rw [𝔾                      ]
    exact ⟨measure_mono_null hdiff (measure_singleton (0 : ℂ)),
      by rw [𝕾.mpr                  hsub]; simp⟩
  rw [setIntegral_congr_set hae]
  have hint : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ S} volume :=
    (integrableOn_inv_norm_closedBall hS).congr_set_ae hae.symm
  rw [setIntegral_annulus_polar (fun z : ℂ => ‖z‖⁻¹) le_rfl hS continuous_norm.measurable.inv hint]
  have hinner : ∀ r ∈ 𝖍        (0 : ℝ) S,
      r * ∫ θ in (-π)..π, ‖(r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)‖⁻¹ = 2 * π := by
    intro r hr
    rw [𝖎              hS] at hr
    have hrpos : 0 < r := hr.1
    have hnorm : ∀ θ : ℝ, ‖(r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)‖⁻¹ = r⁻¹ := by
      intro θ
      rw [norm_mul, 𝒲                , 𝒩                   hrpos.le,
        𝒬                            , mul_one]
    simp_rw [hnorm, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hrpos.ne']
    ring
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => hinner r hr)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

lemma integrableOn_inv_norm_sub_closedBall (ξ : ℂ) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun z : ℂ => ‖z - ξ‖⁻¹) (Metric.closedBall (0 : ℂ) S) volume := by
  have h1 : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.closedBall (0 : ℂ) (S + ‖ξ‖)) volume :=
    integrableOn_inv_norm_closedBall (by positivity)
  have h2 : IntegrableOn (fun z : ℂ => ‖z - ξ‖⁻¹) (Metric.closedBall ξ (S + ‖ξ‖)) volume := by
    have hpre : (fun z : ℂ => z - ξ) ⁻¹' Metric.closedBall (0 : ℂ) (S + ‖ξ‖) =
        Metric.closedBall ξ (S + ‖ξ‖) := by
      ext z; simp [Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre]
    have hmp : MeasurePreserving (fun z : ℂ => z - ξ) volume volume :=
      measurePreserving_sub_right volume ξ
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.subRight ξ).measurableEmbedding).mpr h1
  refine h2.mono_set (fun z hz => ?_)
  simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hz ⊢
  calc ‖z - ξ‖ ≤ ‖z‖ + ‖ξ‖ := norm_sub_le z ξ
    _ ≤ S + ‖ξ‖ := by linarith

lemma integral_inv_norm_sub_le (ξ : ℂ) {S : ℝ} (hS : 0 ≤ S) :
    ∫ z in Metric.closedBall (0 : ℂ) S, ‖z - ξ‖⁻¹ ≤ 2 * π * S := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [Metric.closedBall_zero, mul_zero]
    rw [𝖛                                      _ (measure_singleton (0 : ℂ))]
  have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
  let B : Set ℂ := Metric.closedBall (0 : ℂ) S
  let Bξ : Set ℂ := Metric.closedBall ξ S
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hBξm : MeasurableSet Bξ := measurableSet_closedBall
  have hintB : IntegrableOn (fun z : ℂ => ‖z - ξ‖⁻¹) B volume :=
    integrableOn_inv_norm_sub_closedBall ξ hS
  have hintBξ : IntegrableOn (fun z : ℂ => ‖z - ξ‖⁻¹) Bξ volume := by
    have hpre : (fun z : ℂ => z - ξ) ⁻¹' B = Bξ := by
      ext z; simp [B, Bξ, Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre]
    exact ((measurePreserving_sub_right volume ξ).integrableOn_comp_preimage
      (MeasurableEquiv.subRight ξ).measurableEmbedding).mpr (integrableOn_inv_norm_closedBall hS)
  have hvol_eq : volume B = volume Bξ := by
    have hpre : (fun z : ℂ => z - ξ) ⁻¹' B = Bξ := by
      ext z; simp [B, Bξ, Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre, (measurePreserving_sub_right volume ξ).measure_preimage hBm.nullMeasurableSet]
  have hvol_lt : volume B < ⊤ := by
    rw [Ŋ                        ]; exact 𝕳                  (by simp) (by simp)
  have hdisj1 : Disjoint (B \ Bξ) (B ∩ Bξ) :=
    disjoint_sdiff_self_left.mono_right 𝓐                     
  have hdisj2 : Disjoint (Bξ \ B) (Bξ ∩ B) :=
    disjoint_sdiff_self_left.mono_right 𝓐                     
  have hvol_diff : volume (B \ Bξ) = volume (Bξ \ B) := by
    have h1 : volume (B ∩ Bξ) + volume (B \ Bξ) = volume B := by
      rw [add_comm, ← measure_union hdisj1 (hBm.inter hBξm), 𝓿                    ]
    have h2 : volume (B ∩ Bξ) + volume (Bξ \ B) = volume Bξ := by
      rw [add_comm, 𝕘              B Bξ, ← measure_union hdisj2 (hBξm.inter hBm), 𝓿                    ]
    have hfin : volume (B ∩ Bξ) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono 𝒽                    ) hvol_lt).ne
    exact (𝕟                     hfin).mp (h1.trans (hvol_eq.trans h2.symm))
  have hvol_diff_lt : volume (B \ Bξ) < ⊤ :=
    lt_of_le_of_lt (measure_mono 𝓁               ) hvol_lt
  have hle1 : ∫ z in B \ Bξ, ‖z - ξ‖⁻¹ ≤ S⁻¹ * (volume (B \ Bξ)).toReal := by
    have hbd : ∀ z ∈ B \ Bξ, ‖z - ξ‖⁻¹ ≤ S⁻¹ := by
      intro z hz
      have hznot : ¬‖z - ξ‖ ≤ S := by simpa [Bξ, Metric.mem_closedBall, dist_eq_norm] using hz.2
      exact inv_anti₀ hSpos (le_of_not_ge hznot)
    calc ∫ z in B \ Bξ, ‖z - ξ‖⁻¹
        ≤ ∫ _ in B \ Bξ, S⁻¹ :=
          setIntegral_mono_on (hintB.mono_set 𝓁               )
            (integrableOn_const hvol_diff_lt.ne) (hBm.diff hBξm) hbd
      _ = S⁻¹ * (volume (B \ Bξ)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
  have hle2 : S⁻¹ * (volume (Bξ \ B)).toReal ≤ ∫ z in Bξ \ B, ‖z - ξ‖⁻¹ := by
    have hbd : ∀ᵐ z ∂(volume.restrict (Bξ \ B)), S⁻¹ ≤ ‖z - ξ‖⁻¹ := by
      have hae_ne : ∀ᵐ z ∂(volume.restrict (Bξ \ B)), z ≠ ξ := by
        rw [ae_iff]
        have : {z : ℂ | ¬z ≠ ξ} = {ξ} := by ext z; simp
        rw [this, Measure.restrict_apply (measurableSet_singleton ξ)]
        exact measure_mono_null 𝒽                     (measure_singleton ξ)
      filter_upwards [ae_restrict_mem (hBξm.diff hBm), hae_ne] with z hz hne
      have hle : ‖z - ξ‖ ≤ S := by simpa [Bξ, Metric.mem_closedBall, dist_eq_norm] using hz.1
      have hpos : 0 < ‖z - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact inv_anti₀ hpos hle
    calc S⁻¹ * (volume (Bξ \ B)).toReal
        = ∫ _ in Bξ \ B, S⁻¹ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      _ ≤ ∫ z in Bξ \ B, ‖z - ξ‖⁻¹ :=
          integral_mono_ae (integrableOn_const (by rw [← hvol_diff]; exact hvol_diff_lt.ne))
            (hintBξ.mono_set 𝓁               ) hbd
  have hsplitB : ∫ z in B, ‖z - ξ‖⁻¹ = (∫ z in B \ Bξ, ‖z - ξ‖⁻¹) + ∫ z in B ∩ Bξ, ‖z - ξ‖⁻¹ := by
    rw [← setIntegral_union hdisj1 (hBm.inter hBξm)
      (hintB.mono_set 𝓁               ) (hintB.mono_set 𝒽                    ), 𝓿                    ]
  have hsplitBξ : ∫ z in Bξ, ‖z - ξ‖⁻¹ = (∫ z in Bξ \ B, ‖z - ξ‖⁻¹) + ∫ z in B ∩ Bξ, ‖z - ξ‖⁻¹ := by
    rw [𝕘              B Bξ, ← setIntegral_union hdisj2 (hBξm.inter hBm)
      (hintBξ.mono_set 𝓁               ) (hintBξ.mono_set 𝒽                    ),
      𝓿                    ]
  have htrans : ∫ z in Bξ, ‖z - ξ‖⁻¹ = 2 * π * S := by
    have hpre : (fun z : ℂ => z - ξ) ⁻¹' B = Bξ := by
      ext z; simp [B, Bξ, Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre, (measurePreserving_sub_right volume ξ).setIntegral_preimage_emb
      (MeasurableEquiv.subRight ξ).measurableEmbedding (fun z : ℂ => ‖z‖⁻¹) B]
    exact integral_inv_norm_closedBall hS
  rw [hsplitB, ← htrans, hsplitBξ]
  rw [hvol_diff] at hle1
  linarith

/- Module 3: Integrability of V and the R = 0 case -/

lemma integrableOn_V_norm {m : ℕ} (ξ : Fin m → ℂ) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖) (Metric.closedBall (0 : ℂ) S) volume := by
  have hsum : IntegrableOn (fun z : ℂ => ∑ j : Fin m, ‖z - ξ j‖⁻¹)
      (Metric.closedBall (0 : ℂ) S) volume :=
    integrable_finsetSum _ (fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) hS)
  refine hsum.mono' ?_ ?_
  · have hm : Measurable (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖) := by fun_prop
    exact hm.aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [𝒩                   (norm_nonneg _)]
    calc ‖∑ j : Fin m, (z - ξ j)⁻¹‖ ≤ ∑ j : Fin m, ‖(z - ξ j)⁻¹‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, ‖z - ξ j‖⁻¹ := by simp_rw [norm_inv]

lemma measurable_phase {m : ℕ} (k : ℕ) (ξ : Fin m → ℂ) :
    Measurable (fun z : ℂ =>
      (k : ℝ) * 𝒥           (∑ i : Fin m, (z - ξ i)⁻¹) - 𝒥           (∏ i : Fin m, (z - ξ i))) := by
  have h1 : Measurable (fun z : ℂ => ∑ i : Fin m, (z - ξ i)⁻¹) := by fun_prop
  have h2 : Measurable (fun z : ℂ => ∏ i : Fin m, (z - ξ i)) := by fun_prop
  exact (measurable_const.mul (𝓖.comp                      h1)).sub (𝓖.comp                      h2)

lemma integrableOn_V_mul_Pk {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (ξ : Fin m → ℂ) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖ *
        Pk k ((k : ℝ) * 𝒥           (∑ i : Fin m, (z - ξ i)⁻¹) -
          𝒥           (∏ i : Fin m, (z - ξ i))))
      (Metric.closedBall (0 : ℂ) S) volume := by
  let M : ℝ := 1 / ((k : ℝ) * 𝒦        (π / (2 * (k : ℝ))))
  have hM : 0 ≤ M := by have := sin_pi_div_two_k_pos k hk; positivity
  refine ((integrableOn_V_norm ξ hS).const_mul M).mono' ?_ ?_
  · have hm : Measurable (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖ *
        Pk k ((k : ℝ) * 𝒥           (∑ i : Fin m, (z - ξ i)⁻¹) -
          𝒥           (∏ i : Fin m, (z - ξ i)))) :=
      (by fun_prop : Measurable (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖)).mul
        ((Pk_continuous k).measurable.comp (measurable_phase k ξ))
    exact hm.aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [𝒩                   (mul_nonneg (norm_nonneg _) (Pk_nonneg k _)), mul_comm M]
    exact mul_le_mul_of_nonneg_left (Pk_le_max k hk _) (norm_nonneg _)

lemma integral_Pk_mul_neg_int (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∫ θ in (-π)..π, Pk k (-(n : ℝ) * θ) = 4 := by
  have hn0 : -(n : ℝ) ≠ 0 := neg_ne_zero.mpr (𝒸.mpr                (by omega))
  have h1 := intervalIntegral.integral_comp_mul_left (f := Pk k) (a := -π) (b := π) hn0
  have hsub : ∫ θ in (-π)..π, Pk k (-(n : ℝ) * θ) =
      (n : ℝ)⁻¹ * ∫ u in (-(n : ℝ) * π)..((n : ℝ) * π), Pk k u := by
    have h2 : -(n : ℝ) * -π = (n : ℝ) * π := by ring
    rw [h2, intervalIntegral.integral_symm (-(n : ℝ) * π) ((n : ℝ) * π), smul_eq_mul] at h1
    have h3 : (-(n : ℝ))⁻¹ * -(∫ u in (-(n : ℝ) * π)..((n : ℝ) * π), Pk k u) =
        (n : ℝ)⁻¹ * ∫ u in (-(n : ℝ) * π)..((n : ℝ) * π), Pk k u := by ring
    linarith
  rw [hsub]
  have hper : ∀ N : ℕ, ∫ u in (-(n : ℝ) * π)..(-(n : ℝ) * π + (N : ℝ) * π), Pk k u =
      (N : ℝ) * 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((Pk_continuous k).intervalIntegrable (-(n : ℝ) * π) (-(n : ℝ) * π + (N : ℝ) * π))
        ((Pk_continuous k).intervalIntegrable (-(n : ℝ) * π + (N : ℝ) * π)
          (-(n : ℝ) * π + ((N + 1 : ℕ) : ℝ) * π))).symm
      rw [hsplit, ih]
      have hshift : -(n : ℝ) * π + ((N + 1 : ℕ) : ℝ) * π =
          (-(n : ℝ) * π + (N : ℝ) * π) + π := by push_cast; ring
      rw [hshift, (Pk_periodic k hk).intervalIntegral_add_eq (-(n : ℝ) * π + (N : ℝ) * π) 0,
        zero_add, integral_Pk_zero_pi k hk]
      push_cast; ring
  have h2n := hper (2 * n)
  have hend : -(n : ℝ) * π + ((2 * n : ℕ) : ℝ) * π = (n : ℝ) * π := by push_cast; ring
  rw [hend] at h2n
  rw [h2n]
  have hnpos : (n : ℝ) ≠ 0 := 𝒸.mpr                (by omega)
  push_cast
  field_simp [hnpos]
  ring

lemma H3_zero_case {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {ξ : Fin (n - k) → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 0) {T : ℝ} (hT : 0 ≤ T) :
    ∫ z in Metric.closedBall (0 : ℂ) T,
      ‖∑ j, (z - ξ j)⁻¹‖ *
        (Pk k ((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) -
          𝒥           (∏ i, (z - ξ i))) - 2 / π) = 0 := by
  have hξ0 : ∀ i, ξ i = 0 := fun i => norm_eq_zero.mp (le_antisymm (hξ i) (norm_nonneg _))
  have hm_ge : 2 ≤ n - k := by omega
  have hae : (Metric.closedBall (0 : ℂ) T : Set ℂ) =ᵐ[volume] {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ T} := by
    have hdiff : (Metric.closedBall (0 : ℂ) T \ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ T}) ⊆ {(0 : ℂ)} := by
      intro z hz
      rw [𝔯            , Metric.mem_closedBall, dist_zero_right] at hz
      have h0 : ‖z‖ = 0 := by
        by_contra hne
        exact hz.2 ⟨lt_of_le_of_ne (norm_nonneg z) (Ne.symm hne), hz.1⟩
      exact 𝔤.mpr                     (norm_eq_zero.mp h0)
    have hsub : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ T} ⊆ Metric.closedBall (0 : ℂ) T := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2
    rw [𝔾                      ]
    exact ⟨measure_mono_null hdiff (measure_singleton (0 : ℂ)),
      by rw [𝕾.mpr                  hsub]; simp⟩
  let f : ℂ → ℝ := fun z =>
    ‖∑ j, (z - ξ j)⁻¹‖ *
      (Pk k ((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) - 𝒥           (∏ i, (z - ξ i))) - 2 / π)
  have hf_int : IntegrableOn f (Metric.closedBall (0 : ℂ) T) volume := by
    have h1 := integrableOn_V_mul_Pk k hk ξ hT
    have h2 := (integrableOn_V_norm ξ hT).mul_const (2 / π)
    refine (h1.sub h2).congr_fun (fun z _ => ?_) measurableSet_closedBall
    dsimp [f]; ring
  have hf_meas : Measurable f := by
    have h1 : Measurable (fun z : ℂ => ‖∑ j, (z - ξ j)⁻¹‖) := by fun_prop
    have h2 : Measurable (fun z : ℂ => Pk k ((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) -
        𝒥           (∏ i, (z - ξ i))) - 2 / π) :=
      ((Pk_continuous k).measurable.comp (measurable_phase k ξ)).sub measurable_const
    exact h1.mul h2
  change ∫ z in Metric.closedBall (0 : ℂ) T, f z = 0
  rw [setIntegral_congr_set hae,
    setIntegral_annulus_polar f le_rfl hT hf_meas (hf_int.congr_set_ae hae.symm)]
  have hinner : ∀ r ∈ 𝖍        (0 : ℝ) T,
      r * ∫ θ in (-π)..π, f ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)) = 0 := by
    intro r hr
    rw [𝖎              hT] at hr
    have hrpos : 0 < r := hr.1
    have hfeq : ∀ θ : ℝ, f ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)) =
        (((n - k : ℕ) : ℝ) / r) * (Pk k (-(n : ℝ) * θ) - 2 / π) := by
      intro θ
      let z : ℂ := (r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)
      have hz_ne : z ≠ 0 := by
        simp only [z, ne_eq, mul_eq_zero, ŕ                     , 𝓯                  , or_false]
        exact hrpos.ne'
      have hV : ∑ j : Fin (n - k), (z - ξ j)⁻¹ = ((n - k : ℕ) : ℂ) * z⁻¹ := by
        simp_rw [hξ0, sub_zero, 𝓡               , 𝓌               , 𝓆               , nsmul_eq_mul]
      have hP : ∏ j : Fin (n - k), (z - ξ j) = z ^ (n - k) := by
        simp_rw [hξ0, sub_zero, 𝓺                , 𝓌               , 𝓆               ]
      have hnormV : ‖∑ j : Fin (n - k), (z - ξ j)⁻¹‖ = ((n - k : ℕ) : ℝ) / r := by
        rw [hV, norm_mul, 𝓒                   , norm_inv, norm_mul, 𝒲                ,
          𝒩                   hrpos.le, 𝒬                            , mul_one, div_eq_mul_inv]
      have harg_eq : Pk k ((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) -
          𝒥           (∏ i, (z - ξ i))) = Pk k (-(n : ℝ) * θ) := by
        rw [hV, hP]
        have hexpV : 𝒞           ((𝒥           (((n - k : ℕ) : ℂ) * z⁻¹) : ℂ) * Complex.I) =
            𝒞           ((-(θ : ℂ)) * Complex.I) := by
          have h1 := 𝓠                              (((n - k : ℕ) : ℂ) * z⁻¹)
          have h2 : (‖((n - k : ℕ) : ℂ) * z⁻¹‖ : ℂ) = ((n - k : ℕ) : ℂ) * (r : ℂ)⁻¹ := by
            rw [norm_mul, 𝓒                   , norm_inv, norm_mul, 𝒲                ,
              𝒩                   hrpos.le, 𝒬                            , mul_one]
            push_cast; rfl
          have h3 : ((n - k : ℕ) : ℂ) * z⁻¹ =
              ((n - k : ℕ) : ℂ) * (r : ℂ)⁻¹ * 𝒞           ((-(θ : ℂ)) * Complex.I) := by
            simp only [z, mul_inv, ← 𝔛              , neg_mul]
            ring
          rw [h2] at h1
          have hc : ((n - k : ℕ) : ℂ) * (r : ℂ)⁻¹ ≠ 0 :=
            mul_ne_zero (𝒸.mpr                (by omega))
              (inv_ne_zero (Complex.ofReal_ne_zero.mpr hrpos.ne'))
          exact mul_left_cancel₀ hc (h1.trans h3)
        have hexpP : 𝒞           ((𝒥           (z ^ (n - k)) : ℂ) * Complex.I) =
            𝒞           ((((n - k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) := by
          have h1 := 𝓠                              (z ^ (n - k))
          have h2 : (‖z ^ (n - k)‖ : ℂ) = (r : ℂ) ^ (n - k) := by
            rw [norm_pow, norm_mul, 𝒲                , 𝒩                   hrpos.le,
              𝒬                            , mul_one]
            push_cast; rfl
          have h3 : z ^ (n - k) =
              (r : ℂ) ^ (n - k) * 𝒞           ((((n - k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) := by
            simp only [z, mul_pow, ← 𝓉                  ]
            congr 2; ring
          rw [h2] at h1
          have hc : (r : ℂ) ^ (n - k) ≠ 0 :=
            pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hrpos.ne')
          exact mul_left_cancel₀ hc (h1.trans h3)
        have hexp_comb : 𝒞          
            ((((k : ℝ) * 𝒥           (((n - k : ℕ) : ℂ) * z⁻¹) -
              𝒥           (z ^ (n - k)) : ℝ) : ℂ) * Complex.I) =
            𝒞           (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          have hL : 𝒞          
              ((((k : ℝ) * 𝒥           (((n - k : ℕ) : ℂ) * z⁻¹) -
                𝒥           (z ^ (n - k)) : ℝ) : ℂ) * Complex.I) =
              (𝒞           ((𝒥           (((n - k : ℕ) : ℂ) * z⁻¹) : ℂ) * Complex.I)) ^ k *
                (𝒞           ((𝒥           (z ^ (n - k)) : ℂ) * Complex.I))⁻¹ := by
            rw [← 𝓉                  , ← 𝔛              , ← 𝓅              ]
            congr 1; push_cast; ring
          rw [hL, hexpV, hexpP, ← 𝓉                  , ← 𝔛              , ← 𝓅              ]
          congr 1
          have hn_eq : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by
            exact_mod_cast 𝔓                 (by omega : k ≤ n)
          push_cast
          linear_combination -θ * Complex.I * hn_eq
        rw [Complex.exp_eq_exp_iff_exists_int] at hexp_comb
        obtain ⟨l, hl⟩ := hexp_comb
        have hlR : (k : ℝ) * 𝒥           (((n - k : ℕ) : ℂ) * z⁻¹) - 𝒥           (z ^ (n - k)) =
            -(n : ℝ) * θ + (2 * l : ℤ) * π := by
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          have hl2 : (((k : ℝ) * 𝒥           (((n - k : ℕ) : ℂ) * z⁻¹) -
              𝒥           (z ^ (n - k)) : ℝ) : ℂ) =
              ((-(n : ℝ) * θ + (2 * l : ℤ) * π : ℝ) : ℂ) := by
            apply mul_right_cancel₀ hI
            rw [hl]
            push_cast
            ring
          exact Ŕ                        hl2
        rw [hlR]
        exact (Pk_periodic k hk).int_mul (2 * l) (-(n : ℝ) * θ)
      dsimp only [f]
      rw [hnormV, harg_eq]
    simp_rw [hfeq, intervalIntegral.integral_const_mul]
    have hPk_int : IntervalIntegrable (fun θ : ℝ => Pk k (-(n : ℝ) * θ)) volume (-π) π :=
      ((Pk_continuous k).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hPk_int intervalIntegrable_const]
    rw [integral_Pk_mul_neg_int k n hk (by omega), intervalIntegral.integral_const, smul_eq_mul]
    have h4 : (π - -π) * (2 / π) = 4 := by
      have hpi : π ≠ 0 := pi_pos.ne'
      field_simp [hpi]; ring
    rw [h4, sub_self, mul_zero, mul_zero]
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => hinner r hr)]
  simp

/- Module 4: Holomorphic disk bounds and Contour Shift -/

noncomputable def Bfun {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  ∏ i : Fin m, (1 - ξ i * t)

noncomputable def Afun {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ i : Fin m, (1 - ξ i * t)⁻¹

noncomputable def Sfun {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  𝒞           (𝔷           (Afun ξ t) / 2)

def schwarz (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  starRingEnd ℂ (f (starRingEnd ℂ t))

lemma hasDerivAt_schwarz {f : ℂ → ℂ} {d t : ℂ}
    (hf : HasDerivAt f d (starRingEnd ℂ t)) :
    HasDerivAt (schwarz f) (starRingEnd ℂ d) t := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  have hcont : Filter.Tendsto (fun w : ℂ => starRingEnd ℂ w) (nhds t) (nhds (starRingEnd ℂ t)) :=
    Complex.continuous_conj.continuousAt.tendsto
  have hcomp := hf.comp hcont
  refine hcomp.congr fun w => ?_
  dsimp only [ĺ                , schwarz]
  rw [← map_sub, 𝓍                ]
  congr 1
  simp only [smul_eq_mul]
  have h1 : starRingEnd ℂ (f (starRingEnd ℂ w)) - starRingEnd ℂ (f (starRingEnd ℂ t)) -
      (w - t) * starRingEnd ℂ d =
      starRingEnd ℂ (f (starRingEnd ℂ w) - f (starRingEnd ℂ t) -
        (starRingEnd ℂ w - starRingEnd ℂ t) * d) := by
    simp [map_sub, map_mul]
  rw [h1, 𝓍                , map_sub]

lemma inv_sub_disk_bound {v : ℂ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hv : ‖v‖ ≤ p) :
    ‖(1 - v)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ ≤ p / (1 - p ^ 2) := by
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  have h1v_ne : 1 - v ≠ 0 := by
    intro h
    have hv1 : v = 1 := by linear_combination -h
    rw [hv1, norm_one] at hv
    linarith
  have h1p2_ne : ((1 - p ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1p2.ne'
  have hdiff : (1 - v)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹ =
      (v - ((p ^ 2 : ℝ) : ℂ)) / ((1 - v) * ((1 - p ^ 2 : ℝ) : ℂ)) := by
    field_simp [h1v_ne, h1p2_ne]
    push_cast
    ring
  rw [hdiff, norm_div, norm_mul, 𝒲                , 𝒩                   h1p2.le]
  rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr h1v_ne) h1p2) h1p2]
  have hnum : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ≤ p * ‖1 - v‖ := by
    have hsq : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤ (p * ‖1 - v‖) ^ 2 := by
      have hL : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ^ 2 = ‖v‖ ^ 2 - 2 * p ^ 2 * v.re + p ^ 4 := by
        rw [← 𝓇                        , 𝒾                   ]
        have hvn : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by
          rw [← 𝓇                        , 𝒾                   ]
        simp only [𝕍             , 𝓓                , 𝖁             , 𝓚                , sub_zero]
        nlinarith [hvn]
      have hR : (p * ‖1 - v‖) ^ 2 = p ^ 2 * (1 - 2 * v.re + ‖v‖ ^ 2) := by
        rw [mul_pow, ← 𝓇                        , 𝒾                   ]
        have hvn : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by
          rw [← 𝓇                        , 𝒾                   ]
        simp only [𝕍             , 𝖂             , 𝖁             , 𝖃             , zero_sub]
        nlinarith [hvn]
      rw [hL, hR]
      have hvp : ‖v‖ ^ 2 ≤ p ^ 2 := by nlinarith [norm_nonneg v]
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg hp0 (norm_nonneg _))
  nlinarith

lemma Afun_disk_bound {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ht : ‖t‖ ≤ p) :
    ‖Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ ≤ p / (1 - p ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := 𝒸.mpr                (by omega)
  have hmC : (m : ℂ) ≠ 0 := 𝒸.mpr                (by omega)
  have hrew : Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹ =
      (m : ℂ)⁻¹ * ∑ i : Fin m, ((1 - ξ i * t)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹) := by
    unfold Afun
    rw [Finset.sum_sub_distrib, 𝓡               , 𝓌               , 𝓆               , nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hmC]
  rw [hrew, norm_mul, norm_inv, 𝓒                   ]
  calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, ((1 - ξ i * t)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹)‖
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖(1 - ξ i * t)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (p / (1 - p ^ 2)) := by
        gcongr with i
        refine inv_sub_disk_bound hp0 hp1 ?_
        calc ‖ξ i * t‖ = ‖ξ i‖ * ‖t‖ := norm_mul _ _
          _ ≤ 1 * p := mul_le_mul (hξ i) ht (norm_nonneg t) zero_le_one
          _ = p := one_mul p
    _ = p / (1 - p ^ 2) := by
        rw [𝓡               , 𝓌               , 𝓆               , nsmul_eq_mul]
        field_simp [hm0]

lemma Afun_bounds {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ht : ‖t‖ ≤ p) :
    (1 + p)⁻¹ ≤ (Afun ξ t).re ∧ (1 + p)⁻¹ ≤ ‖Afun ξ t‖ ∧ ‖Afun ξ t‖ ≤ (1 - p)⁻¹ := by
  have hdisk := Afun_disk_bound hm hξ hp0 hp1 ht
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  have h1mp : 0 < 1 - p := by linarith
  have h1pp : 0 < 1 + p := by linarith
  have hre : (1 + p)⁻¹ ≤ (Afun ξ t).re := by
    have h1 : |(Afun ξ t).re - (1 - p ^ 2)⁻¹| ≤ p / (1 - p ^ 2) := by
      have hsub : (Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹).re = (Afun ξ t).re - (1 - p ^ 2)⁻¹ := by
        rw [← œ                 , 𝕍             , 𝓓                ]
      rw [← hsub]
      exact (𝓸                      _).trans hdisk
    have h2 := (abs_le.mp h1).1
    have h3 : (1 - p ^ 2)⁻¹ - p / (1 - p ^ 2) = (1 + p)⁻¹ := by
      have hfac : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
      rw [hfac]; field_simp [h1mp.ne', h1pp.ne']
    linarith
  have hlow : (1 + p)⁻¹ ≤ ‖Afun ξ t‖ := hre.trans (𝓲                  _)
  have hup : ‖Afun ξ t‖ ≤ (1 - p)⁻¹ := by
    have htri : ‖Afun ξ t‖ ≤ ‖Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ + ‖((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ := by
      have := norm_add_le (Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹) ((1 - p ^ 2 : ℝ) : ℂ)⁻¹
      rwa [sub_add_cancel] at this
    have hnormc : ‖((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ = (1 - p ^ 2)⁻¹ := by
      rw [norm_inv, 𝒲                , 𝒩                   h1p2.le]
    have h3 : p / (1 - p ^ 2) + (1 - p ^ 2)⁻¹ = (1 - p)⁻¹ := by
      have hfac : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
      rw [hfac]; field_simp [h1mp.ne', h1pp.ne']; ring
    linarith
  exact ⟨hre, hlow, hup⟩

lemma Bfun_bounds {m : ℕ} {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} {p : ℝ} (hp1 : p < 1) (ht : ‖t‖ ≤ p) :
    (1 - p) ^ m ≤ ‖Bfun ξ t‖ ∧ ‖Bfun ξ t‖ ≤ (1 + p) ^ m := by
  unfold Bfun
  rw [norm_prod]
  constructor
  · calc (1 - p) ^ m = ∏ _i : Fin m, (1 - p) := by
          rw [𝓺                , 𝓌               , 𝓆               ]
      _ ≤ ∏ i : Fin m, ‖1 - ξ i * t‖ := by
          refine 𝕲                   (fun _ _ => by linarith) (fun i _ => ?_)
          have h1 : ‖ξ i * t‖ ≤ p := by
            calc ‖ξ i * t‖ = ‖ξ i‖ * ‖t‖ := norm_mul _ _
              _ ≤ 1 * p := mul_le_mul (hξ i) ht (norm_nonneg t) zero_le_one
              _ = p := one_mul p
          have h2 := norm_sub_norm_le (1 : ℂ) (ξ i * t)
          rw [norm_one] at h2
          linarith
  · calc ∏ i : Fin m, ‖1 - ξ i * t‖
        ≤ ∏ _i : Fin m, (1 + p) := by
          refine 𝕲                   (fun _ _ => norm_nonneg _) (fun i _ => ?_)
          have h1 : ‖ξ i * t‖ ≤ p := by
            calc ‖ξ i * t‖ = ‖ξ i‖ * ‖t‖ := norm_mul _ _
              _ ≤ 1 * p := mul_le_mul (hξ i) ht (norm_nonneg t) zero_le_one
              _ = p := one_mul p
          calc ‖1 - ξ i * t‖ ≤ ‖(1 : ℂ)‖ + ‖ξ i * t‖ := norm_sub_le _ _
            _ = 1 + ‖ξ i * t‖ := by rw [norm_one]
            _ ≤ 1 + p := by linarith
      _ = (1 + p) ^ m := by rw [𝓺                , 𝓌               , 𝓆               ]

lemma Sfun_norm {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} (ht : ‖t‖ < 1) :
    ‖Sfun ξ t‖ = 𝒱         ‖Afun ξ t‖ := by
  have hre := (Afun_bounds hm hξ (norm_nonneg t) ht le_rfl).2.1
  have hpos : 0 < ‖Afun ξ t‖ := lt_of_lt_of_le (by positivity) hre
  unfold Sfun
  rw [ř               ]
  have hre_log : (𝔷           (Afun ξ t) / 2).re = Real.log ‖Afun ξ t‖ / 2 := by
    simp [ŝ             ]
  rw [hre_log, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
  ring_nf

lemma Sfun_mul_conj {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} (ht : ‖t‖ < 1) :
    Sfun ξ t * starRingEnd ℂ (Sfun ξ t) = (‖Afun ξ t‖ : ℂ) := by
  rw [𝔳               , 𝓇                        , Sfun_norm hm hξ ht,
    𝔇            (norm_nonneg _)]

lemma differentiableOn_Bfun {m : ℕ} (ξ : Fin m → ℂ) :
    DifferentiableOn ℂ (Bfun ξ) (Metric.ball 0 1) := by
  unfold Bfun
  fun_prop

lemma differentiableOn_Afun {m : ℕ} {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1) :
    DifferentiableOn ℂ (Afun ξ) (Metric.ball 0 1) := by
  intro t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  unfold Afun
  refine (DifferentiableAt.const_mul ?_ _).differentiableWithinAt
  refine DifferentiableAt.fun_sum (fun i _ => ?_)
  have hne : 1 - ξ i * t ≠ 0 := by
    intro h
    have h1 : ‖ξ i * t‖ = 1 := by
      have : ξ i * t = 1 := by linear_combination -h
      rw [this, norm_one]
    have h2 : ‖ξ i * t‖ < 1 := by
      calc ‖ξ i * t‖ = ‖ξ i‖ * ‖t‖ := norm_mul _ _
        _ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right (hξ i) (norm_nonneg t)
        _ = ‖t‖ := one_mul _
        _ < 1 := ht
    linarith
  exact ((differentiableAt_const 1).sub ((differentiableAt_const (ξ i)).mul differentiableAt_id)).inv hne

lemma differentiableOn_Sfun {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1) :
    DifferentiableOn ℂ (Sfun ξ) (Metric.ball 0 1) := by
  intro t ht
  have ht' : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have hslit : Afun ξ t ∈ 𝓶                 := by
    left
    have hre := (Afun_bounds hm hξ (norm_nonneg t) ht' le_rfl).1
    exact lt_of_lt_of_le (by positivity) hre
  have hA : DifferentiableAt ℂ (Afun ξ) t :=
    (differentiableOn_Afun hξ).differentiableAt (Metric.isOpen_ball.mem_nhds ht)
  have hlog : DifferentiableAt ℂ (fun w => 𝔷           (Afun ξ w)) t :=
    (Complex.hasDerivAt_log hslit).differentiableAt.comp t hA
  exact ((hlog.div_const 2).cexp).differentiableWithinAt

lemma differentiableOn_schwarz {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (schwarz f) (Metric.ball 0 1) := by
  intro t ht
  have hct : starRingEnd ℂ t ∈ Metric.ball 0 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using ht
  have hd : DifferentiableAt ℂ f (starRingEnd ℂ t) :=
    hf.differentiableAt (Metric.isOpen_ball.mem_nhds hct)
  exact (hasDerivAt_schwarz hd.hasDerivAt).differentiableAt.differentiableWithinAt

lemma circle_mean_eq_of_differentiableOn_annulus {F : ℂ → ℂ} {a b : ℝ}
    (ha : 0 < a)
    (hF : DifferentiableOn ℂ F {ω : ℂ | a < ‖ω‖ ∧ ‖ω‖ < b})
    {R₁ R₂ : ℝ} (hR₁ : R₁ ∈ Set.Ioo a b) (hR₂ : R₂ ∈ Set.Ioo a b) :
    ∫ θ in (0 : ℝ)..(2 * π), F ((R₁ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * π), F ((R₂ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)) := by
  let U : Set ℂ := {ω : ℂ | a < ‖ω‖ ∧ ‖ω‖ < b}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hderivF_cont : ContinuousOn (deriv F) U :=
    (hF.deriv hU_open).continuousOn
  let g : ℝ → ℂ := fun R =>
    ∫ θ in Set.Ioc (0 : ℝ) (2 * π), F ((R : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))
  have hg_deriv : ∀ R₀ ∈ Set.Ioo a b, HasDerivAt g 0 R₀ := by
    intro R₀ hR₀
    let δ : ℝ := min (R₀ - a) (b - R₀) / 2
    have hδ : 0 < δ := by
      have : 0 < min (R₀ - a) (b - R₀) := lt_min (by linarith [hR₀.1]) (by linarith [hR₀.2])
      dsimp [δ]; linarith
    let K : Set ℂ := {ω : ℂ | R₀ - δ ≤ ‖ω‖ ∧ ‖ω‖ ≤ R₀ + δ}
    have hKU : K ⊆ U := by
      intro ω hω
      have h1 : δ ≤ (R₀ - a) / 2 := by dsimp [δ]; linarith [min_le_left (R₀ - a) (b - R₀)]
      have h2 : δ ≤ (b - R₀) / 2 := by dsimp [δ]; linarith [min_le_right (R₀ - a) (b - R₀)]
      exact ⟨by linarith [hω.1, hR₀.1], by linarith [hω.2, hR₀.2]⟩
    have hK_compact : IsCompact K := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (R₀ + δ)) ?_ ?_
      · exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      · intro ω hω; rw [Metric.mem_closedBall, dist_zero_right]; exact hω.2
    obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hderivF_cont.mono hKU)
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
    have hmemK : ∀ x ∈ Metric.ball R₀ δ, ∀ θ : ℝ,
        (x : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) ∈ K := by
      intro x hx θ
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      have hxpos : 0 < x := by
        have h1 : δ ≤ (R₀ - a) / 2 := by dsimp [δ]; linarith [min_le_left (R₀ - a) (b - R₀)]
        linarith [hR₀.1]
      have hnorm : ‖(x : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)‖ = x := by
        rw [norm_mul, 𝒲                , 𝒩                   hxpos.le,
          𝒬                            , mul_one]
      exact ⟨by rw [hnorm]; linarith, by rw [hnorm]; linarith⟩
    have hhasDeriv : ∀ x ∈ Metric.ball R₀ δ, ∀ θ : ℝ,
        HasDerivAt (fun r : ℝ => F ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)))
          (𝒞           ((θ : ℂ) * Complex.I) *
            deriv F ((x : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))) x := by
      intro x hx θ
      have hUmem : (x : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) ∈ U := hKU (hmemK x hx θ)
      have hFd : HasDerivAt F (deriv F ((x : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)))
          ((x : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)) :=
        (hF.differentiableAt (hU_open.mem_nhds hUmem)).hasDerivAt
      have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))
          (𝒞           ((θ : ℂ) * Complex.I)) x := by
        simpa using (𝓷.hasDerivAt                 (x := x)).mul_const (𝒞           ((θ : ℂ) * Complex.I))
      have hcomp2 := (hFd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hlin
      exact hcomp2.congr_deriv (by
        change (ContinuousLinearMap.toSpanSingleton ℂ
          (deriv F ((x : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)))) (𝒞           ((θ : ℂ) * Complex.I)) = _
        simp [ContinuousLinearMap.toSpanSingleton_apply])
    have hball_nhds : Metric.ball R₀ δ ∈ nhds R₀ := Metric.ball_mem_nhds R₀ hδ
    have hF_meas : ∀ᶠ (x : ℝ) in nhds R₀,
        AEStronglyMeasurable (fun θ : ℝ => F ((x : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))) μ := by
      filter_upwards [hball_nhds] with x hx
      have hcont : Continuous (fun θ : ℝ => F ((x : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))) :=
        hF.continuousOn.comp_continuous (by fun_prop) (fun θ => hKU (hmemK x hx θ))
      exact hcont.aestronglyMeasurable
    have hF_int : Integrable (fun θ : ℝ => F ((R₀ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))) μ := by
      have hcont : Continuous (fun θ : ℝ => F ((R₀ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))) :=
        hF.continuousOn.comp_continuous (by fun_prop)
          (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ))
      exact hcont.integrableOn_Ioc
    have hF'_meas : AEStronglyMeasurable
        (fun θ : ℝ => 𝒞           ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))) μ := by
      have hcont : Continuous (fun θ : ℝ => 𝒞           ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))) :=
        (by fun_prop : Continuous (fun θ : ℝ => 𝒞           ((θ : ℂ) * Complex.I))).mul
          (hderivF_cont.comp_continuous (by fun_prop)
            (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)))
      exact hcont.aestronglyMeasurable
    have h_bound : ∀ᵐ (θ : ℝ) ∂μ, ∀ x ∈ Metric.ball R₀ δ,
        ‖𝒞           ((θ : ℂ) * Complex.I) *
          deriv F ((x : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))‖ ≤ M := by
      refine ae_of_all _ fun θ x hx => ?_
      rw [norm_mul, 𝒬                            , one_mul]
      exact hM _ (hmemK x hx θ)
    have hbound_int : Integrable (fun _ : ℝ => M) μ :=
      continuous_const.integrableOn_Ioc
    have hdiff_ae : ∀ᵐ (θ : ℝ) ∂μ, ∀ x ∈ Metric.ball R₀ δ,
        HasDerivAt (fun r : ℝ => F ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)))
          (𝒞           ((θ : ℂ) * Complex.I) *
            deriv F ((x : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))) x :=
      ae_of_all _ fun θ x hx => hhasDeriv x hx θ
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hF_meas hF_int
      hF'_meas h_bound hbound_int hdiff_ae).2
    have hzero : ∫ θ in Set.Ioc (0 : ℝ) (2 * π),
        𝒞           ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)) = 0 := by
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      have hR0_pos : 0 < R₀ := lt_trans ha hR₀.1
      have hR0_ne : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0_pos.ne'
      let G : ℝ → ℂ := fun θ =>
        (Complex.I * (R₀ : ℂ))⁻¹ * F ((R₀ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))
      have hGd : ∀ θ ∈ 𝔜        (0 : ℝ) (2 * π),
          HasDerivAt G (𝒞           ((θ : ℂ) * Complex.I) *
            deriv F ((R₀ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))) θ := by
        intro θ _
        have hUmem : (R₀ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) ∈ U :=
          hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)
        have hFd : HasDerivAt F (deriv F ((R₀ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)))
            ((R₀ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)) :=
          (hF.differentiableAt (hU_open.mem_nhds hUmem)).hasDerivAt
        have hexp : HasDerivAt (fun t : ℝ => (R₀ : ℂ) * 𝒞           ((t : ℂ) * Complex.I))
            ((R₀ : ℂ) * (𝒞           ((θ : ℂ) * Complex.I) * Complex.I)) θ := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
            simpa using (𝓷.hasDerivAt                 (x := θ)).mul_const Complex.I
          have h2 : HasDerivAt (fun t : ℝ => 𝒞           ((t : ℂ) * Complex.I))
              (𝒞           ((θ : ℂ) * Complex.I) * Complex.I) θ := by
            have hc := ((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ h1
            exact hc.congr_deriv (by
              change (ContinuousLinearMap.toSpanSingleton ℂ (𝒞           ((θ : ℂ) * Complex.I))) Complex.I = _
              simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm])
          exact h2.const_mul (R₀ : ℂ)
        have hcomp := ((hFd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hexp).const_mul (Complex.I * (R₀ : ℂ))⁻¹
        exact hcomp.congr_deriv (by
          change (Complex.I * (R₀ : ℂ))⁻¹ *
            ((ContinuousLinearMap.toSpanSingleton ℂ
              (deriv F ((R₀ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))))
              ((R₀ : ℂ) * (𝒞           ((θ : ℂ) * Complex.I) * Complex.I))) = _
          simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          field_simp [hI, hR0_ne])
      have hcont_int : Continuous (fun θ : ℝ => 𝒞           ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))) :=
        (by fun_prop : Continuous (fun θ : ℝ => 𝒞           ((θ : ℂ) * Complex.I))).mul
          (hderivF_cont.comp_continuous (by fun_prop)
            (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
        (hcont_int.intervalIntegrable _ _)]
      simp only [G, 𝔅                 , 𝕦                   , 𝕭                  , zero_mul,
        𝕻               ]
      have hexp2pi : 𝒞           (2 * (π : ℂ) * Complex.I) = 1 := 𝕖                       
      rw [show (2 : ℂ) * (π : ℂ) * Complex.I = 2 * (π : ℂ) * Complex.I from rfl, hexp2pi, sub_self]
    rw [hzero] at hmain
    exact hmain
  have hconst : g R₁ = g R₂ := by
    have hftc : ∫ _x in R₁..R₂, (0 : ℂ) = g R₂ - g R₁ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) intervalIntegrable_const
      have hx_in : x ∈ Set.Ioo a b := by
        rw [𝔜       ] at hx
        exact ⟨lt_of_lt_of_le (lt_min hR₁.1 hR₂.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hR₁.2 hR₂.2)⟩
      exact hg_deriv x hx_in
    simp only [intervalIntegral.integral_zero] at hftc
    exact (sub_eq_zero.mp hftc.symm).symm
  simpa only [g, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] using hconst

lemma exp_two_arg_eq_div_conj {w : ℂ} (hw : w ≠ 0) :
    𝒞           (2 * (𝒥           w : ℂ) * Complex.I) = w / starRingEnd ℂ w := by
  have h1 := 𝓠                              w
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  have hexp : 𝒞           ((𝒥           w : ℂ) * Complex.I) = w / (‖w‖ : ℂ) := by
    rw [eq_div_iff hn, mul_comm]; exact h1
  have hsq : 𝒞           (2 * (𝒥           w : ℂ) * Complex.I) =
      (𝒞           ((𝒥           w : ℂ) * Complex.I)) ^ 2 := by
    rw [← 𝓉                  ]; congr 1; push_cast; ring
  rw [hsq, hexp, div_pow]
  have hmul : w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2 := by
    rw [𝔳               , 𝓇                        ]; push_cast; rfl
  rw [← hmul, sq, mul_div_mul_left _ _ hw]

lemma Cq_bound {n k q : ℕ} (_hk : 1 ≤ k) (hkn : k + 2 ≤ n) (_hq : 1 ≤ q)
    {ξ : Fin (n - k) → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1) {r : ℝ} (hr : 2 ≤ r) :
    ‖∫ θ in (-π)..π,
      (‖∑ j, ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ j)⁻¹‖ : ℂ) *
        𝒞           (2 * (q : ℂ) *
          (((k : ℝ) * 𝒥           (∑ i, ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ i)⁻¹) -
            𝒥           (∏ i, ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ i)) : ℝ) : ℂ) *
          Complex.I)‖ ≤
      2 * π * (4 * ((n - k : ℕ) : ℝ) / r * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q)) := by
  let m := n - k
  have hm1 : 1 ≤ m := by omega
  have hnm : k + m = n := by omega
  have hrpos : 0 < r := by linarith
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
  have hmC : (m : ℂ) ≠ 0 := 𝒸.mpr                (by omega)
  let Hplus : ℂ → ℂ := fun t => (Afun ξ t) ^ (k * q) * Sfun ξ t * (Bfun ξ t)⁻¹ ^ q
  let HminusS : ℂ → ℂ := fun t =>
    (schwarz (Afun ξ) t)⁻¹ ^ (k * q) * schwarz (Sfun ξ) t * (schwarz (Bfun ξ) t) ^ q
  let F : ℂ → ℂ := fun ω =>
    ω⁻¹ ^ (2 * n * q) * Hplus (1 / ((r : ℂ) * ω)) * HminusS (ω / (r : ℂ))
  have hF_diff : DifferentiableOn ℂ F {ω : ℂ | r⁻¹ < ‖ω‖ ∧ ‖ω‖ < r} := by
    intro ω hω
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans (inv_pos.mpr hrpos) hω.1))
    have ht1 : 1 / ((r : ℂ) * ω) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, one_div, norm_inv, norm_mul, 𝒲                ,
        𝒩                   hrpos.le]
      rw [inv_lt_one_iff₀]; right
      have := (inv_lt_iff_one_lt_mul₀ hrpos).mp hω.1
      linarith
    have ht2 : ω / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_div, 𝒲                ,
        𝒩                   hrpos.le, div_lt_one hrpos]
      exact hω.2
    have hB_ne : Bfun ξ (1 / ((r : ℂ) * ω)) ≠ 0 := by
      have ht1' : ‖1 / ((r : ℂ) * ω)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht1
      have hbl := (Bfun_bounds hξ ht1' le_rfl).1
      have hpos : 0 < (1 - ‖1 / ((r : ℂ) * ω)‖) ^ m := pow_pos (by linarith) m
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hpos hbl))
    have hAs_ne : schwarz (Afun ξ) (ω / (r : ℂ)) ≠ 0 := by
      have ht2' : ‖starRingEnd ℂ (ω / (r : ℂ))‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using ht2
      have hal := (Afun_bounds hm1 hξ (norm_nonneg _) ht2' le_rfl).2.1
      have hpos : 0 < (1 + ‖starRingEnd ℂ (ω / (r : ℂ))‖)⁻¹ := by positivity
      have hne : Afun ξ (starRingEnd ℂ (ω / (r : ℂ))) ≠ 0 :=
        norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hpos hal))
      dsimp only [schwarz]
      exact (map_ne_zero (starRingEnd ℂ)).mpr hne
    have hHplus_at : DifferentiableAt ℂ Hplus (1 / ((r : ℂ) * ω)) := by
      have hA := (differentiableOn_Afun hξ).differentiableAt (Metric.isOpen_ball.mem_nhds ht1)
      have hS := (differentiableOn_Sfun hm1 hξ).differentiableAt (Metric.isOpen_ball.mem_nhds ht1)
      have hB := (differentiableOn_Bfun ξ).differentiableAt (Metric.isOpen_ball.mem_nhds ht1)
      exact ((hA.pow _).mul hS).mul ((hB.inv hB_ne).pow _)
    have hHminus_at : DifferentiableAt ℂ HminusS (ω / (r : ℂ)) := by
      have hA := (differentiableOn_schwarz (differentiableOn_Afun hξ)).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht2)
      have hS := (differentiableOn_schwarz (differentiableOn_Sfun hm1 hξ)).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht2)
      have hB := (differentiableOn_schwarz (differentiableOn_Bfun ξ)).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht2)
      exact (((hA.inv hAs_ne).pow _).mul hS).mul (hB.pow _)
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w⁻¹ ^ (2 * n * q)) ω :=
      (differentiableAt_id.inv hω_ne).pow _
    have h2 : DifferentiableAt ℂ (fun w : ℂ => 1 / ((r : ℂ) * w)) ω := by
      have : (r : ℂ) * ω ≠ 0 := mul_ne_zero hrC hω_ne
      exact (differentiableAt_const 1).div ((differentiableAt_const (r : ℂ)).mul differentiableAt_id) this
    have h3 : DifferentiableAt ℂ (fun w : ℂ => w / (r : ℂ)) ω :=
      differentiableAt_id.div_const (r : ℂ)
    exact ((h1.mul (hHplus_at.comp ω h2)).mul (hHminus_at.comp ω h3)).differentiableWithinAt
  have hEq_circle : ∀ θ : ℝ,
      (‖∑ j, ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ j)⁻¹‖ : ℂ) *
        𝒞           (2 * (q : ℂ) *
          (((k : ℝ) * 𝒥           (∑ i, ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ i)⁻¹) -
            𝒥           (∏ i, ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ i)) : ℝ) : ℂ) *
          Complex.I) =
      ((m : ℂ) / (r : ℂ)) * F ((1 : ℝ) * 𝒞           ((θ : ℂ) * Complex.I)) := by
    intro θ
    set ω : ℂ := 𝒞           ((θ : ℂ) * Complex.I)
    have hω_norm : ‖ω‖ = 1 := 𝒬                             θ
    have hω_ne : ω ≠ 0 := 𝓯                   _
    have hω_conj : starRingEnd ℂ ω = ω⁻¹ := by
      have hmul : ω * starRingEnd ℂ ω = 1 := by
        rw [𝔳               , 𝓇                        , hω_norm]; norm_num
      exact eq_inv_of_mul_eq_one_right hmul
    set z : ℂ := (r : ℂ) * ω
    have hz_ne : z ≠ 0 := mul_ne_zero hrC hω_ne
    have ht_norm : ‖1 / z‖ < 1 := by
      rw [one_div, norm_inv, norm_mul, 𝒲                , 𝒩                   hrpos.le,
        hω_norm, mul_one, inv_lt_one_iff₀]
      right; linarith
    have ht_conj : starRingEnd ℂ (1 / z) = ω / (r : ℂ) := by
      simp only [z, one_div, map_inv₀, map_mul, 𝔧                  , hω_conj]
      field_simp [hrC, hω_ne]
    have hV_eq : ∑ j : Fin m, (z - ξ j)⁻¹ = ((m : ℂ) / z) * Afun ξ (1 / z) := by
      unfold Afun
      have hterm : ∀ j : Fin m, (z - ξ j)⁻¹ = z⁻¹ * (1 - ξ j * (1 / z))⁻¹ := by
        intro j
        have : z - ξ j = z * (1 - ξ j * (1 / z)) := by field_simp [hz_ne]
        rw [this, mul_inv]
      simp_rw [hterm, ← 𝓬             ]
      dsimp only [m] at hmC ⊢
      field_simp [hmC, hz_ne]
    have hP_eq : ∏ j : Fin m, (z - ξ j) = z ^ m * Bfun ξ (1 / z) := by
      unfold Bfun
      have hterm : ∀ j : Fin m, z - ξ j = z * (1 - ξ j * (1 / z)) := by
        intro j; field_simp [hz_ne]
      simp_rw [hterm, 𝕚                      , 𝓺                , 𝓌               , 𝓆               ]
      rfl
    have hA_ne : Afun ξ (1 / z) ≠ 0 := by
      have hal := (Afun_bounds hm1 hξ (norm_nonneg _) ht_norm le_rfl).2.1
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by positivity) hal))
    have hB_ne : Bfun ξ (1 / z) ≠ 0 := by
      have hbl := (Bfun_bounds hξ ht_norm le_rfl).1
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (pow_pos (by linarith) m) hbl))
    have hV_ne : ∑ j : Fin m, (z - ξ j)⁻¹ ≠ 0 := by
      rw [hV_eq]; exact mul_ne_zero (div_ne_zero hmC hz_ne) hA_ne
    have hP_ne : ∏ j : Fin m, (z - ξ j) ≠ 0 := by
      rw [hP_eq]; exact mul_ne_zero (pow_ne_zero m hz_ne) hB_ne
    have hexp_split : 𝒞           (2 * (q : ℂ) *
        (((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) - 𝒥           (∏ i, (z - ξ i)) : ℝ) : ℂ) *
        Complex.I) =
        ((∑ i, (z - ξ i)⁻¹) / starRingEnd ℂ (∑ i, (z - ξ i)⁻¹)) ^ (k * q) *
          ((∏ i, (z - ξ i)) / starRingEnd ℂ (∏ i, (z - ξ i)))⁻¹ ^ q := by
      have h1 : 𝒞           (2 * (q : ℂ) *
          (((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) - 𝒥           (∏ i, (z - ξ i)) : ℝ) : ℂ) *
          Complex.I) =
          (𝒞           (2 * (𝒥           (∑ i, (z - ξ i)⁻¹) : ℂ) * Complex.I)) ^ (k * q) *
            ((𝒞           (2 * (𝒥           (∏ i, (z - ξ i)) : ℂ) * Complex.I))⁻¹) ^ q := by
        rw [← 𝓉                  , ← 𝔛              , ← 𝓉                  , ← 𝓅              ]
        congr 1; push_cast; ring
      rw [h1, exp_two_arg_eq_div_conj hV_ne, exp_two_arg_eq_div_conj hP_ne]
    rw [hexp_split]
    have hnormV : (‖∑ j : Fin m, (z - ξ j)⁻¹‖ : ℂ) =
        ((m : ℂ) / (r : ℂ)) * (Sfun ξ (1 / z) * schwarz (Sfun ξ) (ω / (r : ℂ))) := by
      rw [hV_eq, norm_mul, norm_div, 𝓒                   , norm_mul, 𝒲                ,
        𝒩                   hrpos.le, hω_norm, mul_one]
      push_cast
      rw [← Sfun_mul_conj hm1 hξ ht_norm]
      have hSconj : starRingEnd ℂ (Sfun ξ (1 / z)) = schwarz (Sfun ξ) (ω / (r : ℂ)) := by
        dsimp only [schwarz]
        rw [← ht_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [hSconj]
    have hVdiv : (∑ j : Fin m, (z - ξ j)⁻¹) / starRingEnd ℂ (∑ j : Fin m, (z - ξ j)⁻¹) =
        ω⁻¹ ^ 2 * (Afun ξ (1 / z) * (schwarz (Afun ξ) (ω / (r : ℂ)))⁻¹) := by
      rw [hV_eq]
      have hAconj : starRingEnd ℂ (Afun ξ (1 / z)) = schwarz (Afun ξ) (ω / (r : ℂ)) := by
        dsimp only [schwarz]; rw [← ht_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
      simp only [z, map_mul, map_div₀, map_natCast, 𝔧                  , hω_conj, hAconj]
      field_simp [hmC, hrC, hω_ne]
    have hPdiv : ((∏ j : Fin m, (z - ξ j)) / starRingEnd ℂ (∏ j : Fin m, (z - ξ j)))⁻¹ =
        (ω⁻¹ ^ (2 * m)) * ((Bfun ξ (1 / z))⁻¹ * schwarz (Bfun ξ) (ω / (r : ℂ))) := by
      rw [hP_eq]
      have hBconj : starRingEnd ℂ (Bfun ξ (1 / z)) = schwarz (Bfun ξ) (ω / (r : ℂ)) := by
        dsimp only [schwarz]; rw [← ht_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
      simp only [z, map_mul, map_pow, 𝔧                  , hω_conj, hBconj]
      have h1 : ((r : ℂ) * ω) ^ m = (r : ℂ) ^ m * ω ^ m := mul_pow _ _ _
      have h2 : ((r : ℂ) * ω⁻¹) ^ m = (r : ℂ) ^ m * ω⁻¹ ^ m := mul_pow _ _ _
      rw [h1, h2, pow_mul, sq]
      field_simp [hrC, hω_ne, hB_ne]
      simp only [div_pow, one_pow, ← pow_mul]
      field_simp [hω_ne]
      rw [← pow_mul, mul_comm m 2]
      ring
    rw [hnormV, hVdiv, hPdiv]
    simp only [F, Hplus, HminusS, ő                 , one_mul, z]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hexp_ω : ω⁻¹ ^ (2 * (k * q)) * ω⁻¹ ^ (2 * m * q) = ω⁻¹ ^ (2 * n * q) := by
      rw [← pow_add]
      congr 1
      have : 2 * (k * q) + 2 * m * q = 2 * (k + m) * q := by ring
      rw [this, hnm]
    calc ((m : ℂ) / (r : ℂ)) * (Sfun ξ (1 / ((r : ℂ) * ω)) * schwarz (Sfun ξ) (ω / (r : ℂ))) *
          (ω⁻¹ ^ (2 * (k * q)) * (Afun ξ (1 / ((r : ℂ) * ω)) ^ (k * q) *
              (schwarz (Afun ξ) (ω / (r : ℂ)))⁻¹ ^ (k * q)) *
            (ω⁻¹ ^ (2 * m * q) * ((Bfun ξ (1 / ((r : ℂ) * ω)))⁻¹ ^ q *
              schwarz (Bfun ξ) (ω / (r : ℂ)) ^ q)))
        = ((m : ℂ) / (r : ℂ)) *
            ((ω⁻¹ ^ (2 * (k * q)) * ω⁻¹ ^ (2 * m * q)) *
              (Afun ξ (1 / ((r : ℂ) * ω)) ^ (k * q) * Sfun ξ (1 / ((r : ℂ) * ω)) *
                (Bfun ξ (1 / ((r : ℂ) * ω)))⁻¹ ^ q) *
              ((schwarz (Afun ξ) (ω / (r : ℂ)))⁻¹ ^ (k * q) * schwarz (Sfun ξ) (ω / (r : ℂ)) *
                schwarz (Bfun ξ) (ω / (r : ℂ)) ^ q)) := by ring
      _ = ((m : ℂ) / (r : ℂ)) *
            (ω⁻¹ ^ (2 * n * q) *
              (Afun ξ (1 / ((r : ℂ) * ω)) ^ (k * q) * Sfun ξ (1 / ((r : ℂ) * ω)) *
                (Bfun ξ (1 / ((r : ℂ) * ω)))⁻¹ ^ q) *
              ((schwarz (Afun ξ) (ω / (r : ℂ)))⁻¹ ^ (k * q) * schwarz (Sfun ξ) (ω / (r : ℂ)) *
                schwarz (Bfun ξ) (ω / (r : ℂ)) ^ q)) := by rw [hexp_ω]
  simp_rw [hEq_circle, intervalIntegral.integral_const_mul]
  have hper : 𝕱                 (fun θ : ℝ => F ((1 : ℝ) * 𝒞           ((θ : ℂ) * Complex.I)))
      (2 * π) := by
    intro θ
    simp only [ŗ                 , 𝔅                 , 𝕦                   , add_mul,
      𝓅              , 𝕖                       , mul_one]
  have hshift_int : ∫ θ in (-π)..π, F ((1 : ℝ) * 𝒞           ((θ : ℂ) * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * π), F ((1 : ℝ) * 𝒞           ((θ : ℂ) * Complex.I)) := by
    have := hper.intervalIntegral_add_eq (-π) 0
    have h1 : -π + 2 * π = π := by ring
    have h2 : (0 : ℝ) + 2 * π = 2 * π := by ring
    rw [h1, h2] at this
    exact this
  rw [hshift_int]
  set c : ℝ := 9 / 10
  have hR1 : (1 : ℝ) ∈ Set.Ioo r⁻¹ r := by
    refine ⟨?_, by linarith⟩
    rw [inv_lt_one_iff₀]; right; linarith
  have hR2 : c * r ∈ Set.Ioo r⁻¹ r := by
    refine ⟨?_, by dsimp [c]; linarith⟩
    have : r⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    have : 1 < c * r := by dsimp [c]; linarith
    linarith
  rw [circle_mean_eq_of_differentiableOn_annulus (inv_pos.mpr hrpos) hF_diff hR1 hR2]
  rw [norm_mul, norm_div, 𝓒                   , 𝒲                , 𝒩                   hrpos.le]
  have hF_bd : ∀ θ ∈ 𝖍        (0 : ℝ) (2 * π),
      ‖F (((c * r : ℝ) : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))‖ ≤
        4 * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q) := by
    intro θ _
    set ω : ℂ := ((c * r : ℝ) : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)
    have hcr_pos : 0 < c * r := by dsimp [c]; linarith
    have hω_norm : ‖ω‖ = c * r := by
      rw [norm_mul, 𝒲                , 𝒩                   hcr_pos.le,
        𝒬                            , mul_one]
    set p1 : ℝ := (c * r ^ 2)⁻¹
    have hp1_nonneg : 0 ≤ p1 := by dsimp [p1, c]; positivity
    have hp1_le : p1 ≤ 5 / 18 := by
      dsimp [p1, c]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    have hp1_lt1 : p1 < 1 := by linarith
    have ht1_norm : ‖1 / ((r : ℂ) * ω)‖ = p1 := by
      rw [one_div, norm_inv, norm_mul, 𝒲                , 𝒩                   hrpos.le, hω_norm]
      dsimp [p1]; ring_nf
    have ht2_norm : ‖starRingEnd ℂ (ω / (r : ℂ))‖ = c := by
      rw [𝓍                , norm_div, hω_norm, 𝒲                , 𝒩                   hrpos.le]
      field_simp [hrpos.ne']
    have hA1 := (Afun_bounds hm1 hξ hp1_nonneg hp1_lt1 ht1_norm.le).2.2
    have hB1 := (Bfun_bounds hξ hp1_lt1 ht1_norm.le).1
    have hS1 : ‖Sfun ξ (1 / ((r : ℂ) * ω))‖ ≤ (𝒱         (1 - p1))⁻¹ := by
      rw [Sfun_norm hm1 hξ (by rw [ht1_norm]; exact hp1_lt1), ← 𝖏            ]
      exact 𝔸                 hA1
    have hA2_low := (Afun_bounds hm1 hξ (by dsimp [c]; norm_num) (by dsimp [c]; norm_num) ht2_norm.le).2.1
    have hA2_up := (Afun_bounds hm1 hξ (by dsimp [c]; norm_num) (by dsimp [c]; norm_num) ht2_norm.le).2.2
    have hB2 := (Bfun_bounds hξ (by dsimp [c]; norm_num) ht2_norm.le).2
    have hS2 : ‖schwarz (Sfun ξ) (ω / (r : ℂ))‖ ≤ (𝒱         (1 - c))⁻¹ := by
      dsimp only [schwarz]
      rw [𝓍                , Sfun_norm hm1 hξ (by rw [ht2_norm]; dsimp [c]; norm_num), ← 𝖏            ]
      exact 𝔸                 hA2_up
    have hHp_bd : ‖Hplus (1 / ((r : ℂ) * ω))‖ ≤
        (𝒱         (1 - p1))⁻¹ * ((1 - p1)⁻¹) ^ (n * q) := by
      dsimp only [Hplus]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv]
      have h1 : ‖Afun ξ (1 / ((r : ℂ) * ω))‖ ^ (k * q) ≤ ((1 - p1)⁻¹) ^ (k * q) :=
        pow_le_pow_left₀ (norm_nonneg _) hA1 _
      have h2 : ‖Bfun ξ (1 / ((r : ℂ) * ω))‖⁻¹ ^ q ≤ ((1 - p1)⁻¹) ^ (m * q) := by
        have hinv : ‖Bfun ξ (1 / ((r : ℂ) * ω))‖⁻¹ ≤ ((1 - p1) ^ m)⁻¹ :=
          inv_anti₀ (pow_pos (by linarith) m) hB1
        calc ‖Bfun ξ (1 / ((r : ℂ) * ω))‖⁻¹ ^ q
            ≤ (((1 - p1) ^ m)⁻¹) ^ q := pow_le_pow_left₀ (by positivity) hinv _
          _ = ((1 - p1)⁻¹) ^ (m * q) := by rw [← inv_pow, ← pow_mul, inv_pow]
      calc ‖Afun ξ (1 / ((r : ℂ) * ω))‖ ^ (k * q) * ‖Sfun ξ (1 / ((r : ℂ) * ω))‖ *
            ‖Bfun ξ (1 / ((r : ℂ) * ω))‖⁻¹ ^ q
          ≤ ((1 - p1)⁻¹) ^ (k * q) * (𝒱         (1 - p1))⁻¹ * ((1 - p1)⁻¹) ^ (m * q) := by
            gcongr
        _ = (𝒱         (1 - p1))⁻¹ * (((1 - p1)⁻¹) ^ (k * q) * ((1 - p1)⁻¹) ^ (m * q)) := by ring
        _ = (𝒱         (1 - p1))⁻¹ * ((1 - p1)⁻¹) ^ (n * q) := by
            rw [← pow_add, ← add_mul, hnm]
    have hHm_bd : ‖HminusS (ω / (r : ℂ))‖ ≤
        (𝒱         (1 - c))⁻¹ * (1 + c) ^ (n * q) := by
      dsimp only [HminusS, schwarz]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, 𝓍                ,
        𝓍                , 𝓍                ]
      have h1 : ‖Afun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖⁻¹ ^ (k * q) ≤ (1 + c) ^ (k * q) := by
        have hinv : ‖Afun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖⁻¹ ≤ 1 + c := by
          have := inv_anti₀ (by dsimp [c]; positivity : (0 : ℝ) < (1 + c)⁻¹) hA2_low
          rwa [inv_inv] at this
        exact pow_le_pow_left₀ (by positivity) hinv _
      have h2 : ‖Bfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ ^ q ≤ (1 + c) ^ (m * q) := by
        calc ‖Bfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ ^ q
            ≤ ((1 + c) ^ m) ^ q := pow_le_pow_left₀ (norm_nonneg _) hB2 _
          _ = (1 + c) ^ (m * q) := by rw [← pow_mul]
      have hS2' : ‖Sfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ ≤ (𝒱         (1 - c))⁻¹ := by
        simpa [schwarz, 𝓍                ] using hS2
      calc ‖Afun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖⁻¹ ^ (k * q) *
            ‖Sfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ *
            ‖Bfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ ^ q
          ≤ (1 + c) ^ (k * q) * (𝒱         (1 - c))⁻¹ * (1 + c) ^ (m * q) := by gcongr
        _ = (𝒱         (1 - c))⁻¹ * ((1 + c) ^ (k * q) * (1 + c) ^ (m * q)) := by ring
        _ = (𝒱         (1 - c))⁻¹ * (1 + c) ^ (n * q) := by rw [← pow_add, ← add_mul, hnm]
    have hsqrt_le : (𝒱         (1 - p1))⁻¹ * (𝒱         (1 - c))⁻¹ ≤ 4 := by
      rw [← mul_inv, ← Real.sqrt_mul (by linarith)]
      have hprod : (1 / 16 : ℝ) ≤ (1 - p1) * (1 - c) := by
        have : 13 / 18 ≤ 1 - p1 := by linarith
        dsimp [c]; nlinarith
      have hsq : (1 / 4 : ℝ) ≤ 𝒱         ((1 - p1) * (1 - c)) := by
        calc (1 / 4 : ℝ) = 𝒱         (1 / 16) := by norm_num
          _ ≤ 𝒱         ((1 - p1) * (1 - c)) := 𝔸                 hprod
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hsq
      have h4 : ((1 / 4 : ℝ))⁻¹ = 4 := by norm_num
      linarith [hinv, h4]
    have hbase_le : (c * r)⁻¹ ^ 2 * (1 - p1)⁻¹ * (1 + c) ≤ (95 / 117 : ℝ) * (2 / r) ^ 2 := by
      have hden : 0 < c ^ 2 * r ^ 2 - c := by dsimp [c]; nlinarith
      have heq : (c * r)⁻¹ ^ 2 * (1 - p1)⁻¹ * (1 + c) = (1 + c) / (c ^ 2 * r ^ 2 - c) := by
        dsimp [p1]
        have hc0 : c ≠ 0 := by dsimp [c]; norm_num
        have h1mp1 : 1 - (c * r ^ 2)⁻¹ ≠ 0 := by linarith
        field_simp [hc0, hrpos.ne', h1mp1, hden.ne']
      rw [heq]
      have hR : (95 / 117 : ℝ) * (2 / r) ^ 2 = 380 / (117 * r ^ 2) := by ring
      rw [hR, div_le_div_iff₀ hden (by positivity)]
      dsimp [c]
      nlinarith
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, norm_inv, hω_norm]
    calc (c * r)⁻¹ ^ (2 * n * q) * ‖Hplus (1 / ((r : ℂ) * ω))‖ * ‖HminusS (ω / (r : ℂ))‖
        ≤ (c * r)⁻¹ ^ (2 * n * q) * ((𝒱         (1 - p1))⁻¹ * ((1 - p1)⁻¹) ^ (n * q)) *
            ((𝒱         (1 - c))⁻¹ * (1 + c) ^ (n * q)) := by gcongr
      _ = ((𝒱         (1 - p1))⁻¹ * (𝒱         (1 - c))⁻¹) *
            (((c * r)⁻¹ ^ 2 * (1 - p1)⁻¹ * (1 + c)) ^ (n * q)) := by
          rw [mul_pow, mul_pow, ← pow_mul, show 2 * (n * q) = 2 * n * q by ring]
          ring
      _ ≤ 4 * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q) := by
          gcongr
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
    (f := fun θ : ℝ => F (((c * r : ℝ) : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)))
    (C := 4 * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q)) hF_bd
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hint_norm
  calc (m : ℝ) / r * ‖∫ θ in (0 : ℝ)..(2 * π), F (((c * r : ℝ) : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))‖
      ≤ (m : ℝ) / r * (4 * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q) * (2 * π)) := by gcongr
    _ = 2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q)) := by ring

/- Module 5: Putting Step 2 + Step 3 together -/

lemma outer_circle_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {ξ : Fin (n - k) → ℂ} {R : ℝ} (hR : 0 < R) (hξ : ∀ i, ‖ξ i‖ ≤ R)
    {r : ℝ} (hr : 2 * R < r) :
    ∫ θ in (-π)..π,
      ‖∑ j, ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ j)⁻¹‖ *
        (Pk k ((k : ℝ) * 𝒥           (∑ i, ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ i)⁻¹) -
          𝒥           (∏ i, ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ i))) - 2 / π) ≤
      ∑' q : ℕ, (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
        (2 * π * (4 * ((n - k : ℕ) : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))) := by
  let ξ' : Fin (n - k) → ℂ := fun i => ξ i / (R : ℂ)
  have hξ' : ∀ i, ‖ξ' i‖ ≤ 1 := by
    intro i
    dsimp [ξ']
    rw [norm_div, 𝒲                , 𝒩                   hR.le, div_le_one hR]
    exact hξ i
  set r' : ℝ := r / R
  have hr' : 2 ≤ r' := by
    dsimp [r']
    rw [le_div_iff₀ hR]
    linarith
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let m := n - k
  have hscale : ∀ θ : ℝ,
      ‖∑ j, ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ j)⁻¹‖ *
        (Pk k ((k : ℝ) * 𝒥           (∑ i, ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ i)⁻¹) -
          𝒥           (∏ i, ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ i))) - 2 / π) =
      R⁻¹ * (‖∑ j, ((r' : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ' j)⁻¹‖ *
        (Pk k ((k : ℝ) * 𝒥           (∑ i, ((r' : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ' i)⁻¹) -
          𝒥           (∏ i, ((r' : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ' i))) - 2 / π)) := by
    intro θ
    set w : ℂ := (r' : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)
    have hRw : (r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) = (R : ℂ) * w := by
      simp only [w, r', Ŗ                 ]
      field_simp [hR_ne]
    have hV : ∑ j : Fin m, ((R : ℂ) * w - ξ j)⁻¹ = (R : ℂ)⁻¹ * ∑ j : Fin m, (w - ξ' j)⁻¹ := by
      rw [𝓬             ]
      refine 𝓊                rfl fun j _ => ?_
      dsimp [ξ']
      have : (R : ℂ) * w - ξ j = (R : ℂ) * (w - ξ j / (R : ℂ)) := by field_simp [hR_ne]
      rw [this, mul_inv]
    have hP : ∏ j : Fin m, ((R : ℂ) * w - ξ j) = ((R ^ m : ℝ) : ℂ) * ∏ j : Fin m, (w - ξ' j) := by
      have hterm : ∀ j : Fin m, (R : ℂ) * w - ξ j = (R : ℂ) * (w - ξ' j) := by
        intro j; dsimp [ξ']; field_simp [hR_ne]
      simp_rw [hterm, 𝕚                      , 𝓺                , 𝓌               , 𝓆               ]
      push_cast; rfl
    rw [hRw, hV, hP]
    rw [norm_mul, norm_inv, 𝒲                , 𝒩                   hR.le]
    rw [show (R : ℂ)⁻¹ = ((R⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    rw [𝕨                    _ (inv_pos.mpr hR), 𝕨                    _ (pow_pos hR m)]
    ring
  simp_rw [hscale, intervalIntegral.integral_const_mul]
  let V' : ℝ → ℂ := fun θ => ∑ j : Fin m, ((r' : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ' j)⁻¹
  let P' : ℝ → ℂ := fun θ => ∏ j : Fin m, ((r' : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ' j)
  let v' : ℝ → ℝ := fun θ => (k : ℝ) * 𝒥           (V' θ) - 𝒥           (P' θ)
  have hV'_bd : ∀ θ : ℝ, ‖V' θ‖ ≤ (m : ℝ) := by
    intro θ
    calc ‖V' θ‖ ≤ ∑ j : Fin m, ‖((r' : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ' j)⁻¹‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, (1 : ℝ) := by
          refine 𝓔                 fun j _ => ?_
          rw [norm_inv]
          have h1 : 1 ≤ ‖(r' : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) - ξ' j‖ := by
            have hnorm : ‖(r' : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)‖ = r' := by
              rw [norm_mul, 𝒲                , 𝒩                   (by linarith),
                𝒬                            , mul_one]
            have htri := norm_sub_norm_le ((r' : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)) (ξ' j)
            rw [hnorm] at htri
            linarith [hξ' j]
          exact inv_le_one_of_one_le₀ h1
      _ = (m : ℝ) := by simp
  let term : ℕ → ℝ → ℝ := fun q θ =>
    ‖V' θ‖ * (-(4 / π) * (𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v' θ) /
      (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))
  have htsum_pt : ∀ θ : ℝ, ‖V' θ‖ * (Pk k (v' θ) - 2 / π) = ∑' q : ℕ, term q θ := by
    intro θ
    exact ((Pk_hasSum_fourier k hk (v' θ)).mul_left ‖V' θ‖).tsum_eq.symm
  have hterm_meas : ∀ q : ℕ, Measurable (term q) := by
    intro q
    have hV'm : Measurable V' := by unfold V'; fun_prop
    have hP'm : Measurable P' := by unfold P'; fun_prop
    have hv'm : Measurable v' :=
      (measurable_const.mul (𝓖.comp                      hV'm)).sub (𝓖.comp                      hP'm)
    have hcos : Measurable (fun θ => 𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v' θ)) :=
      Real.continuous_cos.measurable.comp (measurable_const.mul hv'm)
    exact (continuous_norm.measurable.comp hV'm).mul
      (measurable_const.mul (hcos.div measurable_const))
  have hterm_bound : ∀ q : ℕ, ∀ θ : ℝ, ‖term q θ‖ ≤
      (m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
    intro q θ
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
      exact_mod_cast this
    have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ (q + 1) ^ 2 := 𝓮              _ _ (𝓘            q)
      exact_mod_cast this
    have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    dsimp only [term]
    rw [𝖅               , abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < 4 / π),
      abs_div, abs_of_pos hden]
    calc ‖V' θ‖ * (4 / π * (|𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v' θ)| /
          (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))
        ≤ (m : ℝ) * (4 / π * (1 / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
          gcongr
          · exact hV'_bd θ
          · exact Real.abs_cos_le_one _
      _ = (m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) := by ring
  have hterm_int : ∀ q : ℕ, IntervalIntegrable (term q) volume (-π) π := by
    intro q
    refine IntervalIntegrable.mono_fun' (g := fun _ =>
        (m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))
      intervalIntegrable_const (hterm_meas q).aestronglyMeasurable
      (ae_of_all _ fun θ => hterm_bound q θ)
  have hsum_int : Summable (fun q : ℕ => ∫ θ in Set.Ioc (-π) π, ‖term q θ‖) := by
    have hbd_sum : Summable (fun q : ℕ =>
        (2 * π) * ((m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))) :=
      ((beta_hasSum k hk).summable.mul_left (m : ℝ)).mul_left (2 * π)
    refine Summable.of_nonneg_of_le (fun q => integral_nonneg (fun _ => norm_nonneg _)) ?_ hbd_sum
    intro q
    calc ∫ θ in Set.Ioc (-π) π, ‖term q θ‖
        ≤ ∫ _ in Set.Ioc (-π) π,
            (m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
          refine setIntegral_mono_on (hterm_int q).norm.1 (continuous_const.integrableOn_Ioc)
            measurableSet_Ioc (fun θ _ => hterm_bound q θ)
      _ = (2 * π) * ((m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, 𝔢              ,
            Ŀ                     (by linarith [pi_pos])]
          ring
  have hswap : ∫ θ in (-π)..π, ‖V' θ‖ * (Pk k (v' θ) - 2 / π) =
      ∑' q : ℕ, ∫ θ in (-π)..π, term q θ := by
    simp_rw [htsum_pt, intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
    exact integral_tsum (fun q => (hterm_meas q).aestronglyMeasurable)
      (by
        have : ∑' q : ℕ, ∫⁻ θ in Set.Ioc (-π) π, ‖term q θ‖ₑ =
            ∑' q : ℕ, 𝒢              (∫ θ in Set.Ioc (-π) π, ‖term q θ‖) := by
          congr 1; ext q
          exact (ofReal_integral_norm_eq_lintegral_enorm (hterm_int q).1).symm
        rw [this, ← 𝕀                             (fun q => integral_nonneg (fun _ => norm_nonneg _)) hsum_int]
        exact 𝓙                    )
  change R⁻¹ * (∫ θ in (-π)..π, ‖V' θ‖ * (Pk k (v' θ) - 2 / π)) ≤ _
  rw [hswap, ← tsum_mul_left]
  have hq_le : ∀ q : ℕ,
      R⁻¹ * (∫ θ in (-π)..π, term q θ) ≤
        (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
          (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))) := by
    intro q
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
      exact_mod_cast this
    have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ (q + 1) ^ 2 := 𝓮              _ _ (𝓘            q)
      exact_mod_cast this
    have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have hpull : ∫ θ in (-π)..π, term q θ =
        -((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
          ∫ θ in (-π)..π, ‖V' θ‖ * 𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v' θ) := by
      have hterm_eq : ∀ θ : ℝ, term q θ =
          -((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
            (‖V' θ‖ * 𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v' θ)) := by
        intro θ; dsimp only [term]; ring
      simp_rw [hterm_eq, intervalIntegral.integral_const_mul]
    rw [hpull]
    have hcos_le : |∫ θ in (-π)..π, ‖V' θ‖ * 𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v' θ)| ≤
        2 * π * (4 * (m : ℝ) / r' * ((95 / 117 : ℝ) * (2 / r') ^ 2) ^ (n * (q + 1))) := by
      have hre : (∫ θ in (-π)..π, (‖V' θ‖ : ℂ) *
          𝒞           (2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I)).re =
          ∫ θ in (-π)..π, ‖V' θ‖ * 𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v' θ) := by
        have hintC : IntervalIntegrable
            (fun θ : ℝ => (‖V' θ‖ : ℂ) * 𝒞           (2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I))
            volume (-π) π := by
          have hV'm : Measurable V' := by unfold V'; fun_prop
          have hP'm : Measurable P' := by unfold P'; fun_prop
          have hv'm : Measurable v' :=
            (measurable_const.mul (𝓖.comp                      hV'm)).sub
              (𝓖.comp                      hP'm)
          have hmeasC : Measurable (fun θ : ℝ =>
              (‖V' θ‖ : ℂ) * 𝒞           (2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I)) :=
            (𝓈.measurable.comp                         (continuous_norm.measurable.comp hV'm)).mul
              (𝔗.measurable.comp                     
                ((measurable_const.mul (𝓈.measurable.comp                         hv'm)).mul
                  measurable_const))
          refine IntervalIntegrable.mono_fun' (g := fun _ => (m : ℝ)) intervalIntegrable_const
            hmeasC.aestronglyMeasurable (ae_of_all _ fun θ => ?_)
          dsimp only
          rw [norm_mul, 𝒲                , 𝒩                   (norm_nonneg _),
            show 2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I =
              ((2 * ((q + 1 : ℕ) : ℝ) * v' θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            𝒬                            , mul_one]
          exact hV'_bd θ
        rw [← 𝕬                  , ← 𝕕.intervalIntegral_comp_comm             hintC]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [𝕬                  ,
          show 2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I =
            ((2 * ((q + 1 : ℕ) : ℝ) * v' θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          𝓨                , ← 𝓥                 , ← 𝓣                 ]
        simp only [𝔃             , 𝓵             , 𝓓                , 𝓚                ,
          𝔔           , 𝔖           , mul_zero, zero_mul, add_zero, sub_zero, mul_one]
      rw [← hre]
      exact (𝓸                      _).trans (Cq_bound hk hkn (𝓘            q) hξ' hr')
    have hcoeff_pos : 0 ≤ (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) := by positivity
    have hneg_le : -((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
        (∫ θ in (-π)..π, ‖V' θ‖ * 𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v' θ)) ≤
        (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
          (2 * π * (4 * (m : ℝ) / r' * ((95 / 117 : ℝ) * (2 / r') ^ 2) ^ (n * (q + 1)))) := by
      have h1 : -(∫ θ in (-π)..π, ‖V' θ‖ * 𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v' θ)) ≤
          |∫ θ in (-π)..π, ‖V' θ‖ * 𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v' θ)| := neg_le_abs _
      calc -((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
            (∫ θ in (-π)..π, ‖V' θ‖ * 𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v' θ))
          = (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
              (-(∫ θ in (-π)..π, ‖V' θ‖ * 𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v' θ))) := by ring
        _ ≤ (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
              (2 * π * (4 * (m : ℝ) / r' * ((95 / 117 : ℝ) * (2 / r') ^ 2) ^ (n * (q + 1)))) := by
            gcongr; exact h1.trans hcos_le
    calc R⁻¹ * (-((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
            (∫ θ in (-π)..π, ‖V' θ‖ * 𝒳        (2 * ((q + 1 : ℕ) : ℝ) * v' θ)))
        ≤ R⁻¹ * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r' * ((95 / 117 : ℝ) * (2 / r') ^ 2) ^ (n * (q + 1))))) := by
          gcongr
      _ = (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))) := by
          have h2r : 2 / r' = 2 * R / r := by dsimp [r']; field_simp [hR.ne', (by linarith : r ≠ 0)]
          have hmr : R⁻¹ * (4 * (m : ℝ) / r') = 4 * (m : ℝ) / r := by
            dsimp [r']; field_simp [hR.ne', (by linarith : r ≠ 0)]
          rw [h2r]
          linear_combination ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
            (2 * π) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)) * hmr
  have hsumL : Summable (fun q : ℕ => R⁻¹ * ∫ θ in (-π)..π, term q θ) := by
    have h1 : Summable (fun q : ℕ => ∫ θ in (-π)..π, term q θ) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hsum_int
      intro q
      rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
      exact norm_integral_le_integral_norm _
    exact h1.mul_left R⁻¹
  have hsumR : Summable (fun q : ℕ =>
      (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
        (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1))))) := by
    have hconst : Summable (fun q : ℕ =>
        (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
          (2 * π * (4 * (m : ℝ) / r))) :=
      (beta_hasSum k hk).summable.mul_right _
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) hconst
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
        exact_mod_cast this
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ (q + 1) ^ 2 := 𝓮              _ _ (𝓘            q)
        exact_mod_cast this
      have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
      have hrpos : 0 < r := by linarith
      positivity
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
        exact_mod_cast this
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ (q + 1) ^ 2 := 𝓮              _ _ (𝓘            q)
        exact_mod_cast this
      have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
      have hrpos : 0 < r := by linarith
      have hpow_le : ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)) ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        have h2Rr : 2 * R / r ≤ 1 := (div_le_one hrpos).mpr hr.le
        have hsq : (2 * R / r) ^ 2 ≤ 1 := by nlinarith [div_nonneg (by linarith : 0 ≤ 2 * R) hrpos.le]
        nlinarith
      calc (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1))))
          ≤ (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r * 1)) := by gcongr
        _ = (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r)) := by ring
  exact Summable.tsum_le_tsum hq_le hsumL hsumR

lemma H3_outer_annulus {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {ξ : Fin (n - k) → ℂ} {R : ℝ} (hR : 0 < R) (hξ : ∀ i, ‖ξ i‖ ≤ R)
    {T : ℝ} (hT : 2 * R < T) :
    1 / 2 * (∫ z in {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T},
      ‖∑ j, (z - ξ j)⁻¹‖ *
        (Pk k ((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) -
          𝒥           (∏ i, (z - ξ i))) - 2 / π)) ≤
      R * (2 * π * ((n - k : ℕ) : ℝ) *
        (4 * (2 / π - 1 / ((k : ℝ) * 𝓳        (π / (2 * (k : ℝ))))) /
          (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by
  let m := n - k
  let f : ℂ → ℝ := fun z =>
    ‖∑ j, (z - ξ j)⁻¹‖ *
      (Pk k ((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) - 𝒥           (∏ i, (z - ξ i))) - 2 / π)
  have hfm : Measurable f := by
    have h1 : Measurable (fun z : ℂ => ‖∑ j, (z - ξ j)⁻¹‖) := by fun_prop
    have h2 : Measurable (fun z : ℂ => Pk k ((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) -
        𝒥           (∏ i, (z - ξ i))) - 2 / π) :=
      ((Pk_continuous k).measurable.comp (measurable_phase k ξ)).sub measurable_const
    exact h1.mul h2
  have hf_int_ball : IntegrableOn f (Metric.closedBall (0 : ℂ) T) volume := by
    have h1 := integrableOn_V_mul_Pk k hk ξ (by linarith)
    have h2 := (integrableOn_V_norm ξ (by linarith)).mul_const (2 / π)
    refine (h1.sub h2).congr_fun (fun z _ => ?_) measurableSet_closedBall
    dsimp [f]; ring
  have hf_int : IntegrableOn f {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} volume :=
    hf_int_ball.mono_set (fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2)
  change 1 / 2 * (∫ z in {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T}, f z) ≤ _
  rw [setIntegral_annulus_polar f (by linarith) hT.le hfm hf_int]
  let c_q : ℕ → ℝ := fun q => (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)
  let G : ℕ → ℝ → ℝ := fun q r =>
    c_q q * (8 * π * (m : ℝ) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))
  have hc_pos : ∀ q : ℕ, 0 < c_q q := by
    intro q
    dsimp [c_q]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
      exact_mod_cast this
    have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ (q + 1) ^ 2 := 𝓮              _ _ (𝓘            q)
      exact_mod_cast this
    have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hpt : ∀ r ∈ Set.Ioc (2 * R) T,
      r * (∫ θ in (-π)..π, f ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I))) ≤ ∑' q : ℕ, G q r := by
    intro r hr
    have hrpos : 0 < r := lt_trans (by linarith) hr.1
    calc r * (∫ θ in (-π)..π, f ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)))
        ≤ r * ∑' q : ℕ, c_q q *
            (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))) := by
          gcongr
          exact outer_circle_bound hk hkn hR hξ hr.1
      _ = ∑' q : ℕ, r * (c_q q *
            (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1))))) :=
          tsum_mul_left.symm
      _ = ∑' q : ℕ, G q r := by
          congr 1; ext q; dsimp [G]; field_simp [hrpos.ne']; ring
  have hG_int_bound : ∀ q : ℕ,
      ∫ r in (2 * R)..T, G q r ≤
        c_q q * (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) := by
    intro q
    let N : ℕ := 2 * (n * (q + 1))
    have hN_cast : (N : ℝ) = 2 * (n : ℝ) * ((q + 1 : ℕ) : ℝ) := by
      dsimp [N]; push_cast; ring
    have hpow_int : ∫ r in (2 * R)..T, (r : ℝ) ^ (-(N : ℤ)) ≤
        (2 * R) ^ (1 - (N : ℤ)) / ((N : ℝ) - 1) := by
      have hne : -(N : ℤ) ≠ -1 := by dsimp [N]; omega
      have h0 : (0 : ℝ) ∉ 𝔜        (2 * R) T := by
        rw [𝔎              hT.le, Set.mem_Icc]
        intro h; linarith
      rw [integral_zpow (Or.inr ⟨hne, h0⟩)]
      have hexp_eq : -(N : ℤ) + 1 = 1 - (N : ℤ) := by omega
      rw [hexp_eq, Int.cast_neg, 𝕌               , show -(N : ℝ) + 1 = -((N : ℝ) - 1) by ring]
      have hden_pos : 0 < (N : ℝ) - 1 := by
        rw [hN_cast]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast 𝓘            q
        nlinarith
      have hTpow : 0 ≤ T ^ (1 - (N : ℤ)) := zpow_nonneg (by linarith) _
      rw [div_neg, neg_le_iff_add_nonneg]
      have : (T ^ (1 - (N : ℤ)) - (2 * R) ^ (1 - (N : ℤ))) / ((N : ℝ) - 1) +
          (2 * R) ^ (1 - (N : ℤ)) / ((N : ℝ) - 1) =
          T ^ (1 - (N : ℤ)) / ((N : ℝ) - 1) := by
        rw [← add_div, sub_add_cancel]
      rw [add_comm, this]
      exact div_nonneg hTpow hden_pos.le
    have hG_eq : ∀ r ∈ 𝔜        (2 * R) T, G q r =
        (c_q q * 8 * π * (m : ℝ) * (95 / 117 : ℝ) ^ (n * (q + 1)) * (2 * R) ^ N) *
          r ^ (-(N : ℤ)) := by
      intro r hr
      rw [𝔎              hT.le] at hr
      dsimp only [G, N]
      rw [mul_pow, ← pow_mul, div_pow, zpow_neg, zpow_natCast]
      ring
    rw [intervalIntegral.integral_congr hG_eq, intervalIntegral.integral_const_mul]
    have hpow_cancel : (2 * R) ^ N * (2 * R) ^ (1 - (N : ℤ)) = 2 * R := by
      rw [← zpow_natCast (2 * R), ← zpow_add₀ (by linarith : 2 * R ≠ 0)]
      have : (N : ℤ) + (1 - (N : ℤ)) = 1 := by omega
      rw [this, zpow_one]
    have hden_le : 2 * (n : ℝ) - 1 ≤ (N : ℝ) - 1 := by
      rw [hN_cast]
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast 𝓘            q
      nlinarith
    have hden_pos : 0 < 2 * (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    have hfrac_le : (95 / 117 : ℝ) ^ (n * (q + 1)) ≤ (95 / 117 : ℝ) ^ n := by
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right n (𝓘            q))
    calc (c_q q * 8 * π * (m : ℝ) * (95 / 117 : ℝ) ^ (n * (q + 1)) * (2 * R) ^ N) *
          ∫ r in (2 * R)..T, r ^ (-(N : ℤ))
        ≤ (c_q q * 8 * π * (m : ℝ) * (95 / 117 : ℝ) ^ (n * (q + 1)) * (2 * R) ^ N) *
          ((2 * R) ^ (1 - (N : ℤ)) / ((N : ℝ) - 1)) := by
          gcongr
          have := hc_pos q
          positivity
      _ = c_q q * 8 * π * (m : ℝ) * (95 / 117 : ℝ) ^ (n * (q + 1)) *
          ((2 * R) ^ N * (2 * R) ^ (1 - (N : ℤ))) / ((N : ℝ) - 1) := by ring
      _ = c_q q * (16 * π * (m : ℝ) * R / ((N : ℝ) - 1) *
          (95 / 117 : ℝ) ^ (n * (q + 1))) := by rw [hpow_cancel]; ring
      _ ≤ c_q q * (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) := by
          have := hc_pos q
          gcongr
  have hG_int_sum : Summable (fun q : ℕ => ∫ r in Set.Ioc (2 * R) T, ‖G q r‖) := by
    have hRsum : Summable (fun q : ℕ =>
        c_q q * (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) :=
      (beta_hasSum k hk).summable.mul_right _
    refine Summable.of_nonneg_of_le (fun q => integral_nonneg (fun _ => norm_nonneg _)) ?_ hRsum
    intro q
    have hG_nn : ∀ r ∈ Set.Ioc (2 * R) T, ‖G q r‖ = G q r := by
      intro r hr
      rw [𝒩                  ]
      have := hc_pos q
      dsimp [G]; positivity
    rw [setIntegral_congr_fun measurableSet_Ioc hG_nn,
      ← intervalIntegral.integral_of_le hT.le]
    exact hG_int_bound q
  have hG_meas : ∀ q : ℕ, AEStronglyMeasurable (G q) (volume.restrict (Set.Ioc (2 * R) T)) := by
    intro q
    have hcont : ContinuousOn (G q) (Set.Ioc (2 * R) T) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.pow ?_ _
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.pow ?_ _
      refine ContinuousOn.div continuousOn_const continuousOn_id (fun r hr => ?_)
      linarith [hr.1]
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hG_int : ∀ q : ℕ, IntegrableOn (G q) (Set.Ioc (2 * R) T) volume := by
    intro q
    have hcont : ContinuousOn (G q) (Set.Icc (2 * R) T) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.pow ?_ _
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.pow ?_ _
      refine ContinuousOn.div continuousOn_const continuousOn_id (fun r hr => ?_)
      linarith [hr.1]
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hswapG : ∫ r in (2 * R)..T, ∑' q : ℕ, G q r = ∑' q : ℕ, ∫ r in (2 * R)..T, G q r := by
    simp_rw [intervalIntegral.integral_of_le hT.le]
    exact integral_tsum hG_meas (by
      have : ∑' q : ℕ, ∫⁻ r in Set.Ioc (2 * R) T, ‖G q r‖ₑ =
          ∑' q : ℕ, 𝒢              (∫ r in Set.Ioc (2 * R) T, ‖G q r‖) := by
        congr 1; ext q
        exact (ofReal_integral_norm_eq_lintegral_enorm (hG_int q)).symm
      rw [this, ← 𝕀                             (fun q => integral_nonneg (fun _ => norm_nonneg _)) hG_int_sum]
      exact 𝓙                    )
  have hrad_int : IntegrableOn
      (fun (r : ℝ) => r * ∫ θ in (-π)..π, f ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)))
      (Set.Ioc (2 * R) T) volume := by
    have hfin1 : HasFiniteIntegral ({z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T}.indicator f) volume := by
      have hSm : MeasurableSet {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} :=
        (measurableSet_lt measurable_const continuous_norm.measurable).inter
          (measurableSet_le continuous_norm.measurable measurable_const)
      exact (hf_int.integrable_indicator hSm).2
    have hfin2 := (hasFiniteIntegral_complex_polar _).mp hfin1
    have hint_prod : IntegrableOn
        (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)))
        (Set.Ioc (2 * R) T ×ˢ Set.Ioo (-π) π) volume := by
      have hsub_set : Set.Ioc (2 * R) T ×ˢ Set.Ioo (-π) π ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π :=
        fun p h => ⟨lt_trans (by linarith) h.1.1, h.2⟩
      have hmono := hfin2.mono_measure (Measure.restrict_mono hsub_set le_rfl)
      have hfin3 : HasFiniteIntegral
          (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)))
          (volume.restrict (Set.Ioc (2 * R) T ×ˢ Set.Ioo (-π) π)) := by
        refine hmono.congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
        have hr : 0 < p.1 := lt_trans (by linarith) hp.1.1
        have hnorm : ‖(p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
          rw [norm_mul, 𝒲                , 𝒩                   hr.le, 𝒬                            ,
            mul_one]
        have hS : (p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I) ∈
            {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} := by
          change 2 * R < ‖(p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)‖ ∧
            ‖(p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)‖ ≤ T
          rw [hnorm]; exact hp.1
        rw [𝒷                    hS]
      exact ⟨(measurable_fst.mul (hfm.comp (by fun_prop))).aestronglyMeasurable, hfin3⟩
    have hint_prod' : Integrable
        (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * 𝒞           ((p.2 : ℂ) * Complex.I)))
        ((volume.restrict (Set.Ioc (2 * R) T)).prod (volume.restrict (Set.Ioo (-π) π))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hint_prod
    have hprod_int : IntegrableOn
        (fun x : ℝ => ∫ y in Set.Ioo (-π) π,
          (x, y).1 * f (((x, y).1 : ℂ) * 𝒞           (((x, y).2 : ℂ) * Complex.I)))
        (Set.Ioc (2 * R) T) volume :=
      hint_prod'.integral_prod_left
    refine hprod_int.congr_fun (fun r _ => ?_) measurableSet_Ioc
    dsimp only
    rw [𝓱                               , ← 𝔊                                         ,
      ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  have htsumG_int : IntegrableOn (fun r => ∑' q : ℕ, G q r) (Set.Ioc (2 * R) T) volume := by
    have hbd_const : ∀ r ∈ Set.Ioc (2 * R) T, ∀ q : ℕ, G q r ≤ c_q q * (8 * π * (m : ℝ)) := by
      intro r hr q
      have hrpos : 0 < r := lt_trans (by linarith) hr.1
      have hpow_le : ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)) ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        have h2Rr : 2 * R / r ≤ 1 := (div_le_one hrpos).mpr hr.1.le
        have hsq : (2 * R / r) ^ 2 ≤ 1 := by nlinarith [div_nonneg (by linarith : 0 ≤ 2 * R) hrpos.le]
        nlinarith
      have hcq := hc_pos q
      dsimp only [G]
      calc c_q q * (8 * π * (m : ℝ) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))
          ≤ c_q q * (8 * π * (m : ℝ) * 1) := by gcongr
        _ = c_q q * (8 * π * (m : ℝ)) := by ring
    have hG_summ : ∀ r ∈ Set.Ioc (2 * R) T, Summable (fun q : ℕ => G q r) := fun r hr =>
      Summable.of_nonneg_of_le (fun q => by have := hc_pos q; dsimp [G]; positivity)
        (hbd_const r hr) ((beta_hasSum k hk).summable.mul_right _)
    have hmeas_tsum : AEStronglyMeasurable (fun r => ∑' q : ℕ, G q r)
        (volume.restrict (Set.Ioc (2 * R) T)) := by
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (f := fun N r => ∑ q ∈ 𝒰            N, G q r)
        (fun N => Finset.aestronglyMeasurable_fun_sum _ (fun q _ => hG_meas q)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (hG_summ r hr).hasSum.tendsto_sum_nat
    refine (continuous_const (y := (∑' q : ℕ, c_q q) * (8 * π * (m : ℝ)))).integrableOn_Ioc.mono'
      hmeas_tsum ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [𝒩                   (tsum_nonneg fun q => by have := hc_pos q; dsimp [G]; positivity),
      ← tsum_mul_right]
    exact Summable.tsum_le_tsum (hbd_const r hr) (hG_summ r hr)
      ((beta_hasSum k hk).summable.mul_right _)
  have hle_int : ∫ r in (2 * R)..T,
        r * ∫ θ in (-π)..π, f ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)) ≤
      ∫ r in (2 * R)..T, ∑' q : ℕ, G q r := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_on hrad_int htsumG_int measurableSet_Ioc hpt
  have hsum_le : ∑' q : ℕ, ∫ r in (2 * R)..T, G q r ≤
      ∑' q : ℕ, c_q q * (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) := by
    refine Summable.tsum_le_tsum hG_int_bound ?_ ((beta_hasSum k hk).summable.mul_right _)
    have : Summable (fun q : ℕ => ∫ r in Set.Ioc (2 * R) T, G q r) := by
      refine Summable.of_nonneg_of_le (fun q => integral_nonneg (fun r => ?_)) ?_ hG_int_sum
      · have := hc_pos q
        dsimp [G]; positivity
      · intro q
        exact setIntegral_mono_on (hG_int q) (hG_int q).norm measurableSet_Ioc
          (fun r _ => le_abs_self _)
    simpa only [intervalIntegral.integral_of_le hT.le] using this
  have hbeta := (beta_hasSum k hk).tsum_eq
  calc 1 / 2 * (∫ r in (2 * R)..T,
          r * ∫ θ in (-π)..π, f ((r : ℂ) * 𝒞           ((θ : ℂ) * Complex.I)))
      ≤ 1 / 2 * (∫ r in (2 * R)..T, ∑' q : ℕ, G q r) := by gcongr
    _ = 1 / 2 * (∑' q : ℕ, ∫ r in (2 * R)..T, G q r) := by rw [hswapG]
    _ ≤ 1 / 2 * (∑' q : ℕ, c_q q *
          (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by gcongr
    _ = 1 / 2 * ((∑' q : ℕ, c_q q) *
          (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by
        rw [tsum_mul_right]
    _ = R * (2 * π * (m : ℝ) *
          (4 * (2 / π - 1 / ((k : ℝ) * 𝓳        (π / (2 * (k : ℝ))))) /
            (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by
        rw [show (∑' q : ℕ, c_q q) = 2 / π - 1 / ((k : ℝ) * 𝓳        (π / (2 * (k : ℝ)))) from hbeta]
        ring

theorem H3_main :
    ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
      ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
        ∀ ξ : Fin (n - k) → ℂ,
          (𝓾         ξ : Multiset ℂ) =
            (C (n.descFactorial k : ℂ)⁻¹ * (𝒪                    ^[k] G)).roots →
        ∀ R : ℝ, (∀ i, ‖ξ i‖ ≤ R) → ∀ T : ℝ, 0 ≤ T →
          1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
              (1 / (k : ℝ) * ∑ j : Fin k, |𝒦        (((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) -
                𝒥           (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)) ≤
            1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) +
              R * (2 * π * ((n - k : ℕ) : ℝ) *
                (1 / ((k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))) - 2 / π +
                  4 * (2 / π - 1 / ((k : ℝ) * 𝓳        (π / (2 * (k : ℝ))))) /
                    (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by
  intro n k hk hkn _G _hmon _hdeg _hcoef ξ _hξ R hR T hT
  have hm_pos : 0 < n - k := by omega
  have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg (ξ ⟨0, hm_pos⟩)) (hR ⟨0, hm_pos⟩)
  let f : ℂ → ℝ := fun z =>
    ‖∑ j, (z - ξ j)⁻¹‖ *
      (Pk k ((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) - 𝒥           (∏ i, (z - ξ i))) - 2 / π)
  have hsub : 1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
        Pk k ((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) - 𝒥           (∏ i, (z - ξ i)))) -
      1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) =
      1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, f z) := by
    have h1 := integrableOn_V_mul_Pk k hk ξ hT
    have h2 := (integrableOn_V_norm ξ hT).mul_const (2 / π)
    have hdiff : ∫ z in Metric.closedBall (0 : ℂ) T, f z =
        (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
          Pk k ((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) - 𝒥           (∏ i, (z - ξ i)))) -
        (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) * (2 / π) := by
      rw [← integral_mul_const, ← integral_sub h1 h2]
      refine setIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
      dsimp [f]; ring
    rw [hdiff]; ring
  suffices hgoal : 1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, f z) ≤
      R * (2 * π * ((n - k : ℕ) : ℝ) *
        (1 / ((k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))) - 2 / π +
          4 * (2 / π - 1 / ((k : ℝ) * 𝓳        (π / (2 * (k : ℝ))))) /
            (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) by
    have hPk_eq : ∀ z : ℂ,
        1 / (k : ℝ) * ∑ j : Fin k, |𝒦        (((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) -
          𝒥           (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))| =
        Pk k ((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) - 𝒥           (∏ i, (z - ξ i))) :=
      fun _ => rfl
    simp_rw [hPk_eq]
    linarith
  by_cases hR0 : R = 0
  · subst hR0
    rw [H3_zero_case hk hkn hR hT]
    simp
  have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
  have hf_int : ∀ S : ℝ, 0 ≤ S → IntegrableOn f (Metric.closedBall (0 : ℂ) S) volume := by
    intro S hS
    have h1 := integrableOn_V_mul_Pk k hk ξ hS
    have h2 := (integrableOn_V_norm ξ hS).mul_const (2 / π)
    refine (h1.sub h2).congr_fun (fun z _ => ?_) measurableSet_closedBall
    dsimp [f]; ring
  have hinner_bd : ∀ S : ℝ, 0 ≤ S → S ≤ 2 * R →
      1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) S, f z) ≤
        R * (2 * π * ((n - k : ℕ) : ℝ) *
          (1 / ((k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))) - 2 / π)) := by
    intro S hS hS2R
    set α : ℝ := 1 / ((k : ℝ) * 𝒦        (π / (2 * (k : ℝ)))) - 2 / π
    have hα : 0 ≤ α := alpha_nonneg k hk
    have h1 : ∫ z in Metric.closedBall (0 : ℂ) S, f z ≤
        α * ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖ := by
      calc ∫ z in Metric.closedBall (0 : ℂ) S, f z
          ≤ ∫ z in Metric.closedBall (0 : ℂ) S, α * ‖∑ j, (z - ξ j)⁻¹‖ := by
            refine setIntegral_mono_on (hf_int S hS) ((integrableOn_V_norm ξ hS).const_mul α)
              measurableSet_closedBall (fun z _ => ?_)
            dsimp only [f]
            rw [mul_comm α]
            have hpk := Pk_le_max k hk
              ((k : ℝ) * 𝒥           (∑ i, (z - ξ i)⁻¹) - 𝒥           (∏ i, (z - ξ i)))
            exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = α * ∫ z in Metric.closedBall (0 : ℂ) S, ‖∑ j, (z - ξ j)⁻¹‖ :=
            integral_const_mul α _
        _ ≤ α * ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖ :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set (integrableOn_V_norm ξ (by linarith))
                (ae_of_all _ fun _ => norm_nonneg _)
                (𝓀                           (Metric.closedBall_subset_closedBall hS2R))) hα
    have h2 : ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖ ≤
        ((n - k : ℕ) : ℝ) * (4 * π * R) := by
      calc ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖
          ≤ ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ∑ j, ‖z - ξ j‖⁻¹ := by
            refine setIntegral_mono_on (integrableOn_V_norm ξ (by linarith))
              (integrable_finsetSum _ (fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) (by linarith)))
              measurableSet_closedBall (fun z _ => ?_)
            calc ‖∑ j, (z - ξ j)⁻¹‖ ≤ ∑ j, ‖(z - ξ j)⁻¹‖ := norm_sum_le _ _
              _ = ∑ j, ‖z - ξ j‖⁻¹ := by simp_rw [norm_inv]
        _ = ∑ j, ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖z - ξ j‖⁻¹ :=
            integral_finsetSum _ (fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) (by linarith))
        _ ≤ ∑ _j : Fin (n - k), (2 * π * (2 * R)) :=
            𝓔                 (fun j _ => integral_inv_norm_sub_le (ξ j) (by linarith))
        _ = ((n - k : ℕ) : ℝ) * (4 * π * R) := by
            rw [𝓡               , 𝓌               , 𝓆               , nsmul_eq_mul]; ring
    have h3 : α * ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖ ≤
        α * (((n - k : ℕ) : ℝ) * (4 * π * R)) := by gcongr
    linarith
  by_cases hTle : T ≤ 2 * R
  · have hbeta_nn : 0 ≤ 4 * (2 / π - 1 / ((k : ℝ) * 𝓳        (π / (2 * (k : ℝ))))) /
        (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n := by
      have hb := beta_nonneg k hk
      have hden : 0 < 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        linarith
      positivity
    have h1 := hinner_bd T hT hTle
    have h2 : 0 ≤ R * (2 * π * ((n - k : ℕ) : ℝ) *
        (4 * (2 / π - 1 / ((k : ℝ) * 𝓳        (π / (2 * (k : ℝ))))) /
          (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by positivity
    linarith
  · push Not at hTle
    have hdisj : Disjoint (Metric.closedBall (0 : ℂ) (2 * R)) {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} := by
      rw [𝓭                ]
      intro z hz1 hz2
      rw [Metric.mem_closedBall, dist_zero_right] at hz1
      linarith [hz2.1]
    have hunion : Metric.closedBall (0 : ℂ) (2 * R) ∪ {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} =
        Metric.closedBall (0 : ℂ) T := by
      ext z
      simp only [𝕢            , Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro (h | h)
        · linarith
        · exact h.2
      · intro h
        by_cases hle : ‖z‖ ≤ 2 * R
        · exact Or.inl hle
        · exact Or.inr ⟨lt_of_not_ge hle, h⟩
    have hSm : MeasurableSet {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hsplit : ∫ z in Metric.closedBall (0 : ℂ) T, f z =
        (∫ z in Metric.closedBall (0 : ℂ) (2 * R), f z) +
        (∫ z in {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T}, f z) := by
      rw [← hunion, setIntegral_union hdisj hSm (hf_int (2 * R) (by linarith))
        ((hf_int T hT).mono_set (fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2))]
    rw [hsplit, mul_add]
    have h1 := hinner_bd (2 * R) (by linarith) le_rfl
    have h2 := H3_outer_annulus hk hkn hR_pos hR hTle
    linarith

end Erdos114H3

theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_case3Proof : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 :=
  Erdos114H3.H3_main

end OMACombCase3


theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 :=
  OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.main OMACombCase1.Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_case1Proof OMACombCase2.Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_case2Proof OMACombCase3.Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_case3Proof
