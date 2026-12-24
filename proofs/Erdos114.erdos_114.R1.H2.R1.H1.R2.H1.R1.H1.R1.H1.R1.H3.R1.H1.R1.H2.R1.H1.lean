import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib
open Complex renaming exp → 𝒞,norm_exp_ofReal_mul_I → 𝒯,normSq_eq_norm_sq → 𝒳,exp_add → 𝓁,ofReal_injective → 𝓌,abs_im_le_norm → 𝓓,continuous_im → 𝓙,norm_real → 𝓯,normSq_apply → 𝓳,star_def → 𝓵,conj_ofReal → 𝓶,ofReal_add → 𝓹,ext → 𝓺,exp_zero → 𝓾,norm_mul_exp_arg_mul_I → 𝓿,exp_ne_zero → 𝔅,exp_nat_mul → 𝔇,continuous_ofReal → 𝔏,arg → 𝔑,ofReal_re → 𝔒,ofReal_im → 𝔓,re → 𝔛,continuous_exp → 𝔜,mul_im → 𝔣,exp_pi_mul_I → 𝔤,ofReal_sin → 𝔮,ofReal_cos → 𝔯,exp_mul_I → 𝔲,mul_conj → 𝔸,dist_eq → 𝕃,exp_ofReal_mul_I_im → 𝕍,div_im → 𝕏,conj_I → 𝕐,ofReal_pow → 𝕳,ofReal_one → 𝕴,ofRealCLM → 𝕸,sub_conj → 𝖀,conj_im → 𝖄,norm_I → 𝖇,normSq → 𝖈,I_re → 𝖋,I_im → 𝖌,im → 𝖐,sub_im → ī,re_add_im → Ĭ,ofReal_zero → ĭ,ofReal_sub → Į,norm_ofNat → į,norm_conj → İ,neg_pi_lt_arg → ı,im_ofReal_mul → Ĳ,imCLM → ĳ,hasStrictDerivAt_exp → Ĵ,exp_two_pi_mul_I → ĵ,exp_sub → Ķ,exp_neg → ķ,exp_eq_exp_iff_exists_int → ĸ,continuous_re → Ĺ,arg_le_pi → ĺ,I_mul_I → Ļ
open ENNReal renaming ofReal → 𝒥,toReal_ofReal → 𝓽,continuous_ofReal → 𝔎,ofReal_le_ofReal → 𝔗,ofReal_mul → 𝔭,ofReal_le_iff_le_toReal → 𝔷,ofReal_sum_of_nonneg → 𝕆,ofReal_toReal → 𝕪,ofReal_ne_top → 𝕫,rpow_one → 𝕿,toReal_ofNat → ġ,toReal_mul → Ģ,toReal → ģ,ofReal_zero → Ĥ,ofReal_ofNat → ĥ,ofReal_natCast → Ħ,ofReal_le_ofReal_iff → ħ,ofReal_inv_of_pos → Ĩ,ofReal_eq_zero → ĩ,mul_inv_cancel → Ī
open Filter renaming mem_of_superset → 𝔡,inter_mem → Ő
open Filter.Eventually renaming of_forall → 𝔧
open Filter.EventuallyEq renaming symm → 𝔨
open Finset renaming range → 𝒢,mem_range → 𝒪,univ → 𝒵,mem_univ → 𝒹,sum_range_succ → 𝓀,mem_coe → 𝓇,finite_toSet → 𝓈,sum_eq_zero → 𝓊,sum_le_sum → 𝓎,mem_image → 𝓖,mem_filter → 𝓚,sum_congr → 𝓢,mem_insert_of_mem → 𝓸,sum_nonneg → 𝓼,mem_insert_self → 𝔟,sum_mul → 𝔦,sum_insert → 𝔳,sum_const → 𝕁,card_image_of_injective → 𝕂,Icc → 𝕕,mul_sum → 𝕗,mem_image_of_mem → 𝕧,exists_min_image → 𝕨,aemeasurable_sum → 𝕩,sum_eq_single → 𝕭,single_le_sum → 𝕮,card_le_card → 𝕱,lt_min'_iff → 𝕷,mem_insert → 𝕼,card_range → 𝕽,sum_apply → 𝖂,induction → 𝖃,min'_le → 𝖊,univ_nonempty → ļ,sum_subset → Ľ,sum_sub_distrib → ľ,sum_filter → Ŀ,sum_add_distrib → ŀ,subset_insert → Ł,set_biUnion_insert → ł,range_orderEmbOfFin → Ń,range_mono → ń,orderEmbOfFin_mem → Ņ,mem_singleton → ņ,mem_Icc → Ň,measurable_sum → ň,max'_mem → ŉ,le_max' → Ŋ,exists_subset_card_eq → ŋ,eq_of_subset_of_card_le → Ō,coe_subset → ō,card_pair → Ŏ,abs_sum_le_sum_abs → ŏ
open Function renaming uncurry → 𝒰,Injective → 𝒴,Periodic → 𝕰,onFun → 𝖁,invFunOn_mem → Ğ,invFunOn_eq → ğ,invFunOn → Ġ
open Int renaming lt_floor_add_one → 𝕻,floor_le → 𝖔
open MeasureTheory renaming ofReal_integral_eq_lintegral_ofReal → 𝖕,integral_neg_eq_self → 𝖖,integral_const_mul → 𝖗,integral_Ioc_eq_integral_Ioo → 𝖘
open Multiset renaming mem_toFinset → 𝓗,toFinset_card_le → 𝕓,mem_coe → 𝕶,nodup_iff_count_le_one → ě,coe_nodup → Ĝ,card_zero → ĝ
open Nat renaming cast_nonneg → 𝒷,mul_le_mul_left → 𝓔,cast_ne_zero → 𝓦,cast_pos → 𝓭,cast_zero → 𝔄,le_of_lt_succ → 𝔚,le_succ → 𝔬,floor → 𝕎,mul_one → 𝕔,mul_le_mul → 𝕠,add_le_add → 𝕡,cast_add → 𝖒,card_fin → 𝖓,zero_le → 𝖙,cast_le → 𝖚
open Polynomial renaming coeff_eq_zero_of_natDegree_lt → 𝒦,natDegree_C_mul_le → 𝒬,natDegree_add_eq_left_of_natDegree_lt → 𝒲,natDegree_C_mul_X_pow_le → 𝒶,pow_comp → 𝒻,as_sum_range_C_mul_X_pow → 𝒽,natDegree_comp_le → 𝒿,mem_roots → 𝓂,natDegree_add_le → 𝓃,X_comp → 𝓆,natDegree_sum_le_of_forall_le → 𝓉,coeff_map → 𝓋,coeff_C_mul_X_pow → 𝓍,mul_comp → 𝓛,eval_add → 𝓜,eval → 𝓣,natDegree_X_add_C → 𝓥,coeff_zero → 𝓧,natDegree_map_eq_of_injective → 𝓨,IsRoot → 𝓩,C_comp → 𝓪,natDegree_pow_le → 𝓫,natDegree_mul_le → 𝓬,finsetSum_coeff → 𝓱,natDegree_zero → 𝓴,leadingCoeff → 𝓷,coeff_C_mul → 𝓻,eval_eq_sum_range → 𝔀,eval_sub → 𝔁,eval_one → 𝔂,eval_map → 𝔃,natDegree_X_pow → 𝔈,natDegree_one → 𝔉,induction_on' → 𝔊,eval_monomial → 𝔍,natDegree_C → 𝔘,monic_X_pow → 𝔙,coeff_add → 𝔞,funext → 𝔩,eval_X → 𝔪,eval_C → 𝔫,C_pow → 𝔰,natDegree_C_mul_X → 𝔴,leadingCoeff_zero → 𝔵,leadingCoeff_comp → 𝔶,natDegree_sub_le → 𝔹,natDegree_comp → 𝕄,natDegree_neg → 𝕊,monic_X_add_C → 𝕌,derivative_X → 𝕒,card_roots' → 𝕙,eval_comp → 𝕛,coeff_sub → 𝕜,sum_comp → 𝕣,eval_pow → 𝕤,eval_mul → 𝕥,add_comp → 𝕦,roots_zero → 𝖜,natDegree_mul → 𝖝,natDegree_map_le → 𝖞,natDegree_eq_of_le_of_coeff_ne_zero → 𝖟,natDegree_add_eq_right_of_natDegree_lt → Ā,natDegree_X_sub_C → ā,natDegree_C_mul → Ă,leadingCoeff_mul → ă,leadingCoeff_map_of_injective → Ą,leadingCoeff_add_of_degree_lt → ą,leadingCoeff_C → Ć,le_rootMultiplicity_iff → ć,eval_finsetSum → Ĉ,derivative_sub → ĉ,derivative_pow → Ċ,derivative_mul → ċ,derivative_monomial → Č,derivative_map → č,derivative_comp → Ď,derivative_add → ď,derivative_C_mul → Đ,derivative_C → đ,derivative → Ē,degree_lt_degree → ē,count_roots → Ĕ,coeff_derivative → ĕ,coeff_X_pow → Ė,Monic → ė,C_neg → Ę,C_mul → ę,C_1 → Ě
open Real renaming sin → 𝒩,pi_pos → 𝓅,sin_pos_of_pos_of_lt_pi → 𝓑,norm_eq_abs → 𝓘,toNNReal → 𝔱,cos → 𝔾,dist_eq → 𝕀,volume_Icc → 𝕖,sin_int_mul_pi → 𝕺,coe_toNNReal → 𝖆,sin_sub → ő,sin_nonneg_of_nonneg_of_le_pi → Œ,sin_le_one → œ,sin_eq_zero_iff → Ŕ,sin_add_pi_div_two → ŕ,sin_add_pi → Ŗ,sin_add_int_mul_pi → ŗ,rpow_one → Ř,rpow_neg → ř,rpow_natCast → Ś,rpow_mul → ś,norm_of_nonneg → Ŝ,cos_int_mul_pi → ŝ,cos_add_pi_div_two → Ş,continuous_sin → ş
open Set renaming disjoint_left → 𝒱,mem_ofPred_eq → 𝒸,univ → 𝒾,indicator_of_mem → 𝓏,indicator_of_notMem → 𝓐,mem_uIcc → 𝓠,ncard_le_ncard → 𝓮,ncard_image_of_injective → 𝓲,range → 𝔐,mem_iInter → 𝔖,mem_empty_iff_false → 𝔢,ncard_empty → 𝔥,not_nonempty_iff_eq_empty → 𝕘,ncard_range_of_injective → 𝕚,uIcc_of_le → 𝕞,mem_iUnion → 𝕟,ncard_eq_toFinset_card → 𝕢,mem_image → 𝕬,subset_union_right → 𝕯,subset_union_left → 𝕵,finite_singleton → 𝕹,ncard_union_eq → 𝖅,mem_inter_iff → 𝖉,uIcc_of_ge → 𝖎,mem_univ → 𝖑
open Set.Finite renaming mem_toFinset → 𝔔,biUnion → 𝖛

-- Adapted from the merged proof proofs/Erdos114.erdos_114.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.H1.lean; see that file for its original credits.

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1 (eq:curvature-decomposition).

Split the curvature decomposition into two clean steps:

- H1 (Crofton length identity for lemniscates): for any monic polynomial G of degree n and
  sigma^n = 2 i tau, the scaled lemniscate length difference
  (2 tau)^(-1/n) (ell(X^n - 1) - ell(1 + 2 i tau G(X / sigma))) equals the Crofton integral
  D(N (X^n) (M(R)) - N G (M(R))), where M(w) = w / (1 - i tau w) maps R onto the punctured circle
  |1 + 2 i tau w| = 1 \ {i / tau}.
- H2 (algebraic partition R = I u J inside D): splitting R into Ib = [-3, 3] and Jr = R \ [-3, 3]
  (and M(R) into M(Ib) and M(Jr)), using N (X^n) R = n a.e. and integrability of the brackets,
  decomposes D(n - N F R) - D(N (X^n) (M(R)) - N (P 1) (M(R))) into the sum of the three brackets
  B1 + B2 + B3.

The main theorem applies H1 to G = P 1 and rewrites the left side into H2.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

open Polynomial MeasureTheory Set

/-- Crofton length identity: the scaled lemniscate length difference equals the Crofton bracket
on the punctured circle M(R). -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ (τ : ℝ) (G : ℂ[X]) (σ : ℂ),
    0 < τ → G.Monic → G.natDegree = n → σ ^ n = 2 * Complex.I * (τ : ℂ) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Rset : Set ℂ := {w | w.im = 0}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    (2 * τ) ^ (-(1 / (n : ℝ))) * ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
        (Erdos114.lemniscateLength
          (1 + C (2 * Complex.I * (τ : ℂ)) * G.comp (C σ⁻¹ * X))).toReal) =
      D (fun θ h => N (X ^ n) (Mb '' Rset) θ h - N G (Mb '' Rset) θ h)

/-- Algebraic partition R = Ib u Jr inside the Crofton functional D giving B1 + B2 + B3. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ 1 / (128 * (n : ℝ) ^ 2) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Rset : Set ℂ := {w | w.im = 0}
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    D (fun θ h => (n : ℝ) - N F Rset θ h) -
      D (fun θ h => N (X ^ n) (Mb '' Rset) θ h - N (P 1) (Mb '' Rset) θ h) =
      D (fun θ h => N (X ^ n) Ib θ h - N F Ib θ h - N (X ^ n) (Mb '' Ib) θ h +
        N (P 1) (Mb '' Ib) θ h) +
      D (fun θ h => N (P 1) Jr θ h - N F Jr θ h) +
      D (fun θ h => N (X ^ n) Jr θ h - N (P 1) Jr θ h - N (X ^ n) (Mb '' Jr) θ h +
        N (P 1) (Mb '' Jr) θ h)

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn τ F P σ hτ hτ0 hFm hFd hFc hFre hP0 hflow hσ
  have hP1 := hflow 1 ⟨zero_le_one, le_rfl⟩
  have e1 := h1 n hn τ (P 1) σ hτ hP1.1 hP1.2.1 hσ
  have e2 := h2 n hn τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  dsimp only at e1 e2 ⊢
  rw [e1]
  exact e2

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1


namespace OMACombCase1


/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1:
Crofton length identity for lemniscates on the punctured circle M(R).
-/

namespace OMA.Erdos114CroftonLemniscate

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

-- Section 1: 1D Hausdorff measure equals arc length for injective C1 curves in C

private lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

private lemma le_hausdorffMeasure_one_image_of_norm_ge {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    𝒥              c * volume s ≤ (μH[1] : Measure ℂ) (f '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · let g : ℂ → ℝ := Ġ                 f s
      have hleft : ∀ x ∈ s, g (f x) = x := by
        intro x hx
        have hx' : f x ∈ f '' s := ⟨x, hx, rfl⟩
        have hmem : g (f x) ∈ s := Ğ                     hx'
        have hfeq : f (g (f x)) = f x := ğ                    hx'
        have hle := hf (g (f x)) hmem x hx
        rw [hfeq, sub_self, norm_zero] at hle
        have h0 : ‖g (f x) - x‖ = 0 :=
          le_antisymm (by nlinarith [norm_nonneg (g (f x) - x)]) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hlip : LipschitzOnWith (𝔱             c⁻¹) g (f '' s) := by
        refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
        rcases hu with ⟨x, hx, rfl⟩
        rcases hv with ⟨y, hy, rfl⟩
        rw [hleft x hx, hleft y hy, dist_eq_norm, dist_eq_norm,
          𝖆                 c⁻¹ (inv_nonneg.mpr hc)]
        have h1 := hf x hx y hy
        rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
        exact h1
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [𝕿               , hausdorffMeasure_real] at h1
      have himg : g '' (f '' s) = s := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [hleft y hy]
        · intro hx
          exact ⟨f x, ⟨x, hx, rfl⟩, hleft x hx⟩
      rw [himg] at h1
      have hcoe : ((𝔱             c⁻¹ : ℝ≥0) : ℝ≥0∞) = (𝒥              c)⁻¹ :=
        Ĩ                         hc_pos
      rw [hcoe] at h1
      have hne0 : 𝒥              c ≠ 0 := by
        simp [ĩ                     , not_le.mpr hc_pos]
      have hnetop : 𝒥              c ≠ ⊤ := 𝕫                    
      calc 𝒥              c * volume s
          ≤ 𝒥              c * ((𝒥              c)⁻¹ * (μH[1] : Measure ℂ) (f '' s)) := by gcongr
        _ = (𝒥              c * (𝒥              c)⁻¹) * (μH[1] : Measure ℂ) (f '' s) := by
            rw [mul_assoc]
        _ = (μH[1] : Measure ℂ) (f '' s) := by
            rw [Ī                      hne0 hnetop, one_mul]

private def gridPt (a b : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (M : ℝ))

private lemma gridPt_zero (a b : ℝ) (M : ℕ) : gridPt a b M 0 = a := by
  simp [gridPt]

private lemma gridPt_end (a b : ℝ) {M : ℕ} (hM : 0 < M) : gridPt a b M M = b := by
  unfold gridPt
  have hM0 : (M : ℝ) ≠ 0 := 𝓦.mpr                (by omega)
  field_simp
  ring

private lemma gridPt_sub_succ (a b : ℝ) (M j : ℕ) :
    gridPt a b M (j + 1) - gridPt a b M j = (b - a) / (M : ℝ) := by
  unfold gridPt
  push_cast
  ring

private lemma gridPt_mono {a b : ℝ} (hab : a ≤ b) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridPt a b M i ≤ gridPt a b M j := by
  unfold gridPt
  have hstep : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (𝒷               M)
  have hijR : (i : ℝ) ≤ (j : ℝ) := 𝖚.mpr           hij
  nlinarith

private lemma gridPt_Icc_subset {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
  intro x hx
  have hlo : a ≤ gridPt a b M j :=
    (gridPt_zero a b M).symm.trans_le (gridPt_mono hab M (𝖙           j))
  have hhi : gridPt a b M (j + 1) ≤ b :=
    (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq (gridPt_end a b hM)
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private lemma Icc_eq_biUnion_grid {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Icc a b = ⋃ j ∈ 𝒢            M, Icc (gridPt a b M j) (gridPt a b M (j + 1)) := by
  ext x
  simp only [mem_Icc, mem_iUnion, 𝒪               ]
  constructor
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, hM, ?_, ?_⟩ <;> simp [gridPt, le_antisymm hxb hax]
    · have hstep_pos : 0 < (b - a) / (M : ℝ) :=
        div_pos (sub_pos.mpr hlt) (𝓭.mpr            hM)
      let k := min (M - 1) (𝕎         ((x - a) / ((b - a) / (M : ℝ))))
      refine ⟨k, by omega, ?_, ?_⟩
      · unfold gridPt
        have hk : (k : ℝ) ≤ (x - a) / ((b - a) / (M : ℝ)) := by
          have h1 : (k : ℝ) ≤ (𝕎         ((x - a) / ((b - a) / (M : ℝ))) : ℝ) :=
            𝖚.mpr           (min_le_right _ _)
          exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) (le_of_lt hstep_pos)))
        have hmul := (le_div_iff₀ hstep_pos).mp hk
        linarith
      · by_cases htop : M - 1 ≤ 𝕎         ((x - a) / ((b - a) / (M : ℝ)))
        · have hk : k = M - 1 := min_eq_left htop
          rw [hk, show M - 1 + 1 = M by omega, gridPt_end a b hM]
          exact hxb
        · have hk : k = 𝕎         ((x - a) / ((b - a) / (M : ℝ))) := min_eq_right (by omega)
          rw [hk]
          unfold gridPt
          have hltf : (x - a) / ((b - a) / (M : ℝ)) <
              (𝕎         ((x - a) / ((b - a) / (M : ℝ))) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hmul := (div_lt_iff₀ hstep_pos).mp hltf
          push_cast
          linarith
  · rintro ⟨j, hj, h1, h2⟩
    exact gridPt_Icc_subset hab hM hj ⟨h1, h2⟩

private lemma hausdorffMeasure_one_image_grid_sum {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) =
      ∑ j ∈ 𝒢            M, (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
  let E : Set ℂ := γ '' ((𝒢            (M + 1)).image (gridPt a b M) : Set ℝ)
  have hE_zero : (μH[1] : Measure ℂ) E = 0 :=
    hausdorffMeasure_one_finite_eq_zero ((𝓈                   _).image γ)
  have hpiece_eq : ∀ j ∈ 𝒢            M,
      (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) =
        (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    refine le_antisymm ?_ (measure_mono (image_mono Ioo_subset_Icc_self))
    have hsub : γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆
        γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨x, ⟨h1, h2⟩, rfl⟩
    have hpair_zero : (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} = 0 :=
      hausdorffMeasure_one_finite_eq_zero ((𝕹                    _).insert _)
    calc (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
            {γ (gridPt a b M j), γ (gridPt a b M (j + 1))}) := measure_mono hsub
      _ ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} :=
          measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
          rw [hpair_zero, add_zero]
  have hmeas : ∀ j ∈ 𝒢            M,
      MeasurableSet (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    have hj' : j < M := 𝒪.mp                hj
    have hle : gridPt a b M j ≤ gridPt a b M (j + 1) := gridPt_mono hab M (𝔬           j)
    have hkc : IsCompact (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono (gridPt_Icc_subset hab hM hj'))
    have hset : γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) =
        (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) \
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (left_mem_Icc.mpr hle)) h1
          linarith [hx.1]
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (right_mem_Icc.mpr hle)) h2
          linarith [hx.2]
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne hx.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne hx.2 fun h => hne (Or.inr (by rw [h]; rfl))
    rw [hset]
    exact hkc.measurableSet.diff ((𝕹                    _).insert _).measurableSet
  have hdisj : PairwiseDisjoint (𝒢            M : Set ℕ)
      (fun j => γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro i hi j hj hij
    dsimp only [𝖁             ]
    rw [𝒱                ]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hi' : i < M := 𝒪.mp                hi
    have hj' : j < M := 𝒪.mp                hj
    have hxe : x = y := hinj (gridPt_Icc_subset hab hM hi' (Ioo_subset_Icc_self hx))
      (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hy)) hxy.symm
    subst hxe
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := gridPt_mono hab M (show i + 1 ≤ j by omega)
      linarith [hx.2, hy.1]
    · have := gridPt_mono hab M (show j + 1 ≤ i by omega)
      linarith [hy.2, hx.1]
  have hunion : γ '' Icc a b ⊆
      (⋃ j ∈ 𝒢            M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Icc_eq_biUnion_grid hab hM] at hx
    rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
    rw [𝒪               ] at hj
    rcases eq_or_lt_of_le hxj.1 with rfl | h1
    · exact Or.inr ⟨gridPt a b M j, 𝓇.mpr              (𝓖.mpr                ⟨j, 𝒪.mpr                (by omega), rfl⟩), rfl⟩
    · rcases eq_or_lt_of_le hxj.2 with rfl | h2
      · exact Or.inr ⟨gridPt a b M (j + 1), 𝓇.mpr              (𝓖.mpr                ⟨j + 1, 𝒪.mpr                (by omega), rfl⟩), rfl⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, 𝒪.mpr                hj, ⟨x, ⟨h1, h2⟩, rfl⟩⟩)
  have hrev : (⋃ j ∈ 𝒢            M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ⊆ γ '' Icc a b :=
    iUnion₂_subset fun j hj => image_mono (Ioo_subset_Icc_self.trans (gridPt_Icc_subset hab hM (𝒪.mp                hj)))
  have heq_open : (μH[1] : Measure ℂ) (γ '' Icc a b) =
      (μH[1] : Measure ℂ) (⋃ j ∈ 𝒢            M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    refine le_antisymm ?_ (measure_mono hrev)
    calc (μH[1] : Measure ℂ) (γ '' Icc a b)
        ≤ (μH[1] : Measure ℂ) ((⋃ j ∈ 𝒢            M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E) :=
          measure_mono hunion
      _ ≤ (μH[1] : Measure ℂ) (⋃ j ∈ 𝒢            M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) E := measure_union_le _ _
      _ = _ := by rw [hE_zero, add_zero]
  rw [heq_open, measure_biUnion_finset hdisj hmeas]
  exact 𝓢                rfl fun j hj => (hpiece_eq j hj).symm

private lemma le_hausdorffMeasure_one_image_Icc {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    𝒥              (∫ t in a..b, ‖γ' t‖) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same, Ĥ                  ]
    exact bot_le
  have happrox : ∀ ε > 0,
      𝒥              ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact 𝓭.mp            (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (𝓭.mpr            hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (𝓭.mpr            hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ 𝒢            M,
        𝒥              (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) ≤
          (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
      intro j hj
      have hj' : j < M := 𝒪.mp                hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hmvt : ∀ x ∈ Icc t₀ t₁, ∀ y ∈ Icc t₀ t₁,
          ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ ≤ ε * ‖x - y‖ := by
        intro x hx y hy
        let g : ℝ → ℂ := fun t => γ t - (t : ℂ) * γ' t₀
        have hg_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt g (γ' t - γ' t₀) t := by
          intro t ht
          have h1 := hderiv t (hsub ht)
          have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * γ' t₀) (γ' t₀) t := by
            have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := 𝕸.hasDerivAt                
            simpa using hof.mul_const (γ' t₀)
          exact h1.sub h2
        have hg_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv g t‖ ≤ ε := by
          intro t ht
          rw [(hg_deriv t ht).deriv]
          have hdist : dist t t₀ < δ := by
            rw [𝕀           , abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, hlen]
          exact le_of_lt (by simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist)
        have hconv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hg_deriv t ht).differentiableAt) hg_bound hy hx
        have hgeq : g x - g y = (γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀ := by
          simp only [g, Į                 ]; ring
        rwa [hgeq] at hconv
      have hvol : volume (Icc t₀ t₁) = 𝒥              ((b - a) / (M : ℝ)) := by
        rw [𝕖              , hlen]
      have hlb := le_hausdorffMeasure_one_image_of_norm_ge (f := γ) (s := Icc t₀ t₁)
        (c := max 0 (‖γ' t₀‖ - ε)) (le_max_left _ _) (fun x hx y hy => ?_)
      · rw [hvol, ← 𝔭                  (le_max_left _ _)] at hlb
        exact hlb
      · rcases le_or_gt (‖γ' t₀‖ - ε) 0 with hneg | hpos
        · rw [max_eq_left hneg, zero_mul]; exact norm_nonneg _
        · rw [max_eq_right (le_of_lt hpos)]
          have hm := hmvt x hx y hy
          have htri : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ - ‖γ x - γ y‖ ≤
              ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ := by
            have h := norm_sub_norm_le (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)
            rwa [norm_sub_rev (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)] at h
          have hnorm_eq : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
            rw [norm_mul, 𝓯                ]
          nlinarith
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ 𝒢            M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (𝔬           j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ 𝒢            M,
        ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ ≤
          (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ)) := by
      intro j hj
      have hj' : j < M := 𝒪.mp                hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (𝔬           j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_le : ∀ t ∈ Icc t₀ t₁, ‖γ' t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [𝕀           , abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle hi1 intervalIntegrable_const hdiff_le
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ 𝒢            M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [𝕁               , 𝕽                , nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := 𝓦.mpr                (by omega)
      field_simp
    calc 𝒥              ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
        ≤ 𝒥              (∑ j ∈ 𝒢            M,
            max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          refine 𝔗                        ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ 𝒢            M,
              (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
              2 * ε * (b - a) =
              ∑ j ∈ 𝒢            M,
                ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                  2 * ε * ((b - a) / (M : ℝ))) := by
            rw [ľ                     , ← 𝕗             , hsum_step]
          rw [h1]
          refine 𝓎                 fun j hj => ?_
          have hr := hriem j hj
          have hm : ‖γ' (gridPt a b M j)‖ - ε ≤ max 0 (‖γ' (gridPt a b M j)‖ - ε) :=
            le_max_right _ _
          nlinarith
      _ = ∑ j ∈ 𝒢            M,
            𝒥              (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          rw [𝕆                           ]
          intro j _; exact mul_nonneg (le_max_left _ _) (le_of_lt hstep_pos)
      _ ≤ ∑ j ∈ 𝒢            M,
            (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
          𝓎                 fun j hj => hcell j hj
  by_cases htop : (μH[1] : Measure ℂ) (γ '' Icc a b) = ⊤
  · rw [htop]; exact le_top
  · rw [𝔷                               htop]
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hlb := happrox _ hε
    rw [𝔷                               htop] at hlb
    have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have hba : b - a ≠ 0 := by linarith
      field_simp [hba]
    linarith

-- Section 2: Model petal parameterization for z^n - 1

private lemma hausdorffMeasure_one_image_Icc_le {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ 𝒥              (∫ t in a..b, ‖γ' t‖) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, image_singleton, hausdorffMeasure_one_finite_eq_zero (finite_singleton _)]
    exact bot_le
  have happrox : ∀ ε > 0,
      (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ 𝒥              ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact 𝓭.mp            (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (𝓭.mpr            hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (𝓭.mpr            hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ 𝒢            M,
        (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ≤
          𝒥              ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
      intro j hj
      have hj' : j < M := 𝒪.mp                hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hderiv_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv γ t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        rw [(hderiv t (hsub ht)).deriv]
        have hdist : dist t t₀ < δ := by
          rw [𝕀           , abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have hlip : LipschitzOnWith (𝔱             (‖γ' t₀‖ + ε)) γ (Icc t₀ t₁) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [dist_eq_norm, dist_eq_norm,
          𝖆                 _ (by linarith [norm_nonneg (γ' t₀)])]
        exact (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hderiv t (hsub ht)).differentiableAt) hderiv_bound hy hx
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [𝕿               , hausdorffMeasure_real, 𝕖              , hlen] at h1
      have hcoe : ((𝔱             (‖γ' t₀‖ + ε) : ℝ≥0) : ℝ≥0∞) = 𝒥              (‖γ' t₀‖ + ε) := rfl
      rw [hcoe, ← 𝔭                  (by linarith [norm_nonneg (γ' t₀)])] at h1
      exact h1
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ 𝒢            M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (𝔬           j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ 𝒢            M,
        (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ)) ≤
          ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      intro j hj
      have hj' : j < M := 𝒪.mp                hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (𝔬           j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_ge : ∀ t ∈ Icc t₀ t₁, ‖γ' t₀‖ - ε ≤ ‖γ' t‖ := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [𝕀           , abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hi1 hdiff_ge
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ 𝒢            M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [𝕁               , 𝕽                , nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := 𝓦.mpr                (by omega)
      field_simp
    calc ∑ j ∈ 𝒢            M,
            (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ ∑ j ∈ 𝒢            M,
            𝒥              ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) :=
          𝓎                 fun j hj => hcell j hj
      _ = 𝒥              (∑ j ∈ 𝒢            M,
            (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
          rw [← 𝕆                           ]
          intro j _; exact mul_nonneg (by linarith [norm_nonneg (γ' (gridPt a b M j))]) (le_of_lt hstep_pos)
      _ ≤ 𝒥              ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
          refine 𝔗                        ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ 𝒢            M,
              (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
              2 * ε * (b - a) =
              ∑ j ∈ 𝒢            M,
                ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                  2 * ε * ((b - a) / (M : ℝ))) := by
            rw [ŀ                     , ← 𝕗             , hsum_step]
          rw [h1]
          refine 𝓎                 fun j hj => ?_
          have hr := hriem j hj
          nlinarith
  have hfin : (μH[1] : Measure ℂ) (γ '' Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top 𝕫                     (happrox 1 zero_lt_one)
  rw [← 𝕪                     hfin]
  refine 𝔗                        ?_
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
  have hub := happrox _ hε
  rw [← 𝕪                     hfin] at hub
  have hle := (ħ                            (by
    have hint_nn : 0 ≤ ∫ t in a..b, ‖γ' t‖ :=
      intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
    nlinarith)).mp hub
  have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
    have hba : b - a ≠ 0 := by linarith
    field_simp [hba]
  linarith

private lemma hausdorffMeasure_one_image_Icc_eq {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ∫⁻ t in Icc a b, 𝒥              ‖γ' t‖ := by
  have heq : (μH[1] : Measure ℂ) (γ '' Icc a b) = 𝒥              (∫ t in a..b, ‖γ' t‖) :=
    le_antisymm (hausdorffMeasure_one_image_Icc_le hab hinj hderiv hcont')
      (le_hausdorffMeasure_one_image_Icc hab hinj hderiv hcont')
  rw [heq, intervalIntegral.integral_of_le hab]
  have hint : IntegrableOn (fun t => ‖γ' t‖) (Ioc a b) volume :=
    (hcont'.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => norm_nonneg _)]
  exact setLIntegral_congr Ioc_ae_eq_Icc

private lemma hausdorffMeasure_one_image_Ioo_eq {a b : ℝ} (hab : a < b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Ioo a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Ioo a b)) :
    MeasurableSet (γ '' Ioo a b) ∧
    (μH[1] : Measure ℂ) (γ '' Ioo a b) = ∫⁻ t in Ioo a b, 𝒥              ‖γ' t‖ := by
  let c : ℕ → ℝ := fun k => a + (b - a) / ((k : ℝ) + 3)
  let d : ℕ → ℝ := fun k => b - (b - a) / ((k : ℝ) + 3)
  have hsub : ∀ k, Icc (c k) (d k) ⊆ Ioo a b := by
    intro k t ht
    have hpos : 0 < (b - a) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
    exact ⟨lt_of_lt_of_le (by linarith [ht.1]) ht.1, lt_of_le_of_lt ht.2 (by linarith [ht.2])⟩
  have hcd : ∀ k, c k ≤ d k := by
    intro k
    have h1 : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / 3 := by
      gcongr; linarith
    dsimp only [c, d]; linarith
  have hmono : Monotone (fun k => Icc (c k) (d k)) := by
    intro j k hjk t ht
    have hle : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / ((j : ℝ) + 3) := by
      gcongr
    exact ⟨by dsimp only [c] at *; linarith [ht.1], by dsimp only [d] at *; linarith [ht.2]⟩
  have hunion : (⋃ k : ℕ, Icc (c k) (d k)) = Ioo a b := by
    refine Subset.antisymm (iUnion_subset hsub) fun t ht => ?_
    rw [mem_iUnion]
    have hmin : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / min (t - a) (b - t))
    refine ⟨k, ?_, ?_⟩
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [c]
      linarith [min_le_left (t - a) (b - t)]
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [d]
      linarith [min_le_right (t - a) (b - t)]
  have himg_union : γ '' Ioo a b = ⋃ k : ℕ, γ '' Icc (c k) (d k) := by
    rw [← hunion, image_iUnion]
  have hmeas : MeasurableSet (γ '' Ioo a b) := by
    rw [himg_union]
    refine MeasurableSet.iUnion fun k => ?_
    have hcont_k : ContinuousOn γ (Icc (c k) (d k)) :=
      fun t ht => (hderiv t (hsub k ht)).continuousAt.continuousWithinAt
    exact (isCompact_Icc.image_of_continuousOn hcont_k).isClosed.measurableSet
  refine ⟨hmeas, ?_⟩
  have hmono_img : Monotone (fun k => γ '' Icc (c k) (d k)) :=
    fun j k hjk => image_mono (hmono hjk)
  rw [himg_union, hmono_img.measure_iUnion]
  have hstep : ∀ k, (μH[1] : Measure ℂ) (γ '' Icc (c k) (d k)) =
      ∫⁻ t in Icc (c k) (d k), 𝒥              ‖γ' t‖ := fun k =>
    hausdorffMeasure_one_image_Icc_eq (hcd k) (hinj.mono (hsub k))
      (fun t ht => hderiv t (hsub k ht)) (hcont'.mono (hsub k))
  simp_rw [hstep]
  have hlint_eq : ∀ k, ∫⁻ t in Icc (c k) (d k), 𝒥              ‖γ' t‖ =
      ∫⁻ t : ℝ, (Icc (c k) (d k)).indicator (fun s => 𝒥              ‖γ' s‖) t :=
    fun k => (lintegral_indicator measurableSet_Icc _).symm
  simp_rw [hlint_eq]
  rw [← lintegral_iSup']
  · rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht]
      have ht' := hunion ▸ ht
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp ht'
      refine le_antisymm ?_ (le_iSup_of_le k₀ (by rw [indicator_of_mem hk₀]))
      refine iSup_le fun k => ?_
      by_cases hk : t ∈ Icc (c k) (d k)
      · rw [indicator_of_mem hk]
      · rw [indicator_of_notMem hk]; exact bot_le
    · rw [indicator_of_notMem ht]
      refine le_antisymm (iSup_le fun k => ?_) bot_le
      have hnot : t ∉ Icc (c k) (d k) := fun hk => ht (hsub k hk)
      rw [indicator_of_notMem hnot]
  · intro k
    have hcont_k : ContinuousOn (fun s => 𝒥              ‖γ' s‖) (Icc (c k) (d k)) :=
      𝔎.comp_continuousOn                         (hcont'.norm.mono (hsub k))
    exact (aemeasurable_indicator_iff measurableSet_Icc).mpr (hcont_k.aemeasurable measurableSet_Icc)
  · exact ae_of_all _ fun t j k hjk =>
      indicator_le_indicator_of_subset (hmono hjk) (fun _ => bot_le) t

-- Section 2: 1D Crofton formula for C1 curves

private lemma integral_abs_sin_sub (α : ℝ) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, |𝒩        (α - θ)| = 2 := by
  rw [← 𝖘                                         , ← intervalIntegral.integral_of_le 𝓅.le          ]
  rw [intervalIntegral.integral_comp_sub_left (fun u => |𝒩        u|) α]
  simp only [sub_zero]
  have hper : 𝕰                 (fun u : ℝ => |𝒩        u|) Real.pi := by
    intro u
    simp [Ŗ              ]
  have hshift := hper.intervalIntegral_add_eq (α - Real.pi) 0
  have h1 : α - Real.pi + Real.pi = α := by ring
  have h2 : (0 : ℝ) + Real.pi = Real.pi := by ring
  rw [h1, h2] at hshift
  rw [hshift]
  have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi, |𝒩        u| = 𝒩        u := by
    intro u hu
    rw [𝕞              𝓅.le          ] at hu
    exact abs_of_nonneg (Œ                                  hu.1 hu.2)
  rw [intervalIntegral.integral_congr hcongr, integral_sin]
  simp
  norm_num

private lemma im_exp_neg_mul (θ : ℝ) (w : ℂ) :
    (𝒞           (-(θ : ℂ) * Complex.I) * w).im = ‖w‖ * 𝒩        (𝔑           w - θ) := by
  conv_lhs => rw [← 𝓿                              w]
  rw [show 𝒞           (-(θ : ℂ) * Complex.I) * (‖w‖ * 𝒞           (𝔑           w * Complex.I)) =
      (‖w‖ : ℂ) * 𝒞           ((𝔑           w - θ : ℝ) * Complex.I) by
    push_cast
    rw [sub_mul, Ķ              , neg_mul, ķ              ]
    ring]
  rw [Ĳ                    , 𝕍                          ]

private lemma lintegral_abs_im_exp_neg_mul (w : ℂ) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      𝒥              |(𝒞           (-(θ : ℂ) * Complex.I) * w).im| =
      𝒥              (2 * ‖w‖) := by
  have hpt : ∀ θ : ℝ, |(𝒞           (-(θ : ℂ) * Complex.I) * w).im| =
      ‖w‖ * |𝒩        (𝔑           w - θ)| := by
    intro θ
    rw [im_exp_neg_mul, abs_mul, abs_of_nonneg (norm_nonneg w)]
  simp_rw [hpt]
  have hcont : Continuous (fun θ : ℝ => ‖w‖ * |𝒩        (𝔑           w - θ)|) :=
    continuous_const.mul (ş.comp                   (continuous_const.sub continuous_id)).abs
  have hint : IntegrableOn (fun θ : ℝ => ‖w‖ * |𝒩        (𝔑           w - θ)|) (Set.Ioo 0 Real.pi) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← 𝖕                                                 hint
    (ae_of_all _ fun θ => by positivity)]
  rw [𝖗                               , integral_abs_sin_sub, mul_comm]

private lemma det_smulRight_real (a : ℝ) :
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a).det = a := by
  rw [ContinuousLinearMap.det]
  have hlm : ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a) : ℝ →ₗ[ℝ] ℝ) =
      a • LinearMap.id := by
    ext
    simp [mul_comm]
  rw [hlm, LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]

private lemma area_formula_real {f f' : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hst : ∀ x ∈ s, f' x ≠ 0 → HasStrictDerivAt f (f' x) x) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ᵐ y, g y = ((f ⁻¹' {y} ∩ s).encard : ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in s, 𝒥              |f' x| := by
  let L : ℝ → (ℝ →L[ℝ] ℝ) := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' x)
  have hLdet : ∀ x, (L x).det = f' x := fun x => det_smulRight_real (f' x)
  have hfd : ∀ x ∈ s, HasFDerivWithinAt f (L x) s x := fun x hx => (hd x hx).hasFDerivWithinAt
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis ℝ
  have hbne : b.Nonempty := by
    by_contra h
    rw [𝕘                            ] at h
    have := hb.sUnion_eq
    rw [h, sUnion_empty] at this
    exact empty_ne_univ this
  obtain ⟨e, rfl⟩ := hbc.exists_eq_range hbne
  classical
  let W : ℕ → Set ℝ := fun n => if InjOn f (s ∩ e n) then e n else ∅
  let D := disjointed W
  have hWm : ∀ n, MeasurableSet (W n) := by
    intro n
    simp only [W]
    split_ifs
    · exact (hb.isOpen (mem_range_self n)).measurableSet
    · exact MeasurableSet.empty
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hWm
  have hDd : Pairwise (𝖁              Disjoint D) := disjoint_disjointed W
  have inj : ∀ n, InjOn f (s ∩ D n) := by
    intro n
    have hsub : D n ⊆ W n := disjointed_subset W n
    simp only [W] at hsub
    split_ifs at hsub with h
    · exact h.mono (inter_subset_inter_right _ hsub)
    · rw [subset_empty_iff] at hsub
      rw [hsub, inter_empty]
      exact injOn_empty f
  have cover : ∀ x ∈ s, f' x ≠ 0 → x ∈ ⋃ n, D n := by
    intro x hx hne
    rw [iUnion_disjointed]
    have hdet : (L x).det ≠ 0 := by rw [hLdet]; exact hne
    let Llin := LinearMap.equivOfDetNeZero (L x : ℝ →ₗ[ℝ] ℝ) hdet
    let Lc : ℝ ≃L[ℝ] ℝ := Llin.toContinuousLinearEquiv
    have hL : (Lc : ℝ →L[ℝ] ℝ) = L x := by
      ext
      rfl
    have hst' : HasStrictFDerivAt f (Lc : ℝ →L[ℝ] ℝ) x := hL ▸ (hst x hx hne).hasStrictFDerivAt
    obtain ⟨v, ⟨n, rfl⟩, hxv, hvs⟩ := hb.exists_subset_of_mem_open
      hst'.mem_toOpenPartialHomeomorph_source
      (hst'.toOpenPartialHomeomorph f).open_source
    have hinj : InjOn f (s ∩ e n) := by
      have := (hst'.toOpenPartialHomeomorph f).injOn
      rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at this
      exact this.mono (inter_subset_right.trans hvs)
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [W, if_pos hinj]
    exact hxv
  let s0 := s \ ⋃ n, D n
  have hs0 : ∀ x ∈ s0, (L x).det = 0 := by
    intro x hx
    rw [hLdet]
    by_contra h
    exact hx.2 (cover x hx.1 h)
  have hnull : volume (f '' s0) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hfd x hx.1).mono sdiff_subset) hs0
  have himm : ∀ n, MeasurableSet (f '' (s ∩ D n)) := fun n =>
    measurable_image_of_fderivWithin (hs.inter (hDm n))
      (fun x hx => (hfd x hx.1).mono inter_subset_left) (inj n)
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
    have h0 : ∫⁻ x in s \ ⋃ n, D n, 𝒥              |f' x| = 0 := by
      rw [setLIntegral_congr_fun (hs.diff (MeasurableSet.iUnion hDm))
        (g := fun _ => 0) (fun x hx => by have := hs0 x hx; rw [hLdet] at this; simp [this])]
      simp
    rw [h0, add_zero, inter_iUnion, lintegral_iUnion (fun n => hs.inter (hDm n))]
    · refine tsum_congr fun n => ?_
      have hdet_eq : ∫⁻ x in s ∩ D n, 𝒥              |f' x| =
          ∫⁻ x in s ∩ D n, 𝒥              |(L x).det| :=
        setLIntegral_congr_fun (hs.inter (hDm n)) (fun x _ => by rw [hLdet])
      rw [hdet_eq, lintegral_abs_det_fderiv_eq_addHaar_image volume (hs.inter (hDm n))
        (fun x hx => (hfd x hx.1).mono inter_subset_left) (inj n)]
    · intro i j hij
      exact (hDd hij).mono inter_subset_right inter_subset_right

private lemma lintegral_encard_curve_proj {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ r ∈ s, HasStrictDerivAt γ (γ' r) r) (θ : ℝ) :
    AEMeasurable (fun h : ℝ =>
      (({r ∈ s | (𝒞           (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞)) volume ∧
    ∫⁻ h : ℝ, (({r ∈ s | (𝒞           (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) =
      ∫⁻ r in s, 𝒥              |(𝒞           (-(θ : ℂ) * Complex.I) * γ' r).im| := by
  let f : ℝ → ℝ := fun r => (𝒞           (-(θ : ℂ) * Complex.I) * γ r).im
  let f' : ℝ → ℝ := fun r => (𝒞           (-(θ : ℂ) * Complex.I) * γ' r).im
  have hst : ∀ r ∈ s, HasStrictDerivAt f (f' r) r := by
    intro r hr
    have h1 : HasStrictDerivAt (fun t : ℝ => 𝒞           (-(θ : ℂ) * Complex.I) * γ t)
        (𝒞           (-(θ : ℂ) * Complex.I) * γ' r) r :=
      (hγ r hr).const_mul (𝒞           (-(θ : ℂ) * Complex.I))
    exact ĳ.hasStrictFDerivAt.comp_hasStrictDerivAt             r h1
  obtain ⟨g, hgm, hgae, hge⟩ := area_formula_real hs
    (fun r hr => (hst r hr).hasDerivAt.hasDerivWithinAt)
    (fun r hr _ => hst r hr)
  have hgae' : g =ᵐ[volume] fun h : ℝ =>
      (({r ∈ s | (𝒞           (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) := by
    filter_upwards [hgae] with h hh
    rw [hh]
    congr 2
    ext r
    simp [f, and_comm]
  refine ⟨hgm.aemeasurable.congr hgae', ?_⟩
  rw [← hge]
  exact lintegral_congr_ae hgae'.symm

private lemma crofton_1d_curve {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ r ∈ s, HasStrictDerivAt γ (γ' r) r) (hγ'_cont : ContinuousOn γ' s) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ, (({r ∈ s | (𝒞           (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) =
      2 * ∫⁻ r in s, 𝒥              ‖γ' r‖ := by
  simp_rw [fun θ => (lintegral_encard_curve_proj hs hγ θ).2]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ =>
      𝒥              |(𝒞           (-(p.1 : ℂ) * Complex.I) * γ' p.2).im|)
      ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s)) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        𝒥              |(𝒞           (-(p.1 : ℂ) * Complex.I) * γ' p.2).im|)
        ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      refine 𝔎.comp_continuousOn                         ?_
      refine continuous_abs.comp_continuousOn ?_
      refine 𝓙.comp_continuousOn                     ?_
      refine ContinuousOn.mul ?_ (hγ'_cont.comp continuousOn_snd fun p hp => hp.2)
      exact (𝔜.comp                     
        ((𝔏.comp                         continuous_fst).neg.mul continuous_const)).continuousOn
    have hprod_meas : MeasurableSet ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) :=
      measurableSet_Ioo.prod hs
    have hrest : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s) =
        volume.restrict ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hrest]
    exact hcont.aemeasurable hprod_meas
  rw [lintegral_lintegral_swap hmeas]
  simp_rw [lintegral_abs_im_exp_neg_mul]
  have h2 : ∀ r : ℝ, 𝒥              (2 * ‖γ' r‖) = 2 * 𝒥              ‖γ' r‖ := fun r => by
    rw [𝔭                  (by norm_num : (0 : ℝ) ≤ 2), ĥ                   ]
  simp_rw [h2]
  rw [lintegral_const_mul' 2 _ (by simp)]

-- Section 3a: Complex derivative helpers

private noncomputable def complexMulEquiv (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc)).restrictScalars ℝ

private lemma hasStrictFDerivAt_of_complex_hasStrictDerivAt {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasStrictDerivAt f f' z) (hne : f' ≠ 0) :
    HasStrictFDerivAt f (complexMulEquiv f' hne : ℂ →L[ℝ] ℂ) z := by
  have h1 : HasStrictFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ) z :=
    hf.hasStrictFDerivAt.restrictScalars ℝ
  convert h1 using 1
  ext v
  simp [complexMulEquiv, mul_comm]

private lemma poly_derivative_ne_zero {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) : Q.derivative ≠ 0 := by
  intro h0
  have hsub : n - 1 + 1 = n := by omega
  have hc : (derivative Q).coeff (n - 1) = (n : ℂ) := by
    have h1 : (derivative Q).coeff (n - 1) = Q.coeff n * (n : ℂ) := by
      rw [ĕ                          , hsub]
      have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hsub
      rw [hcast]
    rw [h1, ← hQd, hQm.coeff_natDegree, one_mul]
  rw [h0, 𝓧                    ] at hc
  exact 𝓦.mpr                (by omega) hc.symm

private lemma poly_norm_bound_of_eval_le {Q : ℂ[X]} (hQm : Q.Monic) (hQd : 1 ≤ Q.natDegree)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖Q.eval z‖ ≤ M → ‖z‖ ≤ R := by
  set n := Q.natDegree
  set K := ∑ k ∈ 𝒢            n, ‖Q.coeff k‖
  have hK : 0 ≤ K := 𝓼                 fun _ _ => norm_nonneg _
  refine ⟨max 1 (M + K + 1), by positivity, fun z hz => ?_⟩
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := le_of_lt ((le_max_left _ _).trans_lt hgt)
  have hzMK : M + K + 1 < ‖z‖ := (le_max_right _ _).trans_lt hgt
  have hsum : Q.eval z = z ^ n + ∑ k ∈ 𝒢            n, Q.coeff k * z ^ k := by
    have h := congr_arg (𝓣               z) hQm.as_sum
    simpa [n, Ĉ                        ] using h
  have hle : ‖z ^ n‖ ≤ ‖Q.eval z‖ + ∑ k ∈ 𝒢            n, ‖Q.coeff k * z ^ k‖ := by
    calc ‖z ^ n‖
        = ‖Q.eval z - ∑ k ∈ 𝒢            n, Q.coeff k * z ^ k‖ := by rw [hsum, add_sub_cancel_right]
      _ ≤ ‖Q.eval z‖ + ‖∑ k ∈ 𝒢            n, Q.coeff k * z ^ k‖ := norm_sub_le _ _
      _ ≤ ‖Q.eval z‖ + ∑ k ∈ 𝒢            n, ‖Q.coeff k * z ^ k‖ := by
          gcongr; exact norm_sum_le _ _
  have hterm : ∑ k ∈ 𝒢            n, ‖Q.coeff k * z ^ k‖ ≤ K * ‖z‖ ^ (n - 1) := by
    rw [𝔦             ]
    refine 𝓎                 fun k hk => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (Nat.le_sub_one_of_lt (𝒪.mp                hk)))
      (norm_nonneg _)
  have hpow1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  rw [norm_pow, hpow] at hle
  nlinarith

private lemma poly_roots_sub_C_nodup {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    (Q - C w).roots.Nodup ∧ (Q - C w).roots.card = n := by
  have hdeg : (Q - C w).natDegree = n := by
    rw [sub_eq_add_neg, ← Ę               ]
    rw [𝒲                                               ]
    · exact hQd
    · rw [𝔘                     ]; omega
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, 𝓴                        ] at hdeg
    omega
  have hcard : (Q - C w).roots.card = n := by
    rw [← hdeg]
    exact (IsAlgClosed.splits (Q - C w)).natDegree_eq_card_roots.symm
  refine ⟨?_, hcard⟩
  rw [ě                              ]
  intro z
  rw [Ĕ                     ]
  by_contra hgt
  push Not at hgt
  have hmul : 2 ≤ (Q - C w).rootMultiplicity z := hgt
  have hdvd : (X - C z) ^ 2 ∣ Q - C w :=
    (ć                                  hne).1 hmul
  obtain ⟨q, hq⟩ := hdvd
  have hqz : Q.eval z = w := by
    have h0 := congr_arg (𝓣               z) hq
    simp at h0
    exact sub_eq_zero.mp h0
  have hd := congr_arg Ē                     hq
  simp only [ĉ                        , đ                      , sub_zero,
    ċ                        , Ċ                        , 𝕒                      ,
    mul_one] at hd
  have hdz := congr_arg (𝓣               z) hd
  simp at hdz
  exact hreg z hqz hdz

private lemma poly_regular_roots_equiv {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    ∃ z : Fin n → ℂ, 𝒴                  z ∧
      (∀ j, Q.eval (z j) = w) ∧
      (∀ u : ℂ, Q.eval u = w → ∃ j, z j = u) ∧
      ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
        ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
  obtain ⟨hnodup, hcard⟩ := poly_roots_sub_C_nodup hn hQd hreg
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, 𝖜                    , ĝ                 ] at hcard
    omega
  obtain ⟨l, hl⟩ := Quotient.exists_rep (Q - C w).roots
  have hl' : (l : Multiset ℂ) = (Q - C w).roots := hl
  have hlen : l.length = n := by
    have : (l : Multiset ℂ).card = n := by rw [hl', hcard]
    simpa using this
  have hlnodup : l.Nodup := by
    rw [← Ĝ                 , hl']
    exact hnodup
  let z : Fin n → ℂ := fun j => l[j.1]'(by omega)
  have hofFn : (List.ofFn z : Multiset ℂ) = (Q - C w).roots := by
    rw [← hl']
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [z]
  have hinj : 𝒴                  z := by
    intro i j hij
    have h1 : (⟨i.1, by omega⟩ : Fin l.length) = ⟨j.1, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hlnodup hij
    exact Fin.ext (by simpa using congr_arg Fin.val h1)
  have heval : ∀ j, Q.eval (z j) = w := by
    intro j
    have hmem : z j ∈ (Q - C w).roots := by
      rw [← hofFn]
      exact 𝕶.mpr                (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [𝓂                    hne, 𝓩.def                , 𝔁                  ,
      𝔫                , sub_eq_zero] at hmem
    exact hmem
  have hsurj : ∀ u : ℂ, Q.eval u = w → ∃ j, z j = u := by
    intro u hu
    have hmem : u ∈ (Q - C w).roots := by
      rw [𝓂                    hne, 𝓩.def                , 𝔁                  ,
        𝔫                , hu, sub_self]
    rw [← hofFn] at hmem
    exact List.mem_ofFn.mp (𝕶.mp                hmem)
  have hsum : ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
      ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
    rw [← hofFn]
    simp [List.map_ofFn, List.sum_ofFn]
  exact ⟨z, hinj, heval, hsurj, hsum⟩

private lemma poly_hasStrictDerivAt (Q : ℂ[X]) (z : ℂ) :
    HasStrictDerivAt (fun w : ℂ => Q.eval w) (Q.derivative.eval z) z := by
  induction Q using 𝔊                        with
  | add p q hp hq =>
    have h := hp.add hq
    have hfun : (fun w : ℂ => (p + q).eval w) = (fun w : ℂ => p.eval w + q.eval w) := by
      ext w; exact 𝓜                  
    rw [hfun, ď                        , 𝓜                  ]
    exact h
  | monomial k a =>
    have hpow : HasStrictDerivAt (fun w : ℂ => w ^ k) ((k : ℂ) * z ^ (k - 1)) z :=
      hasStrictDerivAt_pow k z
    have hmul := hpow.const_mul a
    have hfun : (fun w : ℂ => (monomial k a).eval w) = (fun w : ℂ => a * w ^ k) := by
      ext w; exact 𝔍                       
    have hder : (derivative (monomial k a)).eval z = a * ((k : ℂ) * z ^ (k - 1)) := by
      rw [Č                             , 𝔍                       ]
      ring
    rw [hfun, hder]
    exact hmul


-- Section 3: Polynomial root branches on regular arcs of the unit circle

private def unitCirc (t : ℝ) : ℂ :=
  𝒞           ((t : ℂ) * Complex.I)

private def unitCirc' (t : ℝ) : ℂ :=
  Complex.I * 𝒞           ((t : ℂ) * Complex.I)

private lemma unitCirc_norm (t : ℝ) : ‖unitCirc t‖ = 1 :=
  𝒯                             t

private lemma unitCirc_continuous : Continuous unitCirc :=
  𝔜.comp                      (𝔏.mul                         continuous_const)

private lemma unitCirc'_continuous : Continuous unitCirc' :=
  continuous_const.mul unitCirc_continuous

private lemma unitCirc_hasStrictDerivAt (t : ℝ) :
    HasStrictDerivAt unitCirc (unitCirc' t) t := by
  have h1 : HasStrictDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using (𝕸.hasStrictDerivAt                 (x := t)).mul_const Complex.I
  have h2 := (Ĵ                            ((t : ℂ) * Complex.I)).comp t h1
  rw [mul_comm (𝒞           _) Complex.I] at h2
  exact h2

private lemma unitCirc_norm_sub_le (s t : ℝ) : ‖unitCirc s - unitCirc t‖ ≤ |s - t| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := 1)
    (fun x _ => (unitCirc_hasStrictDerivAt x).hasDerivAt.differentiableAt)
    (fun x _ => by
      rw [(unitCirc_hasStrictDerivAt x).hasDerivAt.deriv]
      simp [unitCirc', 𝒯                            ])
    (mem_univ t) (mem_univ s)
  simpa [𝓘               ] using h

private lemma unitCirc_injOn_Ioo : InjOn unitCirc (Ioo (0 : ℝ) (2 * Real.pi)) := by
  intro s hs t ht heq
  rw [unitCirc, unitCirc, ĸ                                ] at heq
  obtain ⟨k, hk⟩ := heq
  have hk' : ((s : ℂ) - (t : ℂ) - (k : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by
    linear_combination hk
  have hzero : (s : ℂ) - (t : ℂ) - (k : ℂ) * (2 * Real.pi) = 0 :=
    (mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero
  have hreal : s - t - (k : ℝ) * (2 * Real.pi) = 0 := by
    have := congr_arg 𝔛          hzero
    simpa using this
  have hlt1 : -(2 * Real.pi) < s - t := by linarith [hs.1, ht.2]
  have hlt2 : s - t < 2 * Real.pi := by linarith [hs.2, ht.1]
  have hk_lt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [𝓅          ]
  have hk_lt2 : (k : ℝ) < (1 : ℝ) := by nlinarith [𝓅          ]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_lt1
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt2
    omega
  subst hk0
  simp at hreal
  linarith

private lemma exists_unitCirc_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), unitCirc t = w := by
  have hexp : 𝒞           ((w.arg : ℂ) * Complex.I) = w := by
    have h := 𝓿                              w
    rw [hw, 𝕴                 , one_mul] at h
    exact h
  by_cases harg : 0 ≤ w.arg
  · refine ⟨w.arg, ⟨harg, lt_of_le_of_lt (ĺ                 w) (by linarith [𝓅          ])⟩, hexp⟩
  · push Not at harg
    refine ⟨w.arg + 2 * Real.pi, ⟨by linarith [ı                     w], by linarith⟩, ?_⟩
    rw [unitCirc, 𝓹                 , add_mul, 𝓁              ]
    have h2pi : 𝒞           (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact ĵ                       
    rw [h2pi, mul_one]
    exact hexp

private lemma local_branches_at_reg_circ {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b r₀ : ℝ} (hr₀ : r₀ ∈ Ioo a b)
    (hreg : ∀ z : ℂ, Q.eval z = unitCirc r₀ → Q.derivative.eval z ≠ 0) :
    ∃ (δ : ℝ) (ψ : Fin n → ℝ → ℂ), 0 < δ ∧ Ioo (r₀ - δ) (r₀ + δ) ⊆ Ioo a b ∧
      (∀ j, ContinuousOn (ψ j) (Ioo (r₀ - δ) (r₀ + δ))) ∧
      (∀ j, ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Q.eval (ψ j r) = unitCirc r) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), 𝒴                  (fun j => ψ j r)) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, ψ j r = z) := by
  obtain ⟨z, hinj, heval, hsurj, -⟩ := poly_regular_roots_equiv hn hQd hreg
  let hf : ∀ j : Fin n, HasStrictFDerivAt (fun w => Q.eval w)
      (complexMulEquiv (Q.derivative.eval (z j)) (hreg (z j) (heval j)) : ℂ →L[ℝ] ℂ) (z j) :=
    fun j => hasStrictFDerivAt_of_complex_hasStrictDerivAt
      (poly_hasStrictDerivAt Q (z j)) (hreg (z j) (heval j))
  let e : Fin n → OpenPartialHomeomorph ℂ ℂ := fun j =>
    (hf j).toOpenPartialHomeomorph (fun w => Q.eval w)
  have he_src : ∀ j, z j ∈ (e j).source := fun j =>
    (hf j).mem_toOpenPartialHomeomorph_source
  have he_coe : ∀ j w, e j w = Q.eval w := fun j w =>
    congr_fun (hf j).toOpenPartialHomeomorph_coe w
  have he_symm_apply : ∀ j w, w ∈ (e j).target → Q.eval ((e j).symm w) = w := fun j w hw => by
    rw [← he_coe j ((e j).symm w)]
    exact (e j).right_inv hw
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      (∀ j, Metric.ball (z j) ε ⊆ (e j).source) ∧
      (∀ i j, i ≠ j → Disjoint (Metric.ball (z i) ε) (Metric.ball (z j) ε)) := by
    have hε1 : ∀ j, ∃ ε > 0, Metric.ball (z j) ε ⊆ (e j).source := fun j =>
      Metric.isOpen_iff.mp (e j).open_source (z j) (he_src j)
    choose ε1 hε1_pos hε1_sub using hε1
    have hpair : ∀ i j : Fin n, ∃ d > 0, i ≠ j → d ≤ dist (z i) (z j) / 2 := by
      intro i j
      by_cases h : i = j
      · exact ⟨1, zero_lt_one, fun hne => absurd h hne⟩
      · refine ⟨dist (z i) (z j) / 2, by positivity [dist_pos.mpr (hinj.ne h)], fun _ => le_rfl⟩
    choose d hd_pos hd_le using hpair
    have hne_fin : (𝒵           : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact ļ                   
    let ε_src := (𝒵.image           ε1).min' (hne_fin.image _)
    let ε_sep := ((𝒵           ×ˢ 𝒵          ).image (fun p : Fin n × Fin n => d p.1 p.2)).min'
      ((hne_fin.product hne_fin).image _)
    have hε_src_pos : 0 < ε_src := by
      rw [𝕷                 ]
      rintro y hy
      obtain ⟨j, -, rfl⟩ := 𝓖.mp                hy
      exact hε1_pos j
    have hε_sep_pos : 0 < ε_sep := by
      rw [𝕷                 ]
      rintro y hy
      obtain ⟨p, -, rfl⟩ := 𝓖.mp                hy
      exact hd_pos p.1 p.2
    refine ⟨min ε_src ε_sep, lt_min hε_src_pos hε_sep_pos, ?_, ?_⟩
    · intro j
      refine (Metric.ball_subset_ball ?_).trans (hε1_sub j)
      exact (min_le_left _ _).trans (𝖊              _ _ (𝕧                       _ (𝒹               j)))
    · intro i j hij
      rw [𝒱                ]
      intro w hwi hwj
      have h1 : min ε_src ε_sep ≤ dist (z i) (z j) / 2 :=
        ((min_le_right _ _).trans (𝖊              _ _
          (𝕧                       (fun p : Fin n × Fin n => d p.1 p.2)
            (𝒹               (i, j))))).trans (hd_le i j hij)
      have htri := dist_triangle (z i) w (z j)
      rw [dist_comm w (z j)] at htri
      simp only [Metric.mem_ball, dist_comm w] at hwi hwj
      linarith
  obtain ⟨ε, hε_pos, hε_sub, hε_disj⟩ := hε_exists
  let Uj : Fin n → Set ℂ := fun j => (e j).target ∩ (e j).symm ⁻¹' Metric.ball (z j) ε
  have hUj_open : ∀ j, IsOpen (Uj j) := fun j =>
    (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target Metric.isOpen_ball
  have hUj_mem : ∀ j, unitCirc r₀ ∈ Uj j := fun j => by
    have ht : unitCirc r₀ ∈ (e j).target := by
      rw [← heval j, ← he_coe j]
      exact (e j).map_source (he_src j)
    refine ⟨ht, ?_⟩
    show (e j).symm (unitCirc r₀) ∈ Metric.ball (z j) ε
    rw [← heval j, ← he_coe j, (e j).left_inv (he_src j)]
    exact Metric.mem_ball_self hε_pos
  have hU_open : IsOpen (⋂ j : Fin n, Uj j) := isOpen_iInter_of_finite hUj_open
  have hU_mem : unitCirc r₀ ∈ ⋂ j : Fin n, Uj j := 𝔖.mpr              hUj_mem
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU_open (unitCirc r₀) hU_mem
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le hQm (by omega) 1 (by norm_num)
  let K : Set ℂ := Metric.closedBall 0 R \ ⋃ j : Fin n, Metric.ball (z j) ε
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).diff (isOpen_iUnion fun j => Metric.isOpen_ball)
  have hδ₂_exists : ∃ δ₂ > 0, ∀ w ∈ K, δ₂ ≤ ‖Q.eval w - unitCirc r₀‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨w₀, hw₀K, hw₀min⟩ := hK_comp.exists_isMinOn hKne
        ((Q.continuous.sub continuous_const).norm.continuousOn)
      have hw₀_pos : 0 < ‖Q.eval w₀ - unitCirc r₀‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        obtain ⟨j, hj⟩ := hsurj w₀ heq
        exact hw₀K.2 (𝕟.mpr              ⟨j, by rw [← hj]; exact Metric.mem_ball_self hε_pos⟩)
      exact ⟨‖Q.eval w₀ - unitCirc r₀‖, hw₀_pos, fun w hw => hw₀min hw⟩
    · rw [𝕘                            ] at hKne
      exact ⟨1, zero_lt_one, fun w hw => by rw [hKne] at hw; exact hw.elim⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hδ₂_exists
  let δ := min (min (min (r₀ - a) (b - r₀)) δ₁) δ₂
  have hδ_pos : 0 < δ := by
    have ha : 0 < r₀ - a := sub_pos.mpr hr₀.1
    have hb : 0 < b - r₀ := sub_pos.mpr hr₀.2
    positivity
  let ψ : Fin n → ℝ → ℂ := fun j r => (e j).symm (unitCirc r)
  have hmemU : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), unitCirc r ∈ ⋂ j : Fin n, Uj j := by
    intro r hr
    apply hδ₁_sub
    rw [Metric.mem_ball, 𝕃              ]
    have h0 := unitCirc_norm_sub_le r r₀
    have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h2 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine ⟨δ, ψ, hδ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have h1 : δ ≤ r₀ - a := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 : δ ≤ b - r₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · intro j
    have hmap : MapsTo unitCirc (Ioo (r₀ - δ) (r₀ + δ)) (e j).target :=
      fun r hr => (𝔖.mp              (hmemU r hr) j).1
    exact (e j).continuousOn_symm.comp unitCirc_continuous.continuousOn hmap
  · intro j r hr
    exact he_symm_apply j (unitCirc r) (𝔖.mp              (hmemU r hr) j).1
  · intro r hr i j hij
    by_contra hne
    have hi : ψ i r ∈ Metric.ball (z i) ε := (𝔖.mp              (hmemU r hr) i).2
    have hj : ψ j r ∈ Metric.ball (z j) ε := (𝔖.mp              (hmemU r hr) j).2
    dsimp only at hij
    rw [hij] at hi
    exact 𝒱.mp                 (hε_disj i j hne) hi hj
  · intro r hr w hw
    have hdist : ‖Q.eval w - unitCirc r₀‖ < δ₂ := by
      rw [hw]
      have h0 := unitCirc_norm_sub_le r r₀
      have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h2 : δ ≤ δ₂ := min_le_right _ _
      linarith
    have hwR : w ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR_bound w (by rw [hw, unitCirc_norm])
    have hw_union : w ∈ ⋃ j : Fin n, Metric.ball (z j) ε := by
      by_contra hnot
      have := hδ₂_le w ⟨hwR, hnot⟩
      linarith
    obtain ⟨j, hj⟩ := 𝕟.mp              hw_union
    refine ⟨j, ?_⟩
    have hw_src : w ∈ (e j).source := hε_sub j hj
    dsimp [ψ]
    rw [← hw, ← he_coe j w, (e j).left_inv hw_src]

private lemma clopen_subset_eq_univ_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {A : Set S} (hA : IsClopen A) (hne : A.Nonempty) :
    A = 𝒾        := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  exact hA.eq_univ hne

private lemma unique_lift_on_uIcc_circ {Q : ℂ[X]} {a b r₀ c : ℝ}
    (hr₀ : r₀ ∈ Ioo a b) (hc : c ∈ Ioo a b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → Q.derivative.eval z ≠ 0)
    {u v : ℝ → ℂ} (hu : ContinuousOn u (uIcc r₀ c)) (hv : ContinuousOn v (uIcc r₀ c))
    (hQu : ∀ r ∈ uIcc r₀ c, Q.eval (u r) = unitCirc r)
    (hQv : ∀ r ∈ uIcc r₀ c, Q.eval (v r) = unitCirc r)
    (heq₀ : u r₀ = v r₀) :
    ∀ r ∈ uIcc r₀ c, u r = v r := by
  let S : Set ℝ := uIcc r₀ c
  have hS_sub : S ⊆ Ioo a b := by
    intro r hr
    rw [𝓠           ] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
    · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
  have hA_closed : IsClosed {r : S | u r.1 = v r.1} := by
    have hcu : Continuous (fun r : S => u r.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun r : S => v r.1) := continuousOn_iff_continuous_domRestrict.mp hv
    exact isClosed_eq hcu hcv
  have hA_open : IsOpen {r : S | u r.1 = v r.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨r, hrS⟩ heq
    have hne : Q.derivative.eval (u r) ≠ 0 := hreg r (hS_sub hrS) (u r) (hQu r hrS)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (u r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : u r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hcu : Continuous (fun t : S => u t.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun t : S => v t.1) := continuousOn_iff_continuous_domRestrict.mp hv
    have hnbhd : {t : S | u t.1 ∈ e.source ∧ v t.1 ∈ e.source} ∈ 𝓝 (⟨r, hrS⟩ : S) := by
      refine Ő                ?_ ?_
      · exact hcu.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
      · exact hcv.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rw [← heq]; exact hsrc))
    refine 𝔡                      hnbhd ?_
    rintro ⟨t, htS⟩ ⟨htu, htv⟩
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    exact e.injOn htu htv (by rw [hcoe, hcoe, hQu t htS, hQv t htS])
  have huniv : {r : S | u r.1 = v r.1} = 𝒾        :=
    clopen_subset_eq_univ_of_isPreconnected isPreconnected_uIcc ⟨hA_closed, hA_open⟩
      ⟨⟨r₀, left_mem_uIcc⟩, heq₀⟩
  intro r hr
  have : (⟨r, hr⟩ : S) ∈ ({t : S | u t.1 = v t.1} : Set S) := by rw [huniv]; trivial
  exact this

private lemma exists_branches_on_Ioo_circ {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → Q.derivative.eval z ≠ 0) :
    ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = unitCirc r) ∧
      (∀ j, ∀ r ∈ Ioo a b, HasStrictDerivAt (γ j) (unitCirc' r / Q.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => unitCirc' r / Q.derivative.eval (γ j r)) (Ioo a b)) ∧
      (∀ r ∈ Ioo a b, 𝒴                  (fun j => γ j r)) ∧
      (∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, γ j r = z) := by
  set r₀ : ℝ := (a + b) / 2 with hr₀_def
  have hr₀ : r₀ ∈ Ioo a b := ⟨by linarith [hr₀_def], by linarith [hr₀_def]⟩
  obtain ⟨z₀, hz₀_inj, hz₀_eval, -, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r₀ hr₀)
  let Good : ℝ → Prop := fun c =>
    ∃ γ : Fin n → ℝ → ℂ, (∀ j, γ j r₀ = z₀ j) ∧
      (∀ j, ContinuousOn (γ j) (uIcc r₀ c)) ∧
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γ j r) = unitCirc r)
  have hGood_r₀ : Good r₀ :=
    ⟨fun j _ => z₀ j, fun _ => rfl, fun _ => continuousOn_const, fun j r hr => by
      rw [uIcc_self, Set.mem_singleton_iff] at hr; rw [hr]; exact hz₀_eval j⟩
  have hstep : ∀ c ∈ Ioo a b, ∀ c' ∈ Ioo a b, Good c →
      (∃ ψ : Fin n → ℝ → ℂ,
        (∀ j, ContinuousOn (ψ j) (uIcc c c')) ∧
        (∀ j, ∀ r ∈ uIcc c c', Q.eval (ψ j r) = unitCirc r) ∧
        (∀ z : ℂ, Q.eval z = unitCirc c → ∃ k, ψ k c = z)) →
      Good c' := by
    intro c hc c' hc' ⟨γ, hγ0, hγc, hγQ⟩ ⟨ψ, hψc, hψQ, hψsurj⟩
    have hmatch : ∀ j : Fin n, ∃ k : Fin n, ψ k c = γ j c := fun j =>
      hψsurj (γ j c) (hγQ j c right_mem_uIcc)
    choose perm hperm using hmatch
    classical
    let γ' : Fin n → ℝ → ℂ := fun j r => if r ∈ uIcc r₀ c then γ j r else ψ (perm j) r
    have hsub : uIcc r₀ c' ⊆ uIcc r₀ c ∪ uIcc c c' := by
      intro r hr
      rw [𝓠           ] at hr
      by_cases hrc : r ∈ uIcc r₀ c
      · exact Or.inl hrc
      · refine Or.inr ?_
        rw [𝓠           ] at hrc ⊢
        push Not at hrc
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hrc.1 h1).le, h2⟩
        · have hrc_lt : r < c := by
            by_contra hge; push Not at hge
            exact not_lt.mpr h2 (hrc.2 hge)
          exact Or.inr ⟨h1, hrc_lt.le⟩
    refine ⟨γ', ?_, ?_, ?_⟩
    · intro j
      simp [γ', left_mem_uIcc, hγ0 j]
    · intro j
      have hc1 : ContinuousOn (γ' j) (uIcc r₀ c) :=
        (hγc j).congr fun r hr => by simp [γ', hr]
      have hc2 : ContinuousOn (γ' j) (uIcc c c') := by
        refine (hψc (perm j)).congr fun r hr => ?_
        by_cases hrc : r ∈ uIcc r₀ c
        · simp only [γ', hrc, ↓reduceIte]
          have hsub_both : uIcc c r ⊆ uIcc r₀ c ∧ uIcc c r ⊆ uIcc c c' := by
            constructor
            · intro t ht
              rw [𝓠           ] at ht hrc ⊢
              rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
            · intro t ht
              rw [𝓠           ] at ht hr ⊢
              rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
          have hr_mem : r ∈ Ioo a b := by
            rw [𝓠           ] at hrc
            rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
            · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
          exact (unique_lift_on_uIcc_circ hc hr_mem hreg
            ((hγc j).mono hsub_both.1) ((hψc (perm j)).mono hsub_both.2)
            (fun t ht => hγQ j t (hsub_both.1 ht))
            (fun t ht => hψQ (perm j) t (hsub_both.2 ht))
            (hperm j).symm) r right_mem_uIcc
        · simp [γ', hrc]
      exact (hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).mono hsub
    · intro j r hr
      by_cases hrc : r ∈ uIcc r₀ c
      · simp only [γ', hrc, ↓reduceIte]; exact hγQ j r hrc
      · simp only [γ', hrc, ↓reduceIte]
        have hr2 : r ∈ uIcc c c' := (hsub hr).resolve_left hrc
        exact hψQ (perm j) r hr2
  have hGood_open : IsOpen {x : Ioo a b | Good x.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_circ (by omega) hQm hQd hc (hreg c hc)
    have hnbhd : {x : Ioo a b | x.1 ∈ Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine 𝔡                      hnbhd ?_
    rintro ⟨c', hc'⟩ hcc'
    have hsub_u : uIcc c c' ⊆ Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [𝓠           ] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c hc c' hc' hGc ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c ⟨by linarith, by linarith⟩⟩
  have hGood_closed : IsClosed {x : Ioo a b | Good x.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hnotGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_circ (by omega) hQm hQd hc (hreg c hc)
    have hnbhd : {x : Ioo a b | x.1 ∈ Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine 𝔡                      hnbhd ?_
    rintro ⟨c', hc'⟩ hcc' hGc'
    apply hnotGc
    have hsub_u : uIcc c' c ⊆ Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [𝓠           ] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c' hc' c hc hGc' ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c' hcc'⟩
  have hGood_univ : {x : Ioo a b | Good x.1} = 𝒾        :=
    clopen_subset_eq_univ_of_isPreconnected isPreconnected_Ioo ⟨hGood_closed, hGood_open⟩
      ⟨⟨r₀, hr₀⟩, hGood_r₀⟩
  have hGood_all : ∀ c ∈ Ioo a b, Good c := fun c hc => by
    have : (⟨c, hc⟩ : Ioo a b) ∈ ({x : Ioo a b | Good x.1} : Set (Ioo a b)) := by
      rw [hGood_univ]; trivial
    exact this
  classical
  let γ : Fin n → ℝ → ℂ := fun j r =>
    if hr : r ∈ Ioo a b then (Classical.choose (hGood_all r hr)) j r else 0
  have hγ_eq_choose : ∀ c (hc : c ∈ Ioo a b),
      ∀ (γc : Fin n → ℝ → ℂ), (∀ j, γc j r₀ = z₀ j) →
      (∀ j, ContinuousOn (γc j) (uIcc r₀ c)) →
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γc j r) = unitCirc r) →
      ∀ j, ∀ r ∈ uIcc r₀ c, γ j r = γc j r := by
    intro c hc γc h0 hcc hcQ j r hr
    have hr_mem : r ∈ Ioo a b := by
      rw [𝓠           ] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
      · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
    simp only [γ, hr_mem, ↓reduceDIte]
    have hspec := Classical.choose_spec (hGood_all r hr_mem)
    have hsub_r : uIcc r₀ r ⊆ uIcc r₀ c := by
      intro t ht
      rw [𝓠           ] at ht hr ⊢
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
    exact unique_lift_on_uIcc_circ hr₀ hr_mem hreg
      (hspec.2.1 j) ((hcc j).mono hsub_r)
      (hspec.2.2 j) (fun t ht => hcQ j t (hsub_r ht))
      (by rw [hspec.1 j, h0 j]) r right_mem_uIcc
  have hγQ : ∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = unitCirc r := by
    intro j r hr
    simp only [γ, hr, ↓reduceDIte]
    exact (Classical.choose_spec (hGood_all r hr)).2.2 j r right_mem_uIcc
  have hγ_cont : ∀ j, ContinuousOn (γ j) (Ioo a b) := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    rintro ⟨r, hr⟩
    obtain ⟨c, hc, hrc⟩ : ∃ c ∈ Ioo a b, r ∈ interior (uIcc r₀ c) ∨ r = r₀ := by
      by_cases h : r = r₀
      · exact ⟨r₀, hr₀, Or.inr h⟩
      · rcases lt_or_gt_of_ne h with hlt | hgt
        · refine ⟨(a + r) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [𝖎              (by linarith [hr.1] : (a + r) / 2 ≤ r₀), interior_Icc]
          exact ⟨by linarith [hr.1], hlt⟩
        · refine ⟨(r + b) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [𝕞              (by linarith [hr.2] : r₀ ≤ (r + b) / 2), interior_Icc]
          exact ⟨hgt, by linarith [hr.2]⟩
    rcases hrc with hint | rfl
    · obtain ⟨γc, h0, hcc, hcQ⟩ := hGood_all c hc
      have heq_on : ∀ t ∈ uIcc r₀ c, γ j t = γc j t := hγ_eq_choose c hc γc h0 hcc hcQ j
      have hca : ContinuousAt (γ j) r := by
        have hca' : ContinuousAt (γc j) r := (hcc j).continuousAt (mem_interior_iff_mem_nhds.mp hint)
        refine hca'.congr ?_
        filter_upwards [mem_interior_iff_mem_nhds.mp hint] with t ht
        exact (heq_on t ht).symm
      exact hca.comp continuous_subtype_val.continuousAt
    · set cL := (a + r₀) / 2 with hcL_def
      set cR := (r₀ + b) / 2 with hcR_def
      have hcL : cL ∈ Ioo a b := ⟨by linarith [hr₀.1, hcL_def], by linarith [hr₀.2, hcL_def]⟩
      have hcR : cR ∈ Ioo a b := ⟨by linarith [hr₀.1, hcR_def], by linarith [hr₀.2, hcR_def]⟩
      obtain ⟨γL, h0L, hcL_cont, hQL⟩ := hGood_all cL hcL
      obtain ⟨γR, h0R, hcR_cont, hQR⟩ := hGood_all cR hcR
      have h1 : ContinuousOn (γ j) (Icc cL r₀) := by
        have : Icc cL r₀ = uIcc r₀ cL := (𝖎              (by linarith [hr₀.1, hcL_def])).symm
        rw [this]
        exact (hcL_cont j).congr fun t ht => hγ_eq_choose cL hcL γL h0L hcL_cont hQL j t ht
      have h2 : ContinuousOn (γ j) (Icc r₀ cR) := by
        have : Icc r₀ cR = uIcc r₀ cR := (𝕞              (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact (hcR_cont j).congr fun t ht => hγ_eq_choose cR hcR γR h0R hcR_cont hQR j t ht
      have hU : ContinuousOn (γ j) (Icc cL cR) := by
        have : Icc cL cR = Icc cL r₀ ∪ Icc r₀ cR :=
          (Set.Icc_union_Icc_eq_Icc (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have hca : ContinuousAt (γ j) r₀ :=
        hU.continuousAt (Icc_mem_nhds (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def]))
      exact ContinuousAt.comp (f := Subtype.val) (g := γ j) hca continuous_subtype_val.continuousAt
  have hγ_deriv : ∀ j, ∀ r ∈ Ioo a b,
      HasStrictDerivAt (γ j) (unitCirc' r / Q.derivative.eval (γ j r)) r := by
    intro j r hr
    have hne : Q.derivative.eval (γ j r) ≠ 0 := hreg r hr (γ j r) (hγQ j r hr)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (γ j r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : γ j r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hinv_f := hf.to_localInverse
    rw [hγQ j r hr] at hinv_f
    have hcomp_f := hinv_f.comp r (unitCirc_hasStrictDerivAt r).hasStrictFDerivAt
    have hlin : (((complexMulEquiv (Q.derivative.eval (γ j r)) hne).symm : ℂ →L[ℝ] ℂ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (unitCirc' r))) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (unitCirc' r / Q.derivative.eval (γ j r)) := by
      ext
      simp [complexMulEquiv, div_eq_inv_mul, mul_comm]
    have hcomp : HasStrictDerivAt (fun t : ℝ => e.symm (unitCirc t))
        (unitCirc' r / Q.derivative.eval (γ j r)) r := by
      rw [hlin] at hcomp_f
      exact hcomp_f
    have hca : ContinuousAt (γ j) r := (hγ_cont j).continuousAt (isOpen_Ioo.mem_nhds hr)
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    have hmem : ∀ᶠ t in 𝓝 r, γ j t = e.symm (unitCirc t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr,
        hca.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with t ht htsrc
      have hQt : Q.eval (γ j t) = unitCirc t := hγQ j t ht
      have hli := e.left_inv htsrc
      rw [hcoe, hQt] at hli
      exact hli.symm
    exact hcomp.congr_of_eventuallyEq (𝔨                        hmem)
  have hγ'_cont : ∀ j, ContinuousOn (fun r => unitCirc' r / Q.derivative.eval (γ j r)) (Ioo a b) := by
    intro j
    exact unitCirc'_continuous.continuousOn.div
      (Q.derivative.continuous.comp_continuousOn (hγ_cont j))
      (fun r hr => hreg r hr (γ j r) (hγQ j r hr))
  have hγ_inj : ∀ r ∈ Ioo a b, 𝒴                  (fun j => γ j r) := by
    intro r hr i j hij
    have hspec := Classical.choose_spec (hGood_all r hr)
    have hi_eq : ∀ t ∈ uIcc r₀ r, γ i t = (Classical.choose (hGood_all r hr)) i t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 i
    have hj_eq : ∀ t ∈ uIcc r₀ r, γ j t = (Classical.choose (hGood_all r hr)) j t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 j
    have heq_all := unique_lift_on_uIcc_circ hr hr₀ hreg
      ((hspec.2.1 i).mono (by rw [uIcc_comm])) ((hspec.2.1 j).mono (by rw [uIcc_comm]))
      (fun t ht => hspec.2.2 i t (by rwa [uIcc_comm] at ht))
      (fun t ht => hspec.2.2 j t (by rwa [uIcc_comm] at ht))
      (by rw [← hi_eq r right_mem_uIcc, ← hj_eq r right_mem_uIcc]; exact hij)
    have h0 := heq_all r₀ right_mem_uIcc
    rw [hspec.1 i, hspec.1 j] at h0
    exact hz₀_inj h0
  have hγ_surj : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, γ j r = z := by
    intro r hr z hz
    obtain ⟨w, hwinj, hweval, hwsurj, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r hr)
    have himg_sub : 𝒵.image           (fun j : Fin n => γ j r) ⊆
        𝒵.image           (fun j : Fin n => w j) := by
      intro u hu
      obtain ⟨j, -, rfl⟩ := 𝓖.mp                hu
      obtain ⟨k, hk⟩ := hwsurj (γ j r) (hγQ j r hr)
      exact 𝓖.mpr                ⟨k, 𝒹               _, hk⟩
    have hcard_eq : (𝒵.image           (fun j : Fin n => γ j r)).card =
        (𝒵.image           (fun j : Fin n => w j)).card := by
      rw [𝕂                              _ (hγ_inj r hr),
        𝕂                              _ hwinj]
    have heq_set := Ō                              himg_sub hcard_eq.ge
    obtain ⟨k, hk⟩ := hwsurj z hz
    have hz_mem : z ∈ 𝒵.image           (fun j : Fin n => γ j r) := by
      rw [heq_set]
      exact 𝓖.mpr                ⟨k, 𝒹               _, hk⟩
    obtain ⟨j, -, hj⟩ := 𝓖.mp                hz_mem
    exact ⟨j, hj⟩
  exact ⟨γ, hγQ, hγ_deriv, hγ'_cont, hγ_inj, hγ_surj⟩

-- Section 4: Crofton identity for lemniscates of monic polynomials

private lemma lemniscate_line_roots_finite_and_card_le {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) (θ h : ℝ) :
    let S : Set ℝ := {x : ℝ | ‖P.eval (𝒞           ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}
    S.Finite ∧ S.ncard ≤ 2 * n := by
  intro S
  set u : ℂ := 𝒞           ((θ : ℂ) * Complex.I)
  have hu_ne : u ≠ 0 := 𝔅                   _
  let L : ℂ[X] := C u * X + C (u * ((h : ℂ) * Complex.I))
  have hL_deg : L.natDegree = 1 := by
    have h1 : (C u * X : ℂ[X]).natDegree = 1 := 𝔴                            u hu_ne
    have hlt : (C (u * ((h : ℂ) * Complex.I)) : ℂ[X]).natDegree < (C u * X : ℂ[X]).natDegree := by
      rw [𝔘                     , h1]; exact zero_lt_one
    rw [𝒲                                                hlt, h1]
  have hL_lc : L.leadingCoeff = u := by
    rw [𝓷                      , hL_deg]
    simp [L]
  let q : ℂ[X] := P.comp L
  have hq_deg : q.natDegree = n := by
    rw [𝕄                        , hPd, hL_deg, mul_one]
  have hq_lc : q.leadingCoeff = u ^ n := by
    rw [𝔶                            (by rw [hL_deg]; exact one_ne_zero), hPm.leadingCoeff,
      one_mul, hL_lc, hPd]
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, 𝔵                           ] at hq_lc
    exact pow_ne_zero n hu_ne hq_lc.symm
  let qbar : ℂ[X] := q.map (starRingEnd ℂ)
  have hqb_deg : qbar.natDegree = n := by
    rw [𝓨                                        (starRingEnd ℂ).injective, hq_deg]
  have hqb_lc : qbar.leadingCoeff = starRingEnd ℂ (u ^ n) := by
    rw [Ą                                        (starRingEnd ℂ).injective, hq_lc]
  have hqb_ne : qbar ≠ 0 := by
    intro h0; rw [h0, 𝔵                           ] at hqb_lc
    exact (map_ne_zero (starRingEnd ℂ)).mpr (pow_ne_zero n hu_ne) hqb_lc.symm
  have hprod_deg : (q * qbar).natDegree = 2 * n := by
    rw [𝖝                        hq_ne hqb_ne, hq_deg, hqb_deg]; omega
  let R : ℂ[X] := q * qbar - 1
  have hR_deg : R.natDegree = 2 * n := by
    have hlt : (1 : ℂ[X]).natDegree < (q * qbar).natDegree := by
      rw [𝔉                       , hprod_deg]; omega
    dsimp only [R]
    rw [sub_eq_add_neg, 𝒲                                                (by rwa [𝕊                       ]),
      hprod_deg]
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, 𝓴                        ] at hR_deg; omega
  have hsub : (fun x : ℝ => (x : ℂ)) '' S ⊆ (R.roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [𝓇             , 𝓗                    , 𝓂                    hR_ne, 𝓩.def                ]
    have hLx : L.eval (x : ℂ) = u * ((x : ℂ) + (h : ℂ) * Complex.I) := by
      simp [L, mul_add]
    have hqx : q.eval (x : ℂ) = P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
      rw [𝕛                   , hLx]
    have hqbx : qbar.eval (x : ℂ) = starRingEnd ℂ (q.eval (x : ℂ)) := by
      dsimp only [qbar]
      rw [𝔃                  ]
      have h1 : Polynomial.eval₂ (starRingEnd ℂ) (x : ℂ) q =
          (starRingEnd ℂ) (q.eval ((starRingEnd ℂ) (x : ℂ))) := by
        induction q using 𝔊                        with
        | add p₁ p₂ hp₁ hp₂ => simp [Polynomial.eval₂_add, 𝓜                  , map_add, hp₁, hp₂]
        | monomial k a =>
          simp only [Polynomial.eval₂_monomial, 𝔍                       , map_mul, map_pow,
            RingHomCompTriple.comp_apply]
          congr 1
      rw [h1, 𝓶                  ]
    have hnorm : ‖q.eval (x : ℂ)‖ = 1 := by rw [hqx]; exact hx
    have hns : 𝖈              (q.eval (x : ℂ)) = 1 := by
      rw [𝒳                        , hnorm, one_pow]
    simp only [R, 𝔁                  , 𝕥                  , 𝔂                  , hqbx]
    rw [𝔸               , hns, 𝕴                 , sub_self]
  have hfin_img : ((fun x : ℝ => (x : ℂ)) '' S).Finite :=
    (𝓈                   _).subset hsub
  have hfin : S.Finite := hfin_img.of_finite_image 𝓌.injOn                       
  refine ⟨hfin, ?_⟩
  calc S.ncard = ((fun x : ℝ => (x : ℂ)) '' S).ncard :=
        (𝓲                            S 𝓌                       ).symm
    _ ≤ (R.roots.toFinset : Set ℂ).ncard := 𝓮                  hsub (𝓈                   _)
    _ = R.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ R.roots.card := 𝕓                         _
    _ ≤ R.natDegree := 𝕙                      R
    _ = 2 * n := hR_deg

private lemma lemniscate_line_empty_of_abs_gt {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    ∃ R > 0, ∀ θ h : ℝ, R < |h| →
      {x : ℝ | ‖P.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1} = ∅ := by
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le hPm (by omega) 1 (by norm_num)
  refine ⟨R, hR_pos, fun θ h hh => ?_⟩
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hx
  have hle := hR_bound _ (le_of_eq hx)
  rw [norm_mul, 𝒯                            , one_mul] at hle
  have him : |h| ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := by
    calc |h| = |((x : ℂ) + (h : ℂ) * Complex.I).im| := by simp
      _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := 𝓓                      _
  linarith

private lemma encard_biUnion_finset {α ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → Set α)
    (hdisj : (t : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ t, f i).encard = ∑ i ∈ t, (f i).encard := by
  induction t using 𝖃                with
  | empty => simp
  | insert a s ha ih =>
    rw [ł                        , 𝔳                 ha]
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (𝔟                      a s) (𝓸                        hi)
        (fun h => ha (h ▸ hi))
    rw [Set.encard_union_eq hdisj_a, ih (hdisj.subset (ō.mpr                 (Ł                    a s)))]

private lemma crofton_lemniscate_eq_hausdorff {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let Ncirc : ℝ → ℝ → ℝ := fun θ h =>
      (({x : ℝ | ‖P.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard : ℝ)
    (∀ θ : ℝ, Integrable (fun h => Ncirc θ h) volume) ∧
    IntegrableOn (fun θ => ∫ h : ℝ, Ncirc θ h) (Ioo (0 : ℝ) Real.pi) volume ∧
    (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncirc θ h =
      (Erdos114.lemniscateLength P).toReal := by
  intro Ncirc
  have hP'_ne : P.derivative ≠ 0 := poly_derivative_ne_zero hn hPm hPd
  -- Finite set of critical angles in (0, 2*pi)
  let CritAngles : Set ℝ :=
    {t ∈ Ioo (0 : ℝ) (2 * Real.pi) | ∃ c ∈ P.derivative.roots.toFinset, P.eval c = unitCirc t}
  have hCrit_fin : CritAngles.Finite := by
    have himg_sub : unitCirc '' CritAngles ⊆ P.eval '' (P.derivative.roots.toFinset : Set ℂ) := by
      rintro _ ⟨t, ⟨_, c, hc, hce⟩, rfl⟩
      exact ⟨c, 𝓇.mpr              hc, hce⟩
    have himg_fin : (unitCirc '' CritAngles).Finite :=
      ((𝓈                   _).image P.eval).subset himg_sub
    exact himg_fin.of_finite_image (unitCirc_injOn_Ioo.mono fun _ ht => ht.1)
  classical
  let pts : Finset ℝ := insert (0 : ℝ) (insert (2 * Real.pi) hCrit_fin.toFinset)
  have h0_mem : (0 : ℝ) ∈ pts := 𝔟                      _ _
  have h2pi_mem : 2 * Real.pi ∈ pts := 𝓸                        (𝔟                      _ _)
  have hpts_card : 2 ≤ pts.card := by
    have hsub : ({0, 2 * Real.pi} : Finset ℝ) ⊆ pts := by
      intro x hx
      simp only [𝕼                , ņ                   ] at hx
      rcases hx with rfl | rfl
      · exact h0_mem
      · exact h2pi_mem
    have hpair : ({0, 2 * Real.pi} : Finset ℝ).card = 2 :=
      Ŏ                (by linarith [𝓅          ])
    linarith [𝕱                   hsub]
  let m : ℕ := pts.card - 1
  have hm_eq : pts.card = m + 1 := by omega
  let a : Fin (m + 1) ↪o ℝ := pts.orderEmbOfFin hm_eq
  have ha_mem : ∀ k : Fin (m + 1), a k ∈ pts := fun k => Ņ                        pts hm_eq k
  have ha_bounds : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ 2 * Real.pi := by
    intro x hx
    simp only [pts, 𝕼                , 𝔔                      ] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨le_rfl, by linarith [𝓅          ]⟩
    · exact ⟨by linarith [𝓅          ], le_rfl⟩
    · exact ⟨le_of_lt hx.1.1, le_of_lt hx.1.2⟩
  have ha_range : 𝔐         a = (pts : Set ℝ) := Ń                          pts hm_eq
  have ha_zero : a ⟨0, by omega⟩ = 0 := by
    have hge : 0 ≤ a ⟨0, by omega⟩ := (ha_bounds _ (ha_mem _)).1
    have hmem : (0 : ℝ) ∈ 𝔐         a := by rw [ha_range]; exact 𝓇.mpr              h0_mem
    obtain ⟨k, hk⟩ := hmem
    have hle : a ⟨0, by omega⟩ ≤ a k := a.monotone (Fin.zero_le k)
    linarith
  have ha_last : a ⟨m, by omega⟩ = 2 * Real.pi := by
    have hle : a ⟨m, by omega⟩ ≤ 2 * Real.pi := (ha_bounds _ (ha_mem _)).2
    have hmem : 2 * Real.pi ∈ 𝔐         a := by rw [ha_range]; exact 𝓇.mpr              h2pi_mem
    obtain ⟨k, hk⟩ := hmem
    have hge : a k ≤ a ⟨m, by omega⟩ := a.monotone (by exact 𝔚                 k.2)
    linarith
  let lo : Fin m → ℝ := fun i => a ⟨i.1, by omega⟩
  let hi : Fin m → ℝ := fun i => a ⟨i.1 + 1, by omega⟩
  have hlo_lt_hi : ∀ i : Fin m, lo i < hi i := fun i =>
    a.strictMono (show (⟨i.1, by omega⟩ : Fin (m + 1)) < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self _)
  have hIoo_sub : ∀ i : Fin m, Ioo (lo i) (hi i) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := by
    intro i t ht
    have h1 : 0 ≤ lo i := by
      rw [← ha_zero]; exact a.monotone (𝖙           i.1)
    have h2 : hi i ≤ 2 * Real.pi := by
      rw [← ha_last]; exact a.monotone (by exact i.2)
    exact ⟨lt_of_le_of_lt h1 ht.1, lt_of_lt_of_le ht.2 h2⟩
  have hIoo_disj_pts : ∀ i : Fin m, ∀ t ∈ Ioo (lo i) (hi i), t ∉ pts := by
    intro i t ht hmem
    have hmem' : t ∈ 𝔐         a := by rw [ha_range]; exact 𝓇.mpr              hmem
    obtain ⟨k, rfl⟩ := hmem'
    have h1 : (⟨i.1, by omega⟩ : Fin (m + 1)) < k := a.lt_iff_lt.mp ht.1
    have h2 : k < (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) := a.lt_iff_lt.mp ht.2
    have h1' : i.1 < k.1 := h1
    have h2' : k.1 < i.1 + 1 := h2
    omega
  have hIoo_reg : ∀ i : Fin m, ∀ t ∈ Ioo (lo i) (hi i),
      ∀ z : ℂ, P.eval z = unitCirc t → P.derivative.eval z ≠ 0 := by
    intro i t ht z hz hdz
    have hz_root : z ∈ P.derivative.roots.toFinset := by
      rw [𝓗                    , 𝓂                    hP'_ne, 𝓩.def                ]
      exact hdz
    have ht_crit : t ∈ CritAngles := ⟨hIoo_sub i ht, z, hz_root, hz⟩
    have ht_pts : t ∈ pts :=
      𝓸                        (𝓸                        (hCrit_fin.mem_toFinset.mpr ht_crit))
    exact hIoo_disj_pts i t ht ht_pts
  have hIoo_pair_disj : Pairwise fun i₁ i₂ : Fin m =>
      Disjoint (Ioo (lo i₁) (hi i₁)) (Ioo (lo i₂) (hi i₂)) := by
    intro i₁ i₂ hne
    rw [𝒱                ]
    intro t ht₁ ht₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : hi i₁ ≤ lo i₂ := a.monotone (show (i₁.1 + 1 : ℕ) ≤ i₂.1 by omega)
      linarith [ht₁.2, ht₂.1]
    · have hle : hi i₂ ≤ lo i₁ := a.monotone (show (i₂.1 + 1 : ℕ) ≤ i₁.1 by omega)
      linarith [ht₂.2, ht₁.1]
  have hcover_Ico : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), t ∉ pts →
      ∃ i : Fin m, t ∈ Ioo (lo i) (hi i) := by
    intro t ht hnot
    let S_lt : Finset (Fin (m + 1)) := 𝒵.filter           fun k => a k < t
    have h0_lt : (⟨0, by omega⟩ : Fin (m + 1)) ∈ S_lt := by
      rw [𝓚                ]
      refine ⟨𝒹               _, ?_⟩
      rw [ha_zero]
      exact lt_of_le_of_ne ht.1 (fun h => hnot (h ▸ h0_mem))
    let kmax := S_lt.max' ⟨⟨0, by omega⟩, h0_lt⟩
    have hkmax_mem : kmax ∈ S_lt := ŉ               S_lt _
    have hkmax_lt : a kmax < t := (𝓚.mp                 hkmax_mem).2
    have hkmax_ne_m : kmax.1 < m := by
      have hkm : kmax.1 ≤ m := 𝔚                 kmax.2
      by_contra hge
      have heq : kmax = ⟨m, by omega⟩ := Fin.ext (show kmax.1 = m by omega)
      rw [heq, ha_last] at hkmax_lt
      linarith [ht.2]
    refine ⟨⟨kmax.1, hkmax_ne_m⟩, hkmax_lt, ?_⟩
    have hnext_not : (⟨kmax.1 + 1, by omega⟩ : Fin (m + 1)) ∉ S_lt := by
      intro hmem
      have hle := Ŋ              S_lt _ hmem
      have : kmax.1 + 1 ≤ kmax.1 := hle
      omega
    rw [𝓚                ] at hnext_not
    have hge : t ≤ hi ⟨kmax.1, hkmax_ne_m⟩ := by
      by_contra hlt; push Not at hlt
      exact hnext_not ⟨𝒹               _, hlt⟩
    exact lt_of_le_of_ne hge (fun heq => hnot (heq ▸ ha_mem _))
  -- Construct branches on each interval I_i = Ioo (lo i) (hi i)
  have hbr : ∀ i : Fin m, ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo (lo i) (hi i), P.eval (γ j r) = unitCirc r) ∧
      (∀ j, ∀ r ∈ Ioo (lo i) (hi i),
        HasStrictDerivAt (γ j) (unitCirc' r / P.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => unitCirc' r / P.derivative.eval (γ j r)) (Ioo (lo i) (hi i))) ∧
      (∀ r ∈ Ioo (lo i) (hi i), 𝒴                  (fun j => γ j r)) ∧
      (∀ r ∈ Ioo (lo i) (hi i), ∀ z : ℂ, P.eval z = unitCirc r → ∃ j, γ j r = z) :=
    fun i => exists_branches_on_Ioo_circ hn hPm hPd (hlo_lt_hi i) (hIoo_reg i)
  choose γ hγP hγ_deriv hγ'_cont hγ_inj hγ_surj using hbr
  let γ' : Fin m → Fin n → ℝ → ℂ := fun i j r => unitCirc' r / P.derivative.eval (γ i j r)
  -- Each branch is injective on its interval
  have hγ_injOn : ∀ (i : Fin m) (j : Fin n), InjOn (γ i j) (Ioo (lo i) (hi i)) := by
    intro i j r₁ hr₁ r₂ hr₂ heq
    have h1 : unitCirc r₁ = unitCirc r₂ := by
      rw [← hγP i j r₁ hr₁, ← hγP i j r₂ hr₂, heq]
    exact unitCirc_injOn_Ioo (hIoo_sub i hr₁) (hIoo_sub i hr₂) h1
  -- Branch images are pairwise disjoint across Fin m x Fin n
  let imgSet : Fin m × Fin n → Set ℂ := fun p => γ p.1 p.2 '' Ioo (lo p.1) (hi p.1)
  have himg_disj : Pairwise fun p₁ p₂ : Fin m × Fin n => Disjoint (imgSet p₁) (imgSet p₂) := by
    intro p₁ p₂ hne
    rw [𝒱                ]
    rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have hu : unitCirc t₁ = unitCirc t₂ := by
      rw [← hγP p₁.1 p₁.2 t₁ ht₁, ← hγP p₂.1 p₂.2 t₂ ht₂, heq]
    have ht_eq : t₁ = t₂ := unitCirc_injOn_Ioo (hIoo_sub p₁.1 ht₁) (hIoo_sub p₂.1 ht₂) hu
    subst ht_eq
    have hi_eq : p₁.1 = p₂.1 := by
      by_contra hne_i
      exact 𝒱.mp                 (hIoo_pair_disj hne_i) ht₁ ht₂
    have hj_eq : p₁.2 = p₂.2 := by
      cases p₁; cases p₂; dsimp only at hi_eq heq ⊢
      subst hi_eq
      exact hγ_inj _ t₁ ht₁ heq.symm
    exact hne (Prod.ext hi_eq hj_eq)
  -- Bad set F_bad of points mapping to unitCirc '' pts is finite
  let Fbad : Set ℂ := {z : ℂ | ∃ t ∈ pts, P.eval z = unitCirc t}
  have hFbad_fin : Fbad.Finite := by
    have hP_ne : P ≠ 0 := hPm.ne_zero
    have heq : Fbad = ⋃ t ∈ pts, {z : ℂ | P.eval z = unitCirc t} := by
      ext z; simp [Fbad]
    rw [heq]
    refine 𝖛                  (𝓈                   pts) fun t _ => ?_
    have hsub : {z : ℂ | P.eval z = unitCirc t} ⊆ ((P - C (unitCirc t)).roots.toFinset : Set ℂ) := by
      intro z hz
      dsimp only [mem_ofPred_eq] at hz
      rw [𝓇             , 𝓗                    , 𝓂                   , 𝓩.def                ]
      · simp [hz]
      · intro h0
        have hdeg : (P - C (unitCirc t)).natDegree = n := by
          rw [sub_eq_add_neg, 𝒲                                               ]
          · exact hPd
          · rw [𝕊                       , 𝔘                     , hPd]; omega
        rw [h0, 𝓴                        ] at hdeg; omega
    exact (𝓈                   _).subset hsub
  -- Lemniscate decomposition: lemniscate P = (⋃ p, imgSet p) ∪ Fbad
  have hlem_eq : Erdos114.lemniscate P = (⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, ht, hteq⟩ := exists_unitCirc_of_norm_eq_one hz
      by_cases hmem : t ∈ pts
      · exact Or.inr ⟨t, hmem, hteq.symm⟩
      · obtain ⟨i, hi_t⟩ := hcover_Ico t ht hmem
        obtain ⟨j, hj⟩ := hγ_surj i t hi_t z hteq.symm
        exact Or.inl (mem_iUnion.mpr ⟨(i, j), t, hi_t, hj⟩)
    · rintro (hz | ⟨t, _, hteq⟩)
      · obtain ⟨⟨i, j⟩, t, ht, rfl⟩ := mem_iUnion.mp hz
        show ‖P.eval (γ i j t)‖ = 1
        rw [hγP i j t ht, unitCirc_norm]
      · show ‖P.eval z‖ = 1
        rw [hteq, unitCirc_norm]
  -- Hausdorff measure identity: μH[1] (lemniscate P) = ∑ p, ∫⁻ t in I_p, ofReal ‖γ' p t‖
  have hhaus_branch : ∀ p : Fin m × Fin n,
      MeasurableSet (imgSet p) ∧
      (μH[1] : Measure ℂ) (imgSet p) = ∫⁻ t in Ioo (lo p.1) (hi p.1), 𝒥              ‖γ' p.1 p.2 t‖ :=
    fun p => hausdorffMeasure_one_image_Ioo_eq (hlo_lt_hi p.1) (hγ_injOn p.1 p.2)
      (fun t ht => (hγ_deriv p.1 p.2 t ht).hasDerivAt) (hγ'_cont p.1 p.2)
  have hhaus_eq : Erdos114.lemniscateLength P =
      ∑ p : Fin m × Fin n, ∫⁻ t in Ioo (lo p.1) (hi p.1), 𝒥              ‖γ' p.1 p.2 t‖ := by
    rw [Erdos114.lemniscateLength, hlem_eq]
    have hdiff : (μH[1] : Measure ℂ) ((⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad) =
        (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) := by
      refine le_antisymm ?_ (measure_mono subset_union_left)
      calc (μH[1] : Measure ℂ) ((⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad)
          ≤ (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) + (μH[1] : Measure ℂ) Fbad :=
            measure_union_le _ _
        _ = (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) := by
            rw [hausdorffMeasure_one_finite_eq_zero hFbad_fin, add_zero]
    rw [hdiff, measure_iUnion himg_disj (fun p => (hhaus_branch p).1), tsum_fintype]
    exact 𝓢                rfl fun p _ => (hhaus_branch p).2
  -- For each θ, relate the line intersection count to the sum of branch counts for a.e. h
  have hline_ae : ∀ θ : ℝ, ∀ᵐ h : ℝ ∂volume,
      (({x : ℝ | ‖P.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞) =
      ∑ p : Fin m × Fin n,
        (({t ∈ Ioo (lo p.1) (hi p.1) |
          (𝒞           (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h}).encard : ℝ≥0∞) := by
    intro θ
    let badH : Set ℝ := (fun z : ℂ => (𝒞           (-(θ : ℂ) * Complex.I) * z).im) '' Fbad
    have hbadH_fin : badH.Finite := hFbad_fin.image _
    have hbadH_zero : volume badH = 0 := hbadH_fin.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hbadH_zero] with h hh
    let lineMap : ℝ → ℂ := fun x =>
      𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
    have hline_inj : 𝒴                  lineMap := by
      intro x₁ x₂ heq
      have h1 : (x₁ : ℂ) + (h : ℂ) * Complex.I = (x₂ : ℂ) + (h : ℂ) * Complex.I :=
        mul_left_cancel₀ (𝔅                   _) heq
      have h2 := congr_arg 𝔛          h1
      simpa using h2
    have hset_eq : {x : ℝ | ‖P.eval (lineMap x)‖ = 1} =
        ⋃ p ∈ (𝒵           : Finset (Fin m × Fin n)), {x : ℝ | lineMap x ∈ imgSet p} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, 𝒹              , exists_true_left]
      constructor
      · intro hx
        have hx' : lineMap x ∈ Erdos114.lemniscate P := hx
        rw [hlem_eq] at hx'
        rcases hx' with hu | hbad
        · exact mem_iUnion.mp hu
        · exfalso; apply hh
          refine ⟨lineMap x, hbad, ?_⟩
          simp only [lineMap, ← mul_assoc, ← 𝓁              ]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, 𝓾               , one_mul]
          simp
      · rintro ⟨p, hp⟩
        have : lineMap x ∈ Erdos114.lemniscate P := by
          rw [hlem_eq]; exact Or.inl (mem_iUnion.mpr ⟨p, hp⟩)
        exact this
    have hdisj_x : ((𝒵           : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)).PairwiseDisjoint
        (fun p => {x : ℝ | lineMap x ∈ imgSet p}) := by
      intro p₁ _ p₂ _ hne
      exact 𝒱.mpr                 fun x hx₁ hx₂ => 𝒱.mp                 (himg_disj hne) hx₁ hx₂
    have hcoe_sum : ∀ (s : Finset (Fin m × Fin n)) (f : Fin m × Fin n → ℕ∞),
        ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) := by
      intro s f
      induction s using 𝖃                with
      | empty => simp
      | insert a s ha ih => rw [𝔳                 ha, 𝔳                 ha, ENat.toENNReal_add, ih]
    rw [hset_eq, encard_biUnion_finset 𝒵           _ hdisj_x, hcoe_sum]
    refine 𝓢                rfl fun p _ => ?_
    -- Bijection between {x | lineMap x ∈ imgSet p} and {t ∈ I_p | (exp (-θ I) * γ p t).im = h}
    let toX : ℝ → ℝ := fun t => (𝒞           (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).re
    have himg_eq : toX '' {t ∈ Ioo (lo p.1) (hi p.1) |
        (𝒞           (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h} =
        {x : ℝ | lineMap x ∈ imgSet p} := by
      ext x
      constructor
      · rintro ⟨t, ⟨ht, him⟩, rfl⟩
        refine ⟨t, ht, ?_⟩
        dsimp only [lineMap, toX]
        have hre_im : ((𝒞           (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).re : ℂ) +
            (h : ℂ) * Complex.I = 𝒞           (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t := by
          rw [← him, Ĭ                ]
        rw [hre_im, ← mul_assoc, ← 𝓁              ]
        have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
        rw [this, 𝓾               , one_mul]
      · rintro ⟨t, ht, hteq⟩
        refine ⟨t, ⟨ht, ?_⟩, ?_⟩
        · rw [hteq]
          simp only [lineMap, ← mul_assoc, ← 𝓁              ]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, 𝓾               , one_mul]
          simp
        · dsimp only [toX]
          rw [hteq]
          simp only [lineMap, ← mul_assoc, ← 𝓁              ]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, 𝓾               , one_mul]
          simp
    have htoX_inj : InjOn toX {t ∈ Ioo (lo p.1) (hi p.1) |
        (𝒞           (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h} := by
      rintro t₁ ⟨ht₁, him₁⟩ t₂ ⟨ht₂, him₂⟩ heq
      have hce : 𝒞           (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t₁ =
          𝒞           (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t₂ :=
        𝓺           heq (by rw [him₁, him₂])
      have hge : γ p.1 p.2 t₁ = γ p.1 p.2 t₂ :=
        mul_left_cancel₀ (𝔅                   _) hce
      exact hγ_injOn p.1 p.2 ht₁ ht₂ hge
    rw [← himg_eq, htoX_inj.encard_image]
  -- Bounds on Ncirc
  obtain ⟨R, hR_pos, hR_empty⟩ := lemniscate_line_empty_of_abs_gt (by omega) hPm hPd
  have hNcirc_le : ∀ θ h : ℝ, Ncirc θ h ≤ (2 * n : ℝ) := by
    intro θ h
    dsimp only [Ncirc]
    exact_mod_cast (lemniscate_line_roots_finite_and_card_le (by omega) hPm hPd θ h).2
  have hNcirc_zero : ∀ θ h : ℝ, R < |h| → Ncirc θ h = 0 := by
    intro θ h hh
    simp only [Ncirc, hR_empty θ h hh, 𝔥              , 𝔄            ]
  have hNcirc_ofReal : ∀ θ h : ℝ,
      𝒥              (Ncirc θ h) =
      (({x : ℝ | ‖P.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞) := by
    intro θ h
    dsimp only [Ncirc]
    have hfin := (lemniscate_line_roots_finite_and_card_le (by omega) hPm hPd θ h).1
    rw [Ħ                     , ← ENat.toENNReal_coe, hfin.cast_ncard_eq]
  -- Integrability in h for every θ and inner integral formula
  have hint_h : ∀ θ : ℝ, Integrable (fun h => Ncirc θ h) volume := by
    intro θ
    have hmeas_sum : AEMeasurable (fun h : ℝ => ∑ p : Fin m × Fin n,
        (({t ∈ Ioo (lo p.1) (hi p.1) |
          (𝒞           (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h}).encard : ℝ≥0∞)) volume := by
      convert 𝕩                       (𝒵           : Finset (Fin m × Fin n)) (fun p _ =>
          (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv p.1 p.2) θ).1) using 1
      ext h
      rw [𝖂               ]
    have hmeas_encard : AEMeasurable (fun h : ℝ =>
        (({x : ℝ | ‖P.eval (𝒞           ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞)) volume :=
      hmeas_sum.congr (𝔨                        (hline_ae θ))
    have hmeas_real : AEStronglyMeasurable (fun h => Ncirc θ h) volume := by
      have h1 : (fun h => Ncirc θ h) = fun h => (𝒥              (Ncirc θ h)).toReal := by
        ext h; exact (𝓽                     (𝒷               _)).symm
      rw [h1]
      have h2 : AEMeasurable (fun h => 𝒥              (Ncirc θ h)) volume := by
        simpa [hNcirc_ofReal] using hmeas_encard
      exact h2.ennreal_toReal.aestronglyMeasurable
    refine Integrable.mono' ((integrable_indicator_iff (measurableSet_Icc (a := -R) (b := R))).mpr
      (integrableOn_const (C := (2 * n : ℝ)) (hs := measure_Icc_lt_top.ne))) hmeas_real (ae_of_all _ fun h => ?_)
    rw [𝓘               , abs_of_nonneg (𝒷               _)]
    by_cases hh : h ∈ Icc (-R) R
    · rw [indicator_of_mem hh]; exact hNcirc_le θ h
    · rw [indicator_of_notMem hh]
      have habs : R < |h| := by
        rw [mem_Icc] at hh; push Not at hh
        by_cases h0 : 0 ≤ h
        · rw [abs_of_nonneg h0]; exact hh (by linarith)
        · rw [abs_of_neg (lt_of_not_ge h0)]
          by_contra hle; push Not at hle
          have := hh (by linarith); linarith
      rw [hNcirc_zero θ h habs]
  have hinner_lint : ∀ θ : ℝ,
      𝒥              (∫ h : ℝ, Ncirc θ h) =
      ∑ p : Fin m × Fin n,
        ∫⁻ t in Ioo (lo p.1) (hi p.1),
          𝒥              |(𝒞           (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im| := by
    intro θ
    rw [ofReal_integral_eq_lintegral_ofReal (hint_h θ) (ae_of_all _ fun _ => 𝒷               _)]
    simp_rw [hNcirc_ofReal]
    rw [lintegral_congr_ae (hline_ae θ)]
    rw [lintegral_finsetSum' (𝒵           : Finset (Fin m × Fin n)) fun p _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv p.1 p.2) θ).1]
    exact 𝓢                rfl fun p _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv p.1 p.2) θ).2
  -- Outer measurability and integrability on (0, pi)
  have houter_meas_term : ∀ p : Fin m × Fin n,
      AEMeasurable (fun θ : ℝ => ∫⁻ t in Ioo (lo p.1) (hi p.1),
        𝒥              |(𝒞           (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im|)
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
    intro p
    have hcont : ContinuousOn (fun q : ℝ × ℝ =>
        𝒥              |(𝒞           (-(q.1 : ℂ) * Complex.I) * γ' p.1 p.2 q.2).im|)
        ((Ioo (0 : ℝ) Real.pi) ×ˢ (Ioo (lo p.1) (hi p.1))) := by
      refine 𝔎.comp_continuousOn                         ?_
      refine continuous_abs.comp_continuousOn ?_
      refine 𝓙.comp_continuousOn                     ?_
      refine ContinuousOn.mul ?_ ((hγ'_cont p.1 p.2).comp continuousOn_snd fun q hq => hq.2)
      exact (𝔜.comp                     
        ((𝔏.comp                         continuous_fst).neg.mul continuous_const)).continuousOn
    have hprod : AEMeasurable (fun q : ℝ × ℝ =>
        𝒥              |(𝒞           (-(q.1 : ℂ) * Complex.I) * γ' p.1 p.2 q.2).im|)
        ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (lo p.1) (hi p.1)))) := by
      have hrest : (volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (lo p.1) (hi p.1))) =
          volume.restrict ((Ioo (0 : ℝ) Real.pi) ×ˢ (Ioo (lo p.1) (hi p.1))) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      rw [hrest]
      exact hcont.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    exact hprod.lintegral_prod_right'
  have houter_bound : ∀ θ : ℝ, 0 ≤ ∫ h : ℝ, Ncirc θ h ∧
      ∫ h : ℝ, Ncirc θ h ≤ (2 * n : ℝ) * (2 * R) := by
    intro θ
    refine ⟨integral_nonneg fun _ => 𝒷               _, ?_⟩
    have hle : ∫ h : ℝ, Ncirc θ h ≤
        ∫ h : ℝ, (Icc (-R) R).indicator (fun _ => (2 * n : ℝ)) h := by
      refine integral_mono (hint_h θ)
        ((integrable_indicator_iff measurableSet_Icc).mpr
          (integrableOn_const (hs := measure_Icc_lt_top.ne))) fun h => ?_
      by_cases hh : h ∈ Icc (-R) R
      · rw [indicator_of_mem hh]; exact hNcirc_le θ h
      · rw [indicator_of_notMem hh]
        have habs : R < |h| := by
          rw [mem_Icc] at hh; push Not at hh
          by_cases h0 : 0 ≤ h
          · rw [abs_of_nonneg h0]; exact hh (by linarith)
          · rw [abs_of_neg (lt_of_not_ge h0)]
            by_contra hle; push Not at hle
            have := hh (by linarith); linarith
        rw [hNcirc_zero θ h habs]
    calc ∫ h : ℝ, Ncirc θ h
        ≤ ∫ h : ℝ, (Icc (-R) R).indicator (fun _ => (2 * n : ℝ)) h := hle
      _ = (2 * n : ℝ) * (2 * R) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Measure.real, 𝕖              , 𝓽                     (by linarith)]
          ring
  have hint_θ : IntegrableOn (fun θ => ∫ h : ℝ, Ncirc θ h) (Ioo (0 : ℝ) Real.pi) volume := by
    have hmeas_sum : AEMeasurable (fun θ => 𝒥              (∫ h : ℝ, Ncirc θ h))
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
      simp_rw [hinner_lint]
      convert 𝕩                       (𝒵           : Finset (Fin m × Fin n)) (fun p _ =>
          houter_meas_term p) using 1
      ext θ
      rw [𝖂               ]
    have hmeas_real : AEStronglyMeasurable (fun θ => ∫ h : ℝ, Ncirc θ h)
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
      have h1 : (fun θ => ∫ h : ℝ, Ncirc θ h) =
          fun θ => (𝒥              (∫ h : ℝ, Ncirc θ h)).toReal := by
        ext θ; exact (𝓽                     (houter_bound θ).1).symm
      rw [h1]
      exact hmeas_sum.ennreal_toReal.aestronglyMeasurable
    refine Integrable.mono' (integrableOn_const (C := (2 * n : ℝ) * (2 * R))
      (hs := measure_Ioo_lt_top.ne)) hmeas_real (ae_of_all _ fun θ => ?_)
    rw [𝓘               , abs_of_nonneg (houter_bound θ).1]
    exact (houter_bound θ).2
  -- Combine outer integral with crofton_1d_curve and hhaus_eq
  refine ⟨hint_h, hint_θ, ?_⟩
  have hofReal_eq : 𝒥              (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncirc θ h) =
      2 * Erdos114.lemniscateLength P := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_θ (ae_of_all _ fun θ => (houter_bound θ).1)]
    simp_rw [hinner_lint]
    rw [lintegral_finsetSum' (𝒵           : Finset (Fin m × Fin n)) fun p _ => houter_meas_term p]
    have hterm : ∀ p : Fin m × Fin n,
        (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ t in Ioo (lo p.1) (hi p.1),
          𝒥              |(𝒞           (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im|) =
        2 * ∫⁻ t in Ioo (lo p.1) (hi p.1), 𝒥              ‖γ' p.1 p.2 t‖ := by
      intro p
      have hc := crofton_1d_curve measurableSet_Ioo (hγ_deriv p.1 p.2) (hγ'_cont p.1 p.2)
      simp_rw [fun θ => (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv p.1 p.2) θ).2] at hc
      exact hc
    simp_rw [hterm]
    rw [← 𝕗             , hhaus_eq]
  have htoReal := congr_arg ģ              hofReal_eq
  rw [𝓽                     (setIntegral_nonneg measurableSet_Ioo fun θ _ => (houter_bound θ).1),
    Ģ                 , ġ                   ] at htoReal
  linarith

-- Section 5: Scaling and rotation invariance, and main theorem H1

private lemma Mb_image_Rset_iff_norm_one {τ : ℝ} (hτ : 0 < τ) (w : ℂ) :
    w ∈ (fun u : ℂ => u / (1 - Complex.I * (τ : ℂ) * u)) '' {u : ℂ | u.im = 0} ↔
      ‖1 + 2 * Complex.I * (τ : ℂ) * w‖ = 1 ∧ 1 + 2 * Complex.I * (τ : ℂ) * w ≠ -1 := by
  constructor
  · rintro ⟨r, hrim, rfl⟩
    dsimp only [mem_ofPred_eq] at hrim
    have hr : r = (r.re : ℂ) := 𝓺           rfl (by simp [hrim])
    rw [hr]
    set x : ℝ := r.re
    have hd_ne : (1 : ℂ) - Complex.I * (τ : ℂ) * (x : ℂ) ≠ 0 := by
      intro h0
      have hre := congr_arg 𝔛          h0
      simp at hre
    have hval : 1 + 2 * Complex.I * (τ : ℂ) * ((x : ℂ) / (1 - Complex.I * (τ : ℂ) * (x : ℂ))) =
        (1 + Complex.I * (τ : ℂ) * (x : ℂ)) / (1 - Complex.I * (τ : ℂ) * (x : ℂ)) := by
      field_simp [hd_ne]; ring
    rw [hval]
    refine ⟨?_, ?_⟩
    · rw [norm_div]
      have hnorm_eq : ‖(1 : ℂ) + Complex.I * (τ : ℂ) * (x : ℂ)‖ =
          ‖(1 : ℂ) - Complex.I * (τ : ℂ) * (x : ℂ)‖ := by
        have hconj : starRingEnd ℂ ((1 : ℂ) + Complex.I * (τ : ℂ) * (x : ℂ)) =
            (1 : ℂ) - Complex.I * (τ : ℂ) * (x : ℂ) := by
          simp [sub_eq_add_neg]
        rw [← hconj, İ                ]
      rw [hnorm_eq, div_self (norm_ne_zero_iff.mpr hd_ne)]
    · intro heq
      have h1 := (div_eq_iff hd_ne).mp heq
      have hre := congr_arg 𝔛          h1
      simp at hre
      norm_num at hre
  · rintro ⟨hnorm, hne⟩
    have hns : 𝖈              (1 + 2 * Complex.I * (τ : ℂ) * w) = 1 := by
      rw [𝒳                        , hnorm, one_pow]
    have hre1 : (1 + 2 * Complex.I * (τ : ℂ) * w).re = 1 - 2 * τ * w.im := by simp; ring
    have him1 : (1 + 2 * Complex.I * (τ : ℂ) * w).im = 2 * τ * w.re := by simp
    have hwim : w.im = τ * ‖w‖ ^ 2 := by
      rw [𝓳                   , hre1, him1] at hns
      have hwn : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
        rw [← 𝒳                        , 𝓳                   ]
      have hdiff : 4 * τ * (τ * ‖w‖ ^ 2 - w.im) = 0 := by linear_combination hns - 4 * τ ^ 2 * hwn
      have h4τ : 4 * τ ≠ 0 := by positivity
      have := (mul_eq_zero.mp hdiff).resolve_left h4τ
      linarith
    have hd_ne : 1 + Complex.I * (τ : ℂ) * w ≠ 0 := by
      intro h0
      apply hne
      linear_combination 2 * h0
    set r : ℂ := w / (1 + Complex.I * (τ : ℂ) * w)
    have hrim : r.im = 0 := by
      dsimp only [r]
      rw [𝕏             ]
      have hns_w : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
        rw [← 𝒳                        , 𝓳                   ]
      have hre : (1 + Complex.I * (τ : ℂ) * w).re = 1 - τ * w.im := by simp; ring
      have him : (1 + Complex.I * (τ : ℂ) * w).im = τ * w.re := by simp
      rw [hre, him]
      have hnum : w.im * (1 - τ * w.im) - w.re * (τ * w.re) = 0 := by
        linear_combination hwim - τ * hns_w
      rw [← sub_div, hnum, zero_div]
    refine ⟨r, hrim, ?_⟩
    have hrd : 1 - Complex.I * (τ : ℂ) * r ≠ 0 := by
      intro h0
      have hre := congr_arg 𝔛          h0
      simp [hrim] at hre
    rw [div_eq_iff hrd]
    have hwr : r * (1 + Complex.I * (τ : ℂ) * w) = w := div_mul_cancel₀ w hd_ne
    linear_combination hwr

private lemma lemniscateLength_one_add_X_pow {n : ℕ} (hn : 1 ≤ n) :
    Erdos114.lemniscateLength (1 + X ^ n) = Erdos114.lemniscateLength (X ^ n - 1) := by
  let u : ℂ := 𝒞           (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := 𝒯                             _
  have hu_ne : u ≠ 0 := 𝔅                   _
  have hu_pow : u ^ n = -1 := by
    dsimp only [u]
    rw [← 𝔇                  ]
    have harg : (n : ℂ) * (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I := by
      have hn0 : (n : ℂ) ≠ 0 := 𝓦.mpr                (by omega)
      push_cast
      field_simp [hn0]
    rw [harg, 𝔤                   ]
  let e : ℂ ≃ᵢ ℂ :=
    { toFun := fun z => u * z
      invFun := fun z => u⁻¹ * z
      left_inv := fun z => by simp [hu_ne]
      right_inv := fun z => by simp [hu_ne]
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [𝕃              , 𝕃              , ← mul_sub, norm_mul, hu_norm, one_mul] }
  have hset : Erdos114.lemniscate (1 + X ^ n) = e ⁻¹' Erdos114.lemniscate (X ^ n - 1) := by
    ext z
    simp only [Erdos114.lemniscate, mem_preimage, mem_ofPred_eq, 𝓜                  ,
      𝔁                  , 𝔂                  , 𝕤                  , 𝔪                ]
    show ‖1 + z ^ n‖ = 1 ↔ ‖(u * z) ^ n - 1‖ = 1
    rw [mul_pow, hu_pow]
    have : -1 * z ^ n - 1 = -(1 + z ^ n) := by ring
    rw [this, norm_neg]
  rw [Erdos114.lemniscateLength, Erdos114.lemniscateLength, hset, e.hausdorffMeasure_preimage]

private lemma scaled_poly_monic_and_deg {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {Q : ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n) {σ : ℂ}
    (hσ : σ ^ n = 2 * Complex.I * (τ : ℂ)) :
    let P : ℂ[X] := 1 + C (2 * Complex.I * (τ : ℂ)) * Q.comp (C σ⁻¹ * X)
    P.Monic ∧ P.natDegree = n := by
  intro P
  have h2iτ_ne : 2 * Complex.I * (τ : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hτ.ne')
  have hσ_ne : σ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hσ; exact h2iτ_ne hσ.symm
  have hL_deg : (C σ⁻¹ * X : ℂ[X]).natDegree = 1 := by
    rw [𝔴                            _ (inv_ne_zero hσ_ne)]
  have hL_lc : (C σ⁻¹ * X : ℂ[X]).leadingCoeff = σ⁻¹ := by
    rw [𝓷                      , hL_deg]; simp
  have hcomp_deg : (Q.comp (C σ⁻¹ * X)).natDegree = n := by
    rw [𝕄                        , hQd, hL_deg, mul_one]
  have hcomp_lc : (Q.comp (C σ⁻¹ * X)).leadingCoeff = (σ⁻¹) ^ n := by
    rw [𝔶                            (by rw [hL_deg]; exact one_ne_zero), hQm.leadingCoeff,
      one_mul, hL_lc, hQd]
  have hmul_lc : (C (2 * Complex.I * (τ : ℂ)) * Q.comp (C σ⁻¹ * X)).leadingCoeff = 1 := by
    rw [ă                          , Ć                        , hcomp_lc, inv_pow, hσ, mul_inv_cancel₀ h2iτ_ne]
  have hmul_deg : (C (2 * Complex.I * (τ : ℂ)) * Q.comp (C σ⁻¹ * X)).natDegree = n := by
    rw [Ă                          h2iτ_ne, hcomp_deg]
  have hlt : (1 : ℂ[X]).natDegree < (C (2 * Complex.I * (τ : ℂ)) * Q.comp (C σ⁻¹ * X)).natDegree := by
    rw [𝔉                       , hmul_deg]; omega
  refine ⟨?_, ?_⟩
  · rw [ė               , ą                                       
      (ē                           hlt), hmul_lc]
  · rw [Ā                                                 hlt, hmul_deg]

private lemma crofton_Mb_Rset_eq {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {Q : ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n) {σ : ℂ}
    (hσ : σ ^ n = 2 * Complex.I * (τ : ℂ)) :
    let NQ : ℝ → ℝ → ℝ := fun θ h =>
      (({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}}).ncard : ℝ)
    let P : ℂ[X] := 1 + C (2 * Complex.I * (τ : ℂ)) * Q.comp (C σ⁻¹ * X)
    (∀ θ : ℝ, Integrable (fun h => NQ θ h) volume) ∧
    IntegrableOn (fun θ => ∫ h : ℝ, NQ θ h) (Ioo (0 : ℝ) Real.pi) volume ∧
    (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, NQ θ h =
      (2 * τ) ^ (-(1 / (n : ℝ))) * (Erdos114.lemniscateLength P).toReal := by
  intro NQ P
  have h2iτ_ne : 2 * Complex.I * (τ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hτ.ne')
  have hσ_ne : σ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hσ; exact h2iτ_ne hσ.symm
  obtain ⟨hPm, hPd⟩ := scaled_poly_monic_and_deg (by omega) hτ hQm hQd hσ
  obtain ⟨hNP_int_h, hNP_int_θ, hNP_eq⟩ := crofton_lemniscate_eq_hausdorff hn hPm hPd
  let NP : ℝ → ℝ → ℝ := fun θ h =>
    (({x : ℝ | ‖P.eval (𝒞           ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard : ℝ)
  set r : ℝ := ‖σ‖
  set φ : ℝ := σ.arg
  have hr_pos : 0 < r := norm_pos_iff.mpr hσ_ne
  have hσ_polar : (r : ℂ) * 𝒞           ((φ : ℂ) * Complex.I) = σ :=
    𝓿                              σ
  have hr_inv : r⁻¹ = (2 * τ) ^ (-(1 / (n : ℝ))) := by
    have hrn : r ^ n = 2 * τ := by
      have h1 : ‖σ ^ n‖ = r ^ n := norm_pow σ n
      rw [hσ, norm_mul, norm_mul, į                 , 𝖇             , mul_one,
        𝓯                , 𝓘               , abs_of_pos hτ] at h1
      exact h1.symm
    have h2τ_pos : 0 < 2 * τ := by positivity
    have hr_eq : r = (2 * τ) ^ (1 / (n : ℝ)) := by
      rw [← hrn, ← Ś                 r n, ← ś             hr_pos.le]
      have hn0 : (n : ℝ) ≠ 0 := 𝓦.mpr                (by omega)
      rw [mul_one_div_cancel hn0, Ř            ]
    rw [ř             h2τ_pos.le, ← hr_eq]
  -- P.eval (σ * z) = 1 + 2 * I * τ * Q.eval z
  have hP_eval : ∀ z : ℂ, P.eval (σ * z) = 1 + 2 * Complex.I * (τ : ℂ) * Q.eval z := by
    intro z
    simp only [P, 𝓜                  , 𝔂                  , 𝕥                  ,
      𝔫                , 𝕛                   , 𝔪                ]
    rw [← mul_assoc, inv_mul_cancel₀ hσ_ne, one_mul]
  -- For every θ, NQ θ h = NP (θ + φ) (r * h) for a.e. h
  have hP_add_one_ne : P + 1 ≠ 0 := by
    intro h0
    have hdeg : (P + 1).natDegree = n := by
      rw [𝒲                                               ]
      · exact hPd
      · rw [𝔉                       , hPd]; omega
    rw [h0, 𝓴                        ] at hdeg; omega
  have hae_h : ∀ θ : ℝ, (fun h => NQ θ h) =ᵐ[volume] (fun h => NP (θ + φ) (r * h)) := by
    intro θ
    let badZ : Set ℂ := ((P + 1).roots.toFinset : Set ℂ)
    let badH : Set ℝ := (fun z : ℂ => (𝒞           (-((θ + φ : ℝ) : ℂ) * Complex.I) * z).im / r) '' badZ
    have hbadH_zero : volume badH = 0 := ((𝓈                   _).image _).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hbadH_zero] with h hh
    dsimp only [NQ, NP]
    congr 1
    have hbij : (fun x : ℝ => r * x) '' {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}} =
        {y : ℝ | ‖P.eval (𝒞           (((θ + φ : ℝ) : ℂ) * Complex.I) *
          ((y : ℂ) + ((r * h : ℝ) : ℂ) * Complex.I))‖ = 1} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        dsimp only [mem_ofPred_eq] at hx
        rw [Mb_image_Rset_iff_norm_one hτ] at hx
        have hmul_z : σ * (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) =
            𝒞           (((θ + φ : ℝ) : ℂ) * Complex.I) *
              (((r * x : ℝ) : ℂ) + ((r * h : ℝ) : ℂ) * Complex.I) := by
          rw [← hσ_polar, 𝓹                 , add_mul, 𝓁              ]
          push_cast; ring
        show ‖P.eval _‖ = 1
        rw [← hmul_z, hP_eval]
        exact hx.1
      · intro hy
        refine ⟨r⁻¹ * y, ?_, mul_inv_cancel_left₀ hr_pos.ne' y⟩
        dsimp only [mem_ofPred_eq]
        rw [Mb_image_Rset_iff_norm_one hτ]
        have hmul_z : σ * (𝒞           ((θ : ℂ) * Complex.I) *
            (((r⁻¹ * y : ℝ) : ℂ) + (h : ℂ) * Complex.I)) =
            𝒞           (((θ + φ : ℝ) : ℂ) * Complex.I) *
              ((y : ℂ) + ((r * h : ℝ) : ℂ) * Complex.I) := by
          rw [← hσ_polar, 𝓹                 , add_mul, 𝓁              ]
          have hrr : (r : ℂ) * (r⁻¹ : ℂ) = 1 := by
            norm_cast; exact mul_inv_cancel₀ hr_pos.ne'
          push_cast
          linear_combination ((y : ℂ) * 𝒞           ((θ : ℂ) * Complex.I) *
            𝒞           ((φ : ℂ) * Complex.I)) * hrr
        rw [← hP_eval, hmul_z]
        refine ⟨hy, ?_⟩
        intro hneg1
        apply hh
        let z0 : ℂ := 𝒞           (((θ + φ : ℝ) : ℂ) * Complex.I) *
          ((y : ℂ) + ((r * h : ℝ) : ℂ) * Complex.I)
        refine ⟨z0, ?_, ?_⟩
        · rw [𝓇             , 𝓗                    , 𝓂                    hP_add_one_ne,
            𝓩.def                , 𝓜                  , 𝔂                  , hneg1, neg_add_cancel]
        · dsimp only [z0]
          rw [← mul_assoc, ← 𝓁              ]
          have : -((θ + φ : ℝ) : ℂ) * Complex.I + ((θ + φ : ℝ) : ℂ) * Complex.I = 0 := by ring
          rw [this, 𝓾               , one_mul]
          simp [hr_pos.ne']
    rw [← hbij, 𝓲                            _ (mul_right_injective₀ hr_pos.ne')]
  -- Integrability in h and scaling of inner integral
  have hNQ_int_h : ∀ θ : ℝ, Integrable (fun h => NQ θ h) volume := by
    intro θ
    have hcomp : Integrable (fun h => NP (θ + φ) (r * h)) volume :=
      (hNP_int_h (θ + φ)).comp_mul_left' hr_pos.ne'
    exact hcomp.congr (hae_h θ).symm
  let g : ℝ → ℝ := fun θ => ∫ h : ℝ, NP θ h
  have hNQ_inner : ∀ θ : ℝ, ∫ h : ℝ, NQ θ h = r⁻¹ * g (θ + φ) := by
    intro θ
    rw [integral_congr_ae (hae_h θ)]
    have hsc := Measure.integral_comp_mul_left (fun h => NP (θ + φ) h) r
    rw [abs_of_pos (inv_pos.mpr hr_pos), smul_eq_mul] at hsc
    exact hsc
  -- Periodicity of g with period pi
  have hg_per : 𝕰                 g Real.pi := by
    intro θ
    dsimp only [g]
    have hpt : ∀ h : ℝ, NP (θ + Real.pi) h = NP θ (-h) := by
      intro h
      dsimp only [NP]
      congr 1
      have hbij : (fun x : ℝ => -x) '' {x : ℝ | ‖P.eval (𝒞           (((θ + Real.pi : ℝ) : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1} =
          {y : ℝ | ‖P.eval (𝒞           ((θ : ℂ) * Complex.I) *
            ((y : ℂ) + ((-h : ℝ) : ℂ) * Complex.I))‖ = 1} := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hexp : 𝒞           (((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
              -𝒞           ((θ : ℂ) * Complex.I) := by
            rw [𝓹                 , add_mul, 𝓁              , 𝔤                   , mul_neg_one]
          have harg : 𝒞           (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) =
              𝒞           ((θ : ℂ) * Complex.I) * (((-x : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) := by
            rw [hexp]; push_cast; ring
          show ‖P.eval _‖ = 1
          rw [← harg]; exact hx
        · intro hy
          refine ⟨-y, ?_, neg_neg y⟩
          have hexp : 𝒞           (((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
              -𝒞           ((θ : ℂ) * Complex.I) := by
            rw [𝓹                 , add_mul, 𝓁              , 𝔤                   , mul_neg_one]
          have harg : 𝒞           (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I) =
              𝒞           ((θ : ℂ) * Complex.I) * ((y : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) := by
            rw [hexp]; push_cast; ring
          show ‖P.eval _‖ = 1
          rw [harg]; exact hy
      rw [← hbij, 𝓲                            _ neg_injective]
    simp_rw [hpt]
    exact 𝖖                                  (fun h => NP θ h) volume
  -- Integrability and integral of θ ↦ g (θ + φ) on (0, pi)
  have hg_int_shift : ∀ k : ℤ, IntegrableOn g (Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) volume := by
    intro k
    have hper_k : ∀ θ : ℝ, g (θ + (k : ℝ) * Real.pi) = g θ := by
      intro θ
      have := hg_per.int_mul k θ
      simpa [mul_comm] using this
    have hcomp : IntegrableOn (fun θ => g (θ + (k : ℝ) * Real.pi)) (Ioo (0 : ℝ) Real.pi) volume :=
      hNP_int_θ.congr_fun (fun θ _ => (hper_k θ).symm) measurableSet_Ioo
    have hind : Integrable ((Ioo (0 : ℝ) Real.pi).indicator (fun θ => g (θ + (k : ℝ) * Real.pi))) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hcomp
    have hshift := hind.comp_add_right (-(k : ℝ) * Real.pi)
    rw [← integrable_indicator_iff measurableSet_Ioo]
    refine hshift.congr (ae_of_all _ fun θ => ?_)
    dsimp only
    by_cases hθ : θ ∈ Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)
    · have hθ' : θ + -(k : ℝ) * Real.pi ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rw [indicator_of_mem hθ', indicator_of_mem hθ]
      congr 1; ring
    · have hθ' : θ + -(k : ℝ) * Real.pi ∉ Ioo (0 : ℝ) Real.pi := fun hm =>
        hθ ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [indicator_of_notMem hθ', indicator_of_notMem hθ]
  have hg_int_Ioo_phi : IntegrableOn (fun θ => g (θ + φ)) (Ioo (0 : ℝ) Real.pi) volume := by
    let k : ℤ := ⌊φ / Real.pi⌋
    have hk_le : (k : ℝ) * Real.pi ≤ φ := by
      have := 𝖔            (φ / Real.pi)
      rwa [le_div_iff₀ 𝓅          ] at this
    have hφ_lt : φ < ((k : ℝ) + 1) * Real.pi := by
      have := 𝕻                    (φ / Real.pi)
      rwa [div_lt_iff₀ 𝓅          ] at this
    have hsub : Ioo φ (φ + Real.pi) ⊆
        Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∪
        {((k : ℝ) + 1) * Real.pi} ∪
        Ioo (((k : ℝ) + 1) * Real.pi) (((k : ℝ) + 2) * Real.pi) := by
      intro x hx
      rcases lt_trichotomy x (((k : ℝ) + 1) * Real.pi) with h1 | rfl | h2
      · exact Or.inl (Or.inl ⟨by linarith [hx.1], h1⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨h2, by linarith [hx.2]⟩
    have hint_union : IntegrableOn g
        (Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∪
        {((k : ℝ) + 1) * Real.pi} ∪
        Ioo (((k : ℝ) + 1) * Real.pi) (((k : ℝ) + 2) * Real.pi)) volume := by
      have hsing : IntegrableOn g {((k : ℝ) + 1) * Real.pi} volume := by
        show Integrable g (volume.restrict {((k : ℝ) + 1) * Real.pi})
        rw [Measure.restrict_eq_zero.mpr (measure_singleton _)]
        exact integrable_zero_measure
      refine ((hg_int_shift k).union hsing).union ?_
      have h1 := hg_int_shift (k + 1)
      have hcast : (((k + 1 : ℤ) : ℝ) * Real.pi) = ((k : ℝ) + 1) * Real.pi := by push_cast; ring
      have hcast2 : ((((k + 1 : ℤ) : ℝ) + 1) * Real.pi) = ((k : ℝ) + 2) * Real.pi := by push_cast; ring
      rwa [hcast, hcast2] at h1
    have hint_phi : IntegrableOn g (Ioo φ (φ + Real.pi)) volume := hint_union.mono_set hsub
    have hind : Integrable ((Ioo φ (φ + Real.pi)).indicator g) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hint_phi
    have hshift := hind.comp_add_right φ
    rw [← integrable_indicator_iff measurableSet_Ioo]
    refine hshift.congr (ae_of_all _ fun θ => ?_)
    dsimp only
    by_cases hθ : θ ∈ Ioo (0 : ℝ) Real.pi
    · have hθ' : θ + φ ∈ Ioo φ (φ + Real.pi) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rw [indicator_of_mem hθ', indicator_of_mem hθ]
    · have hθ' : θ + φ ∉ Ioo φ (φ + Real.pi) := fun hm =>
        hθ ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [indicator_of_notMem hθ', indicator_of_notMem hθ]
  have hNQ_int_θ : IntegrableOn (fun θ => ∫ h : ℝ, NQ θ h) (Ioo (0 : ℝ) Real.pi) volume := by
    simp_rw [hNQ_inner]
    exact hg_int_Ioo_phi.const_mul r⁻¹
  refine ⟨hNQ_int_h, hNQ_int_θ, ?_⟩
  simp_rw [hNQ_inner]
  rw [integral_const_mul]
  have hint_shift_eq : ∫ θ in Ioo (0 : ℝ) Real.pi, g (θ + φ) = ∫ θ in Ioo (0 : ℝ) Real.pi, g θ := by
    have h1 : ∫ θ in Ioo (0 : ℝ) Real.pi, g (θ + φ) = ∫ θ in (0 : ℝ)..Real.pi, g (θ + φ) := by
      rw [intervalIntegral.integral_of_le 𝓅.le          , integral_Ioc_eq_integral_Ioo]
    have h2 : ∫ θ in Ioo (0 : ℝ) Real.pi, g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
      rw [intervalIntegral.integral_of_le 𝓅.le          , integral_Ioc_eq_integral_Ioo]
    rw [h1, h2, intervalIntegral.integral_comp_add_right, zero_add, add_comm Real.pi φ]
    simpa using hg_per.intervalIntegral_add_eq φ 0
  rw [hint_shift_eq, ← mul_assoc, mul_comm (1 / 2 : ℝ) r⁻¹, mul_assoc, hNP_eq, hr_inv]

theorem main_H1 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hn τ G σ hτ hGm hGd hσ
  dsimp only
  have hXn_monic : (X ^ n : ℂ[X]).Monic := 𝔙                      n
  have hXn_deg : (X ^ n : ℂ[X]).natDegree = n := 𝔈                          n
  obtain ⟨hXn_int_h, hXn_int_θ, hXn_eq⟩ :=
    crofton_Mb_Rset_eq (by omega) hτ hXn_monic hXn_deg hσ
  obtain ⟨hG_int_h, hG_int_θ, hG_eq⟩ :=
    crofton_Mb_Rset_eq (by omega) hτ hGm hGd hσ
  dsimp only at hXn_int_h hXn_int_θ hXn_eq hG_int_h hG_int_θ hG_eq
  have hsub_inner : ∀ θ : ℝ,
      (∫ h : ℝ,
        ((({x : ℝ | (X ^ n : ℂ[X]).eval (𝒞           ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}}).ncard : ℝ) -
         (({x : ℝ | G.eval (𝒞           ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}}).ncard : ℝ))) =
      (∫ h : ℝ, (({x : ℝ | (X ^ n : ℂ[X]).eval (𝒞           ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}}).ncard : ℝ)) -
      (∫ h : ℝ, (({x : ℝ | G.eval (𝒞           ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}}).ncard : ℝ)) :=
    fun θ => integral_sub (hXn_int_h θ) (hG_int_h θ)
  simp_rw [hsub_inner]
  rw [integral_sub hXn_int_θ hG_int_θ, mul_sub, mul_sub, hXn_eq, hG_eq]
  have hPXn : (1 : ℂ[X]) + C (2 * Complex.I * (τ : ℂ)) * (X ^ n : ℂ[X]).comp (C σ⁻¹ * X) =
      1 + X ^ n := by
    have h2iτ_ne : 2 * Complex.I * (τ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hτ.ne')
    rw [𝒻                  , 𝓆                , mul_pow, ← 𝔰               , ← mul_assoc,
      ← ę               , inv_pow, hσ, mul_inv_cancel₀ h2iτ_ne, Ě             , one_mul]
  rw [hPXn, lemniscateLength_one_add_X_pow (by omega)]

end
end OMA.Erdos114CroftonLemniscate

theorem Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_case1Proof :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.Erdos114CroftonLemniscate.main_H1

end OMACombCase1


namespace OMACombCase2


/-!
Proof of Erdos114.erdos_114.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2
(Algebraic partition R = Ib u Jr inside the Crofton functional D).
-/

namespace OMA.Erdos114R1H2R1H1R1H2R1H2R1H2R1H1R1H2

open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal Real

/- Section 1: Conjugated and Complexified Slice Polynomials -/

noncomputable def polyConj (p : ℂ[X]) : ℂ[X] :=
  p.map (starRingEnd ℂ)

lemma polyConj_eval (p : ℂ[X]) (z : ℂ) :
    (polyConj p).eval z = star (p.eval (star z)) := by
  unfold polyConj
  rw [𝔃                  ]
  have h1 : Polynomial.eval₂ (starRingEnd ℂ) z p =
      (starRingEnd ℂ) (p.eval ((starRingEnd ℂ) z)) := by
    induction p using 𝔊                        with
    | add p q hp hq => simp [eval₂_add, eval_add, map_add, hp, hq]
    | monomial n a =>
      simp only [eval₂_monomial, eval_monomial, map_mul, map_pow, RingHomCompTriple.comp_apply]
      congr 1
  simpa using h1

lemma polyConj_natDegree_le (p : ℂ[X]) : (polyConj p).natDegree ≤ p.natDegree :=
  𝖞                          

lemma polyConj_derivative (p : ℂ[X]) :
    (polyConj p).derivative = polyConj p.derivative := by
  unfold polyConj
  exact č                         p (starRingEnd ℂ)

noncomputable def rotPoly (G : ℂ[X]) (θ : ℝ) : ℂ[X] :=
  G.comp (C (𝒞           ((θ : ℂ) * Complex.I)) * X)

lemma rotPoly_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).eval z = G.eval (𝒞           ((θ : ℂ) * Complex.I) * z) := by
  simp [rotPoly, eval_comp]

lemma rotPoly_natDegree_le (G : ℂ[X]) (θ : ℝ) : (rotPoly G θ).natDegree ≤ G.natDegree := by
  unfold rotPoly
  calc (G.comp (C (𝒞           ((θ : ℂ) * Complex.I)) * X)).natDegree
      ≤ G.natDegree * (C (𝒞           ((θ : ℂ) * Complex.I)) * X).natDegree :=
        𝒿                           
    _ ≤ G.natDegree * 1 := by
        apply 𝓔                  
        exact (𝒬                             _ _).trans (by simp)
    _ = G.natDegree := 𝕔           _

lemma rotPoly_derivative_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).derivative.eval z =
      𝒞           ((θ : ℂ) * Complex.I) * G.derivative.eval (𝒞           ((θ : ℂ) * Complex.I) * z) := by
  unfold rotPoly
  rw [Ď                         , eval_mul, eval_comp]
  simp only [Đ                          , 𝕒                      , mul_one, eval_C, eval_mul, eval_X]

noncomputable def slicePolyC (G : ℂ[X]) (θ h : ℝ) : ℂ[X] :=
  C ((2 * Complex.I)⁻¹) *
    ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I)) -
      (polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I)))

lemma slicePolyC_eval (G : ℂ[X]) (θ h : ℝ) (w : ℂ) :
    (slicePolyC G θ h).eval w =
      (G.eval (𝒞           ((θ : ℂ) * Complex.I) * (w + (h : ℂ) * Complex.I)) -
        star (G.eval (𝒞           ((θ : ℂ) * Complex.I) * (star w + (h : ℂ) * Complex.I)))) /
        (2 * Complex.I) := by
  unfold slicePolyC
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, rotPoly_eval, polyConj_eval,
    div_eq_inv_mul]
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  simp [star_sub, star_mul, 𝓶                  , 𝕐             ]
  ring

lemma slicePolyC_eval_real (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyC G θ h).eval (x : ℂ) =
      ((G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im : ℂ) := by
  rw [slicePolyC_eval]
  have hstar : star (x : ℂ) = (x : ℂ) := 𝓶                   x
  rw [hstar]
  set z := G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
  have him : (z.im : ℂ) = (z - star z) / (2 * Complex.I) := by
    rw [𝓵               , 𝖀               ]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    field_simp [h2I]
    push_cast; ring
  exact him.symm

lemma slicePolyC_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyC G θ h).natDegree ≤ G.natDegree := by
  unfold slicePolyC
  refine (𝒬                             _ _).trans ?_
  refine (𝔹                           _ _).trans ?_
  apply max_le
  · calc ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I))).natDegree
        ≤ (rotPoly G θ).natDegree * (X + C ((h : ℂ) * Complex.I)).natDegree :=
          𝒿                           
      _ ≤ G.natDegree * 1 := by
          apply 𝕠              (rotPoly_natDegree_le G θ)
          rw [𝓥                           ]
      _ = G.natDegree := 𝕔           _
  · calc ((polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I))).natDegree
        ≤ (polyConj (rotPoly G θ)).natDegree * (X - C ((h : ℂ) * Complex.I)).natDegree :=
          𝒿                           
      _ ≤ G.natDegree * 1 := by
          apply 𝕠              ((polyConj_natDegree_le _).trans (rotPoly_natDegree_le G θ))
          rw [ā                           ]
      _ = G.natDegree := 𝕔           _

lemma slicePolyC_add (G₁ G₂ : ℂ[X]) (θ h : ℝ) :
    slicePolyC (G₁ + G₂) θ h = slicePolyC G₁ θ h + slicePolyC G₂ θ h := by
  apply 𝔩                
  intro w
  simp only [eval_add, slicePolyC_eval, star_add]
  ring

noncomputable def slicePolyR (G : ℂ[X]) (θ h : ℝ) : ℝ[X] :=
  ∑ j ∈ 𝒢            (G.natDegree + 1),
    C (((slicePolyC G θ h).coeff j).re) * X ^ j

lemma slicePolyC_coeff_im_zero (G : ℂ[X]) (θ h : ℝ) (j : ℕ) :
    ((slicePolyC G θ h).coeff j).im = 0 := by
  have hconj : polyConj (slicePolyC G θ h) = slicePolyC G θ h := by
    apply 𝔩                
    intro w
    rw [polyConj_eval, slicePolyC_eval, slicePolyC_eval]
    simp only [star_div₀, star_sub, star_mul, star_star]
    simp only [𝓵               , map_ofNat, 𝕐             ]
    ring
  have hc := congrArg (fun p : ℂ[X] => p.coeff j) hconj
  simp only [polyConj, 𝓋                   ] at hc
  have him := congrArg 𝖐          hc
  simp only [𝖄              ] at him
  linarith

lemma slicePolyR_map (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).map (algebraMap ℝ ℂ) = slicePolyC G θ h := by
  ext j
  rw [𝓋                   ]
  unfold slicePolyR
  rw [𝓱                         ]
  simp only [𝓍                           ]
  by_cases hj : j < G.natDegree + 1
  · rw [𝕭                    j]
    · simp only [↓reduceIte]
      apply 𝓺          
      · simp
      · simp [slicePolyC_coeff_im_zero]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hnot; exact absurd (𝒪.mpr                hj) hnot
  · rw [𝓊                 ]
    · simp only [map_zero]
      symm
      exact 𝒦                                       
        (lt_of_le_of_lt (slicePolyC_natDegree_le G θ h) (by omega))
    · intro b hb
      have hb' : b < G.natDegree + 1 := 𝒪.mp                hb
      simp [show j ≠ b by omega]

lemma slicePolyR_eval (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyR G θ h).eval x =
      (G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  have h1 : (((slicePolyR G θ h).eval x : ℝ) : ℂ) = (slicePolyC G θ h).eval (x : ℂ) := by
    rw [← slicePolyR_map G θ h, 𝔃                  ]
    simpa using (Polynomial.hom_eval₂ (slicePolyR G θ h) (RingHom.id ℝ) (algebraMap ℝ ℂ) x)
  rw [slicePolyC_eval_real] at h1
  exact 𝓌                        h1

lemma slicePolyR_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).natDegree ≤ G.natDegree := by
  have h1 := slicePolyR_map G θ h
  rw [← 𝓨                                        (algebraMap ℝ ℂ).injective, h1]
  exact slicePolyC_natDegree_le G θ h

lemma slicePolyR_leading_coeff {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (θ h : ℝ) :
    (slicePolyR G θ h).coeff n = 𝒩        ((n : ℝ) * θ) := by
  have hmap := congrArg (fun p : ℂ[X] => p.coeff n) (slicePolyR_map G θ h)
  rw [𝓋                   ] at hmap
  have h1 : (((slicePolyR G θ h).coeff n : ℝ) : ℂ) = (slicePolyC G θ h).coeff n := by
    simpa using hmap
  -- Compute coeff n of rotPoly G θ
  have hrot_coeff : (rotPoly G θ).coeff n = 𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) := by
    unfold rotPoly
    have hG_split : G = X ^ n + ∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j := by
      conv_lhs => rw [𝒽                                   G]
      rw [hdG, 𝓀                    , ← hdG, hG.coeff_natDegree, map_one, one_mul, add_comm]
    rw [hG_split, 𝕦                  , 𝒻                  , 𝓆                ,
      𝔞                   , mul_pow, ← 𝔰               , 𝓍                           ]
    simp only [↓reduceIte]
    have hlow : ((∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).comp
        (C (𝒞           ((θ : ℂ) * Complex.I)) * X)).natDegree < n ∨ n = 0 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr rfl
      · left
        have hsum_deg : (∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).natDegree < n := by
          have hle_nm1 : (∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).natDegree ≤ n - 1 :=
            𝓉                                        _ _ fun j hj =>
              (𝒶                                   _ _).trans (by have := 𝒪.mp                hj; omega)
          omega
        calc ((∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).comp
              (C (𝒞           ((θ : ℂ) * Complex.I)) * X)).natDegree
            ≤ (∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).natDegree *
                (C (𝒞           ((θ : ℂ) * Complex.I)) * X).natDegree :=
              𝒿                           
          _ ≤ (∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).natDegree * 1 := by
              apply 𝓔                  
              exact (𝒬                             _ _).trans (by simp)
          _ < n := by simpa using hsum_deg
    have hzero : ((∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).comp
        (C (𝒞           ((θ : ℂ) * Complex.I)) * X)).coeff n = 0 := by
      rcases hlow with hlt | rfl
      · exact 𝒦                                        hlt
      · simp
    rw [hzero, add_zero, ← 𝔇                  ]
    congr 1; ring
  -- Shift by ± C (h * I) preserves the top coeff n for a polynomial of degree ≤ n
  have hshift_coeff : ∀ (P : ℂ[X]) (a : ℂ), P.natDegree ≤ n →
      (P.comp (X + C a)).coeff n = P.coeff n := by
    intro P a hPn
    conv_lhs => rw [𝒽                                   P]
    rw [𝕣                  , 𝓱                         ]
    have hle : P.natDegree + 1 ≤ n + 1 := Nat.add_le_add_right hPn 1
    by_cases hlt : P.natDegree < n
    · rw [𝓊                 , 𝒦                                        hlt]
      intro j hj
      have hjlt : j < n := lt_of_lt_of_le (𝒪.mp                hj) (𝔚                 (by omega))
      rw [𝓛                  , 𝓪                , 𝒻                  , 𝓆                ]
      apply 𝒦                                       
      calc (C (P.coeff j) * (X + C a) ^ j).natDegree
          ≤ ((X + C a) ^ j).natDegree := 𝒬                             _ _
        _ ≤ j * (X + C a).natDegree := 𝓫                          
        _ ≤ j * 1 := 𝓔                   j ((𝓃                           _ _).trans (by simp))
        _ < n := by omega
    · have heq : P.natDegree = n := by omega
      rw [heq, 𝓀                    ]
      have hsum0 : ∑ x ∈ 𝒢            n, ((C (P.coeff x) * X ^ x).comp (X + C a)).coeff n = 0 := by
        apply 𝓊                 
        intro j hj
        have hjlt : j < n := 𝒪.mp                hj
        rw [𝓛                  , 𝓪                , 𝒻                  , 𝓆                ]
        apply 𝒦                                       
        calc (C (P.coeff j) * (X + C a) ^ j).natDegree
            ≤ ((X + C a) ^ j).natDegree := 𝒬                             _ _
          _ ≤ j * (X + C a).natDegree := 𝓫                          
          _ ≤ j * 1 := 𝓔                   j ((𝓃                           _ _).trans (by simp))
          _ < n := by omega
      rw [hsum0, zero_add, 𝓛                  , 𝓪                , 𝒻                  ,
        𝓆                , 𝓻                     ]
      have hmon : (X + C a).Monic := 𝕌                        a
      have hpow_mon : ((X + C a) ^ n).Monic := hmon.pow n
      have hpow_deg : ((X + C a) ^ n).natDegree = n := by
        rw [hmon.natDegree_pow, 𝓥                           , mul_one]
      have hcn : ((X + C a) ^ n).coeff n = 1 := by
        simpa [hpow_deg] using hpow_mon.coeff_natDegree
      rw [hcn, mul_one]
  have hrot_deg : (rotPoly G θ).natDegree ≤ n := (rotPoly_natDegree_le G θ).trans hdG.le
  have hc1 := hshift_coeff (rotPoly G θ) ((h : ℂ) * Complex.I) hrot_deg
  have hc2 := hshift_coeff (polyConj (rotPoly G θ)) (-((h : ℂ) * Complex.I))
    ((polyConj_natDegree_le _).trans hrot_deg)
  have hsub_eq : X - C ((h : ℂ) * Complex.I) = X + C (-((h : ℂ) * Complex.I)) := by
    simp [sub_eq_add_neg]
  rw [slicePolyC, 𝓻                     , 𝕜                   , hsub_eq, hc1, hc2] at h1
  have hpc : (polyConj (rotPoly G θ)).coeff n = star ((rotPoly G θ).coeff n) := by
    simp [polyConj]
  rw [hpc, hrot_coeff] at h1
  have hsin : (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) -
      star (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I))) =
      2 * Complex.I * (𝒩        ((n : ℝ) * θ) : ℂ) := by
    rw [𝓵               , 𝖀               ]
    have him : (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I)).im = 𝒩        ((n : ℝ) * θ) := by
      have : (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, 𝕍                          ]
    rw [him]
    push_cast; ring
  rw [hsin] at h1
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
  have h1' : (((slicePolyR G θ h).coeff n : ℝ) : ℂ) = (𝒩        ((n : ℝ) * θ) : ℂ) := by
    rw [h1]
    field_simp [h2I]
  exact 𝓌                        h1'

lemma slicePolyR_natDegree_eq {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    {θ : ℝ} (hsin : 𝒩        ((n : ℝ) * θ) ≠ 0) (h : ℝ) :
    (slicePolyR G θ h).natDegree = n := by
  apply 𝖟                                             
  · exact (slicePolyR_natDegree_le G θ h).trans hdG.le
  · rw [slicePolyR_leading_coeff G hG hdG θ h]; exact hsin


lemma real_poly_roots_card_le (p : ℝ[X]) (hp : p ≠ 0) :
    ({x : ℝ | p.eval x = 0}).Finite ∧ ({x : ℝ | p.eval x = 0}).ncard ≤ p.natDegree := by
  have hfin : ({x : ℝ | p.eval x = 0}).Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [𝓇             , 𝓗                    , 𝓂                    hp]
    exact hx
  refine ⟨hfin, ?_⟩
  rw [𝕢                          _ hfin]
  calc (hfin.toFinset).card ≤ p.roots.toFinset.card := by
        apply 𝕱                  
        intro x hx
        rw [𝔔                      ] at hx
        rw [𝓗                    , 𝓂                    hp]
        exact hx
    _ ≤ p.roots.card := 𝕓                         _
    _ ≤ p.natDegree := 𝕙                      p

/-- If a real polynomial `p` of degree `n ≥ 1` has `n` sign-alternating points `t_0 < ... < t_{n-1}`
plus matching leading sign, or simply `n + 1` strictly increasing points where `p` alternates signs,
then `p` has `n` distinct real roots. -/
lemma real_poly_n_roots_of_sign_changes {n : ℕ} (hn : 1 ≤ n) (p : ℝ[X]) (hdeg : p.natDegree = n)
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (hsign : ∀ i : Fin n, p.eval (t i.castSucc) * p.eval (t i.succ) < 0) :
    ({x : ℝ | p.eval x = 0}).ncard = n := by
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hroot : ∀ i : Fin n, ∃ x ∈ Set.Ioo (t i.castSucc) (t i.succ), p.eval x = 0 := by
    intro i
    have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
    have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc (t i.castSucc) (t i.succ)) :=
      p.continuous.continuousOn
    have hprod := hsign i
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hprod)) with h1 | h1
    · have h2 : 0 < p.eval (t i.succ) := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (p.eval (t i.castSucc)) (p.eval (t i.succ)) := ⟨h1.le, h2.le⟩
      obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc hlt.le hcont hmem
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun he => by rw [← he] at hx0; linarith),
        lt_of_le_of_ne hxIcc.2 (fun he => by rw [he] at hx0; linarith)⟩, hx0⟩
    · have h2 : p.eval (t i.succ) < 0 := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (p.eval (t i.succ)) (p.eval (t i.castSucc)) := ⟨h2.le, h1.le⟩
      obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc' hlt.le hcont hmem
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun he => by rw [← he] at hx0; linarith),
        lt_of_le_of_ne hxIcc.2 (fun he => by rw [he] at hx0; linarith)⟩, hx0⟩
  choose r hrIoo hr0 using hroot
  have hinj : 𝒴                  r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : t i.succ ≤ t j.castSucc := ht.monotone (by
        change i.val + 1 ≤ j.val; exact hlt)
      linarith [(hrIoo i).2, (hrIoo j).1]
    · have hle : t j.succ ≤ t i.castSucc := ht.monotone (by
        change j.val + 1 ≤ i.val; exact hgt)
      linarith [(hrIoo j).2, (hrIoo i).1]
  have hle : ({x : ℝ | p.eval x = 0}).ncard ≤ n := by
    rw [← hdeg]; exact (real_poly_roots_card_le p hp0).2
  have hge : n ≤ ({x : ℝ | p.eval x = 0}).ncard := by
    have hsub : 𝔐         r ⊆ {x : ℝ | p.eval x = 0} := by
      rintro _ ⟨i, rfl⟩; exact hr0 i
    have hcard_range : (𝔐         r).ncard = n := by
      rw [𝕚                            hinj, 𝖓           ]
    rw [← hcard_range]
    exact 𝓮                  hsub (real_poly_roots_card_le p hp0).1
  exact le_antisymm hle hge

/-- Uniform compact support in `h`: for monic `G` of degree `n ≥ 1`, let
`R₀ = 2 + ∑ j < n, ‖G.coeff j‖`. Whenever `sin (n * θ) ≠ 0` and `|h| ≥ R₀`,
`slicePolyR G θ h` has `n` distinct real roots. -/
lemma slicePolyR_uniform_full_roots {n : ℕ} (hn : 1 ≤ n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) {θ : ℝ} (hsin : 𝒩        ((n : ℝ) * θ) ≠ 0) {h : ℝ}
    (hh : 2 + ∑ j ∈ 𝒢            n, ‖G.coeff j‖ ≤ |h|) :
    ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard = n := by
  -- Use n+1 angles α_k in (0, π) where sin(nθ + nα) alternates sign!
  -- Wait: if sin(nθ) ≠ 0, choose an offset φ ∈ (0, π) with n*θ ≡ φ (mod π) or directly find
  -- k₀ ∈ ℤ such that k₀ * π < n * θ < (k₀ + 1) * π.
  -- For j = 0..n-1, let β_j = ((k₀ + j) * π + π / 2 - n * θ) / n!
  -- Check: for j = 0..n-1, β_j ∈ (0, π)?Wait:
  --   k₀*π + π/2 - n*θ could be negative if n*θ > k₀*π + π/2!
  -- Instead, let m₀ = ⌊(n*θ - π/2) / π⌋ + 1 = ⌈(n*θ - π/2) / π⌉ (or strictly > n*θ - π/2):
  -- Actually: let m₀ = Int.floor ((n * θ) / π)!
  -- Then m₀ * π < n * θ < (m₀ + 1) * π (strict since sin(n*θ) ≠ 0!).
  -- Set γ_j = (m₀ + 1 + j) * π - π / 2? Check:
  --   For j = 0: γ_0 = m₀*π + π/2. Could be < n*θ!
  -- Set m₁ = Int.floor ((n * θ) / π - 1 / 2) + 1:
  --   Then n*θ - π/2 < m₁*π ≤ n*θ + π/2, i.e., n*θ < (m₁ + 1/2)*π ≤ n*θ + π!
  -- Better: let m₁ = Int.floor ((n * θ) / π + 1 / 2):
  --   Then m₁*π - π/2 ≤ n*θ < m₁*π + π/2.
  --   So for j = 0..n-1, ψ_j := (m₁ + j) * π + π/2 satisfies:
  --     0 < ψ_0 - n*θ ≤ π, and for j = n - 1: ψ_{n-1} - n*θ = (ψ_0 - n*θ) + (n - 1)*π ≤ n*π!
  --   If ψ_0 - n*θ < π, ALL n angles α_j = (ψ_j - n*θ) / n lie STRICTLY in (0, π)!
  --   If ψ_0 - n*θ = π, then n*θ = (m₁ - 1/2)*π, so sin(n*θ) = ±1, and the n-1 angles
  --     α_j = (j + 1) * π / n (j = 0..n-2) give sin(n*θ + n*α_j) = (-1)^{j+1} * sin(n*θ)
  --     AND we take two extreme points ±X_big for the two ends!
  -- EVEN SIMPLER: ALWAYS take the n-1 interior rays + two extreme points ±X_big?!
  -- Wait: if sin(nθ + nα_j) = (-1)^j * s for j = 0..n-1, AND we add ONE extra extreme point
  -- (either -X_big or +X_big), let's check both cases in one uniform way:
  -- For ANY real polynomial p of degree n with leading coeff L = sin(nθ) ≠ 0:
  --   for X_big huge, sign(p(X_big)) = sign(L) and sign(p(-X_big)) = (-1)^n * sign(L)!
  -- And on (0, π), as α increases from 0 to π, x(α) = h * cot(α) runs from +∞ to -∞ (if h > 0)
  -- or -∞ to +∞ (if h < 0)!
  -- Specifically, pick ANY n - 1 or n angles in (0, π):
  -- Let m₀ := Int.floor ((n : ℝ) * θ / Real.pi).
  -- Since sin(n*θ) ≠ 0, m₀ * π < n * θ < (m₀ + 1) * π!
  -- Look at the n-1 points α_j := ((m₀ + 1 + j) * π - n * θ) / n? No, sin = 0 there!
  -- Look at the n-1 midpoints where sin = ±1:
  --   At α = 0+: n*θ ∈ (m₀*π, (m₀+1)*π), so sign(sin(n*θ)) = (-1)^{m₀}!
  --   At α_j := ((m₀ + 1 + j) * π + π / 2 - n * θ) / n for j = 0, ..., n - 2:
  --     Check 0 < α_j < π:
  --       Numerator for j = 0: (m₀ + 1)*π + π/2 - n*θ > π/2 > 0!
  --       Numerator for j = n - 2: (m₀ + n - 1)*π + π/2 - n*θ < (n - 1)*π + π/2 < n*π!
  --     AND sin(n*θ + n*α_j) = sin((m₀ + 1 + j)*π + π/2) = (-1)^{m₀ + 1 + j}!
  --   At α = π-: n*θ + n*π ∈ ((m₀ + n)*π, (m₀ + n + 1)*π), sign = (-1)^{m₀ + n}!
  -- CHECK ALL n + 1 SIGNS FROM α = 0+ THROUGH α_0, ..., α_{n-2} TO α = π-!!
  --   α = 0+   : (-1)^{m₀}
  --   α_0      : (-1)^{m₀ + 1}
  --   α_1      : (-1)^{m₀ + 2}
  --   ...
  --   α_{n-2}  : (-1)^{m₀ + n - 1}
  --   α = π-   : (-1)^{m₀ + n}
  -- EVERY SINGLE CONSECUTIVE PAIR HAS OPPOSITE SIGN, FOR EVERY SINGLE θ WITH sin(n*θ) ≠ 0, ZERO CASE SPLIT!!
  have hn_pos : (0 : ℝ) < (n : ℝ) := 𝓭.mpr            (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := 𝓅          
  have hh_pos : 0 < |h| := by
    have : 0 ≤ ∑ j ∈ 𝒢            n, ‖G.coeff j‖ := 𝓼                 fun _ _ => norm_nonneg _
    linarith
  have hh_ne : h ≠ 0 := abs_pos.mp hh_pos
  -- Core estimate: for any z = e^{iθ}(x + ih) with |z| ≥ R₀, |G(z) - z^n| < |z|^n
  have htail : ∀ z : ℂ, 2 + ∑ j ∈ 𝒢            n, ‖G.coeff j‖ ≤ ‖z‖ →
      ‖G.eval z - z ^ n‖ < ‖z‖ ^ n := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := by
      have : 0 ≤ ∑ j ∈ 𝒢            n, ‖G.coeff j‖ := 𝓼                 fun _ _ => norm_nonneg _
      linarith
    have hsplit : G.eval z - z ^ n = ∑ j ∈ 𝒢            n, G.coeff j * z ^ j := by
      conv_lhs => rw [𝔀                           ]
      rw [hdG, 𝓀                    , ← hdG, hG.coeff_natDegree, one_mul, add_sub_cancel_right]
    rw [hsplit]
    calc ‖∑ j ∈ 𝒢            n, G.coeff j * z ^ j‖
        ≤ ∑ j ∈ 𝒢            n, ‖G.coeff j * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ 𝒢            n, ‖G.coeff j‖ * ‖z‖ ^ j := by
          apply 𝓢                rfl; intro j _; rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ 𝒢            n, ‖G.coeff j‖ * ‖z‖ ^ (n - 1) := by
          apply 𝓎                ; intro j hj
          have hjle : j ≤ n - 1 := by have := 𝒪.mp                hj; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hjle) (norm_nonneg _)
      _ = (∑ j ∈ 𝒢            n, ‖G.coeff j‖) * ‖z‖ ^ (n - 1) := (𝔦              _ _ _).symm
      _ < ‖z‖ * ‖z‖ ^ (n - 1) := by
          apply mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
      _ = ‖z‖ ^ n := by rw [← pow_succ', show n - 1 + 1 = n by omega]
  -- Define m₀ = floor(n*θ / π)
  let m₀ : ℤ := Int.floor ((n : ℝ) * θ / Real.pi)
  have hm₀_le : (m₀ : ℝ) * Real.pi ≤ (n : ℝ) * θ := by
    have := 𝖔            ((n : ℝ) * θ / Real.pi)
    exact (le_div_iff₀ hpi_pos).mp this
  have hm₀_lt : (m₀ : ℝ) * Real.pi < (n : ℝ) * θ := by
    refine lt_of_le_of_ne hm₀_le ?_
    intro heq
    apply hsin
    rw [← heq, 𝕺                  ]
  have hm₀_hi : (n : ℝ) * θ < ((m₀ : ℝ) + 1) * Real.pi := by
    have := 𝕻                    ((n : ℝ) * θ / Real.pi)
    exact (div_lt_iff₀ hpi_pos).mp this
  -- Define the n-1 interior angles α_j ∈ (0, π)
  let α : Fin (n - 1) → ℝ := fun j =>
    (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 - (n : ℝ) * θ) / (n : ℝ)
  have hα_pos : ∀ j : Fin (n - 1), 0 < α j := by
    intro j
    apply div_pos _ hn_pos
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := 𝒷               _
    push_cast
    nlinarith
  have hα_lt_pi : ∀ j : Fin (n - 1), α j < Real.pi := by
    intro j
    rw [div_lt_iff₀ hn_pos]
    have hjle : (j : ℝ) ≤ (n : ℝ) - 2 := by
      have : j.val + 1 ≤ n - 1 := j.isLt
      have : (j.val : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show j.val + 2 ≤ n by omega)
      linarith
    push_cast
    nlinarith
  have hα_mono : StrictMono α := by
    intro i j hij
    apply div_lt_div_of_pos_right _ hn_pos
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    push_cast
    nlinarith
  -- At x_j = |h| * cot(α_j) (if h > 0) or -|h| * cot(α_j) (if h < 0), check sign of slicePolyR!
  -- Wait: for h > 0, x + i*h = (h / sin α) * e^{i α} when x = h * cos α / sin α!
  -- For h < 0, x + i*h = (-h / sin α) * e^{-i α} when x = (-h) * cos α / sin α?
  -- Wait: better! If h < 0, set x = h * cos α / sin α = -|h| * cot α:
  --   x + i*h = (|h| / sin α) * (-cos α - i sin α) = (|h| / sin α) * e^{i(α + π)}!
  --   So (x + i*h)^n = (|h| / sin α)^n * e^{i n α} * (-1)^n!
  --   That multiplies ALL signs by (-1)^n — which STILL alternates!
  --   AND as α increases in (0, π), cot(α) strictly decreases!
  --   So if h > 0, h * cot(α) strictly decreases; if h < 0, h * cot(α) strictly increases!
  let xpt : Fin (n - 1) → ℝ := fun j => h * (𝔾        (α j) / 𝒩        (α j))
  have hxpt_sign : ∀ j : Fin (n - 1),
      0 < (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) *
        (slicePolyR G θ h).eval (xpt j) := by
    intro j
    have hsinα : 0 < 𝒩        (α j) := 𝓑                            (hα_pos j) (hα_lt_pi j)
    let r : ℝ := |h| / 𝒩        (α j)
    have hr_pos : 0 < r := div_pos hh_pos hsinα
    have hr_ge : 2 + ∑ k ∈ 𝒢            n, ‖G.coeff k‖ ≤ r := by
      have hs1 : 𝒩        (α j) ≤ 1 := œ               _
      exact hh.trans (le_div_iff₀ hsinα |>.mpr (mul_le_of_le_one_right hh_pos.le hs1))
    set z : ℂ := 𝒞           ((θ : ℂ) * Complex.I) * ((xpt j : ℂ) + (h : ℂ) * Complex.I)
    have hz_eq : z = (if h < 0 then (-1 : ℂ) else 1) * (r : ℂ) *
        𝒞           (((θ + α j : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z, xpt, r]
      have hfactor : ((h * (𝔾        (α j) / 𝒩        (α j)) : ℝ) : ℂ) + (h : ℂ) * Complex.I =
          (if h < 0 then (-1 : ℂ) else 1) * ((|h| / 𝒩        (α j) : ℝ) : ℂ) *
            𝒞           ((α j : ℂ) * Complex.I) := by
        have hsne : (𝒩        (α j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinα.ne'
        split_ifs with hneg
        · rw [abs_of_neg hneg]; push_cast
          rw [𝔲                , ← 𝔯                 , ← 𝔮                 ]
          field_simp [hsne]
        · rw [abs_of_nonneg (not_lt.mp hneg)]; push_cast
          rw [𝔲                , ← 𝔯                 , ← 𝔮                 ]
          field_simp [hsne]
      rw [hfactor]
      have hexp : 𝒞           ((θ : ℂ) * Complex.I) * 𝒞           ((α j : ℂ) * Complex.I) =
          𝒞           (((θ + α j : ℝ) : ℂ) * Complex.I) := by
        rw [← 𝓁              ]; congr 1; push_cast; ring
      linear_combination ((if h < 0 then (-1 : ℂ) else 1) * ((|h| / 𝒩        (α j) : ℝ) : ℂ)) * hexp
    have hz_norm : ‖z‖ = r := by
      rw [hz_eq, norm_mul, norm_mul, 𝒯                            , mul_one,
        𝓯                , 𝓘               , abs_of_pos hr_pos]
      split_ifs <;> simp
    have hzn_im : (z ^ n).im =
        (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) * r ^ n := by
      rw [hz_eq, mul_pow, mul_pow, ← 𝔇                  ]
      have hang : (n : ℂ) * (((θ + α j : ℝ) : ℂ) * Complex.I) =
          ((((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [α]
        push_cast
        have hne : (n : ℂ) ≠ 0 := 𝓦.mpr                (by omega)
        field_simp [hne]
        ring
      rw [hang, 𝔲                , ← 𝔯                 , ← 𝔮                 ]
      have hsin_val : 𝒩        (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2) =
          (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
        rw [ŕ                      , ŝ                  ]
      have hcos_val : 𝔾        (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2) = 0 := by
        rw [Ş                      , 𝕺                  , neg_zero]
      rw [hcos_val, hsin_val, ĭ                  , zero_add]
      split_ifs with hneg
      · have heq : ((-1 : ℂ) ^ n * (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I)).im =
            (-1 : ℝ) ^ n * r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
          have : (-1 : ℂ) ^ n * (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I) =
              ((((-1 : ℝ) ^ n * r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, 𝔣             , 𝔒                , 𝔓                , 𝖋           , 𝖌           ]
          ring
        rw [heq]; ring
      · simp only [one_pow, one_mul, pow_zero]
        have heq : ((r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I)).im =
            r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
          have : (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I) =
              (((r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, 𝔣             , 𝔒                , 𝔓                , 𝖋           , 𝖌           ]
          ring
        rw [heq]; ring
    have hdiff : |(slicePolyR G θ h).eval (xpt j) - (z ^ n).im| < r ^ n := by
      rw [slicePolyR_eval]
      change |(G.eval z).im - (z ^ n).im| < r ^ n
      rw [← ī             ]
      calc |(G.eval z - z ^ n).im| ≤ ‖G.eval z - z ^ n‖ := 𝓓                      _
        _ < ‖z‖ ^ n := htail z (by rw [hz_norm]; exact hr_ge)
        _ = r ^ n := by rw [hz_norm]
    set sg : ℝ := (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ))
    have hsg_sq : sg * sg = 1 := by
      dsimp only [sg]
      have h1 : ((-1 : ℝ) ^ (if h < 0 then n else 0)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h2 : ((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ))) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
        norm_num
      nlinarith
    have hsg_abs : |sg| = 1 := by
      have : |sg| ^ 2 = 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg sg]
    have hprod_diff : |sg * (slicePolyR G θ h).eval (xpt j) - r ^ n| < r ^ n := by
      have heq : sg * (slicePolyR G θ h).eval (xpt j) - r ^ n =
          sg * ((slicePolyR G θ h).eval (xpt j) - (z ^ n).im) := by
        have hzn' : (z ^ n).im = sg * r ^ n := hzn_im
        rw [hzn']
        calc sg * (slicePolyR G θ h).eval (xpt j) - r ^ n
            = sg * (slicePolyR G θ h).eval (xpt j) - (sg * sg) * r ^ n := by rw [hsg_sq, one_mul]
          _ = sg * ((slicePolyR G θ h).eval (xpt j) - sg * r ^ n) := by ring
      rw [heq, abs_mul, hsg_abs, one_mul]
      exact hdiff
    linarith [(abs_lt.mp hprod_diff).1]
  -- Also find a huge X > max |xpt j| where slicePolyR(±X) has the leading-term sign!
  let p := slicePolyR G θ h
  have hp_deg : p.natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h
  have hp_lead : p.leadingCoeff = 𝒩        ((n : ℝ) * θ) := by
    rw [𝓷                      , hp_deg, slicePolyR_leading_coeff G hG hdG θ h]
  have hlead_sign : 0 < (-1 : ℝ) ^ m₀ * 𝒩        ((n : ℝ) * θ) := by
    have h1 : 𝒩        ((n : ℝ) * θ) = (-1 : ℝ) ^ m₀ * 𝒩        ((n : ℝ) * θ - (m₀ : ℝ) * Real.pi) := by
      have : (n : ℝ) * θ = ((n : ℝ) * θ - (m₀ : ℝ) * Real.pi) + (m₀ : ℝ) * Real.pi := by ring
      conv_lhs => rw [this]
      rw [ŗ                      , mul_comm]
    rw [h1, ← mul_assoc]
    have hsq : ((-1 : ℝ) ^ m₀) * ((-1 : ℝ) ^ m₀) = 1 := by
      have : ((-1 : ℝ) ^ m₀) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
      nlinarith
    rw [hsq, one_mul]
    exact 𝓑                            (by linarith) (by linarith)
  -- Pick X large enough that X > |xpt j| for all j, and leading term dominates at ±X!
  let M_pts : ℝ := 1 + ∑ j : Fin (n - 1), |xpt j|
  have hM_pts : ∀ j : Fin (n - 1), |xpt j| < M_pts := by
    intro j
    have hle : |xpt j| ≤ ∑ i : Fin (n - 1), |xpt i| :=
      𝕮                    (f := fun i => |xpt i|) (fun _ _ => abs_nonneg _) (𝒹               j)
    linarith
  let X : ℝ := max M_pts (1 + (1 + ∑ j ∈ 𝒢            n, |p.coeff j|) / |𝒩        ((n : ℝ) * θ)|)
  have hX_gt : ∀ j : Fin (n - 1), |xpt j| < X := fun j => lt_of_lt_of_le (hM_pts j) (le_max_left _ _)
  have hX_pos : 1 ≤ X := le_trans (by
    have : 0 ≤ ∑ j : Fin (n - 1), |xpt j| := 𝓼                 fun _ _ => abs_nonneg _
    linarith) (le_max_left _ _)
  have hX_dom : ∀ u : ℝ, |u| = X → |p.eval u - 𝒩        ((n : ℝ) * θ) * u ^ n| <
      |𝒩        ((n : ℝ) * θ)| * X ^ n := by
    intro u hu
    have hsplit : p.eval u - 𝒩        ((n : ℝ) * θ) * u ^ n =
        ∑ j ∈ 𝒢            n, p.coeff j * u ^ j := by
      conv_lhs =>
        arg 1
        rw [𝔀                           , hp_deg, 𝓀                    ,
          ← hp_deg, ← 𝓷                      , hp_lead, hp_deg]
      ring
    rw [hsplit]
    have hX_bd : (1 + ∑ j ∈ 𝒢            n, |p.coeff j|) / |𝒩        ((n : ℝ) * θ)| < X := by
      have := le_max_right M_pts
        (1 + (1 + ∑ j ∈ 𝒢            n, |p.coeff j|) / |𝒩        ((n : ℝ) * θ)|)
      linarith
    have hsin_pos : 0 < |𝒩        ((n : ℝ) * θ)| := abs_pos.mpr hsin
    have hmul : 1 + ∑ j ∈ 𝒢            n, |p.coeff j| < |𝒩        ((n : ℝ) * θ)| * X := by
      rw [div_lt_iff₀ hsin_pos] at hX_bd; linarith
    calc |∑ j ∈ 𝒢            n, p.coeff j * u ^ j|
        ≤ ∑ j ∈ 𝒢            n, |p.coeff j * u ^ j| := ŏ                         _ _
      _ = ∑ j ∈ 𝒢            n, |p.coeff j| * X ^ j := by
          apply 𝓢                rfl; intro j _; rw [abs_mul, abs_pow, hu]
      _ ≤ ∑ j ∈ 𝒢            n, |p.coeff j| * X ^ (n - 1) := by
          apply 𝓎                ; intro j hj
          have hjle : j ≤ n - 1 := by have := 𝒪.mp                hj; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX_pos hjle) (abs_nonneg _)
      _ = (∑ j ∈ 𝒢            n, |p.coeff j|) * X ^ (n - 1) := (𝔦              _ _ _).symm
      _ < (|𝒩        ((n : ℝ) * θ)| * X) * X ^ (n - 1) := by
          apply mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
      _ = |𝒩        ((n : ℝ) * θ)| * X ^ n := by
          rw [mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
  have hp_posX : 0 < (-1 : ℝ) ^ m₀ * p.eval X := by
    have hd := hX_dom X (abs_of_pos (by linarith))
    have hsm : |(-1 : ℝ) ^ m₀| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have h1 : |(-1 : ℝ) ^ m₀ * p.eval X - (-1 : ℝ) ^ m₀ * 𝒩        ((n : ℝ) * θ) * X ^ n| <
        (-1 : ℝ) ^ m₀ * 𝒩        ((n : ℝ) * θ) * X ^ n := by
      have heq : (-1 : ℝ) ^ m₀ * p.eval X - (-1 : ℝ) ^ m₀ * 𝒩        ((n : ℝ) * θ) * X ^ n =
          (-1 : ℝ) ^ m₀ * (p.eval X - 𝒩        ((n : ℝ) * θ) * X ^ n) := by ring
      rw [heq, abs_mul, hsm, one_mul]
      have habs : |𝒩        ((n : ℝ) * θ)| = (-1 : ℝ) ^ m₀ * 𝒩        ((n : ℝ) * θ) := by
        rw [← abs_of_pos hlead_sign, abs_mul, hsm, one_mul]
      rw [← habs]; exact hd
    linarith [(abs_lt.mp h1).1]
  have hp_negX : 0 < (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) := by
    have hd := hX_dom (-X) (by rw [abs_neg, abs_of_pos (by linarith)])
    have hsm : |(-1 : ℝ) ^ m₀| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have hsn : |(-1 : ℝ) ^ n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    have hneg_pow : (-X) ^ n = (-1 : ℝ) ^ n * X ^ n := by rw [neg_eq_neg_one_mul, mul_pow]
    have hsqn : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have h1 : |(-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) -
        (-1 : ℝ) ^ m₀ * 𝒩        ((n : ℝ) * θ) * X ^ n| <
        (-1 : ℝ) ^ m₀ * 𝒩        ((n : ℝ) * θ) * X ^ n := by
      have heq : (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) -
          (-1 : ℝ) ^ m₀ * 𝒩        ((n : ℝ) * θ) * X ^ n =
          (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * (p.eval (-X) - 𝒩        ((n : ℝ) * θ) * (-X) ^ n) := by
        rw [hneg_pow]; linear_combination (-1 : ℝ) ^ m₀ * 𝒩        ((n : ℝ) * θ) * X ^ n * hsqn
      rw [heq, abs_mul, abs_mul, hsm, hsn, one_mul, one_mul]
      have habs : |𝒩        ((n : ℝ) * θ)| = (-1 : ℝ) ^ m₀ * 𝒩        ((n : ℝ) * θ) := by
        rw [← abs_of_pos hlead_sign, abs_mul, hsm, one_mul]
      rw [← habs]; exact hd
    linarith only [(abs_lt.mp h1).1]
  -- Assemble the n + 1 strictly increasing points t : Fin (n + 1) → ℝ!
  have hcot_anti : StrictAnti (fun j : Fin (n - 1) => 𝔾        (α j) / 𝒩        (α j)) := by
    intro i j hij
    have hlt := hα_mono hij
    have hi_pos := 𝓑                            (hα_pos i) (hα_lt_pi i)
    have hj_pos := 𝓑                            (hα_pos j) (hα_lt_pi j)
    rw [div_lt_div_iff₀ hj_pos hi_pos]
    have hsub : 𝔾        (α j) * 𝒩        (α i) - 𝔾        (α i) * 𝒩        (α j) =
        -𝒩        (α j - α i) := by
      rw [ő           ]; ring
    have hdiff_pos : 0 < 𝒩        (α j - α i) :=
      𝓑                            (by linarith) (by linarith [hα_pos i, hα_lt_pi j])
    linarith
  rcases lt_or_gt_of_ne hh_ne with hneg | hpos
  · -- h < 0: xpt is strictly INCREASING! Order: -X < xpt 0 < ... < xpt (n-2) < X
    let t : Fin (n + 1) → ℝ := fun i =>
      if h0 : i.val = 0 then -X
      else if hlast : i.val = n then X
      else xpt ⟨i.val - 1, by omega⟩
    have ht_mono : StrictMono t := by
      intro i j hij
      dsimp only [t]
      split_ifs with h1 h2 h3 h4 h5 h6
      · omega
      · linarith
      · have := hX_gt ⟨j.val - 1, by omega⟩; linarith [(abs_lt.mp this).1]
      · omega
      · omega
      · omega
      · omega
      · have := hX_gt ⟨i.val - 1, by omega⟩; linarith [(abs_lt.mp this).2]
      · dsimp only [xpt]
        exact mul_lt_mul_of_neg_left (hcot_anti (show (⟨i.val - 1, by omega⟩ : Fin (n - 1)) <
          ⟨j.val - 1, by omega⟩ by change i.val - 1 < j.val - 1; omega)) hneg
    apply real_poly_n_roots_of_sign_changes hn p hp_deg t ht_mono
    intro i
    -- Sign at t i is (-1)^(m₀ + n + i)!!
    have hts : ∀ r : Fin (n + 1), 0 < (-1 : ℝ) ^ (m₀ + (n : ℤ) + (r : ℤ)) * p.eval (t r) := by
      intro r
      dsimp only [t]
      split_ifs with h0 hlast
      · rw [h0]; simp only [𝔄            , add_zero]
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
        exact hp_negX
      · rw [hlast]
        have heven : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (n : ℤ)) = (-1 : ℝ) ^ m₀ := by
          rw [show m₀ + (n : ℤ) + (n : ℤ) = m₀ + (2 : ℤ) * (n : ℤ) by ring,
            zpow_add₀ (by norm_num), zpow_mul]
          norm_num
        rw [heven]; exact hp_posX
      · have hx := hxpt_sign ⟨r.val - 1, by omega⟩
        rw [if_pos hneg] at hx
        have heq : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (r : ℤ)) =
            (-1 : ℝ) ^ n * (-1 : ℝ) ^ (m₀ + 1 + ((r.val - 1 : ℕ) : ℤ)) := by
          rw [← zpow_natCast (-1 : ℝ) n, ← zpow_add₀ (by norm_num)]
          congr 1; omega
        rw [heq]; exact hx
    have h1 := hts i.castSucc
    have h2 := hts i.succ
    have hflip : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.succ : ℤ)) =
        -((-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.castSucc : ℤ))) := by
      have : (m₀ + (n : ℤ) + (i.succ : ℤ)) = (m₀ + (n : ℤ) + (i.castSucc : ℤ)) + 1 := by
        simp; ring
      rw [this, zpow_add_one₀ (by norm_num)]; ring
    rw [hflip] at h2
    have hsq : ((-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.castSucc : ℤ))) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    nlinarith
  · -- h > 0: xpt is strictly DECREASING! Order: -X < xpt (n-2) < ... < xpt 0 < X
    let t : Fin (n + 1) → ℝ := fun i =>
      if h0 : i.val = 0 then -X
      else if hlast : i.val = n then X
      else xpt ⟨n - 1 - i.val, by omega⟩
    have ht_mono : StrictMono t := by
      intro i j hij
      dsimp only [t]
      split_ifs with h1 h2 h3 h4 h5 h6
      · omega
      · linarith
      · have := hX_gt ⟨n - 1 - j.val, by omega⟩; linarith [(abs_lt.mp this).1]
      · omega
      · omega
      · omega
      · omega
      · have := hX_gt ⟨n - 1 - i.val, by omega⟩; linarith [(abs_lt.mp this).2]
      · dsimp only [xpt]
        exact mul_lt_mul_of_pos_left (hcot_anti (show (⟨n - 1 - j.val, by omega⟩ : Fin (n - 1)) <
          ⟨n - 1 - i.val, by omega⟩ by change n - 1 - j.val < n - 1 - i.val; omega)) hpos
    apply real_poly_n_roots_of_sign_changes hn p hp_deg t ht_mono
    intro i
    have hts : ∀ r : Fin (n + 1), 0 < (-1 : ℝ) ^ (m₀ + (n : ℤ) - (r : ℤ)) * p.eval (t r) := by
      intro r
      dsimp only [t]
      split_ifs with h0 hlast
      · rw [h0]; simp only [𝔄            , sub_zero]
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
        exact hp_negX
      · rw [hlast]; simp only [add_sub_cancel_right]
        exact hp_posX
      · have hx := hxpt_sign ⟨n - 1 - r.val, by omega⟩
        rw [if_neg (not_lt.mpr hpos.le), pow_zero, one_mul] at hx
        have heq : (-1 : ℝ) ^ (m₀ + (n : ℤ) - (r : ℤ)) =
            (-1 : ℝ) ^ (m₀ + 1 + ((n - 1 - r.val : ℕ) : ℤ)) := by
          congr 1; omega
        rw [heq]; exact hx
    have h1 := hts i.castSucc
    have h2 := hts i.succ
    have hflip : (-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.succ : ℤ)) =
        -((-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.castSucc : ℤ))) := by
      have : (m₀ + (n : ℤ) - (i.castSucc : ℤ)) = (m₀ + (n : ℤ) - (i.succ : ℤ)) + 1 := by
        simp; ring
      rw [this, zpow_add_one₀ (by norm_num)]; ring
    rw [hflip] at h2
    have hsq : ((-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.castSucc : ℤ))) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    nlinarith


/- Section 4: Circle-Slice Polynomial and Finiteness for Mb(R) -/

noncomputable def shiftedRotPoly (G : ℂ[X]) (θ h : ℝ) : ℂ[X] :=
  (rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I))

lemma shiftedRotPoly_eval (G : ℂ[X]) (θ h : ℝ) (w : ℂ) :
    (shiftedRotPoly G θ h).eval w =
      G.eval (𝒞           ((θ : ℂ) * Complex.I) * (w + (h : ℂ) * Complex.I)) := by
  simp [shiftedRotPoly, eval_comp, rotPoly_eval]

lemma shiftedRotPoly_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (shiftedRotPoly G θ h).natDegree ≤ G.natDegree := by
  unfold shiftedRotPoly
  calc ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I))).natDegree
      ≤ (rotPoly G θ).natDegree * (X + C ((h : ℂ) * Complex.I)).natDegree :=
        𝒿                           
    _ ≤ G.natDegree * 1 := by
        apply 𝕠              (rotPoly_natDegree_le G θ)
        rw [𝓥                           ]
    _ = G.natDegree := 𝕔           _

lemma shiftedRotPoly_coeff_top {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (θ h : ℝ) :
    (shiftedRotPoly G θ h).coeff n = 𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) := by
  have hrot_coeff : (rotPoly G θ).coeff n = 𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) := by
    unfold rotPoly
    have hG_split : G = X ^ n + ∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j := by
      conv_lhs => rw [𝒽                                   G]
      rw [hdG, 𝓀                    , ← hdG, hG.coeff_natDegree, map_one, one_mul, add_comm]
    rw [hG_split, 𝕦                  , 𝒻                  , 𝓆                ,
      𝔞                   , mul_pow, ← 𝔰               , 𝓍                           ]
    simp only [↓reduceIte]
    have hlow : ((∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).comp
        (C (𝒞           ((θ : ℂ) * Complex.I)) * X)).natDegree < n ∨ n = 0 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr rfl
      · left
        have hsum_deg : (∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).natDegree < n := by
          have hle_nm1 : (∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).natDegree ≤ n - 1 :=
            𝓉                                        _ _ fun j hj =>
              (𝒶                                   _ _).trans (by have := 𝒪.mp                hj; omega)
          omega
        calc ((∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).comp
              (C (𝒞           ((θ : ℂ) * Complex.I)) * X)).natDegree
            ≤ (∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).natDegree *
                (C (𝒞           ((θ : ℂ) * Complex.I)) * X).natDegree :=
              𝒿                           
          _ ≤ (∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).natDegree * 1 := by
              apply 𝓔                  
              exact (𝒬                             _ _).trans (by simp)
          _ < n := by simpa using hsum_deg
    have hzero : ((∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).comp
        (C (𝒞           ((θ : ℂ) * Complex.I)) * X)).coeff n = 0 := by
      rcases hlow with hlt | rfl
      · exact 𝒦                                        hlt
      · simp
    rw [hzero, add_zero, ← 𝔇                  ]
    congr 1; ring
  have hshift_coeff : ∀ (P : ℂ[X]) (a : ℂ), P.natDegree ≤ n →
      (P.comp (X + C a)).coeff n = P.coeff n := by
    intro P a hPn
    conv_lhs => rw [𝒽                                   P]
    rw [𝕣                  , 𝓱                         ]
    by_cases hlt : P.natDegree < n
    · rw [𝓊                 , 𝒦                                        hlt]
      intro j hj
      have hjlt : j < n := lt_of_lt_of_le (𝒪.mp                hj) (𝔚                 (by omega))
      rw [𝓛                  , 𝓪                , 𝒻                  , 𝓆                ]
      apply 𝒦                                       
      calc (C (P.coeff j) * (X + C a) ^ j).natDegree
          ≤ ((X + C a) ^ j).natDegree := 𝒬                             _ _
        _ ≤ j * (X + C a).natDegree := 𝓫                          
        _ ≤ j * 1 := 𝓔                   j ((𝓃                           _ _).trans (by simp))
        _ < n := by omega
    · have heq : P.natDegree = n := by omega
      rw [heq, 𝓀                    ]
      have hsum0 : ∑ x ∈ 𝒢            n, ((C (P.coeff x) * X ^ x).comp (X + C a)).coeff n = 0 := by
        apply 𝓊                 
        intro j hj
        have hjlt : j < n := 𝒪.mp                hj
        rw [𝓛                  , 𝓪                , 𝒻                  , 𝓆                ]
        apply 𝒦                                       
        calc (C (P.coeff j) * (X + C a) ^ j).natDegree
            ≤ ((X + C a) ^ j).natDegree := 𝒬                             _ _
          _ ≤ j * (X + C a).natDegree := 𝓫                          
          _ ≤ j * 1 := 𝓔                   j ((𝓃                           _ _).trans (by simp))
          _ < n := by omega
      rw [hsum0, zero_add, 𝓛                  , 𝓪                , 𝒻                  ,
        𝓆                , 𝓻                     ]
      have hmon : (X + C a).Monic := 𝕌                        a
      have hpow_mon : ((X + C a) ^ n).Monic := hmon.pow n
      have hpow_deg : ((X + C a) ^ n).natDegree = n := by
        rw [hmon.natDegree_pow, 𝓥                           , mul_one]
      have hcn : ((X + C a) ^ n).coeff n = 1 := by
        simpa [hpow_deg] using hpow_mon.coeff_natDegree
      rw [hcn, mul_one]
  unfold shiftedRotPoly
  rw [hshift_coeff (rotPoly G θ) ((h : ℂ) * Complex.I) ((rotPoly_natDegree_le G θ).trans hdG.le)]
  exact hrot_coeff

noncomputable def circPolyC (G : ℂ[X]) (τ θ h : ℝ) : ℂ[X] :=
  C (τ : ℂ) * (shiftedRotPoly G θ h * polyConj (shiftedRotPoly G θ h)) - slicePolyC G θ h

lemma circPolyC_eval_real (G : ℂ[X]) (τ θ h x : ℝ) :
    (circPolyC G τ θ h).eval (x : ℂ) =
      ((τ * ‖G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2 -
        (G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im : ℝ) : ℂ) := by
  unfold circPolyC
  simp only [eval_sub, eval_mul, eval_C, shiftedRotPoly_eval, polyConj_eval, slicePolyC_eval_real]
  have hstar : star (x : ℂ) = (x : ℂ) := 𝓶                   x
  rw [hstar]
  set z := G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
  have hmul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [𝓵               , 𝔸               , 𝒳                        ]
  rw [hmul]
  push_cast
  ring

lemma circPolyC_natDegree_le (G : ℂ[X]) (τ θ h : ℝ) :
    (circPolyC G τ θ h).natDegree ≤ 2 * G.natDegree := by
  unfold circPolyC
  refine (𝔹                           _ _).trans (max_le ?_ ?_)
  · refine (𝒬                             _ _).trans ?_
    refine (𝓬                          ).trans ?_
    have h1 := shiftedRotPoly_natDegree_le G θ h
    have h2 := (polyConj_natDegree_le (shiftedRotPoly G θ h)).trans h1
    omega
  · exact (slicePolyC_natDegree_le G θ h).trans (by omega)

lemma circPolyC_coeff_im_zero (G : ℂ[X]) (τ θ h : ℝ) (j : ℕ) :
    ((circPolyC G τ θ h).coeff j).im = 0 := by
  have hconj : polyConj (circPolyC G τ θ h) = circPolyC G τ θ h := by
    apply 𝔩                
    intro w
    rw [polyConj_eval]
    unfold circPolyC
    simp only [eval_sub, eval_mul, eval_C, polyConj_eval, star_sub, star_mul, star_star]
    have htau : star (τ : ℂ) = (τ : ℂ) := 𝓶                   τ
    have hslice : star ((slicePolyC G θ h).eval (star w)) = (slicePolyC G θ h).eval w := by
      rw [slicePolyC_eval, slicePolyC_eval]
      simp only [star_div₀, star_sub, star_mul, star_star]
      simp only [𝓵               , map_ofNat, 𝕐             ]
      ring
    rw [htau, hslice]
    ring
  have hc := congrArg (fun p : ℂ[X] => p.coeff j) hconj
  simp only [polyConj, 𝓋                   ] at hc
  have him := congrArg 𝖐          hc
  simp only [𝖄              ] at him
  linarith

noncomputable def circPolyR (G : ℂ[X]) (τ θ h : ℝ) : ℝ[X] :=
  ∑ j ∈ 𝒢            (2 * G.natDegree + 1),
    C (((circPolyC G τ θ h).coeff j).re) * X ^ j

lemma circPolyR_map (G : ℂ[X]) (τ θ h : ℝ) :
    (circPolyR G τ θ h).map (algebraMap ℝ ℂ) = circPolyC G τ θ h := by
  ext j
  rw [𝓋                   ]
  unfold circPolyR
  rw [𝓱                         ]
  simp only [𝓍                           ]
  by_cases hj : j < 2 * G.natDegree + 1
  · rw [𝕭                    j]
    · simp only [↓reduceIte]
      apply 𝓺          
      · simp
      · simp [circPolyC_coeff_im_zero]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hnot; exact absurd (𝒪.mpr                hj) hnot
  · rw [𝓊                 ]
    · simp only [map_zero]
      symm
      exact 𝒦                                       
        (lt_of_le_of_lt (circPolyC_natDegree_le G τ θ h) (by omega))
    · intro b hb
      have hb' : b < 2 * G.natDegree + 1 := 𝒪.mp                hb
      simp [show j ≠ b by omega]

lemma circPolyR_eval (G : ℂ[X]) (τ θ h x : ℝ) :
    (circPolyR G τ θ h).eval x =
      τ * ‖G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2 -
        (G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  have h1 : (((circPolyR G τ θ h).eval x : ℝ) : ℂ) = (circPolyC G τ θ h).eval (x : ℂ) := by
    rw [← circPolyR_map G τ θ h, 𝔃                  ]
    simpa using (Polynomial.hom_eval₂ (circPolyR G τ θ h) (RingHom.id ℝ) (algebraMap ℝ ℂ) x)
  rw [circPolyC_eval_real] at h1
  exact 𝓌                        h1

lemma circPolyR_natDegree_le (G : ℂ[X]) (τ θ h : ℝ) :
    (circPolyR G τ θ h).natDegree ≤ 2 * G.natDegree := by
  have h1 := circPolyR_map G τ θ h
  rw [← 𝓨                                        (algebraMap ℝ ℂ).injective, h1]
  exact circPolyC_natDegree_le G τ θ h

lemma circPolyR_leading_coeff {n : ℕ} (hn : 1 ≤ n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) (τ θ h : ℝ) :
    (circPolyR G τ θ h).coeff (2 * n) = τ := by
  have hmap := congrArg (fun p : ℂ[X] => p.coeff (2 * n)) (circPolyR_map G τ θ h)
  rw [𝓋                   ] at hmap
  have h1 : (((circPolyR G τ θ h).coeff (2 * n) : ℝ) : ℂ) = (circPolyC G τ θ h).coeff (2 * n) := by
    simpa using hmap
  apply 𝓌                       
  rw [h1]
  unfold circPolyC
  rw [𝕜                   , 𝓻                     ]
  have hslice0 : (slicePolyC G θ h).coeff (2 * n) = 0 :=
    𝒦                                       
      (lt_of_le_of_lt (slicePolyC_natDegree_le G θ h) (by omega))
  rw [hslice0, sub_zero]
  set q := shiftedRotPoly G θ h
  have hqd : q.natDegree ≤ n := (shiftedRotPoly_natDegree_le G θ h).trans hdG.le
  have hqcd : (polyConj q).natDegree ≤ n := (polyConj_natDegree_le q).trans hqd
  have hmul_coeff : (q * polyConj q).coeff (2 * n) = q.coeff n * (polyConj q).coeff n := by
    have hsplit : ∀ (p : ℂ[X]), p.natDegree ≤ n →
        p = C (p.coeff n) * X ^ n + ∑ j ∈ 𝒢            n, C (p.coeff j) * X ^ j := by
      intro p hp
      conv_lhs => rw [𝒽                                   p]
      have hsub : ∑ j ∈ 𝒢            (p.natDegree + 1), C (p.coeff j) * X ^ j =
          ∑ j ∈ 𝒢            (n + 1), C (p.coeff j) * X ^ j := by
        refine Ľ                 (ń                 (by omega)) ?_
        intro j _ hj
        have hgt : p.natDegree < j := by
          simp only [𝒪               , not_lt] at hj; omega
        rw [𝒦                                        hgt, map_zero, zero_mul]
      rw [hsub, 𝓀                    , add_comm]
    set qL := ∑ j ∈ 𝒢            n, C (q.coeff j) * X ^ j
    set qcL := ∑ j ∈ 𝒢            n, C ((polyConj q).coeff j) * X ^ j
    have hqL_deg : qL.natDegree ≤ n - 1 :=
      𝓉                                        _ _ fun j hj =>
        (𝒶                                   _ _).trans (by have := 𝒪.mp                hj; omega)
    have hqcL_deg : qcL.natDegree ≤ n - 1 :=
      𝓉                                        _ _ fun j hj =>
        (𝒶                                   _ _).trans (by have := 𝒪.mp                hj; omega)
    have hq_eq := hsplit q hqd
    have hqc_eq := hsplit (polyConj q) hqcd
    have hexpand : q * polyConj q =
        C (q.coeff n * (polyConj q).coeff n) * X ^ (2 * n) +
        (C (q.coeff n) * X ^ n * qcL + qL * (C ((polyConj q).coeff n) * X ^ n) + qL * qcL) := by
      calc q * polyConj q
          = (C (q.coeff n) * X ^ n + qL) * (C ((polyConj q).coeff n) * X ^ n + qcL) :=
            congrArg₂ (· * ·) hq_eq hqc_eq
        _ = C (q.coeff n * (polyConj q).coeff n) * X ^ (2 * n) +
            (C (q.coeff n) * X ^ n * qcL + qL * (C ((polyConj q).coeff n) * X ^ n) + qL * qcL) := by
            rw [map_mul, show (2 * n) = n + n by omega, pow_add]; ring
    rw [hexpand, 𝔞                   , 𝓍                           , if_pos rfl]
    have hrem_deg : (C (q.coeff n) * X ^ n * qcL + qL * (C ((polyConj q).coeff n) * X ^ n) +
        qL * qcL).natDegree < 2 * n := by
      refine lt_of_le_of_lt (𝓃                           _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (𝓃                           _ _) (max_lt ?_ ?_)
        · calc (C (q.coeff n) * X ^ n * qcL).natDegree
              ≤ (C (q.coeff n) * X ^ n).natDegree + qcL.natDegree := 𝓬                          
            _ ≤ n + (n - 1) := 𝕡              (𝒶                                   _ _) hqcL_deg
            _ < 2 * n := by omega
        · calc (qL * (C ((polyConj q).coeff n) * X ^ n)).natDegree
              ≤ qL.natDegree + (C ((polyConj q).coeff n) * X ^ n).natDegree := 𝓬                          
            _ ≤ (n - 1) + n := 𝕡              hqL_deg (𝒶                                   _ _)
            _ < 2 * n := by omega
      · calc (qL * qcL).natDegree
            ≤ qL.natDegree + qcL.natDegree := 𝓬                          
          _ ≤ (n - 1) + (n - 1) := 𝕡              hqL_deg hqcL_deg
          _ < 2 * n := by omega
    rw [𝒦                                        hrem_deg, add_zero]
  rw [hmul_coeff]
  have hqn : q.coeff n = 𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) :=
    shiftedRotPoly_coeff_top G hG hdG θ h
  have hqcn : (polyConj q).coeff n = star (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I)) := by
    simp [polyConj, 𝓋                   , hqn]
  rw [hqn, hqcn]
  have hnorm1 : ‖𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
    have : (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, 𝒯                            ]
  have hprod : 𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) *
      star (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I)) = 1 := by
    rw [𝓵               , 𝔸               , 𝒳                        , hnorm1]
    norm_num
  rw [hprod, mul_one]

lemma circ_roots_finite_and_card_le {n : ℕ} (hn : 1 ≤ n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) {τ : ℝ} (hτ : 0 < τ) (θ h : ℝ) :
    let S := {x : ℝ | (G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im =
      τ * ‖G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2}
    S.Finite ∧ S.ncard ≤ 2 * n := by
  have hp_ne : circPolyR G τ θ h ≠ 0 := by
    intro h0
    have hc := circPolyR_leading_coeff hn G hG hdG τ θ h
    rw [h0, 𝓧                    ] at hc
    linarith
  have hset : {x : ℝ | (G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im =
      τ * ‖G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2} =
      {x : ℝ | (circPolyR G τ θ h).eval x = 0} := by
    ext x
    simp only [𝒸                , circPolyR_eval, sub_eq_zero]
    exact eq_comm
  rw [hset]
  have hrc := real_poly_roots_card_le (circPolyR G τ θ h) hp_ne
  exact ⟨hrc.1, hrc.2.trans ((circPolyR_natDegree_le G τ θ h).trans (by omega))⟩

/- Section 5: Mobius Map Geometry, Polynomial Growth, and X^n Rescaling -/

lemma Mb_denom_ne_zero {τ : ℝ} {w : ℂ} (hw : w.im = 0) :
    1 - Complex.I * (τ : ℂ) * w ≠ 0 := by
  intro h0
  have hre := congrArg 𝔛          h0
  simp [hw] at hre

lemma Mb_injOn_Rset {τ : ℝ} :
    Set.InjOn (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) {w : ℂ | w.im = 0} := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hd1 : 1 - Complex.I * (τ : ℂ) * w₁ ≠ 0 := Mb_denom_ne_zero hw₁
  have hd2 : 1 - Complex.I * (τ : ℂ) * w₂ ≠ 0 := Mb_denom_ne_zero hw₂
  have hcross : w₁ * (1 - Complex.I * (τ : ℂ) * w₂) = w₂ * (1 - Complex.I * (τ : ℂ) * w₁) := by
    rwa [div_eq_div_iff hd1 hd2] at heq
  linear_combination hcross

lemma Mb_real_parts {τ : ℝ} {r : ℝ} :
    let w : ℂ := (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ))
    w.im = τ * ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 = r ^ 2 / (1 + τ ^ 2 * r ^ 2) ∧
    1 + Complex.I * (τ : ℂ) * w ≠ 0 := by
  set d : ℂ := 1 - Complex.I * (τ : ℂ) * (r : ℂ)
  have hd_ne : d ≠ 0 := Mb_denom_ne_zero (by simp : ((r : ℂ)).im = 0)
  have hnd : ‖d‖ ^ 2 = 1 + τ ^ 2 * r ^ 2 := by
    rw [← 𝒳                        , 𝓳                   ]
    simp [d]; ring
  have hw_norm : ‖(r : ℂ) / d‖ ^ 2 = r ^ 2 / (1 + τ ^ 2 * r ^ 2) := by
    rw [norm_div, div_pow, 𝓯                , 𝓘               , sq_abs, hnd]
  have hw_im : ((r : ℂ) / d).im = τ * (r ^ 2 / (1 + τ ^ 2 * r ^ 2)) := by
    rw [𝕏             , 𝒳                        , hnd]
    simp [d]
    ring
  have h1_ne : 1 + Complex.I * (τ : ℂ) * ((r : ℂ) / d) ≠ 0 := by
    have heq : 1 + Complex.I * (τ : ℂ) * ((r : ℂ) / d) = 1 / d := by
      field_simp [hd_ne]
      dsimp only [d]; ring
    rw [heq]
    exact one_div_ne_zero hd_ne
  exact ⟨by rw [hw_norm]; exact hw_im, hw_norm, h1_ne⟩

lemma Mb_image_Rset {τ : ℝ} :
    (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0} =
      {w : ℂ | w.im = τ * ‖w‖ ^ 2 ∧ 1 + Complex.I * (τ : ℂ) * w ≠ 0} := by
  ext w
  simp only [𝕬            , 𝒸                ]
  constructor
  · rintro ⟨r, hrim, rfl⟩
    have hr : r = (r.re : ℂ) := 𝓺           rfl (by simp [hrim])
    rw [hr]
    have hm := Mb_real_parts (τ := τ) (r := r.re)
    exact ⟨hm.1, hm.2.2⟩
  · rintro ⟨hwim, hd_ne⟩
    set r : ℂ := w / (1 + Complex.I * (τ : ℂ) * w)
    have hrim : r.im = 0 := by
      dsimp only [r]
      rw [𝕏             ]
      have hns : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
        rw [← 𝒳                        , 𝓳                   ]
      have hre : (1 + Complex.I * (τ : ℂ) * w).re = 1 - τ * w.im := by simp; ring
      have him : (1 + Complex.I * (τ : ℂ) * w).im = τ * w.re := by simp
      rw [hre, him]
      have hnum : w.im * (1 - τ * w.im) - w.re * (τ * w.re) = 0 := by
        linear_combination hwim - τ * hns
      rw [← sub_div, hnum, zero_div]
    refine ⟨r, hrim, ?_⟩
    have hrd : 1 - Complex.I * (τ : ℂ) * r ≠ 0 := Mb_denom_ne_zero hrim
    rw [div_eq_iff hrd]
    have hwr : r * (1 + Complex.I * (τ : ℂ) * w) = w := div_mul_cancel₀ w hd_ne
    linear_combination hwr

lemma Mb_image_Ib {τ : ℝ} (hτ : 0 < τ) :
    (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3} =
      {w : ℂ | w.im = τ * ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ 9 / (1 + 9 * τ ^ 2)} := by
  ext w
  simp only [𝕬            , 𝒸                ]
  have hden_pos : 0 < 1 + 9 * τ ^ 2 := by positivity
  constructor
  · rintro ⟨r, ⟨hrim, hrle⟩, rfl⟩
    have hr : r = (r.re : ℂ) := 𝓺           rfl (by simp [hrim])
    rw [hr]
    have hm := Mb_real_parts (τ := τ) (r := r.re)
    refine ⟨hm.1, ?_⟩
    rw [hm.2.1, div_le_div_iff₀ (by positivity) hden_pos]
    have hr2 : r.re ^ 2 ≤ 9 := by nlinarith [sq_abs r.re, abs_nonneg r.re]
    nlinarith
  · rintro ⟨hwim, hnormle⟩
    have hd_ne : 1 + Complex.I * (τ : ℂ) * w ≠ 0 := by
      intro h0
      have hw_eq : w = Complex.I / (τ : ℂ) := by
        have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
        have h1 : Complex.I * (τ : ℂ) * w = -1 := by linear_combination h0
        have h2 : (τ : ℂ) * w = Complex.I := by
          have := congrArg (fun z : ℂ => -Complex.I * z) h1
          simp only [← mul_assoc] at this
          have hI : -Complex.I * Complex.I = 1 := by
            rw [neg_mul, Ļ              , neg_neg]
          rw [hI, one_mul] at this
          simpa using this
        rw [eq_div_iff hτc, mul_comm]; exact h2
      rw [hw_eq, norm_div, 𝖇             , 𝓯                , Ŝ                   hτ.le,
        one_div, inv_pow] at hnormle
      have hτ2_pos : 0 < τ ^ 2 := by positivity
      rw [le_div_iff₀ hden_pos] at hnormle
      have : (τ ^ 2)⁻¹ * (1 + 9 * τ ^ 2) = (τ ^ 2)⁻¹ + 9 := by field_simp [hτ2_pos.ne']
      rw [this] at hnormle
      have : 0 < (τ ^ 2)⁻¹ := inv_pos.mpr hτ2_pos
      linarith
    have hmem : w ∈ (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0} := by
      rw [Mb_image_Rset]; exact ⟨hwim, hd_ne⟩
    rcases hmem with ⟨r, hrim, rfl⟩
    dsimp only at hnormle ⊢
    have hr : r = (r.re : ℂ) := 𝓺           rfl (by simpa using hrim)
    rw [hr] at hnormle ⊢
    have hm := Mb_real_parts (τ := τ) (r := r.re)
    rw [hm.2.1, div_le_div_iff₀ (by positivity) hden_pos] at hnormle
    have hr2 : r.re ^ 2 ≤ 9 := by nlinarith
    have hrle : |r.re| ≤ 3 := by
      have hsq : |r.re| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg r.re]
    exact ⟨(r.re : ℂ), ⟨by simp, by simpa using hrle⟩, rfl⟩

lemma norm_le_inv_of_im_eq_mul_norm_sq {τ : ℝ} (hτ : 0 < τ) {w : ℂ}
    (hw : w.im = τ * ‖w‖ ^ 2) : ‖w‖ ≤ 1 / τ := by
  have h1 : τ * ‖w‖ ^ 2 ≤ ‖w‖ := by
    rw [← hw]
    exact (le_abs_self w.im).trans (𝓓                      w)
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; positivity
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    rw [le_div_iff₀ hτ]
    nlinarith

lemma poly_norm_gt_of_norm_ge {n : ℕ} (hn : 1 ≤ n) (Q : ℂ[X]) (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {M : ℝ} (hM : 0 ≤ M) {z : ℂ}
    (hz : max 1 (1 + M + ∑ j ∈ 𝒢            n, ‖Q.coeff j‖) ≤ ‖z‖) :
    M < ‖Q.eval z‖ := by
  have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hzM : 1 + M + ∑ j ∈ 𝒢            n, ‖Q.coeff j‖ ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hQ_eval : Q.eval z = z ^ n + ∑ j ∈ 𝒢            n, Q.coeff j * z ^ j := by
    rw [𝔀                           , hdQ, 𝓀                    , add_comm]
    congr 1
    rw [← hdQ, hQ.coeff_natDegree, one_mul]
  rw [hQ_eval]
  have hsum_le : ‖∑ j ∈ 𝒢            n, Q.coeff j * z ^ j‖ ≤
      (∑ j ∈ 𝒢            n, ‖Q.coeff j‖) * ‖z‖ ^ (n - 1) := by
    calc ‖∑ j ∈ 𝒢            n, Q.coeff j * z ^ j‖
        ≤ ∑ j ∈ 𝒢            n, ‖Q.coeff j * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ 𝒢            n, ‖Q.coeff j‖ * ‖z‖ ^ j := by
          congr 1; ext j; rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ 𝒢            n, ‖Q.coeff j‖ * ‖z‖ ^ (n - 1) := by
          apply 𝓎                
          intro j hj
          have hjle : j ≤ n - 1 := by
            have := 𝒪.mp                hj; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hjle) (norm_nonneg _)
      _ = (∑ j ∈ 𝒢            n, ‖Q.coeff j‖) * ‖z‖ ^ (n - 1) := (𝔦              _ _ _).symm
  have htri : ‖z ^ n‖ - ‖∑ j ∈ 𝒢            n, Q.coeff j * z ^ j‖ ≤
      ‖z ^ n + ∑ j ∈ 𝒢            n, Q.coeff j * z ^ j‖ := by
    have h1 := norm_sub_le (z ^ n + ∑ j ∈ 𝒢            n, Q.coeff j * z ^ j)
      (∑ j ∈ 𝒢            n, Q.coeff j * z ^ j)
    rw [add_sub_cancel_right] at h1
    linarith
  have hzn : ‖z ^ n‖ = ‖z‖ ^ (n - 1) * ‖z‖ := by
    rw [norm_pow, ← pow_succ, Nat.sub_add_cancel hn]
  have hpow1 : 1 ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  nlinarith

lemma N_X_pow_Rset_eq_n {n : ℕ} (hn : 1 ≤ n) {θ h : ℝ}
    (hsin : 𝒩        ((n : ℝ) * θ) ≠ 0) (hh : h ≠ 0) :
    ({x : ℝ | ((X ^ n : ℂ[X]).eval (𝒞           ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard = n := by
  let c : ℝ := 2 / |h|
  have hc_pos : 0 < c := by positivity
  have hch_abs : |c * h| = 2 := by
    rw [abs_mul, abs_of_pos hc_pos]
    dsimp only [c]
    exact div_mul_cancel₀ 2 (abs_ne_zero.mpr hh)
  have hR0 : 2 + ∑ j ∈ 𝒢            n, ‖(X ^ n : ℂ[X]).coeff j‖ ≤ |c * h| := by
    rw [hch_abs]
    have hsum : ∑ j ∈ 𝒢            n, ‖(X ^ n : ℂ[X]).coeff j‖ = 0 := by
      apply 𝓊                 
      intro j hj
      have hjne : j ≠ n := (𝒪.mp                hj).ne
      simp [Ė                     , hjne]
    linarith
  have hfull := slicePolyR_uniform_full_roots hn (X ^ n : ℂ[X]) (𝔙                      n)
    (𝔈                          n) hsin hR0
  have himg : (fun x : ℝ => c * x) ''
      {x : ℝ | ((X ^ n : ℂ[X]).eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
      {y : ℝ | (slicePolyR (X ^ n : ℂ[X]) θ (c * h)).eval y = 0} := by
    ext y
    simp only [𝕬            , 𝒸                , slicePolyR_eval, 𝕤                  ,
      𝔪                ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hscale : 𝒞           ((θ : ℂ) * Complex.I) * (((c * x : ℝ) : ℂ) + ((c * h : ℝ) : ℂ) * Complex.I) =
          (c : ℂ) * (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
        push_cast; ring
      rw [hscale, mul_pow, ← 𝕳                 , 𝔣             , 𝔒                ,
        𝔓                , hx]
      ring
    · intro hy
      refine ⟨y / c, ?_, mul_div_cancel₀ y hc_pos.ne'⟩
      have hscale : 𝒞           ((θ : ℂ) * Complex.I) * (((y : ℝ) : ℂ) + ((c * h : ℝ) : ℂ) * Complex.I) =
          (c : ℂ) * (𝒞           ((θ : ℂ) * Complex.I) * (((y / c : ℝ) : ℂ) + (h : ℂ) * Complex.I)) := by
        have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
        push_cast; field_simp [hc_ne]
      rw [hscale, mul_pow, ← 𝕳                 , 𝔣             , 𝔒                ,
        𝔓                , zero_mul, add_zero] at hy
      exact (mul_eq_zero.mp hy).resolve_left (pow_pos hc_pos n).ne'
  have hinj : 𝒴                  (fun x : ℝ => c * x) :=
    mul_right_injective₀ hc_pos.ne'
  rw [← 𝓲                            _ hinj, himg]
  exact hfull

/- Section 6: Unified Borel Measurability and Integrability -/

lemma measurableSet_ncard_ge_closed_ne {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {C : Y → ℝ → Prop} (hC : IsClosed {p : Y × ℝ | C p.1 p.2})
    {G : Y → ℝ → ℂ} (hG : Continuous (𝒰                G)) (m : ℕ) :
    MeasurableSet {y : Y | ∃ x : Fin m → ℝ, 𝒴                  x ∧ ∀ i, C y (x i) ∧ G y (x i) ≠ 0} := by
  have heq : {y : Y | ∃ x : Fin m → ℝ, 𝒴                  x ∧ ∀ i, C y (x i) ∧ G y (x i) ≠ 0} =
      ⋃ (M : ℕ) (q : ℕ) (k : ℕ), {y : Y | ∃ x : Fin m → ℝ,
        (∀ i, x i ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) ∧
        (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |x i - x j|) ∧
        (∀ i, C y (x i)) ∧
        (∀ i, (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖G y (x i)‖)} := by
    ext y
    simp only [𝒸                , 𝕟             ]
    constructor
    · rintro ⟨x, hinj, hx⟩
      obtain ⟨M, hM⟩ := exists_nat_gt (∑ i : Fin m, |x i|)
      have hmin_sep : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin m, i ≠ j → δ ≤ |x i - x j| := by
        by_cases hemp : (𝒵.filter           (fun p : Fin m × Fin m => p.1 ≠ p.2)).Nonempty
        · obtain ⟨p₀, hp₀, hminp⟩ := 𝕨                       _
            (fun p : Fin m × Fin m => |x p.1 - x p.2|) hemp
          have hpne : p₀.1 ≠ p₀.2 := (𝓚.mp                 hp₀).2
          refine ⟨|x p₀.1 - x p₀.2|, abs_pos.mpr (sub_ne_zero.mpr fun h => hpne (hinj h)), ?_⟩
          intro i j hij
          exact hminp (i, j) (𝓚.mpr                 ⟨𝒹               _, hij⟩)
        · refine ⟨1, zero_lt_one, fun i j hij =>
            absurd ⟨(i, j), 𝓚.mpr                 ⟨𝒹               _, hij⟩⟩ hemp⟩
      obtain ⟨δ, hδpos, hδ⟩ := hmin_sep
      obtain ⟨q, hq⟩ := exists_nat_gt (1 / δ)
      have hmin_G : ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin m, ε ≤ ‖G y (x i)‖ := by
        by_cases hemp : (𝒵           : Finset (Fin m)).Nonempty
        · obtain ⟨i₀, _, hmini⟩ := 𝕨                       𝒵          
            (fun i : Fin m => ‖G y (x i)‖) hemp
          exact ⟨‖G y (x i₀)‖, norm_pos_iff.mpr (hx i₀).2, fun i => hmini i (𝒹               i)⟩
        · exact ⟨1, zero_lt_one, fun i => absurd ⟨i, 𝒹               i⟩ hemp⟩
      obtain ⟨ε, hεpos, hε⟩ := hmin_G
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      refine ⟨M, q, k, x, fun i => ?_, fun i j hij => ?_, fun i => (hx i).1, fun i => ?_⟩
      · have hle : |x i| ≤ ∑ r : Fin m, |x r| :=
          𝕮                    (f := fun r => |x r|) (fun _ _ => abs_nonneg _) (𝒹               i)
        exact abs_le.mp (le_trans hle hM.le)
      · have h1 : 1 / ((q : ℝ) + 1) ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          have h2 : 1 < (q : ℝ) * δ := (div_lt_iff₀ hδpos).mp hq
          nlinarith
        exact h1.trans (hδ i j hij)
      · have h1 : 1 / ((k : ℝ) + 1) ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          have h2 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hεpos).mp hk
          nlinarith
        exact h1.trans (hε i)
    · rintro ⟨M, q, k, x, _, hsep, hCx, hGx⟩
      refine ⟨x, fun i j hij => ?_, fun i => ⟨hCx i, ?_⟩⟩
      · by_contra hne
        have h1 := hsep i j hne
        rw [hij, sub_self, abs_zero] at h1
        have h2 : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
        linarith
      · intro h0
        have h1 := hGx i
        rw [h0, norm_zero] at h1
        have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
  rw [heq]
  refine MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun k => ?_
  apply IsClosed.measurableSet
  let K : Set (Fin m → ℝ) := Set.pi 𝒾        fun _ => Set.Icc (-(M : ℝ)) (M : ℝ)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let Cset : Set (Y × (Fin m → ℝ)) :=
    {p | p.2 ∈ K ∧ (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|) ∧
      (∀ i : Fin m, C p.1 (p.2 i)) ∧ (∀ i : Fin m, (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖G p.1 (p.2 i)‖)}
  have hC_closed : IsClosed Cset := by
    have h1 : IsClosed {p : Y × (Fin m → ℝ) | p.2 ∈ K} :=
      hK.isClosed.preimage continuous_snd
    have h2 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i j : Fin m, i ≠ j →
        (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|} := by
      have : {p : Y × (Fin m → ℝ) | ∀ i j : Fin m, i ≠ j →
          (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|} =
          ⋂ (i : Fin m) (j : Fin m) (_ : i ≠ j),
            {p : Y × (Fin m → ℝ) | (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|} := by
        ext p; simp
      rw [this]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const
        (continuous_abs.comp (((continuous_apply i).comp continuous_snd).sub
          ((continuous_apply j).comp continuous_snd)))
    have h3 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i : Fin m, C p.1 (p.2 i)} := by
      have : {p : Y × (Fin m → ℝ) | ∀ i : Fin m, C p.1 (p.2 i)} =
          ⋂ i : Fin m, (fun p : Y × (Fin m → ℝ) => (p.1, p.2 i)) ⁻¹' {q : Y × ℝ | C q.1 q.2} := by
        ext p; simp
      rw [this]
      refine isClosed_iInter fun i => ?_
      exact hC.preimage (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    have h4 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i : Fin m, (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖G p.1 (p.2 i)‖} := by
      have : {p : Y × (Fin m → ℝ) | ∀ i : Fin m, (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖G p.1 (p.2 i)‖} =
          ⋂ i : Fin m, {p : Y × (Fin m → ℝ) | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖G p.1 (p.2 i)‖} := by
        ext p; simp
      rw [this]
      refine isClosed_iInter fun i => ?_
      exact isClosed_le continuous_const
        (continuous_norm.comp (hG.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))))
    exact h1.inter (h2.inter (h3.inter h4))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let emb : Y × K → Y × (Fin m → ℝ) := fun p => (p.1, p.2.1)
  have hemb_cont : Continuous emb :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hS_closed : IsClosed (emb ⁻¹' Cset) := hC_closed.preimage hemb_cont
  have hproj : {y : Y | ∃ x : Fin m → ℝ,
      (∀ i, x i ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) ∧
      (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |x i - x j|) ∧
      (∀ i, C y (x i)) ∧
      (∀ i, (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖G y (x i)‖)} = Prod.fst '' (emb ⁻¹' Cset) := by
    ext y
    constructor
    · rintro ⟨x, hx1, hx2, hx3, hx4⟩
      have hxK : x ∈ K := fun i _ => hx1 i
      exact ⟨(y, ⟨x, hxK⟩), ⟨hxK, hx2, hx3, hx4⟩, rfl⟩
    · rintro ⟨⟨y', ⟨x, hxK⟩⟩, ⟨_, hx2, hx3, hx4⟩, hfst⟩
      dsimp at hfst; subst hfst
      exact ⟨x, fun i => hxK i (𝖑            i), hx2, hx3, hx4⟩
  rw [hproj]
  exact isClosedMap_fst_of_compactSpace _ hS_closed

lemma measurable_ncard_of_closed_ne {goodAng : Set ℝ} (hgood : MeasurableSet goodAng)
    (C : (ℝ × ℝ) → ℝ → Prop) (hC : IsClosed {p : (ℝ × ℝ) × ℝ | C p.1 p.2})
    (G : (ℝ × ℝ) → ℝ → ℂ) (hG : Continuous (𝒰                G))
    (K : ℕ) (hfin : ∀ p : ℝ × ℝ, p.1 ∈ goodAng →
      ({x : ℝ | C p x ∧ G p x ≠ 0}).Finite ∧ ({x : ℝ | C p x ∧ G p x ≠ 0}).ncard ≤ K) :
    Measurable ((goodAng ×ˢ 𝒾       ).indicator
      (fun p : ℝ × ℝ => (({x : ℝ | C p x ∧ G p x ≠ 0}).ncard : ℝ))) := by
  have hncard_meas : ∀ m : ℕ, MeasurableSet
      {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | C p x ∧ G p x ≠ 0}).ncard} := by
    intro m
    have heq : {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | C p x ∧ G p x ≠ 0}).ncard} =
        (goodAng ×ˢ 𝒾       ) ∩ {p : ℝ × ℝ | ∃ x : Fin m → ℝ, 𝒴                  x ∧
          ∀ i, C p (x i) ∧ G p (x i) ≠ 0} := by
      ext p
      simp only [𝒸                , 𝖉                , Set.mem_prod, 𝖑           , and_true]
      constructor
      · rintro ⟨hg, hge⟩
        refine ⟨hg, ?_⟩
        have hf := (hfin p hg).1
        rw [𝕢                          _ hf] at hge
        obtain ⟨t, ht_sub, ht_card⟩ := ŋ                            hge
        let e := t.equivFinOfCardEq ht_card
        refine ⟨fun i => (e.symm i).1, fun i j hij => e.symm.injective (Subtype.ext hij), fun i => ?_⟩
        exact (𝔔                       hf).mp (ht_sub (e.symm i).2)
      · rintro ⟨hg, x, hinj, hx⟩
        refine ⟨hg, ?_⟩
        have hf := (hfin p hg).1
        have hsub : 𝔐         x ⊆ {r : ℝ | C p r ∧ G p r ≠ 0} := by
          rintro _ ⟨i, rfl⟩; exact hx i
        calc m = Nat.card (Fin m) := (𝖓            m).symm
          _ = (𝔐         x).ncard := (𝕚                            hinj).symm
          _ ≤ ({r : ℝ | C p r ∧ G p r ≠ 0}).ncard := 𝓮                  hsub hf
    rw [heq]
    exact (hgood.prod MeasurableSet.univ).inter (measurableSet_ncard_ge_closed_ne hC hG m)
  have hsum : (goodAng ×ˢ 𝒾       ).indicator
        (fun p : ℝ × ℝ => (({x : ℝ | C p x ∧ G p x ≠ 0}).ncard : ℝ)) =
      fun p => ∑ m ∈ 𝕕          1 K,
        {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | C q x ∧ G q x ≠ 0}).ncard}.indicator
          (fun _ => (1 : ℝ)) p := by
    ext p
    by_cases hg : p.1 ∈ goodAng
    · rw [𝓏                    (show p ∈ goodAng ×ˢ 𝒾        from ⟨hg, trivial⟩)]
      have hle := (hfin p hg).2
      set c := ({x : ℝ | C p x ∧ G p x ≠ 0}).ncard
      have h1 : ∀ m ∈ 𝕕          1 K,
          {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | C q x ∧ G q x ≠ 0}).ncard}.indicator
            (fun _ => (1 : ℝ)) p = if m ≤ c then (1 : ℝ) else 0 := by
        intro m _
        by_cases hm : m ≤ c
        · rw [if_pos hm]
          exact 𝓏                   
            (show p ∈ {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | C q x ∧ G q x ≠ 0}).ncard}
              from ⟨hg, hm⟩) _
        · rw [if_neg hm]
          exact 𝓐                       (fun h => hm h.2) _
      rw [𝓢                rfl h1, ← Ŀ                ]
      have hfilt : (𝕕          1 K).filter (fun m => m ≤ c) = 𝕕          1 c := by
        ext m; simp only [𝓚                , Ň             ]; omega
      rw [hfilt, 𝕁               , Nat.card_Icc, nsmul_eq_mul, mul_one]
      norm_cast
    · rw [𝓐                       (show p ∉ goodAng ×ˢ 𝒾        from fun h => hg h.1)]
      symm
      exact 𝓊                  fun m _ => 𝓐                       (fun h => hg h.1) _
  rw [hsum]
  exact ň                     _ fun m _ => measurable_const.indicator (hncard_meas m)

def GoodInt (goodAng : Set ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  (∀ θ ∈ goodAng, Integrable (fun h : ℝ => g θ h) volume) ∧
  Integrable (fun θ : ℝ => ∫ h : ℝ, g θ h) (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))

lemma goodInt_of_bounded_compact {goodAng : Set ℝ}
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), θ ∈ goodAng)
    {f : ℝ → ℝ → ℝ}
    (hmeas : Measurable ((goodAng ×ˢ 𝒾       ).indicator (𝒰                f)))
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbd : ∀ θ ∈ goodAng, ∀ h : ℝ, |f θ h| ≤ C)
    (hsupp : ∀ θ ∈ goodAng, ∀ h : ℝ, R ≤ |h| → f θ h = 0) :
    GoodInt goodAng f := by
  let fg : ℝ × ℝ → ℝ := (goodAng ×ˢ 𝒾       ).indicator (𝒰                f)
  let dom : ℝ → ℝ := (Set.Icc (-R) R).indicator (fun _ => C)
  have hdom_int : Integrable dom volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hfg_le : ∀ θ h : ℝ, ‖fg (θ, h)‖ ≤ dom h := by
    intro θ h
    dsimp only [fg, dom]
    by_cases hg : θ ∈ goodAng
    · rw [𝓏                    (show (θ, h) ∈ goodAng ×ˢ 𝒾        from ⟨hg, trivial⟩),
        𝒰               , 𝓘               ]
      by_cases hh : h ∈ Set.Icc (-R) R
      · rw [𝓏                    hh]; exact hbd θ hg h
      · rw [𝓐                       hh]
        have habs : R ≤ |h| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hh
          rcases hh with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hsupp θ hg h habs, abs_zero]
    · rw [𝓐                       (show (θ, h) ∉ goodAng ×ˢ 𝒾        from fun h => hg h.1),
        norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hC) h
  have hfg_int_h : ∀ θ : ℝ, Integrable (fun h : ℝ => fg (θ, h)) volume := by
    intro θ
    have hm : Measurable (fun h : ℝ => fg (θ, h)) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    exact hdom_int.mono' hm.aestronglyMeasurable (𝔧                           fun h => hfg_le θ h)
  have hf_int_h : ∀ θ ∈ goodAng, Integrable (fun h : ℝ => f θ h) volume := by
    intro θ hθ
    have heq : (fun h : ℝ => fg (θ, h)) = (fun h : ℝ => f θ h) := by
      ext h
      exact 𝓏                    (show (θ, h) ∈ goodAng ×ˢ 𝒾        from ⟨hθ, trivial⟩) _
    rw [← heq]
    exact hfg_int_h θ
  let Fg : ℝ → ℝ := fun θ => ∫ h : ℝ, fg (θ, h)
  have hFg_sm : StronglyMeasurable Fg := hmeas.stronglyMeasurable.integral_prod_right'
  have hFg_le : ∀ θ : ℝ, ‖Fg θ‖ ≤ ∫ h : ℝ, dom h := by
    intro θ
    calc ‖∫ h : ℝ, fg (θ, h)‖
        ≤ ∫ h : ℝ, ‖fg (θ, h)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ h : ℝ, dom h := integral_mono (hfg_int_h θ).norm hdom_int (hfg_le θ)
  have hFg_int : Integrable Fg (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    have hconst : Integrable (fun _ : ℝ => ∫ h : ℝ, dom h)
        (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    exact hconst.mono' hFg_sm.aestronglyMeasurable (𝔧                           hFg_le)
  have hf_int_θ : Integrable (fun θ : ℝ => ∫ h : ℝ, f θ h)
      (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    refine hFg_int.congr ?_
    filter_upwards [hae_good] with θ hθ
    have heq : (fun h : ℝ => fg (θ, h)) = (fun h : ℝ => f θ h) := by
      ext h
      exact 𝓏                    (show (θ, h) ∈ goodAng ×ˢ 𝒾        from ⟨hθ, trivial⟩) _
    simp only [Fg, heq]
  exact ⟨hf_int_h, hf_int_θ⟩

lemma GoodInt.add {goodAng : Set ℝ}
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), θ ∈ goodAng)
    {f g : ℝ → ℝ → ℝ} (hf : GoodInt goodAng f) (hg : GoodInt goodAng g) :
    GoodInt goodAng (fun θ h => f θ h + g θ h) := by
  refine ⟨fun θ hθ => (hf.1 θ hθ).add (hg.1 θ hθ), ?_⟩
  refine (hf.2.add hg.2).congr ?_
  filter_upwards [hae_good] with θ hθ
  exact (integral_add (hf.1 θ hθ) (hg.1 θ hθ)).symm

lemma GoodInt.sub {goodAng : Set ℝ}
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), θ ∈ goodAng)
    {f g : ℝ → ℝ → ℝ} (hf : GoodInt goodAng f) (hg : GoodInt goodAng g) :
    GoodInt goodAng (fun θ h => f θ h - g θ h) := by
  refine ⟨fun θ hθ => (hf.1 θ hθ).sub (hg.1 θ hθ), ?_⟩
  refine (hf.2.sub hg.2).congr ?_
  filter_upwards [hae_good] with θ hθ
  exact (integral_sub (hf.1 θ hθ) (hg.1 θ hθ)).symm

lemma GoodInt.congr_good {goodAng : Set ℝ}
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), θ ∈ goodAng)
    {f g : ℝ → ℝ → ℝ} (hf : GoodInt goodAng f)
    (heq : ∀ θ ∈ goodAng, ∀ h : ℝ, f θ h = g θ h) :
    GoodInt goodAng g := by
  refine ⟨fun θ hθ => ?_, ?_⟩
  · have h1 : (fun h => f θ h) = (fun h => g θ h) := funext (heq θ hθ)
    rw [← h1]; exact hf.1 θ hθ
  · refine hf.2.congr ?_
    filter_upwards [hae_good] with θ hθ
    have h1 : (fun h => f θ h) = (fun h => g θ h) := funext (heq θ hθ)
    rw [h1]

lemma goodInt_Rset_deficit {n : ℕ} (hn : 1 ≤ n) (Q : ℂ[X]) (hQ : Q.Monic) (hdQ : Q.natDegree = n)
    (hgood : MeasurableSet {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0})
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      θ ∈ {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0}) :
    GoodInt {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0} (fun θ h =>
      (n : ℝ) - (({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}}).ncard : ℝ)) := by
  set goodAng : Set ℝ := {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0}
  let Cpred : (ℝ × ℝ) → ℝ → Prop := fun p x =>
    (Q.eval (𝒞           ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im = 0
  let Gfun : (ℝ × ℝ) → ℝ → ℂ := fun _ _ => (1 : ℂ)
  have hC_closed : IsClosed {q : (ℝ × ℝ) × ℝ | Cpred q.1 q.2} := by
    have hc : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        (Q.eval (𝒞           ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I))).im) := by
      have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          𝒞           ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I)) := by fun_prop
      exact 𝓙.comp                     (Q.continuous.comp hc1)
    exact isClosed_eq hc continuous_const
  have hfin : ∀ p : ℝ × ℝ, p.1 ∈ goodAng →
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).Finite ∧
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).ncard ≤ n := by
    intro p hp
    have hset : {x : ℝ | Cpred p x ∧ Gfun p x ≠ 0} = {x : ℝ | (slicePolyR Q p.1 p.2).eval x = 0} := by
      ext x; simp [Cpred, Gfun, slicePolyR_eval]
    rw [hset]
    have hp_ne : slicePolyR Q p.1 p.2 ≠ 0 := by
      intro h0; have := slicePolyR_leading_coeff Q hQ hdQ p.1 p.2
      rw [h0, 𝓧                    ] at this; exact hp this.symm
    have hrc := real_poly_roots_card_le _ hp_ne
    exact ⟨hrc.1, hrc.2.trans ((slicePolyR_natDegree_le Q p.1 p.2).trans hdQ.le)⟩
  have hmeas_N := measurable_ncard_of_closed_ne hgood Cpred hC_closed Gfun continuous_const n hfin
  have hmeas : Measurable ((goodAng ×ˢ 𝒾       ).indicator (𝒰                fun (θ h : ℝ) =>
      (n : ℝ) - (({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}}).ncard : ℝ))) := by
    have heq : (goodAng ×ˢ 𝒾       ).indicator (𝒰                fun (θ h : ℝ) =>
          (n : ℝ) - (({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}}).ncard : ℝ)) =
        fun p : ℝ × ℝ => (goodAng ×ˢ 𝒾       ).indicator (fun _ => (n : ℝ)) p -
          (goodAng ×ˢ 𝒾       ).indicator
            (fun q : ℝ × ℝ => (({x : ℝ | Cpred q x ∧ Gfun q x ≠ 0}).ncard : ℝ)) p := by
      ext p
      by_cases hg : p.1 ∈ goodAng
      · have hp : p ∈ goodAng ×ˢ 𝒾        := ⟨hg, trivial⟩
        simp only [𝓏                    hp, 𝒰               , Cpred, Gfun]
        simp
      · have hp : p ∉ goodAng ×ˢ 𝒾        := fun h => hg h.1
        simp only [𝓐                       hp, sub_self]
    rw [heq]
    exact (measurable_const.indicator (hgood.prod MeasurableSet.univ)).sub hmeas_N
  let R₀ : ℝ := 2 + ∑ j ∈ 𝒢            n, ‖Q.coeff j‖
  have hR₀ : 0 ≤ R₀ := by
    have : 0 ≤ ∑ j ∈ 𝒢            n, ‖Q.coeff j‖ := 𝓼                 fun _ _ => norm_nonneg _
    linarith
  refine goodInt_of_bounded_compact hae_good hmeas (𝒷               n) hR₀ ?_ ?_
  · intro θ hθ h
    have hle : ({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}}).ncard ≤ n := by
      simpa [Cpred, Gfun] using (hfin (θ, h) hθ).2
    have hle' : (({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}}).ncard : ℝ) ≤ n := by
      exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)]
    linarith [𝒷               (α := ℝ) ({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}}).ncard]
  · intro θ hθ h hh
    have hfull := slicePolyR_uniform_full_roots hn Q hQ hdQ hθ hh
    have hset : {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}} =
        {x : ℝ | (slicePolyR Q θ h).eval x = 0} := by
      ext x; simp [slicePolyR_eval]
    rw [hset, hfull, sub_self]

lemma goodInt_Ib {n : ℕ} (hn : 1 ≤ n) (Q : ℂ[X]) (hQ : Q.Monic) (hdQ : Q.natDegree = n)
    (hgood : MeasurableSet {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0})
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      θ ∈ {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0}) :
    GoodInt {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0} (fun θ h =>
      (({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}}).ncard : ℝ)) := by
  set goodAng : Set ℝ := {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0}
  let Cpred : (ℝ × ℝ) → ℝ → Prop := fun p x =>
    Q.eval (𝒞           ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I)) ∈
      {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}
  let Gfun : (ℝ × ℝ) → ℝ → ℂ := fun _ _ => (1 : ℂ)
  have hC_closed : IsClosed {q : (ℝ × ℝ) × ℝ | Cpred q.1 q.2} := by
    have hc : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        Q.eval (𝒞           ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I))) := by
      have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          𝒞           ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I)) := by fun_prop
      exact Q.continuous.comp hc1
    have hIb : IsClosed {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3} :=
      (isClosed_eq 𝓙                     continuous_const).inter
        (isClosed_le (continuous_abs.comp Ĺ                    ) continuous_const)
    exact hIb.preimage hc
  have hfin : ∀ p : ℝ × ℝ, p.1 ∈ goodAng →
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).Finite ∧
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).ncard ≤ n := by
    intro p hp
    have hp_ne : slicePolyR Q p.1 p.2 ≠ 0 := by
      intro h0; have := slicePolyR_leading_coeff Q hQ hdQ p.1 p.2
      rw [h0, 𝓧                    ] at this; exact hp this.symm
    have hrc := real_poly_roots_card_le _ hp_ne
    have hsub : {x : ℝ | Cpred p x ∧ Gfun p x ≠ 0} ⊆
        {x : ℝ | (slicePolyR Q p.1 p.2).eval x = 0} := by
      intro x hx
      simp only [𝒸                , slicePolyR_eval]
      exact hx.1.1
    exact ⟨hrc.1.subset hsub,
      (𝓮                  hsub hrc.1).trans (hrc.2.trans ((slicePolyR_natDegree_le Q p.1 p.2).trans hdQ.le))⟩
  have hmeas := measurable_ncard_of_closed_ne hgood Cpred hC_closed Gfun continuous_const n hfin
  have hmeas' : Measurable ((goodAng ×ˢ 𝒾       ).indicator (𝒰                fun (θ h : ℝ) =>
      (({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}}).ncard : ℝ))) := by
    convert hmeas using 1; congr 1; ext ⟨θ, h⟩; simp [Cpred, Gfun, 𝒰               ]
  let R₀ : ℝ := max 1 (1 + 3 + ∑ j ∈ 𝒢            n, ‖Q.coeff j‖)
  have hR₀ : 0 ≤ R₀ := le_trans zero_le_one (le_max_left _ _)
  refine goodInt_of_bounded_compact hae_good hmeas' (𝒷               n) hR₀ ?_ ?_
  · intro θ hθ h
    rw [abs_of_nonneg (𝒷               _)]
    exact_mod_cast (by simpa [Cpred, Gfun] using (hfin (θ, h) hθ).2)
  · intro θ _ h hh
    have hemp : {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}} = ∅ := by
      ext x; simp only [𝒸                , 𝔢                      , iff_false, not_and, not_le]
      intro him
      have hzn : R₀ ≤ ‖𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ := by
        rw [norm_mul, 𝒯                            , one_mul]
        have himz : ((x : ℂ) + (h : ℂ) * Complex.I).im = h := by simp
        calc R₀ ≤ |h| := hh
          _ = |((x : ℂ) + (h : ℂ) * Complex.I).im| := by rw [himz]
          _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := 𝓓                      _
      have hgt := poly_norm_gt_of_norm_ge hn Q hQ hdQ (by norm_num : (0 : ℝ) ≤ 3) hzn
      set z := Q.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
      have hzre : ‖z‖ = |z.re| := by
        have hz : z = (z.re : ℂ) := 𝓺           rfl (by simp [him])
        conv_lhs => rw [hz]
        rw [𝓯                , 𝓘               ]
      linarith
    rw [hemp, 𝔥              , 𝔄            ]

lemma goodInt_Mb_Rset {n : ℕ} (hn : 1 ≤ n) (Q : ℂ[X]) (hQ : Q.Monic) (hdQ : Q.natDegree = n)
    {τ : ℝ} (hτ : 0 < τ)
    (hgood : MeasurableSet {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0})
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      θ ∈ {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0}) :
    GoodInt {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0} (fun θ h =>
      (({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}}).ncard : ℝ)) := by
  set goodAng : Set ℝ := {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0}
  let Cpred : (ℝ × ℝ) → ℝ → Prop := fun p x =>
    (Q.eval (𝒞           ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im =
      τ * ‖Q.eval (𝒞           ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))‖ ^ 2
  let Gfun : (ℝ × ℝ) → ℝ → ℂ := fun p x =>
    1 + Complex.I * (τ : ℂ) * Q.eval (𝒞           ((p.1 : ℂ) * Complex.I) *
      ((x : ℂ) + (p.2 : ℂ) * Complex.I))
  have hc_eval : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      Q.eval (𝒞           ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I))) := by
    have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        𝒞           ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I)) := by fun_prop
    exact Q.continuous.comp hc1
  have hC_closed : IsClosed {q : (ℝ × ℝ) × ℝ | Cpred q.1 q.2} :=
    isClosed_eq (𝓙.comp                     hc_eval)
      (continuous_const.mul ((continuous_norm.comp hc_eval).pow 2))
  have hG_cont : Continuous (𝒰                Gfun) :=
    continuous_const.add (continuous_const.mul hc_eval)
  have hfin : ∀ p : ℝ × ℝ, p.1 ∈ goodAng →
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).Finite ∧
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).ncard ≤ 2 * n := by
    intro p _
    have hcr := circ_roots_finite_and_card_le hn Q hQ hdQ hτ p.1 p.2
    have hsub : {x : ℝ | Cpred p x ∧ Gfun p x ≠ 0} ⊆ {x : ℝ | Cpred p x} := fun _ hx => hx.1
    exact ⟨hcr.1.subset hsub, (𝓮                  hsub hcr.1).trans hcr.2⟩
  have hmeas := measurable_ncard_of_closed_ne hgood Cpred hC_closed Gfun hG_cont (2 * n) hfin
  have hmeas' : Measurable ((goodAng ×ˢ 𝒾       ).indicator (𝒰                fun (θ h : ℝ) =>
      (({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}}).ncard : ℝ))) := by
    convert hmeas using 1; congr 1; ext ⟨θ, h⟩; simp [Cpred, Gfun, 𝒰               , Mb_image_Rset]
  let R₀ : ℝ := max 1 (1 + (1 / τ) + ∑ j ∈ 𝒢            n, ‖Q.coeff j‖)
  have hR₀ : 0 ≤ R₀ := le_trans zero_le_one (le_max_left _ _)
  refine goodInt_of_bounded_compact hae_good hmeas' (𝒷               (2 * n)) hR₀ ?_ ?_
  · intro θ hθ h
    rw [abs_of_nonneg (𝒷               _)]
    have hle : ({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}}).ncard ≤ 2 * n := by
      simpa [Cpred, Gfun, Mb_image_Rset] using (hfin (θ, h) hθ).2
    exact_mod_cast hle
  · intro θ _ h hh
    have hemp : {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}} = ∅ := by
      ext x; simp only [𝒸                , 𝔢                      , iff_false, Mb_image_Rset]
      rintro ⟨hwim, _⟩
      have hzn : R₀ ≤ ‖𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ := by
        rw [norm_mul, 𝒯                            , one_mul]
        have himz : ((x : ℂ) + (h : ℂ) * Complex.I).im = h := by simp
        calc R₀ ≤ |h| := hh
          _ = |((x : ℂ) + (h : ℂ) * Complex.I).im| := by rw [himz]
          _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := 𝓓                      _
      have hgt := poly_norm_gt_of_norm_ge hn Q hQ hdQ (by positivity : (0 : ℝ) ≤ 1 / τ) hzn
      have hle := norm_le_inv_of_im_eq_mul_norm_sq hτ hwim
      linarith
    rw [hemp, 𝔥              , 𝔄            ]

lemma goodInt_Mb_Ib {n : ℕ} (hn : 1 ≤ n) (Q : ℂ[X]) (hQ : Q.Monic) (hdQ : Q.natDegree = n)
    {τ : ℝ} (hτ : 0 < τ)
    (hgood : MeasurableSet {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0})
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      θ ∈ {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0}) :
    GoodInt {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0} (fun θ h =>
      (({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}}).ncard : ℝ)) := by
  set goodAng : Set ℝ := {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0}
  let Cpred : (ℝ × ℝ) → ℝ → Prop := fun p x =>
    (Q.eval (𝒞           ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im =
      τ * ‖Q.eval (𝒞           ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))‖ ^ 2 ∧
    ‖Q.eval (𝒞           ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))‖ ^ 2 ≤
      9 / (1 + 9 * τ ^ 2)
  let Gfun : (ℝ × ℝ) → ℝ → ℂ := fun _ _ => (1 : ℂ)
  have hc_eval : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      Q.eval (𝒞           ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I))) := by
    have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        𝒞           ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I)) := by fun_prop
    exact Q.continuous.comp hc1
  have hC_closed : IsClosed {q : (ℝ × ℝ) × ℝ | Cpred q.1 q.2} :=
    (isClosed_eq (𝓙.comp                     hc_eval)
      (continuous_const.mul ((continuous_norm.comp hc_eval).pow 2))).inter
      (isClosed_le ((continuous_norm.comp hc_eval).pow 2) continuous_const)
  have hfin : ∀ p : ℝ × ℝ, p.1 ∈ goodAng →
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).Finite ∧
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).ncard ≤ 2 * n := by
    intro p _
    have hcr := circ_roots_finite_and_card_le hn Q hQ hdQ hτ p.1 p.2
    have hsub : {x : ℝ | Cpred p x ∧ Gfun p x ≠ 0} ⊆
        {x : ℝ | (Q.eval (𝒞           ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im =
          τ * ‖Q.eval (𝒞           ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))‖ ^ 2} :=
      fun _ hx => hx.1.1
    exact ⟨hcr.1.subset hsub, (𝓮                  hsub hcr.1).trans hcr.2⟩
  have hmeas := measurable_ncard_of_closed_ne hgood Cpred hC_closed Gfun continuous_const (2 * n) hfin
  have hmeas' : Measurable ((goodAng ×ˢ 𝒾       ).indicator (𝒰                fun (θ h : ℝ) =>
      (({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}}).ncard : ℝ))) := by
    convert hmeas using 1; congr 1; ext ⟨θ, h⟩; simp [Cpred, Gfun, 𝒰               , Mb_image_Ib hτ]
  let R₀ : ℝ := max 1 (1 + (1 / τ) + ∑ j ∈ 𝒢            n, ‖Q.coeff j‖)
  have hR₀ : 0 ≤ R₀ := le_trans zero_le_one (le_max_left _ _)
  refine goodInt_of_bounded_compact hae_good hmeas' (𝒷               (2 * n)) hR₀ ?_ ?_
  · intro θ hθ h
    rw [abs_of_nonneg (𝒷               _)]
    have hle : ({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) ''
          {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}}).ncard ≤ 2 * n := by
      simpa [Cpred, Gfun, Mb_image_Ib hτ] using (hfin (θ, h) hθ).2
    exact_mod_cast hle
  · intro θ _ h hh
    have hemp : {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) ''
          {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}} = ∅ := by
      ext x; simp only [𝒸                , 𝔢                      , iff_false, Mb_image_Ib hτ]
      rintro ⟨hwim, _⟩
      have hzn : R₀ ≤ ‖𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ := by
        rw [norm_mul, 𝒯                            , one_mul]
        have himz : ((x : ℂ) + (h : ℂ) * Complex.I).im = h := by simp
        calc R₀ ≤ |h| := hh
          _ = |((x : ℂ) + (h : ℂ) * Complex.I).im| := by rw [himz]
          _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := 𝓓                      _
      have hgt := poly_norm_gt_of_norm_ge hn Q hQ hdQ (by positivity : (0 : ℝ) ≤ 1 / τ) hzn
      have hle := norm_le_inv_of_im_eq_mul_norm_sq hτ hwim
      linarith
    rw [hemp, 𝔥              , 𝔄            ]

end OMA.Erdos114R1H2R1H1R1H2R1H2R1H2R1H1R1H2

theorem Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_case2Proof :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  open Polynomial MeasureTheory Real OMA.Erdos114R1H2R1H1R1H2R1H2R1H2R1H1R1H2 in
  intro n hn τ F P hτ _ hFm hFd _ _ _ hflow
  have hn1 : 1 ≤ n := by omega
  have hP1 := hflow 1 ⟨zero_le_one, le_rfl⟩
  have hP1m : (P 1).Monic := hP1.1
  have hP1d : (P 1).natDegree = n := hP1.2.1
  have hXm : (X ^ n : ℂ[X]).Monic := 𝔙                      n
  have hXd : (X ^ n : ℂ[X]).natDegree = n := 𝔈                          n
  dsimp only
  set N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
    (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
  set D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
    (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
  set Rset : Set ℂ := {w | w.im = 0}
  set Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
  set Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
  set Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
  let goodAng : Set ℝ := {θ : ℝ | 𝒩        ((n : ℝ) * θ) ≠ 0}
  have hgoodAng_meas : MeasurableSet goodAng := by
    have hcont : Continuous (fun θ : ℝ => 𝒩        ((n : ℝ) * θ)) := by fun_prop
    exact (isClosed_eq hcont continuous_const).measurableSet.compl
  have hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), θ ∈ goodAng := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
    have hset : {θ : ℝ | ¬(θ ∈ Set.Ioo (0 : ℝ) Real.pi → θ ∈ goodAng)} =
        goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi := by
      ext θ; simp only [𝒸                , 𝖉                , Set.mem_compl_iff]; tauto
    rw [hset]
    have hfin : (goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi).Finite := by
      have hsub : goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi ⊆
          (fun k : ℕ => (k : ℝ) * Real.pi / (n : ℝ)) '' (𝒢            n : Set ℕ) := by
        intro θ ⟨hsin0, h0, hpi⟩
        have hsin : 𝒩        ((n : ℝ) * θ) = 0 := by simpa [goodAng] using hsin0
        obtain ⟨m, hm⟩ := Ŕ.mp                    hsin
        have hn_pos : (0 : ℝ) < n := 𝓭.mpr            (by omega)
        have hm_pos : 0 < m := by
          by_contra hle; push Not at hle
          have : (m : ℝ) * Real.pi ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) 𝓅.le          
          nlinarith only [hm, h0, this, hn_pos]
        have hm_lt : m < (n : ℤ) := by
          by_contra hge; push Not at hge
          have : (n : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hge) 𝓅.le          
          nlinarith only [hm, hpi, this, hn_pos]
        refine ⟨m.toNat, 𝓇.mpr              (𝒪.mpr                (by omega)), ?_⟩
        have hm_cast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        dsimp only
        rw [hm_cast, hm, mul_div_cancel_left₀ _ hn_pos.ne']
      exact ((𝓈                   _).image _).subset hsub
    exact hfin.measure_zero _
  have hRset_union : Rset = Ib ∪ Jr := by
    ext w; simp only [Rset, Ib, Jr, 𝒸                , Set.mem_union]
    constructor
    · intro hw; rcases le_or_gt |w.re| 3 with h | h; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hIb_Jr_disj : Disjoint Ib Jr := by
    rw [𝒱                ]; intro w h1 h2; linarith [h1.2, h2.2]
  have hMb_union : Mb '' Rset = (Mb '' Ib) ∪ (Mb '' Jr) := by
    rw [hRset_union, Set.image_union]
  have hMb_disj : Disjoint (Mb '' Ib) (Mb '' Jr) := by
    rw [𝒱                ]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    have h12 : w₁ = w₂ := Mb_injOn_Rset hw₁.1 hw₂.1 heq.symm
    subst h12; linarith [hw₁.2, hw₂.2]
  have hN_split_Rset : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n → ∀ θ ∈ goodAng, ∀ h : ℝ,
      N Q Rset θ h = N Q Ib θ h + N Q Jr θ h := by
    intro Q hQm hQd θ hθ h
    have hp_ne : slicePolyR Q θ h ≠ 0 := by
      intro h0; have := slicePolyR_leading_coeff Q hQm hQd θ h
      rw [h0, 𝓧                    ] at this; exact hθ this.symm
    have hfin_R : ({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Rset}).Finite := by
      have hset : {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Rset} = {x : ℝ | (slicePolyR Q θ h).eval x = 0} := by
        ext x; simp [Rset, slicePolyR_eval]
      rw [hset]; exact (real_poly_roots_card_le _ hp_ne).1
    have hunion : {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Rset} =
        {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Ib} ∪
        {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Jr} := by
      ext x; simp [hRset_union]
    have hdisj : Disjoint
        {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Ib}
        {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Jr} := by
      rw [𝒱                ]; intro x hx1 hx2
      exact 𝒱.mp                 hIb_Jr_disj hx1 hx2
    have hfin1 : ({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Ib}).Finite := hfin_R.subset (by rw [hunion]; exact 𝕵                    )
    have hfin2 : ({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Jr}).Finite := hfin_R.subset (by rw [hunion]; exact 𝕯                     )
    dsimp only [N]
    rw [hunion, 𝖅                  hdisj hfin1 hfin2, 𝖒           ]
  have hN_split_Mb : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n → ∀ θ h : ℝ,
      N Q (Mb '' Rset) θ h = N Q (Mb '' Ib) θ h + N Q (Mb '' Jr) θ h := by
    intro Q hQm hQd θ h
    have hcr := circ_roots_finite_and_card_le hn1 Q hQm hQd hτ θ h
    have hfin_R : ({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Rset}).Finite := by
      refine hcr.1.subset fun x hx => ?_
      have hx' := hx
      rw [Mb_image_Rset] at hx'
      exact hx'.1
    have hunion : {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Rset} =
        {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Ib} ∪
        {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Jr} := by
      ext x; simp [hMb_union]
    have hdisj : Disjoint
        {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Ib}
        {x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Jr} := by
      rw [𝒱                ]; intro x hx1 hx2
      exact 𝒱.mp                 hMb_disj hx1 hx2
    have hfin1 : ({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Ib}).Finite :=
      hfin_R.subset (by rw [hunion]; exact 𝕵                    )
    have hfin2 : ({x : ℝ | Q.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Jr}).Finite :=
      hfin_R.subset (by rw [hunion]; exact 𝕯                     )
    dsimp only [N]
    rw [hunion, 𝖅                  hdisj hfin1 hfin2, 𝖒           ]
  have hI_R_X := goodInt_Rset_deficit hn1 (X ^ n : ℂ[X]) hXm hXd hgoodAng_meas hae_good
  have hI_R_F := goodInt_Rset_deficit hn1 F hFm hFd hgoodAng_meas hae_good
  have hI_R_P1 := goodInt_Rset_deficit hn1 (P 1) hP1m hP1d hgoodAng_meas hae_good
  have hI_Ib_X := goodInt_Ib hn1 (X ^ n : ℂ[X]) hXm hXd hgoodAng_meas hae_good
  have hI_Ib_F := goodInt_Ib hn1 F hFm hFd hgoodAng_meas hae_good
  have hI_Ib_P1 := goodInt_Ib hn1 (P 1) hP1m hP1d hgoodAng_meas hae_good
  have hI_MbR_X := goodInt_Mb_Rset hn1 (X ^ n : ℂ[X]) hXm hXd hτ hgoodAng_meas hae_good
  have hI_MbR_P1 := goodInt_Mb_Rset hn1 (P 1) hP1m hP1d hτ hgoodAng_meas hae_good
  have hI_MbIb_X := goodInt_Mb_Ib hn1 (X ^ n : ℂ[X]) hXm hXd hτ hgoodAng_meas hae_good
  have hI_MbIb_P1 := goodInt_Mb_Ib hn1 (P 1) hP1m hP1d hτ hgoodAng_meas hae_good
  have hI_L1 : GoodInt goodAng (fun θ h => (n : ℝ) - N F Rset θ h) := hI_R_F
  have hI_L2 : GoodInt goodAng (fun θ h => N (X ^ n) (Mb '' Rset) θ h - N (P 1) (Mb '' Rset) θ h) :=
    hI_MbR_X.sub hae_good hI_MbR_P1
  have hI_R1 : GoodInt goodAng (fun θ h =>
      N (X ^ n) Ib θ h - N F Ib θ h - N (X ^ n) (Mb '' Ib) θ h + N (P 1) (Mb '' Ib) θ h) :=
    ((hI_Ib_X.sub hae_good hI_Ib_F).sub hae_good hI_MbIb_X).add hae_good hI_MbIb_P1
  have hI_R2 : GoodInt goodAng (fun θ h => N (P 1) Jr θ h - N F Jr θ h) := by
    refine ((hI_R_F.sub hae_good hI_R_P1).add hae_good (hI_Ib_F.sub hae_good hI_Ib_P1)).congr_good hae_good ?_
    intro θ hθ h
    have h1 := hN_split_Rset F hFm hFd θ hθ h
    have h2 := hN_split_Rset (P 1) hP1m hP1d θ hθ h
    linarith
  have hI_R3 : GoodInt goodAng (fun θ h =>
      N (X ^ n) Jr θ h - N (P 1) Jr θ h - N (X ^ n) (Mb '' Jr) θ h + N (P 1) (Mb '' Jr) θ h) := by
    have hJrXP : GoodInt goodAng (fun θ h => N (X ^ n) Jr θ h - N (P 1) Jr θ h) := by
      refine ((hI_R_P1.sub hae_good hI_R_X).add hae_good (hI_Ib_P1.sub hae_good hI_Ib_X)).congr_good hae_good ?_
      intro θ hθ h
      have h1 := hN_split_Rset (X ^ n) hXm hXd θ hθ h
      have h2 := hN_split_Rset (P 1) hP1m hP1d θ hθ h
      linarith
    have hMbJrX : GoodInt goodAng (fun θ h => N (X ^ n) (Mb '' Jr) θ h) := by
      refine (hI_MbR_X.sub hae_good hI_MbIb_X).congr_good hae_good ?_
      intro θ _ h
      have h1 := hN_split_Mb (X ^ n) hXm hXd θ h
      linarith
    have hMbJrP1 : GoodInt goodAng (fun θ h => N (P 1) (Mb '' Jr) θ h) := by
      refine (hI_MbR_P1.sub hae_good hI_MbIb_P1).congr_good hae_good ?_
      intro θ _ h
      have h1 := hN_split_Mb (P 1) hP1m hP1d θ h
      linarith
    exact (hJrXP.sub hae_good hMbJrX).add hae_good hMbJrP1
  have hD_add : ∀ f g : ℝ → ℝ → ℝ, GoodInt goodAng f → GoodInt goodAng g →
      D (fun θ h => f θ h + g θ h) = D f + D g := by
    intro f g hf hg
    dsimp only [D]
    rw [← mul_add, ← integral_add hf.2 hg.2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae_good] with θ hθ
    exact integral_add (hf.1 θ hθ) (hg.1 θ hθ)
  have hD_sub : ∀ f g : ℝ → ℝ → ℝ, GoodInt goodAng f → GoodInt goodAng g →
      D (fun θ h => f θ h - g θ h) = D f - D g := by
    intro f g hf hg
    dsimp only [D]
    rw [← mul_sub, ← integral_sub hf.2 hg.2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae_good] with θ hθ
    exact integral_sub (hf.1 θ hθ) (hg.1 θ hθ)
  rw [← hD_sub _ _ hI_L1 hI_L2, ← hD_add _ _ hI_R1 hI_R2,
    ← hD_add _ _ (hI_R1.add hae_good hI_R2) hI_R3]
  dsimp only [D]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hae_good] with θ hθ
  refine integral_congr_ae ?_
  have hae_h : ∀ᵐ h : ℝ ∂volume, h ≠ 0 := by
    rw [ae_iff]
    have hset : {h : ℝ | ¬ h ≠ 0} = {0} := by ext h; simp
    rw [hset]
    exact measure_singleton 0
  filter_upwards [hae_h] with h hh
  have hXn : N (X ^ n) Rset θ h = (n : ℝ) := by
    dsimp only [N, Rset]
    exact_mod_cast N_X_pow_Rset_eq_n hn1 hθ hh
  have hSX := hN_split_Rset (X ^ n) hXm hXd θ hθ h
  have hSF := hN_split_Rset F hFm hFd θ hθ h
  have hMX := hN_split_Mb (X ^ n) hXm hXd θ h
  have hMP := hN_split_Mb (P 1) hP1m hP1d θ h
  linarith

end OMACombCase2


theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 :=
  OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.main OMACombCase1.Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_case1Proof OMACombCase2.Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_case2Proof
