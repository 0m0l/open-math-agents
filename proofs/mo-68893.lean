import OMAStatements.S_mo_68893
import Mathlib
open ENNReal renaming ofReal → 𝒥,ofReal_rpow_of_nonneg → 𝒻,rpow_mul → 𝓏,toReal_ofReal → 𝓒,ofReal_le_ofReal_iff → 𝓢,rpow_one → 𝓯,lintegral_mul_le_Lp_mul_Lq → 𝓼,measurable_ofReal → 𝔈,ofReal_ne_top → 𝔖,ofReal_lt_top → 𝔗,toReal_ofNat → 𝔚,rpow_le_rpow → 𝔛,rpow_lt_top_of_nonneg → 𝔨,ofReal_sum_of_nonneg → 𝔪,continuous_ofReal → 𝔯,ofReal_le_ofReal → 𝔱,rpow_natCast → 𝔾,ofReal_mul → 𝕂,top_rpow_of_pos → 𝕵,one_le_ofReal → 𝕶,ofReal_zero → 𝕷,ofReal_pos → 𝕸,mul_rpow_of_nonneg → 𝕹
open Filter renaming eventually_of_mem → 𝓠,eventually_all → 𝔁,EventuallyEq → 𝖒
open Filter.Eventually renaming of_forall → 𝒞
open Finset renaming sum_congr → 𝒬,univ → 𝒯,sum_nonneg → 𝒲,sum_le_sum → 𝒴,sum_mul → 𝓂,mul_sum → 𝓆,single_le_sum → 𝓌,sum_add_distrib → 𝓗,mem_univ → 𝓚,aestronglyMeasurable_fun_sum → 𝓥,prod_congr → 𝓨,mem_insert_of_mem → 𝓫,sum_apply → 𝓱,sum_comm → 𝓴,prod_insert → 𝓽,measurable_prod → 𝔀,induction_on → 𝔅,card_univ → 𝔐,mem_insert_self → 𝔔,sum_eq_zero → 𝔤,abs_sum_le_sum_abs → 𝔰,sum_sub_distrib → 𝔸,sum_neg_distrib → 𝔹,prod_le_prod' → 𝕀,sum_insert → 𝕊,prod_const → 𝕌,sum_smul → 𝕐,smul_sum → 𝕒,univ_nonempty → 𝖉,sum_mul_sum → 𝖊,sum_mul_sq_le_sq_mul_sq → 𝖋,sum_ite_eq → 𝖌,sum_const_zero → 𝖍,not_nonempty_iff_eq_empty → 𝖎,not_nonempty_empty → 𝖏,card_insert_of_notMem → 𝖐
open Fintype renaming sum_prod_type → 𝓧,card_fin → 𝓮,card_prod → 𝔦
open Function renaming update → 𝒱,mem_support → 𝓀,comp_apply → 𝓶,support → 𝔊,update_of_ne → 𝔲,update_idem → 𝕳,update_eq_self → 𝕴
open Matrix renaming conjTranspose_eq_transpose_of_trivial → 𝓇,nonsing_inv_mul → 𝓑,mulVec_mulVec → 𝓩,mul_assoc → 𝓰,diagonal → 𝓳,mulVec → 𝓵,mul_one → 𝓾,one_mulVec → 𝓿,det_transpose → 𝔂,IsHermitian → 𝔇,mul_apply → 𝔏,transpose_mul → 𝔜,of_apply → 𝔫,star_eq_conjTranspose → 𝔭,transpose_apply → 𝔵,mul_nonsing_inv → 𝔶,inv_eq_left_inv → 𝔷,det_apply → 𝕎,det_mul → 𝕔,toLin' → 𝕕,vecMul_transpose → 𝕺,updateRow_self → 𝕻,updateRow_ne → 𝕼,transpose_transpose → 𝕽,toLin'_apply → 𝕾,one_apply → 𝕿,mulVec_zero → 𝖀,inv_def → 𝖁,dotProduct_mulVec → 𝖂,diagonal_transpose → 𝖃,diagonal_one → 𝖄,diagonal_mul_diagonal → 𝖅,det_one → 𝖆,det → 𝖇,adjugate_apply → 𝖈
open Matrix.PosDef renaming of_dotProduct_mulVec_pos → 𝔍
open MeasureTheory renaming integral_nonneg → 𝒢,integral_congr_ae → 𝒪,integral_const_mul → 𝒰,ofReal_integral_eq_lintegral_ofReal → 𝒶,setIntegral_eq_integral_of_forall_compl_eq_zero → 𝒸,lintegral_congr → 𝒹,integral_mono → 𝒽,integral_finset_sum → 𝓁,integral_add → 𝓃,integral_sub_left_eq_self → 𝓅,integral_mul_const → 𝓉,integrable_indicator_iff → 𝓊,volume_preserving_piFinSuccAbove → 𝓋,norm_integral_le_integral_norm → 𝓍,setIntegral_congr_fun → 𝓎,integral_sub → 𝓓,integral_finsetSum → 𝓔,integral_image_eq_integral_abs_det_fderiv_smul → 𝓖,tendsto_integral_of_dominated_convergence → 𝓛,setIntegral_le_integral → 𝓜,lintegral_prod_symm → 𝓷,integral_prod_symm → 𝓺,integral_indicator → 𝓻,integral_sub_right_eq_self → 𝔉,integrableOn_congr_fun → 𝔓,setIntegral_mono_set → 𝔘,integrable_finsetSum → 𝔙,convolution_def → 𝔟,lintegral_mono → 𝔢,integral_prod → 𝔥,IntegrableOn → 𝔧,volume_preserving_funUnique → 𝕟,setIntegral_mono_on → 𝕠,lintegral_prod_mul → 𝕡,lintegral_liminf_le → 𝕢,lintegral_const_mul → 𝕣,lintegral_congr_ae → 𝕤,integral_of_hasDerivAt_of_tendsto → 𝕥,integral_neg_eq_self → 𝕦,integral_neg → 𝕧,integral_map → 𝕨,integral_eq_zero_of_ae → 𝕩,integral_div → 𝕪,integral_Iic_of_hasDerivAt_of_tendsto' → 𝕫,integrable_prod_iff' → 𝕬,integrable_prod_iff → 𝕭,integrable_map_measure → 𝕮,integrable_congr → 𝕯,integrableOn_image_iff_integrableOn_abs_det_fderiv_smul → 𝕰,convolution → 𝕱
open MeasureTheory.Measure renaming integral_comp_smul → 𝔄
open Nat renaming cast_add_one_pos → 𝔡,cast_nonneg → 𝕙,cast_ofNat → 𝕞,cast_lt → 𝕲
open Real renaming sqrt → 𝒜,norm_eq_abs → 𝒩,sqrt_nonneg → 𝒳,rpow_nonneg → 𝒾,sqrt_le_sqrt → 𝒿,sqrt_mul → 𝓈,sq_sqrt → 𝓐,zero_rpow → 𝓙,rpow_natCast → 𝓣,rpow_mul → 𝓦,rpow_le_rpow → 𝓪,enorm_eq_ofReal_abs → 𝓭,sqrt_sq → 𝓲,dist_eq → 𝓸,rpow_two → 𝔃,sqrt_pos → 𝔎,holderConjugate_iff → 𝔑,HolderConjugate → 𝔞,norm_of_nonneg → 𝔣,rpow_one → 𝔳,rpow_add → 𝔴,rpow_pos_of_pos → 𝕄,sqrt_sq_eq_abs → 𝕆,mul_self_sqrt → 𝕍,sqrt_eq_rpow → 𝕏,sInf_nonneg → 𝕓,sqrt_zero → 𝖔,rpow_le_rpow_of_exponent_le → 𝖕,rpow_le_one → 𝖖,mul_rpow → 𝖗,le_sqrt_of_sq_le → 𝖘,hasDerivAt_rpow_const → 𝖙,enorm_eq_ofReal → 𝖚
open Set renaming indicator_of_mem → 𝒵,indicator_of_notMem → 𝒷,inter_eq_self_of_subset_left → 𝓬,mem_preimage → 𝓹,mem_image → 𝔒,mem_inter_iff → 𝔩,mem_setOf_eq → 𝔮,mem_univ → 𝕁,inter_subset_left → 𝕃,inter_assoc → 𝕘,univ → 𝕚,mem_iUnion → 𝕛,inter_self → 𝕝


namespace OMA.Mo68893Proof

open Bundle Manifold MeasureTheory Filter Topology
open scoped ContDiff BigOperators

abbrev E (n : ℕ) := OMA.S_mo_68893.E n

/-! ### Section 1: Partial derivatives, Laplacian, and integration by parts on `E n` -/

noncomputable def pderiv {n : ℕ} (i : Fin n) (f : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

lemma pderiv_add {n : ℕ} (i : Fin n) {f g : E n → ℝ} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  simp [pderiv, fderiv_fun_add hf hg]

lemma pderiv_sub {n : ℕ} (i : Fin n) {f g : E n → ℝ} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y - g y) x = pderiv i f x - pderiv i g x := by
  simp [pderiv, fderiv_fun_sub hf hg]

lemma pderiv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : E n → ℝ} {x : E n}
    (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y => c * f y) x = c * pderiv i f x := by
  simp [pderiv, fderiv_const_mul hf]

lemma pderiv_mul {n : ℕ} (i : Fin n) {f g : E n → ℝ} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  simp only [pderiv, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma pderiv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n) {f : ι → E n → ℝ} {x : E n}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    pderiv i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv i (f a) x := by
  simp only [pderiv, fderiv_fun_sum hf, ContinuousLinearMap.sum_apply]

lemma pderiv_contDiff {n : ℕ} (i : Fin n) {f : E n → ℝ} {m : ℕ∞}
    (hf : ContDiff ℝ (m + 1) f) : ContDiff ℝ m (pderiv i f) := by
  unfold pderiv
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma pderiv_contDiff_top {n : ℕ} (i : Fin n) {f : E n → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pderiv i f) := by
  apply pderiv_contDiff
  simpa using hf

lemma pderiv_hasCompactSupport {n : ℕ} (i : Fin n) {f : E n → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (pderiv i f) := by
  refine (hf.fderiv ℝ).mono ?_
  intro x hx
  simp only [𝓀                   , pderiv] at hx ⊢
  intro h0
  exact hx (by simp [h0])

lemma pderiv_pderiv_eq_fderiv2 {n : ℕ} (a b : Fin n) {f : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) :
    pderiv a (pderiv b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a (1 : ℝ))
        (EuclideanSpace.single b (1 : ℝ)) := by
  have hcd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x := hcd.differentiableAt (by simp)
  have hev : HasFDerivAt (fun y => fderiv ℝ f y (EuclideanSpace.single b (1 : ℝ)))
      ((fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single b (1 : ℝ))) x := by
    simpa using hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single b (1 : ℝ)) x)
  unfold pderiv
  rw [hev.fderiv]
  rfl

lemma pderiv_comm {n : ℕ} (i j : Fin n) {f : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  rw [pderiv_pderiv_eq_fderiv2 i j hf, pderiv_pderiv_eq_fderiv2 j i hf]
  exact (hf.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

lemma laplacian_eq_sum_pderiv {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ 2 f) (x : E n) :
    Laplacian.laplacian f x = ∑ i : Fin n, pderiv i (pderiv i f) x := by
  have hlap := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)
  rw [congr_fun hlap x]
  refine 𝒬                rfl fun i _ => ?_
  have hb : (EuclideanSpace.basisFun (Fin n) ℝ) i = EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  rw [hb, pderiv_pderiv_eq_fderiv2 i i hf.contDiffAt, iteratedFDeriv_two_apply]
  rfl

lemma gradient_norm_sq_eq_sum_pderiv {n : ℕ} {f : E n → ℝ} {x : E n} :
    ‖gradient f x‖ ^ 2 = ∑ i : Fin n, (pderiv i f x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine 𝒬                rfl fun i _ => ?_
  rw [𝒩               , sq_abs]
  congr 1
  have hinner : inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) = pderiv i f x := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [← hinner, EuclideanSpace.inner_single_right]
  simp

lemma hasDerivAt_update_coord {n : ℕ} (i : Fin n) {f : E n → ℝ}
    (hf : Differentiable ℝ f) (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (WithLp.toLp 2 (𝒱               x i s)))
      (pderiv i f (WithLp.toLp 2 (𝒱               x i t))) t := by
  have hupd : ∀ s : ℝ, WithLp.toLp 2 (𝒱               x i s) =
      WithLp.toLp 2 (𝒱               x i t) + (s - t) • EuclideanSpace.single i (1 : ℝ) := by
    intro s
    ext k
    by_cases hk : k = i
    · subst hk; simp [PiLp.single_apply]
    · simp [𝒱              , hk, PiLp.single_apply]
  have hline : HasDerivAt (fun s : ℝ => WithLp.toLp 2 (𝒱               x i s))
      (EuclideanSpace.single i (1 : ℝ)) t := by
    have h0 : HasDerivAt (fun s : ℝ =>
        WithLp.toLp 2 (𝒱               x i t) + (s - t) • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) t := by
      simpa using (((hasDerivAt_id t).sub_const t).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add (WithLp.toLp 2 (𝒱               x i t))
    exact h0.congr_of_eventuallyEq (𝒞                           hupd)
  exact (hf (WithLp.toLp 2 (𝒱               x i t))).hasFDerivAt.comp_hasDerivAt t hline

lemma tendsto_zero_of_hasCompactSupport_line {n : ℕ} (i : Fin n) {f : E n → ℝ}
    (hf : HasCompactSupport f) (x : Fin n → ℝ) :
    Tendsto (fun t : ℝ => f (WithLp.toLp 2 (𝒱               x i t))) atBot (nhds 0) ∧
    Tendsto (fun t : ℝ => f (WithLp.toLp 2 (𝒱               x i t))) atTop (nhds 0) := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall (0 : E n)
  have hzero : ∀ t : ℝ, R < |t| → f (WithLp.toLp 2 (𝒱               x i t)) = 0 := by
    intro t ht
    by_contra hne
    have hmem : WithLp.toLp 2 (𝒱               x i t) ∈ tsupport f :=
      subset_tsupport f (𝓀.mpr                    hne)
    have hnorm : ‖WithLp.toLp 2 (𝒱               x i t)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have hle : |t| ≤ ‖WithLp.toLp 2 (𝒱               x i t)‖ := by
      have h1 := PiLp.norm_apply_le (WithLp.toLp 2 (𝒱               x i t)) i
      simpa using h1
    linarith
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-max R 0)] with t ht
    symm
    apply hzero
    rw [abs_of_neg (by linarith [le_max_right R 0])]
    linarith [le_max_left R 0]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max R 0)] with t ht
    symm
    apply hzero
    rw [abs_of_pos (by linarith [le_max_right R 0])]
    linarith [le_max_left R 0]

lemma integrable_update_line {n : ℕ} (i : Fin n) {g : E n → ℝ}
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) (x : Fin n → ℝ) :
    Integrable (fun t : ℝ => g (WithLp.toLp 2 (𝒱               x i t))) := by
  have hline_cont : Continuous (fun t : ℝ => WithLp.toLp 2 (𝒱               x i t)) := by
    have hupd : (fun t : ℝ => WithLp.toLp 2 (𝒱               x i t)) =
        fun t : ℝ => WithLp.toLp 2 (𝒱               x i 0) +
          t • EuclideanSpace.single i (1 : ℝ) := by
      funext t; ext k; by_cases hk : k = i
      · subst hk; simp [PiLp.single_apply]
      · simp [𝒱              , hk, PiLp.single_apply]
    rw [hupd]
    exact continuous_const.add (continuous_id.smul continuous_const)
  refine (hg_cont.comp hline_cont).integrable_of_hasCompactSupport ?_
  obtain ⟨R, hR⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : E n)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -max R 0) (b := max R 0)) ?_
  intro t ht
  simp only [𝓀                   ] at ht
  have hmem : WithLp.toLp 2 (𝒱               x i t) ∈ tsupport g := subset_tsupport g ht
  have hnorm : ‖WithLp.toLp 2 (𝒱               x i t)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have hle : |t| ≤ ‖WithLp.toLp 2 (𝒱               x i t)‖ := by
    have h1 := PiLp.norm_apply_le (WithLp.toLp 2 (𝒱               x i t)) i
    simpa using h1
  have hleR : |t| ≤ R := hle.trans hnorm
  exact ⟨by linarith [neg_abs_le t, le_max_left R 0], by linarith [le_abs_self t, le_max_left R 0]⟩

lemma abs_le_integral_pderiv_line {n : ℕ} (i : Fin n) {f : E n → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) (x : Fin n → ℝ) :
    |f (WithLp.toLp 2 x)| ≤
      ∫ t : ℝ, |pderiv i f (WithLp.toLp 2 (𝒱               x i t))| := by
  have hdiff : Differentiable ℝ f := hf_cd.differentiable (by simp)
  have hcd_p : Continuous (pderiv i f) :=
    (pderiv_contDiff i (m := 0) (by simpa using hf_cd)).continuous
  have hint_g : Integrable (fun t : ℝ => pderiv i f (WithLp.toLp 2 (𝒱               x i t))) :=
    integrable_update_line i hcd_p (pderiv_hasCompactSupport i hf_cs) x
  have hftc := 𝕫                                                   
    (f := fun t => f (WithLp.toLp 2 (𝒱               x i t)))
    (f' := fun t => pderiv i f (WithLp.toLp 2 (𝒱               x i t)))
    (a := x i) (m := 0)
    (fun t _ => hasDerivAt_update_coord i hdiff x t)
    hint_g.integrableOn
    (tendsto_zero_of_hasCompactSupport_line i hf_cs x).1
  simp only [sub_zero, 𝕴                      ] at hftc
  rw [← hftc]
  have hnorm : |∫ t in Set.Iic (x i), pderiv i f (WithLp.toLp 2 (𝒱               x i t))| ≤
      ∫ t in Set.Iic (x i), |pderiv i f (WithLp.toLp 2 (𝒱               x i t))| := by
    simpa [𝒩               ] using
      𝓍                                           
        (fun t => pderiv i f (WithLp.toLp 2 (𝒱               x i t)))
  exact hnorm.trans (𝓜                                     hint_g.abs
    (𝒞                           fun _ => abs_nonneg _))

lemma integral_pderiv_eq_zero {n : ℕ} (i : Fin n) {f : E n → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
    ∫ x : E n, pderiv i f x = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
    have hmp2 := 𝓋                                              (fun _ : Fin (m + 1) => ℝ) i
    let e := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i)
    have hmp_e : MeasurePreserving e volume volume := hmp2.comp hmp1
    have hcont : Continuous (pderiv i f) :=
      (pderiv_contDiff i (m := 0) (by simpa using hf_cd)).continuous
    have hint_E : Integrable (pderiv i f) volume :=
      hcont.integrable_of_hasCompactSupport (pderiv_hasCompactSupport i hf_cs)
    have hrew : ∫ x : E (m + 1), pderiv i f x =
        ∫ p : ℝ × (Fin m → ℝ), pderiv i f (e.symm p) ∂(volume.prod volume) := by
      have hvol : (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume := rfl
      rw [← hvol, ← hmp_e.symm.integral_comp']
    rw [hrew]
    have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => pderiv i f (e.symm p))
        (volume.prod volume) := by
      have hvol : (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume := rfl
      rw [← hvol]
      exact (hmp_e.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_E
    rw [𝓺                                _ hint_prod]
    have hinner : ∀ y : Fin m → ℝ, ∫ t : ℝ, pderiv i f (e.symm (t, y)) = 0 := by
      intro y
      have he_symm : ∀ t : ℝ, e.symm (t, y) =
          WithLp.toLp 2 (𝒱               (Fin.insertNth i 0 y) i t) := by
        intro t
        simp only [e, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
          MeasurableEquiv.symm_symm]
        congr 1
        ext k
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
        by_cases hk : k = i
        · subst hk; simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          simp [𝒱              , Fin.succAbove_ne]
      simp_rw [he_symm]
      have hdiff : Differentiable ℝ f := hf_cd.differentiable (by simp)
      have hint_t := integrable_update_line i hcont (pderiv_hasCompactSupport i hf_cs)
        (Fin.insertNth i 0 y)
      have htend := tendsto_zero_of_hasCompactSupport_line i hf_cs (Fin.insertNth i 0 y)
      have hres := 𝕥                                              
        (fun t => hasDerivAt_update_coord i hdiff (Fin.insertNth i 0 y) t)
        hint_t htend.1 htend.2
      simpa using hres
    simp [hinner]

lemma integral_mul_pderiv {n : ℕ} (i : Fin n) {f g : E n → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hcs : HasCompactSupport (fun x => f x * g x)) :
    ∫ x : E n, f x * pderiv i g x = -(∫ x : E n, pderiv i f x * g x) := by
  have hmul : ContDiff ℝ 1 (fun x => f x * g x) := hf.mul hg
  have h0 := integral_pderiv_eq_zero i hmul hcs
  have hpt : ∀ x, pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x :=
    fun x => pderiv_mul i (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  simp_rw [hpt] at h0
  have hint1 : Integrable (fun x => pderiv i f x * g x) := by
    have hcont : Continuous (fun x => pderiv i f x * g x) :=
      (pderiv_contDiff i (m := 0) (by simpa using hf)).continuous.mul hg.continuous
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact ?_
    intro x hx
    simp only [𝓀                   , ne_eq, mul_eq_zero, not_or] at hx
    have hne : g x ≠ 0 := hx.2
    by_contra hnot
    have hopen : IsOpen (tsupport (fun y => f y * g y))ᶜ := (isClosed_tsupport _).isOpen_compl
    have hfg : f =ᶠ[𝓝 x] 0 := by
      have hgx : ∀ᶠ y in 𝓝 x, g y ≠ 0 := hg.continuous.continuousAt.eventually_ne hne
      filter_upwards [hopen.mem_nhds hnot, hgx] with y hy hgy
      have h0y : f y * g y = 0 := by
        by_contra hne'
        exact hy (subset_tsupport _ hne')
      exact (mul_eq_zero.mp h0y).resolve_right hgy
    have hp0 : pderiv i f x = 0 := by
      unfold pderiv; rw [hfg.fderiv_eq]; simp
    exact hx.1 hp0
  have hint2 : Integrable (fun x => f x * pderiv i g x) := by
    have hcont : Continuous (fun x => f x * pderiv i g x) :=
      hf.continuous.mul (pderiv_contDiff i (m := 0) (by simpa using hg)).continuous
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact ?_
    intro x hx
    simp only [𝓀                   , ne_eq, mul_eq_zero, not_or] at hx
    have hne : f x ≠ 0 := hx.1
    by_contra hnot
    have hopen : IsOpen (tsupport (fun y => f y * g y))ᶜ := (isClosed_tsupport _).isOpen_compl
    have hfg : g =ᶠ[𝓝 x] 0 := by
      have hfx : ∀ᶠ y in 𝓝 x, f y ≠ 0 := hf.continuous.continuousAt.eventually_ne hne
      filter_upwards [hopen.mem_nhds hnot, hfx] with y hy hfy
      have h0y : f y * g y = 0 := by
        by_contra hne'
        exact hy (subset_tsupport _ hne')
      exact (mul_eq_zero.mp h0y).resolve_left hfy
    have hp0 : pderiv i g x = 0 := by
      unfold pderiv; rw [hfg.fderiv_eq]; simp
    exact hx.2 hp0
  rw [𝓃                          hint1 hint2] at h0
  linarith

lemma sum_integral_pderiv2_sq {n : ℕ} {f : E n → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    ∑ i : Fin n, ∑ j : Fin n, ∫ x : E n, (pderiv i (pderiv j f) x) ^ 2 =
      ∫ x : E n, (Laplacian.laplacian f x) ^ 2 := by
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by decide
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by decide
  have hstep : ∀ i j : Fin n,
      ∫ x : E n, (pderiv i (pderiv j f) x) ^ 2 =
        ∫ x : E n, pderiv i (pderiv i f) x * pderiv j (pderiv j f) x := by
    intro i j
    have h1 : ∫ x : E n, pderiv i (pderiv j f) x * pderiv i (pderiv j f) x =
        -(∫ x : E n, pderiv i (pderiv i (pderiv j f)) x * pderiv j f x) :=
      integral_mul_pderiv i
        ((pderiv_contDiff_top i (pderiv_contDiff_top j hf_cd)).of_le h1le)
        ((pderiv_contDiff_top j hf_cd).of_le h1le)
        (pderiv_hasCompactSupport j hf_cs).mul_left
    have hcomm : ∀ x, pderiv i (pderiv i (pderiv j f)) x =
        pderiv j (pderiv i (pderiv i f)) x := by
      intro x
      have h1' : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
        ext y; exact pderiv_comm i j (hf_cd.of_le h2le).contDiffAt
      rw [h1']
      exact pderiv_comm i j ((pderiv_contDiff_top i hf_cd).of_le h2le).contDiffAt
    have h2 : ∫ x : E n, pderiv j (pderiv i (pderiv i f)) x * pderiv j f x =
        -(∫ x : E n, pderiv i (pderiv i f) x * pderiv j (pderiv j f) x) := by
      have := integral_mul_pderiv j
        ((pderiv_contDiff_top i (pderiv_contDiff_top i hf_cd)).of_le h1le)
        ((pderiv_contDiff_top j hf_cd).of_le h1le)
        (pderiv_hasCompactSupport j hf_cs).mul_left
      linarith
    simp_rw [sq]
    rw [h1]
    simp_rw [hcomm]
    rw [h2]
    ring
  simp_rw [hstep]
  have hint : ∀ i j : Fin n,
      Integrable (fun x => pderiv i (pderiv i f) x * pderiv j (pderiv j f) x) := fun i j =>
    ((pderiv_contDiff_top i (pderiv_contDiff_top i hf_cd)).continuous.mul
      (pderiv_contDiff_top j (pderiv_contDiff_top j hf_cd)).continuous).integrable_of_hasCompactSupport
      (pderiv_hasCompactSupport i (pderiv_hasCompactSupport i hf_cs)).mul_right
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      ∫ x : E n, pderiv i (pderiv i f) x * pderiv j (pderiv j f) x =
      ∫ x : E n, ∑ i : Fin n, ∑ j : Fin n,
        pderiv i (pderiv i f) x * pderiv j (pderiv j f) x := by
    rw [𝓁                                 _ fun i _ =>
      integrable_finset_sum _ fun j _ => hint i j]
    refine 𝒬                rfl fun i _ => ?_
    rw [𝓁                                 _ fun j _ => hint i j]
  rw [hsum]
  refine 𝒪                               (𝒞                           fun x => ?_)
  dsimp only
  rw [laplacian_eq_sum_pderiv (hf_cd.of_le h2le) x, sq, 𝖊                 ]

lemma sum_integral_pderiv3_sq {n : ℕ} {f : E n → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      ∫ x : E n, (pderiv i (pderiv j (pderiv k f)) x) ^ 2 =
      ∫ x : E n, ‖gradient (Laplacian.laplacian f) x‖ ^ 2 := by
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by decide
  have h1 : ∀ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      ∫ x : E n, (pderiv i (pderiv j (pderiv k f)) x) ^ 2 =
      ∫ x : E n, (Laplacian.laplacian (pderiv k f) x) ^ 2 :=
    fun k => sum_integral_pderiv2_sq (pderiv_contDiff_top k hf_cd) (pderiv_hasCompactSupport k hf_cs)
  simp_rw [h1]
  have hlap_eq : Laplacian.laplacian f = fun x => ∑ i : Fin n, pderiv i (pderiv i f) x := by
    ext x; exact laplacian_eq_sum_pderiv (hf_cd.of_le h2le) x
  have hlap_cd : ContDiff ℝ ∞ (Laplacian.laplacian f) := by
    rw [hlap_eq]
    exact ContDiff.sum fun i _ => pderiv_contDiff_top i (pderiv_contDiff_top i hf_cd)
  have hlap_cs : HasCompactSupport (Laplacian.laplacian f) := by
    refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact ?_
    intro x hx
    rw [hlap_eq] at hx
    simp only [𝓀                   ] at hx
    by_contra hnot
    have h0 : f =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
      filter_upwards [hopen.mem_nhds hnot] with y hy
      by_contra hne
      exact hy (subset_tsupport f hne)
    have hsum0 : ∑ i : Fin n, pderiv i (pderiv i f) x = 0 := by
      refine 𝔤                  fun i _ => ?_
      have hp1 : pderiv i f =ᶠ[𝓝 x] 0 := by
        filter_upwards [h0.fderiv (𝕜 := ℝ)] with y hy
        simp [pderiv, hy]
      have hpd : fderiv ℝ (pderiv i f) x = fderiv ℝ (0 : E n → ℝ) x := hp1.fderiv_eq
      simp [pderiv, hpd]
    exact hx hsum0
  have hlap_comm : ∀ k : Fin n, ∀ x : E n,
      Laplacian.laplacian (pderiv k f) x = pderiv k (Laplacian.laplacian f) x := by
    intro k x
    rw [laplacian_eq_sum_pderiv ((pderiv_contDiff_top k hf_cd).of_le h2le) x, hlap_eq]
    rw [pderiv_sum 𝒯           k fun i _ =>
      (pderiv_contDiff_top i (pderiv_contDiff_top i hf_cd)).differentiable (by simp) x]
    refine 𝒬                rfl fun i _ => ?_
    have h1' : pderiv i (pderiv k f) = pderiv k (pderiv i f) := by
      ext y; exact pderiv_comm i k (hf_cd.of_le h2le).contDiffAt
    rw [h1']
    exact pderiv_comm i k ((pderiv_contDiff_top i hf_cd).of_le h2le).contDiffAt
  simp_rw [hlap_comm]
  have hint : ∀ k : Fin n, Integrable (fun x => (pderiv k (Laplacian.laplacian f) x) ^ 2) := by
    intro k
    refine ((pderiv_contDiff_top k hlap_cd).continuous.pow 2).integrable_of_hasCompactSupport ?_
    simpa [sq] using (pderiv_hasCompactSupport k hlap_cs).mul_left
  rw [← 𝓁                                 _ fun k _ => hint k]
  refine 𝒪                               (𝒞                           fun x => ?_)
  exact gradient_norm_sq_eq_sum_pderiv.symm

/-! ### Section 2: Loomis-Whitney, Gagliardo-Nirenberg-Sobolev, and `euclideanBest` finiteness -/

lemma ennreal_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ENNReal) {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using 𝔅                   with
  | empty => simp
  | @insert a t hat ih =>
    rw [𝓽                  hat, 𝓽                  hat, 𝕹                          _ _ hr, ih]

lemma lintegral_finset_prod_rpow_inv_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ENNReal) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∏ i ∈ s, (f i x) ^ ((s.card : ℝ)⁻¹) ∂μ ≤
      ∏ i ∈ s, (∫⁻ x, f i x ∂μ) ^ ((s.card : ℝ)⁻¹) := by
  classical
  induction s using 𝔅                   with
  | empty => exact absurd hs 𝖏                        
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have hk_pos : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr ht.card_pos
      have hk1_pos : (0 : ℝ) < (t.card : ℝ) + 1 := by linarith
      have hcard : ((insert a t).card : ℝ) = (t.card : ℝ) + 1 := by
        rw [𝖐                            hat]; push_cast; ring
      have hconj : 𝔞                    ((t.card : ℝ) + 1)
          (((t.card : ℝ) + 1) / (t.card : ℝ)) := by
        rw [𝔑                       ]
        refine ⟨by linarith, ?_⟩
        field_simp
        ring
      have hrew : ∀ x, ∏ i ∈ insert a t, (f i x) ^ (((insert a t).card : ℝ)⁻¹) =
          (f a x) ^ (((t.card : ℝ) + 1)⁻¹) *
            (∏ i ∈ t, (f i x) ^ ((t.card : ℝ)⁻¹)) ^ ((t.card : ℝ) / ((t.card : ℝ) + 1)) := by
        intro x
        rw [𝓽                  hat, hcard, ennreal_finset_prod_rpow _ _ (by positivity)]
        congr 1
        refine 𝓨                 rfl fun i _ => ?_
        rw [← 𝓏               ]
        congr 1
        field_simp
      simp_rw [hrew]
      have hfa : AEMeasurable (fun x => (f a x) ^ (((t.card : ℝ) + 1)⁻¹)) μ :=
        ((hf a (𝔔                      a t)).pow_const _).aemeasurable
      have hft : AEMeasurable
          (fun x => (∏ i ∈ t, (f i x) ^ ((t.card : ℝ)⁻¹)) ^ ((t.card : ℝ) / ((t.card : ℝ) + 1))) μ := by
        refine (𝔀                      t fun i hi =>
          (hf i (𝓫                        hi)).pow_const _).pow_const _ |>.aemeasurable
      have hhol := 𝓼                                  μ hconj hfa hft
      have hp1 : ∀ x, ((f a x) ^ (((t.card : ℝ) + 1)⁻¹)) ^ ((t.card : ℝ) + 1) = f a x := by
        intro x
        rw [← 𝓏               , inv_mul_cancel₀ hk1_pos.ne', 𝓯               ]
      have hp2 : ∀ x, ((∏ i ∈ t, (f i x) ^ ((t.card : ℝ)⁻¹)) ^
          ((t.card : ℝ) / ((t.card : ℝ) + 1))) ^ (((t.card : ℝ) + 1) / (t.card : ℝ)) =
          ∏ i ∈ t, (f i x) ^ ((t.card : ℝ)⁻¹) := by
        intro x
        rw [← 𝓏               ]
        have hmul : (t.card : ℝ) / ((t.card : ℝ) + 1) * (((t.card : ℝ) + 1) / (t.card : ℝ)) = 1 := by
          field_simp
        rw [hmul, 𝓯               ]
      have hinv2 : 1 / (((t.card : ℝ) + 1) / (t.card : ℝ)) = (t.card : ℝ) / ((t.card : ℝ) + 1) := by
        field_simp
      calc ∫⁻ x, (f a x) ^ (((t.card : ℝ) + 1)⁻¹) *
              (∏ i ∈ t, (f i x) ^ ((t.card : ℝ)⁻¹)) ^ ((t.card : ℝ) / ((t.card : ℝ) + 1)) ∂μ
          ≤ (∫⁻ x, ((f a x) ^ (((t.card : ℝ) + 1)⁻¹)) ^ ((t.card : ℝ) + 1) ∂μ) ^
              (1 / ((t.card : ℝ) + 1)) *
            (∫⁻ x, ((∏ i ∈ t, (f i x) ^ ((t.card : ℝ)⁻¹)) ^
              ((t.card : ℝ) / ((t.card : ℝ) + 1))) ^ (((t.card : ℝ) + 1) / (t.card : ℝ)) ∂μ) ^
              (1 / (((t.card : ℝ) + 1) / (t.card : ℝ))) := hhol
        _ = (∫⁻ x, f a x ∂μ) ^ (((t.card : ℝ) + 1)⁻¹) *
            (∫⁻ x, ∏ i ∈ t, (f i x) ^ ((t.card : ℝ)⁻¹) ∂μ) ^ ((t.card : ℝ) / ((t.card : ℝ) + 1)) := by
              simp_rw [hp1, hp2]
              rw [one_div, hinv2]
        _ ≤ (∫⁻ x, f a x ∂μ) ^ (((t.card : ℝ) + 1)⁻¹) *
            (∏ i ∈ t, (∫⁻ x, f i x ∂μ) ^ ((t.card : ℝ)⁻¹)) ^ ((t.card : ℝ) / ((t.card : ℝ) + 1)) := by
              gcongr
              exact ih ht fun i hi => hf i (𝓫                        hi)
        _ = ∏ i ∈ insert a t, (∫⁻ x, f i x ∂μ) ^ (((insert a t).card : ℝ)⁻¹) := by
              rw [𝓽                  hat, hcard, ennreal_finset_prod_rpow _ _ (by positivity)]
              congr 1
              refine 𝓨                 rfl fun i _ => ?_
              rw [← 𝓏               ]
              congr 1
              field_simp
    · rw [𝖎                               ] at ht
      subst ht
      simp

lemma measurable_insertNth_zero {m : ℕ} (i : Fin (m + 1)) :
    Measurable (fun y : Fin m → ℝ => Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) y) := by
  refine measurable_pi_lambda _ fun k => ?_
  by_cases hk : k = i
  · subst hk
    simpa [Fin.insertNth_apply_same] using measurable_const
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simpa [Fin.insertNth_apply_succAbove] using measurable_pi_apply j

lemma loomis_whitney : ∀ (m : ℕ) (g : Fin (m + 2) → (Fin (m + 2) → ℝ) → ENNReal),
    (∀ i, Measurable (g i)) →
    (∀ i x t, g i (𝒱               x i t) = g i x) →
    ∫⁻ x : Fin (m + 2) → ℝ, ∏ i : Fin (m + 2), (g i x) ^ (((m + 1 : ℕ) : ℝ)⁻¹) ≤
      ∏ i : Fin (m + 2),
        (∫⁻ y : Fin (m + 1) → ℝ, g i (Fin.insertNth i 0 y)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) := by
  intro m
  induction m with
  | zero =>
    intro g hg hind
    simp only [Nat.reduceAdd, Nat.cast_one, inv_one, 𝓯               ]
    have hmp := 𝓋                                              (fun _ : Fin 2 => ℝ) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have hrew : ∫⁻ x : Fin 2 → ℝ, ∏ i : Fin 2, g i x =
        ∫⁻ p : ℝ × (Fin 1 → ℝ), ∏ i : Fin 2, g i (e.symm p) ∂(volume.prod volume) := by
      have hvol : (volume : Measure (ℝ × (Fin 1 → ℝ))) = volume.prod volume := rfl
      rw [← hvol, ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    rw [hrew]
    have hprod_eq : ∀ p : ℝ × (Fin 1 → ℝ),
        (∏ i : Fin 2, g i (e.symm p)) =
          g 1 (Fin.insertNth 1 0 (fun _ => p.1)) * g 0 (Fin.insertNth 0 0 p.2) := by
      intro ⟨t, y⟩
      rw [Fin.prod_univ_two, mul_comm]
      congr 1
      · have he1 : e.symm (t, y) = 𝒱               (Fin.insertNth 1 0 (fun _ => t)) 1 (y 0) := by
          ext k
          fin_cases k
          · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, 𝒱              ]
            rfl
          · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, 𝒱              ]
        rw [he1, hind 1]
      · have he0 : e.symm (t, y) = 𝒱               (Fin.insertNth 0 0 y) 0 t := by
          ext k
          fin_cases k
          · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, 𝒱              ]
          · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, 𝒱              ]
        rw [he0, hind 0]
    simp_rw [hprod_eq]
    have hm1 : Measurable (fun t : ℝ => g 1 (Fin.insertNth 1 0 (fun _ : Fin 1 => t))) :=
      (hg 1).comp ((measurable_insertNth_zero (1 : Fin 2)).comp
        (measurable_pi_lambda _ fun _ => measurable_id))
    have hm0 : Measurable (fun y : Fin 1 → ℝ => g 0 (Fin.insertNth 0 0 y)) :=
      (hg 0).comp (measurable_insertNth_zero (0 : Fin 2))
    rw [𝕡                                hm1.aemeasurable hm0.aemeasurable, Fin.prod_univ_two, mul_comm]
    refine le_of_eq ?_
    congr 1
    have hmp1 := 𝕟                                         (Fin 1) ℝ
    have h1 := hmp1.lintegral_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      (fun t : ℝ => g 1 (Fin.insertNth 1 0 (fun _ : Fin 1 => t)))
    rw [← h1]
    refine 𝒹                             fun y => ?_
    congr 2
    ext k
    fin_cases k
    rfl
  | succ m ih =>
    intro g hg hind
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hm2_pos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
    have hmp0 := 𝓋                                              (fun _ : Fin (m + 3) => ℝ) 0
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 3) => ℝ) 0
    have hrew0 : ∫⁻ x : Fin (m + 3) → ℝ, ∏ i : Fin (m + 3), (g i x) ^ (((m + 2 : ℕ) : ℝ)⁻¹) =
        ∫⁻ p : ℝ × (Fin (m + 2) → ℝ),
          ∏ i : Fin (m + 3), (g i (e0.symm p)) ^ (((m + 2 : ℕ) : ℝ)⁻¹) ∂(volume.prod volume) := by
      have hvol : (volume : Measure (ℝ × (Fin (m + 2) → ℝ))) = volume.prod volume := rfl
      rw [← hvol, ← hmp0.symm.lintegral_comp_emb e0.symm.measurableEmbedding]
    rw [hrew0]
    have hmeas_prod : Measurable (fun p : ℝ × (Fin (m + 2) → ℝ) =>
        ∏ i : Fin (m + 3), (g i (e0.symm p)) ^ (((m + 2 : ℕ) : ℝ)⁻¹)) :=
      𝔀                      _ fun i _ => ((hg i).comp e0.symm.measurable).pow_const _
    rw [𝓷                                 _ hmeas_prod.aemeasurable]
    let h : Fin (m + 2) → (Fin (m + 2) → ℝ) → ENNReal :=
      fun j y => ∫⁻ t : ℝ, g j.succ (e0.symm (t, y))
    have hh_meas : ∀ j : Fin (m + 2), Measurable (h j) := fun j =>
      ((hg j.succ).comp e0.symm.measurable).lintegral_prod_left'
    have hh_ind : ∀ j y s, h j (𝒱               y j s) = h j y := by
      intro j y s
      refine 𝒹                             fun t => ?_
      have heq : e0.symm (t, 𝒱               y j s) =
          𝒱               (e0.symm (t, y)) j.succ s := by
        ext k
        refine Fin.cases ?_ ?_ k
        · simp [e0, MeasurableEquiv.piFinSuccAbove_symm_apply,
            𝔲                     (Fin.succ_ne_zero j).symm]
        · intro l
          by_cases hlj : l = j
          · subst hlj
            simp [e0, MeasurableEquiv.piFinSuccAbove_symm_apply, 𝒱              ]
          · simp [e0, MeasurableEquiv.piFinSuccAbove_symm_apply, 𝒱              , hlj]
      rw [heq, hind j.succ]
    have hstep1 : ∀ y : Fin (m + 2) → ℝ,
        ∫⁻ t : ℝ, ∏ i : Fin (m + 3), (g i (e0.symm (t, y))) ^ (((m + 2 : ℕ) : ℝ)⁻¹) ≤
          (g 0 (Fin.insertNth 0 0 y)) ^ (((m + 2 : ℕ) : ℝ)⁻¹) *
            (∏ j : Fin (m + 2), (h j y) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^
              (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
      intro y
      have hg0 : ∀ t : ℝ, g 0 (e0.symm (t, y)) = g 0 (Fin.insertNth 0 0 y) := by
        intro t
        have heq : e0.symm (t, y) = 𝒱               (Fin.insertNth 0 0 y) 0 t := by
          ext k; refine Fin.cases ?_ ?_ k <;>
            simp [e0, MeasurableEquiv.piFinSuccAbove_symm_apply, 𝒱              ]
        rw [heq, hind 0]
      have hsplit : ∀ t : ℝ, ∏ i : Fin (m + 3), (g i (e0.symm (t, y))) ^ (((m + 2 : ℕ) : ℝ)⁻¹) =
          (g 0 (Fin.insertNth 0 0 y)) ^ (((m + 2 : ℕ) : ℝ)⁻¹) *
            ∏ j : Fin (m + 2), (g j.succ (e0.symm (t, y))) ^ (((m + 2 : ℕ) : ℝ)⁻¹) := by
        intro t
        rw [Fin.prod_univ_succ, hg0 t]
      simp_rw [hsplit]
      rw [𝕣                                 _ (𝔀                      _ fun j _ =>
        ((hg j.succ).comp (e0.symm.measurable.comp (measurable_id.prodMk measurable_const))).pow_const _)]
      gcongr
      have hhol := lintegral_finset_prod_rpow_inv_le (μ := volume) (s := 𝒯          )
        (𝖉                   ) (fun (j : Fin (m + 2)) (t : ℝ) => g j.succ (e0.symm (t, y)))
        (fun j _ => (hg j.succ).comp (e0.symm.measurable.comp (measurable_id.prodMk measurable_const)))
      simp only [𝔐               , 𝓮               ] at hhol
      refine hhol.trans ?_
      rw [ennreal_finset_prod_rpow _ _ (by positivity)]
      refine le_of_eq (𝓨                 rfl fun j _ => ?_)
      rw [← 𝓏               ]
      congr 1
      field_simp
    have hstep2 : ∫⁻ y : Fin (m + 2) → ℝ,
        ∫⁻ t : ℝ, ∏ i : Fin (m + 3), (g i (e0.symm (t, y))) ^ (((m + 2 : ℕ) : ℝ)⁻¹) ≤
        (∫⁻ y : Fin (m + 2) → ℝ, g 0 (Fin.insertNth 0 0 y)) ^ (((m + 2 : ℕ) : ℝ)⁻¹) *
          (∫⁻ y : Fin (m + 2) → ℝ, ∏ j : Fin (m + 2), (h j y) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^
            (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
      refine (𝔢                            hstep1).trans ?_
      have hconj : 𝔞                    ((m + 2 : ℕ) : ℝ)
          (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        rw [𝔑                       ]
        refine ⟨by push_cast; linarith, ?_⟩
        push_cast
        field_simp
        ring
      have hfa : AEMeasurable (fun y : Fin (m + 2) → ℝ =>
          (g 0 (Fin.insertNth 0 0 y)) ^ (((m + 2 : ℕ) : ℝ)⁻¹)) volume :=
        ((hg 0).comp (measurable_insertNth_zero (0 : Fin (m + 3)))).pow_const _ |>.aemeasurable
      have hfb : AEMeasurable (fun y : Fin (m + 2) → ℝ =>
          (∏ j : Fin (m + 2), (h j y) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^
            (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))) volume :=
        ((𝔀                      _ fun j _ => (hh_meas j).pow_const _).pow_const _).aemeasurable
      have hhol := 𝓼                                  volume hconj hfa hfb
      refine hhol.trans (le_of_eq ?_)
      have hp1 : ∀ y, ((g 0 (Fin.insertNth 0 0 y)) ^ (((m + 2 : ℕ) : ℝ)⁻¹)) ^
          ((m + 2 : ℕ) : ℝ) = g 0 (Fin.insertNth 0 0 y) := by
        intro y; rw [← 𝓏               , inv_mul_cancel₀ hm2_pos.ne', 𝓯               ]
      have hp2 : ∀ y, ((∏ j : Fin (m + 2), (h j y) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^
          (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))) ^ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          ∏ j : Fin (m + 2), (h j y) ^ (((m + 1 : ℕ) : ℝ)⁻¹) := by
        intro y
        rw [← 𝓏               ]
        have hm : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) *
            (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) = 1 := by field_simp
        rw [hm, 𝓯               ]
      have hinv2 : 1 / (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by field_simp
      simp_rw [hp1, hp2]
      rw [one_div, hinv2]
    refine hstep2.trans ?_
    have hih := ih h hh_meas hh_ind
    calc (∫⁻ y, g 0 (Fin.insertNth 0 0 y)) ^ (((m + 2 : ℕ) : ℝ)⁻¹) *
            (∫⁻ y, ∏ j : Fin (m + 2), (h j y) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^
              (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))
        ≤ (∫⁻ y, g 0 (Fin.insertNth 0 0 y)) ^ (((m + 2 : ℕ) : ℝ)⁻¹) *
            (∏ j : Fin (m + 2), (∫⁻ z : Fin (m + 1) → ℝ, h j (Fin.insertNth j 0 z)) ^
              (((m + 1 : ℕ) : ℝ)⁻¹)) ^ (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
          gcongr
      _ = (∫⁻ y, g 0 (Fin.insertNth 0 0 y)) ^ (((m + 2 : ℕ) : ℝ)⁻¹) *
            ∏ j : Fin (m + 2), (∫⁻ z : Fin (m + 1) → ℝ, h j (Fin.insertNth j 0 z)) ^
              (((m + 2 : ℕ) : ℝ)⁻¹) := by
          rw [ennreal_finset_prod_rpow _ _ (by positivity)]
          congr 1
          refine 𝓨                 rfl fun j _ => ?_
          rw [← 𝓏               ]
          congr 1
          field_simp
      _ = ∏ i : Fin (m + 3),
            (∫⁻ y : Fin (m + 2) → ℝ, g i (Fin.insertNth i 0 y)) ^ (((m + 2 : ℕ) : ℝ)⁻¹) := by
          symm
          rw [Fin.prod_univ_succ]
          symm
          refine congr_arg₂ (· * ·) rfl (𝓨                 rfl fun j _ => ?_)
          refine congrArg (· ^ (((m + 2 : ℕ) : ℝ)⁻¹)) ?_
          have hmpj := 𝓋                                              (fun _ : Fin (m + 2) => ℝ) 0
          let ej := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0
          have hrew_j : ∫⁻ w : Fin (m + 2) → ℝ, g j.succ (Fin.insertNth j.succ 0 w) =
              ∫⁻ p : ℝ × (Fin (m + 1) → ℝ),
                g j.succ (Fin.insertNth j.succ 0 (ej.symm p)) ∂(volume.prod volume) := by
            have hvol : (volume : Measure (ℝ × (Fin (m + 1) → ℝ))) = volume.prod volume := rfl
            rw [← hvol, ← hmpj.symm.lintegral_comp_emb ej.symm.measurableEmbedding]
          rw [hrew_j]
          have hm_j : Measurable (fun p : ℝ × (Fin (m + 1) → ℝ) =>
              g j.succ (Fin.insertNth j.succ 0 (ej.symm p))) :=
            (hg j.succ).comp ((measurable_insertNth_zero j.succ).comp ej.symm.measurable)
          rw [𝓷                                 _ hm_j.aemeasurable]
          refine 𝒹                             fun z => 𝒹                             fun t => ?_
          congr 1
          ext k
          refine Fin.cases ?_ ?_ k
          · simp only [e0, ej, MeasurableEquiv.piFinSuccAbove_symm_apply,
              Fin.insertNth_apply_same]
            have hidx : (0 : Fin (m + 3)) = j.succ.succAbove 0 :=
              Fin.ext (by simp [Fin.succAbove, Fin.lt_def])
            rw [hidx, Fin.insertNth_apply_succAbove]
            simp
          · intro l
            by_cases hlj : l = j
            · subst hlj
              simp [e0, ej, MeasurableEquiv.piFinSuccAbove_symm_apply]
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hlj
              simp only [e0, ej, MeasurableEquiv.piFinSuccAbove_symm_apply,
                Fin.insertNth_apply_succAbove]
              have hs : (j.succAbove r).succ = j.succ.succAbove r.succ := by
                apply Fin.ext
                by_cases h : r.castSucc < j
                · have h' : r.succ.castSucc < j.succ := by
                    rw [Fin.lt_def] at h ⊢; simp at h ⊢; omega
                  simp [Fin.succAbove_of_castSucc_lt, h, h']
                · have h' : ¬ r.succ.castSucc < j.succ := by
                    rw [Fin.lt_def] at h ⊢; simp at h ⊢; omega
                  simp [Fin.succAbove_of_le_castSucc, le_of_not_gt h, le_of_not_gt h']
              rw [hs, Fin.insertNth_apply_succAbove]
              simp

lemma gns_one {n : ℕ} (hn : 2 ≤ n) {f : E n → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
    (∫ x : E n, |f x| ^ ((n : ℝ) / ((n : ℝ) - 1))) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ∑ i : Fin n, ∫ x : E n, |pderiv i f x| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hm2_pos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
  have hsub : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hsub]
  let g : Fin (m + 2) → (Fin (m + 2) → ℝ) → ENNReal := fun i x =>
    ∫⁻ t : ℝ, 𝒥              |pderiv i f (WithLp.toLp 2 (𝒱               x i t))|
  have hcont_p : ∀ i : Fin (m + 2), Continuous (pderiv i f) := fun i =>
    (pderiv_contDiff i (m := 0) (by simpa using hf_cd)).continuous
  have hg_meas : ∀ i : Fin (m + 2), Measurable (g i) := by
    intro i
    have hmap : Continuous (fun p : ℝ × (Fin (m + 2) → ℝ) =>
        WithLp.toLp 2 (𝒱               p.2 i p.1)) := by
      refine ((EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm.continuous).comp (continuous_pi fun k => ?_)
      by_cases hk : k = i
      · subst hk
        have : (fun p : ℝ × (Fin (m + 2) → ℝ) => 𝒱               p.2 k p.1 k) = Prod.fst := by
          ext p; simp
        rw [this]; exact continuous_fst
      · have : (fun p : ℝ × (Fin (m + 2) → ℝ) => 𝒱               p.2 i p.1 k) =
            fun p => p.2 k := by
          ext p; exact 𝔲                     hk _ _
        rw [this]; exact (continuous_apply k).comp continuous_snd
    have hm : Measurable (fun p : ℝ × (Fin (m + 2) → ℝ) =>
        𝒥              |pderiv i f (WithLp.toLp 2 (𝒱               p.2 i p.1))|) :=
      𝔈.comp                         ((hcont_p i).abs.comp hmap).measurable
    exact hm.lintegral_prod_left'
  have hg_ind : ∀ i x t, g i (𝒱               x i t) = g i x := by
    intro i x t
    refine 𝒹                             fun s => ?_
    simp [𝕳                   ]
  have hpt : ∀ x : Fin (m + 2) → ℝ,
      (𝒥              |f (WithLp.toLp 2 x)|) ^ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
        ∏ i : Fin (m + 2), (g i x) ^ (((m + 1 : ℕ) : ℝ)⁻¹) := by
    intro x
    have hprod : (𝒥              |f (WithLp.toLp 2 x)|) ^
        (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
        ∏ _i : Fin (m + 2), (𝒥              |f (WithLp.toLp 2 x)|) ^ (((m + 1 : ℕ) : ℝ)⁻¹) := by
      rw [𝕌                , 𝔐               , 𝓮               , ← 𝔾                   ,
        ← 𝓏               , div_eq_inv_mul]
    rw [hprod]
    refine 𝕀                    fun i _ => ?_
    gcongr
    have hle := abs_le_integral_pderiv_line i hf_cd hf_cs x
    have hint := (integrable_update_line i (hcont_p i) (pderiv_hasCompactSupport i hf_cs) x).abs
    calc 𝒥              |f (WithLp.toLp 2 x)|
        ≤ 𝒥              (∫ t : ℝ, |pderiv i f (WithLp.toLp 2 (𝒱               x i t))|) :=
          𝔱                        hle
      _ = g i x := 𝒶                                                 hint
          (𝒞                           fun _ => abs_nonneg _)
  have hlw := loomis_whitney m g hg_meas hg_ind
  have hmp_toLp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 2))
  have hlhs : ∫⁻ x : E (m + 2),
      𝒥              (|f x| ^ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) =
      ∫⁻ x : Fin (m + 2) → ℝ,
        (𝒥              |f (WithLp.toLp 2 x)|) ^ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    have hcomp := hmp_toLp.lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)).symm.measurableEmbedding
      (fun x : Fin (m + 2) → ℝ =>
        (𝒥              |f (WithLp.toLp 2 x)|) ^ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)))
    rw [← hcomp]
    refine 𝒹                             fun x => ?_
    simp only [MeasurableEquiv.toLp_symm_apply, WithLp.toLp_ofLp]
    exact (𝒻                             (abs_nonneg _) (by positivity)).symm
  have hrhs_eq : ∀ i : Fin (m + 2),
      ∫⁻ y : Fin (m + 1) → ℝ, g i (Fin.insertNth i 0 y) =
        ∫⁻ x : E (m + 2), 𝒥              |pderiv i f x| := by
    intro i
    have hmpi := 𝓋                                              (fun _ : Fin (m + 2) => ℝ) i
    let ei := (MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i)
    have hmp_ei : MeasurePreserving ei volume volume := hmpi.comp hmp_toLp
    have hrew : ∫⁻ x : E (m + 2), 𝒥              |pderiv i f x| =
        ∫⁻ p : ℝ × (Fin (m + 1) → ℝ), 𝒥              |pderiv i f (ei.symm p)| ∂(volume.prod volume) := by
      have hvol : (volume : Measure (ℝ × (Fin (m + 1) → ℝ))) = volume.prod volume := rfl
      rw [← hvol, ← hmp_ei.symm.lintegral_comp_emb ei.symm.measurableEmbedding]
    rw [hrew]
    have hm_i : Measurable (fun p : ℝ × (Fin (m + 1) → ℝ) =>
        𝒥              |pderiv i f (ei.symm p)|) :=
      𝔈.comp                         ((hcont_p i).abs.measurable.comp ei.symm.measurable)
    rw [𝓷                                 _ hm_i.aemeasurable]
    refine 𝒹                             fun y => 𝒹                             fun t => ?_
    congr 2
    simp only [ei, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm]
    congr 1
    ext k
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
    by_cases hk : k = i
    · subst hk; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp [𝒱              , Fin.succAbove_ne]
  have hmain_enn : (∫⁻ x : E (m + 2),
      𝒥              (|f x| ^ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)))) ^
        (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤
      ∑ i : Fin (m + 2), ∫⁻ x : E (m + 2), 𝒥              |pderiv i f x| := by
    have h1 : ∫⁻ x : E (m + 2),
        𝒥              (|f x| ^ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) ≤
        ∏ i : Fin (m + 2),
          (∫⁻ x : E (m + 2), 𝒥              |pderiv i f x|) ^ (((m + 1 : ℕ) : ℝ)⁻¹) := by
      rw [hlhs]
      calc ∫⁻ x, (𝒥              |f (WithLp.toLp 2 x)|) ^
              (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))
          ≤ ∫⁻ x, ∏ i : Fin (m + 2), (g i x) ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
            𝔢                            hpt
        _ ≤ ∏ i : Fin (m + 2), (∫⁻ y, g i (Fin.insertNth i 0 y)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) := hlw
        _ = _ := by simp_rw [hrhs_eq]
    have h2 : (∏ i : Fin (m + 2),
        (∫⁻ x : E (m + 2), 𝒥              |pderiv i f x|) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^
          (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) =
        ∏ i : Fin (m + 2),
          (∫⁻ x : E (m + 2), 𝒥              |pderiv i f x|) ^ (((m + 2 : ℕ) : ℝ)⁻¹) := by
      rw [ennreal_finset_prod_rpow _ _ (by positivity)]
      refine 𝓨                 rfl fun i _ => ?_
      rw [← 𝓏               ]
      congr 1
      field_simp
    calc (∫⁻ x : E (m + 2),
            𝒥              (|f x| ^ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)))) ^
              (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))
        ≤ (∏ i : Fin (m + 2),
            (∫⁻ x : E (m + 2), 𝒥              |pderiv i f x|) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^
              (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by gcongr
      _ = ∏ i : Fin (m + 2),
            (∫⁻ x : E (m + 2), 𝒥              |pderiv i f x|) ^ (((m + 2 : ℕ) : ℝ)⁻¹) := h2
      _ ≤ ∏ _i : Fin (m + 2),
            (∑ j : Fin (m + 2), ∫⁻ x : E (m + 2), 𝒥              |pderiv j f x|) ^
              (((m + 2 : ℕ) : ℝ)⁻¹) := by
          refine 𝕀                    fun i _ => ?_
          exact 𝔛                   
            (𝓌                    (f := fun j : Fin (m + 2) =>
              ∫⁻ x : E (m + 2), 𝒥              |pderiv j f x|)
              (fun _ _ => bot_le) (𝓚               i)) (by positivity)
      _ = ∑ j : Fin (m + 2), ∫⁻ x : E (m + 2), 𝒥              |pderiv j f x| := by
          rw [𝕌                , 𝔐               , 𝓮               ]
          have hpow : ∀ a : ENNReal, (a ^ (((m + 2 : ℕ) : ℝ)⁻¹)) ^ (m + 2) = a := by
            intro a
            rw [← 𝔾                   , ← 𝓏               ,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), 𝓯               ]
          exact hpow _
  have hint_lhs : Integrable (fun x : E (m + 2) =>
      |f x| ^ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
    have hexp_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
    refine (hf_cd.continuous.abs.rpow_const (fun _ => Or.inr hexp_pos.le)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun x hx => ?_
    simp only [𝓀                   ] at hx
    refine subset_tsupport f fun h0 => hx ?_
    simp only [h0, abs_zero]
    exact 𝓙              hexp_pos.ne'
  have hint_rhs : ∀ i : Fin (m + 2), Integrable (fun x : E (m + 2) => |pderiv i f x|) := fun i =>
    ((hcont_p i).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left (g := abs) (pderiv_hasCompactSupport i hf_cs) abs_zero)
  have hofReal_lhs : 𝒥              ((∫ x : E (m + 2),
      |f x| ^ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) ^
        (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))) =
      (∫⁻ x : E (m + 2),
        𝒥              (|f x| ^ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)))) ^
          (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
    rw [← 𝒻                             (𝒢                             fun _ => by positivity) (by positivity)]
    congr 1
    exact 𝒶                                                 hint_lhs
      (𝒞                           fun _ => by positivity)
  have hofReal_rhs : 𝒥              (∑ i : Fin (m + 2), ∫ x : E (m + 2), |pderiv i f x|) =
      ∑ i : Fin (m + 2), ∫⁻ x : E (m + 2), 𝒥              |pderiv i f x| := by
    rw [𝔪                            fun i _ => 𝒢                             fun _ => abs_nonneg _]
    refine 𝒬                rfl fun i _ =>
      𝒶                                                 (hint_rhs i)
        (𝒞                           fun _ => abs_nonneg _)
  rw [← hofReal_lhs, ← hofReal_rhs] at hmain_enn
  exact (𝓢                            (𝒲                 fun _ _ =>
    𝒢                             fun _ => abs_nonneg _)).mp hmain_enn

lemma gns_p {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : 1 < p) (hpn : p < n) {f : E n → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
    (∫ x : E n, |f x| ^ ((n : ℝ) * p / ((n : ℝ) - p))) ^ (((n : ℝ) - p) / ((n : ℝ) * p)) ≤
      (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        ∑ i : Fin n, (∫ x : E n, |pderiv i f x| ^ p) ^ (1 / p) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hnp_pos : (0 : ℝ) < (n : ℝ) - p := by linarith
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < p - 1 := by linarith
  set q : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
  set γ : ℝ := p * ((n : ℝ) - 1) / ((n : ℝ) - p)
  have hq_pos : 0 < q := by positivity
  have hγ_gt_one : 1 < γ := by
    dsimp only [γ]
    rw [one_lt_div hnp_pos]
    nlinarith
  have hγ_pos : 0 < γ := by linarith
  have h_approx : ∀ δ : ℝ, 0 < δ →
      let h : E n → ℝ := fun x => ((f x) ^ 2 + δ ^ 2) ^ (γ / 2) - δ ^ γ
      (∫ x : E n, |h x| ^ ((n : ℝ) / ((n : ℝ) - 1))) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
        γ * ∑ i : Fin n, ∫ x : E n, ((f x) ^ 2 + δ ^ 2) ^ ((γ - 1) / 2) * |pderiv i f x| := by
    intro δ hδ h
    have hpos : ∀ x, 0 < (f x) ^ 2 + δ ^ 2 := fun x => by positivity
    have hh_cd : ContDiff ℝ 1 h := by
      have hsq : ContDiff ℝ 1 (fun x => (f x) ^ 2 + δ ^ 2) := (hf_cd.pow 2).add contDiff_const
      exact (hsq.rpow_const_of_ne (fun x => (hpos x).ne')).sub contDiff_const
    have hh_cs : HasCompactSupport h := by
      refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun x hx => ?_
      refine subset_tsupport f fun hf0 => hx ?_
      simp only [h, hf0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rw [← 𝓣                 δ 2, ← 𝓦             hδ.le]
      have h2g : (2 : ℝ) * (γ / 2) = γ := by ring
      rw [𝕞             , h2g, sub_self]
    have hbase := gns_one hn hh_cd hh_cs
    refine hbase.trans ?_
    rw [𝓆             ]
    refine 𝒴                 fun i _ => ?_
    rw [← 𝒰                               ]
    have hcont_p : Continuous (pderiv i f) :=
      (pderiv_contDiff i (m := 0) (by simpa using hf_cd)).continuous
    have hint_l : Integrable (fun x => |pderiv i h x|) :=
      ((pderiv_contDiff i (m := 0) (by simpa using hh_cd)).continuous.abs).integrable_of_hasCompactSupport
        (HasCompactSupport.comp_left (g := abs) (pderiv_hasCompactSupport i hh_cs) abs_zero)
    have hint_r : Integrable (fun x => γ * (((f x) ^ 2 + δ ^ 2) ^ ((γ - 1) / 2) * |pderiv i f x|)) := by
      have hc : Continuous (fun x => γ * (((f x) ^ 2 + δ ^ 2) ^ ((γ - 1) / 2) * |pderiv i f x|)) :=
        continuous_const.mul ((((hf_cd.continuous.pow 2).add continuous_const).rpow_const
          (fun x => Or.inl (hpos x).ne')).mul hcont_p.abs)
      refine hc.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (pderiv_hasCompactSupport i hf_cs).isCompact fun x hx => ?_
      simp only [𝓀                   , ne_eq, mul_eq_zero, abs_eq_zero, not_or] at hx
      exact subset_tsupport _ hx.2.2
    refine 𝒽                           hint_l hint_r fun x => ?_
    have hdiff_f : DifferentiableAt ℝ f x := hf_cd.differentiable (by simp) x
    have hderiv_sq : HasFDerivAt (fun y => (f y) ^ 2 + δ ^ 2)
        ((2 * f x) • fderiv ℝ f x) x := by
      have h1 : HasFDerivAt (fun y => f y * f y)
          (f x • fderiv ℝ f x + f x • fderiv ℝ f x) x := hdiff_f.hasFDerivAt.mul hdiff_f.hasFDerivAt
      have h2 : (fun y => (f y) ^ 2 + δ ^ 2) = fun y => f y * f y + δ ^ 2 := by
        ext y; simp [sq]
      rw [h2]
      have hsmul : (2 * f x) • fderiv ℝ f x = f x • fderiv ℝ f x + f x • fderiv ℝ f x := by
        rw [two_mul, add_smul]
      rw [hsmul]
      exact h1.add_const (δ ^ 2)
    have hderiv_rpow : HasDerivAt (fun t : ℝ => t ^ (γ / 2))
        ((γ / 2) * ((f x) ^ 2 + δ ^ 2) ^ (γ / 2 - 1)) ((f x) ^ 2 + δ ^ 2) :=
      𝖙                          (Or.inl (hpos x).ne')
    have hderiv_h : HasFDerivAt h
        (((γ / 2) * ((f x) ^ 2 + δ ^ 2) ^ (γ / 2 - 1)) • ((2 * f x) • fderiv ℝ f x)) x :=
      (hderiv_rpow.comp_hasFDerivAt x hderiv_sq).sub_const (δ ^ γ)
    have hpd : pderiv i h x = γ * ((f x) ^ 2 + δ ^ 2) ^ (γ / 2 - 1) * f x * pderiv i f x := by
      unfold pderiv
      rw [hderiv_h.fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hpd, abs_mul, abs_mul, abs_mul, abs_of_pos hγ_pos,
      abs_of_pos (𝕄                    (hpos x) _)]
    have hfx_le : |f x| ≤ ((f x) ^ 2 + δ ^ 2) ^ ((1 : ℝ) / 2) := by
      have h1 : |f x| = ((f x) ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← 𝕏                , 𝕆                  ]
      rw [h1]
      exact 𝓪                 (sq_nonneg _) (by linarith [sq_nonneg δ]) (by positivity)
    calc γ * ((f x) ^ 2 + δ ^ 2) ^ (γ / 2 - 1) * |f x| * |pderiv i f x|
        ≤ γ * ((f x) ^ 2 + δ ^ 2) ^ (γ / 2 - 1) *
            ((f x) ^ 2 + δ ^ 2) ^ ((1 : ℝ) / 2) * |pderiv i f x| := by gcongr
      _ = γ * (((f x) ^ 2 + δ ^ 2) ^ ((γ - 1) / 2) * |pderiv i f x|) := by
          rw [mul_assoc γ, ← 𝔴             (hpos x)]
          have hexp : γ / 2 - 1 + 1 / 2 = (γ - 1) / 2 := by ring
          rw [hexp, mul_assoc]
  -- Pass to the limit δ_k = 1 / (k + 1) → 0 using Dominated Convergence on compact support
  have hcont_p : ∀ i : Fin n, Continuous (pderiv i f) := fun i =>
    (pderiv_contDiff i (m := 0) (by simpa using hf_cd)).continuous
  let K := tsupport f
  have hK_comp : IsCompact K := hf_cs.isCompact
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hf_cd.continuous.continuousOn
  have hM0 : 0 ≤ max M 1 := by positivity
  let M1 := max M 1
  have hf_bound : ∀ x, |f x| ≤ M1 := by
    intro x
    by_cases hx : x ∈ K
    · have hMx : |f x| ≤ M := by simpa [𝒩               ] using hM x hx
      exact hMx.trans (le_max_left M 1)
    · have hf0 : f x = 0 := by
        by_contra hne; exact hx (subset_tsupport f hne)
      simp [hf0, M1, hM0]
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k => by positivity
  have hδ_le1 : ∀ k, δ k ≤ 1 := fun k => by
    dsimp only [δ]
    rw [div_le_one (by positivity)]
    linarith
  have hδ_tend : Tendsto δ atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlhs_tend : Tendsto (fun k : ℕ =>
      (∫ x : E n, |((f x) ^ 2 + (δ k) ^ 2) ^ (γ / 2) - (δ k) ^ γ| ^
        ((n : ℝ) / ((n : ℝ) - 1))) ^ (((n : ℝ) - 1) / (n : ℝ))) atTop
      (nhds ((∫ x : E n, |f x| ^ q) ^ (((n : ℝ) - 1) / (n : ℝ)))) := by
    refine Tendsto.rpow_const ?_ (Or.inr (by positivity))
    let bound : E n → ℝ := K.indicator (fun _ => ((M1 ^ 2 + 1) ^ (γ / 2) + 1) ^ ((n : ℝ) / ((n : ℝ) - 1)))
    have hbound_int : Integrable bound :=
      (integrableOn_const (hs := hK_comp.measure_lt_top.ne)).integrable_indicator hK_comp.measurableSet
    refine 𝓛                                                       bound ?_ hbound_int ?_ ?_
    · intro k
      have hc : Continuous (fun x =>
          |((f x) ^ 2 + (δ k) ^ 2) ^ (γ / 2) - (δ k) ^ γ| ^ ((n : ℝ) / ((n : ℝ) - 1))) :=
        ((((hf_cd.continuous.pow 2).add continuous_const).rpow_const (fun x =>
          Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hδ_pos k) 2)).ne')).sub
          continuous_const).abs.rpow_const (fun _ => Or.inr (by positivity))
      exact hc.aestronglyMeasurable
    · intro k
      refine 𝒞                           fun x => ?_
      rw [𝒩               , abs_of_nonneg (by positivity)]
      by_cases hx : x ∈ K
      · simp only [bound, 𝒵                    hx]
        gcongr
        have h1 : |((f x) ^ 2 + (δ k) ^ 2) ^ (γ / 2) - (δ k) ^ γ| ≤
            ((f x) ^ 2 + (δ k) ^ 2) ^ (γ / 2) + (δ k) ^ γ := by
          calc |((f x) ^ 2 + (δ k) ^ 2) ^ (γ / 2) - (δ k) ^ γ|
              ≤ |((f x) ^ 2 + (δ k) ^ 2) ^ (γ / 2)| + |(δ k) ^ γ| := abs_sub _ _
            _ = ((f x) ^ 2 + (δ k) ^ 2) ^ (γ / 2) + (δ k) ^ γ := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        refine h1.trans (add_le_add ?_ ?_)
        · refine 𝓪                 (by positivity) ?_ (by positivity)
          have hsq : (f x) ^ 2 ≤ M1 ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (f x)]) (hf_bound x)
          have hd2 : (δ k) ^ 2 ≤ 1 := by nlinarith [hδ_pos k, hδ_le1 k]
          linarith
        · exact 𝖖                (hδ_pos k).le (hδ_le1 k) hγ_pos.le
      · have hf0 : f x = 0 := by
          by_contra hne; exact hx (subset_tsupport f hne)
        simp only [bound, 𝒷                       hx, hf0, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add]
        have hcancel : ((δ k) ^ 2) ^ (γ / 2) = (δ k) ^ γ := by
          rw [← 𝓣                 (δ k) 2, ← 𝓦             (hδ_pos k).le]
          ring_nf
        rw [hcancel, sub_self, abs_zero, 𝓙              (by positivity)]
    · refine 𝒞                           fun x => ?_
      have h1 : Tendsto (fun k => ((f x) ^ 2 + (δ k) ^ 2) ^ (γ / 2) - (δ k) ^ γ) atTop
          (nhds (((f x) ^ 2 + 0 ^ 2) ^ (γ / 2) - 0 ^ γ)) := by
        refine Tendsto.sub ?_ (hδ_tend.rpow_const (Or.inr hγ_pos.le))
        exact (tendsto_const_nhds.add (hδ_tend.pow 2)).rpow_const (Or.inr (by positivity))
      have hlim : |((f x) ^ 2 + 0 ^ 2) ^ (γ / 2) - 0 ^ γ| ^ ((n : ℝ) / ((n : ℝ) - 1)) = |f x| ^ q := by
        rw [zero_pow two_ne_zero, add_zero, 𝓙              hγ_pos.ne', sub_zero]
        have hsq : ((f x) ^ 2) ^ (γ / 2) = |f x| ^ γ := by
          rw [← sq_abs, ← 𝓣                 |f x| 2, ← 𝓦             (abs_nonneg _)]
          ring_nf
        rw [hsq, abs_of_nonneg (by positivity), ← 𝓦             (abs_nonneg _)]
        congr 1
        dsimp only [γ, q]
        field_simp
      rw [← hlim]
      exact (h1.abs).rpow_const (Or.inr (by positivity))
  have hrhs_tend : Tendsto (fun k : ℕ =>
      γ * ∑ i : Fin n, ∫ x : E n, ((f x) ^ 2 + (δ k) ^ 2) ^ ((γ - 1) / 2) * |pderiv i f x|)
      atTop (nhds (γ * ∑ i : Fin n, ∫ x : E n, |f x| ^ (γ - 1) * |pderiv i f x|)) := by
    refine tendsto_const_nhds.mul (tendsto_finset_sum _ fun i _ => ?_)
    let bound : E n → ℝ := fun x => (M1 ^ 2 + 1) ^ ((γ - 1) / 2) * |pderiv i f x|
    have hbound_int : Integrable bound :=
      (((hcont_p i).abs).integrable_of_hasCompactSupport
        (HasCompactSupport.comp_left (g := abs) (pderiv_hasCompactSupport i hf_cs) abs_zero)).const_mul _
    refine 𝓛                                                       bound ?_ hbound_int ?_ ?_
    · intro k
      have hc : Continuous (fun x => ((f x) ^ 2 + (δ k) ^ 2) ^ ((γ - 1) / 2) * |pderiv i f x|) :=
        (((hf_cd.continuous.pow 2).add continuous_const).rpow_const (fun x =>
          Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hδ_pos k) 2)).ne')).mul (hcont_p i).abs
      exact hc.aestronglyMeasurable
    · intro k
      refine 𝒞                           fun x => ?_
      rw [𝒩               , abs_of_nonneg (by positivity)]
      dsimp only [bound]
      have hsq : (f x) ^ 2 ≤ M1 ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (f x)]) (hf_bound x)
      have hd2 : (δ k) ^ 2 ≤ 1 := by nlinarith [hδ_pos k, hδ_le1 k]
      have hsub_nonneg : 0 ≤ (γ - 1) / 2 := by linarith
      exact mul_le_mul_of_nonneg_right
        (𝓪                 (by positivity) (by linarith) hsub_nonneg) (abs_nonneg _)
    · refine 𝒞                           fun x => ?_
      have h1 : Tendsto (fun k => ((f x) ^ 2 + (δ k) ^ 2) ^ ((γ - 1) / 2)) atTop
          (nhds (((f x) ^ 2 + 0 ^ 2) ^ ((γ - 1) / 2))) :=
        (tendsto_const_nhds.add (hδ_tend.pow 2)).rpow_const (Or.inr (by linarith))
      have hlim : ((f x) ^ 2 + 0 ^ 2) ^ ((γ - 1) / 2) = |f x| ^ (γ - 1) := by
        rw [zero_pow two_ne_zero, add_zero, ← sq_abs, ← 𝓣                 |f x| 2,
          ← 𝓦             (abs_nonneg _)]
        have h2g : (2 : ℝ) * ((γ - 1) / 2) = γ - 1 := by ring
        rw [𝕞             , h2g]
      rw [← hlim]
      exact h1.mul tendsto_const_nhds
  have hlim_ineq : (∫ x : E n, |f x| ^ q) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      γ * ∑ i : Fin n, ∫ x : E n, |f x| ^ (γ - 1) * |pderiv i f x| :=
    le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (𝒞                           fun k =>
      h_approx (δ k) (hδ_pos k))
  -- Apply Hölder with conjugate exponents (p / (p - 1), p) to each term on RHS
  have hconj : 𝔞                    (p / (p - 1)) p := by
    rw [𝔑                       ]
    refine ⟨by rw [one_lt_div hp1_pos]; linarith, ?_⟩
    field_simp; ring
  have hholder_term : ∀ i : Fin n,
      ∫ x : E n, |f x| ^ (γ - 1) * |pderiv i f x| ≤
        (∫ x : E n, |f x| ^ q) ^ ((p - 1) / p) * (∫ x : E n, |pderiv i f x| ^ p) ^ (1 / p) := by
    intro i
    have hq_eq : (γ - 1) * (p / (p - 1)) = q := by
      dsimp only [γ, q]; field_simp; ring
    have hint1 : Integrable (fun x => |f x| ^ q) := by
      refine (hf_cd.continuous.abs.rpow_const (fun _ => Or.inr hq_pos.le)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun x hx => ?_
      refine subset_tsupport f fun hf0 => hx ?_
      simp [hf0, 𝓙              hq_pos.ne']
    have hint2 : Integrable (fun x => |pderiv i f x| ^ p) := by
      refine ((hcont_p i).abs.rpow_const (fun _ => Or.inr hp_pos.le)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (pderiv_hasCompactSupport i hf_cs).isCompact fun x hx => ?_
      refine subset_tsupport _ fun hp0 => hx ?_
      simp [hp0, 𝓙              hp_pos.ne']
    have hml : Integrable (fun x => |f x| ^ (γ - 1) * |pderiv i f x|) := by
      refine ((hf_cd.continuous.abs.rpow_const (fun _ => Or.inr (by linarith))).mul
        (hcont_p i).abs).integrable_of_hasCompactSupport ?_
      exact (HasCompactSupport.comp_left (g := abs) (pderiv_hasCompactSupport i hf_cs) abs_zero).mul_left
    have henn := 𝓼                                  volume hconj
      ((hf_cd.continuous.abs.rpow_const
        (fun _ => Or.inr (by linarith [hγ_gt_one] : 0 ≤ γ - 1))).aemeasurable.ennreal_ofReal)
      (hcont_p i).abs.aemeasurable.ennreal_ofReal
    have hlhs_e : 𝒥              (∫ x, |f x| ^ (γ - 1) * |pderiv i f x|) =
        ∫⁻ x, 𝒥              (|f x| ^ (γ - 1)) * 𝒥              |pderiv i f x| := by
      rw [𝒶                                                 hml
        (𝒞                           fun _ => by positivity)]
      refine 𝒹                             fun x => ?_
      rw [𝕂                  (by positivity)]
    have hrhs1_e : ∫⁻ x, 𝒥              (|f x| ^ (γ - 1)) ^ (p / (p - 1)) =
        𝒥              (∫ x, |f x| ^ q) := by
      rw [𝒶                                                 hint1
        (𝒞                           fun _ => by positivity)]
      refine 𝒹                             fun x => ?_
      rw [← 𝒻                             (abs_nonneg _) (by linarith [hγ_gt_one]),
        ← 𝓏               , hq_eq, 𝒻                             (abs_nonneg _) hq_pos.le]
    have hrhs2_e : ∫⁻ x, 𝒥              |pderiv i f x| ^ p =
        𝒥              (∫ x, |pderiv i f x| ^ p) := by
      rw [𝒶                                                 hint2
        (𝒞                           fun _ => by positivity)]
      refine 𝒹                             fun x => ?_
      rw [← 𝒻                             (abs_nonneg _) hp_pos.le]
    have hinv_p : 1 / (p / (p - 1)) = (p - 1) / p := by field_simp
    have hcomb : 𝒥              (∫ x, |f x| ^ (γ - 1) * |pderiv i f x|) ≤
        𝒥              ((∫ x, |f x| ^ q) ^ ((p - 1) / p) *
          (∫ x, |pderiv i f x| ^ p) ^ (1 / p)) := by
      rw [hlhs_e]
      refine henn.trans (le_of_eq ?_)
      rw [hrhs1_e, hrhs2_e, hinv_p,
        𝕂                  (by positivity),
        𝒻                             (𝒢                             fun _ => by positivity) (by positivity),
        𝒻                             (𝒢                             fun _ => by positivity) (by positivity)]
    exact (𝓢                            (by positivity)).mp hcomb
  have hcombined : (∫ x : E n, |f x| ^ q) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      (∫ x : E n, |f x| ^ q) ^ ((p - 1) / p) *
        (γ * ∑ i : Fin n, (∫ x : E n, |pderiv i f x| ^ p) ^ (1 / p)) := by
    calc (∫ x : E n, |f x| ^ q) ^ (((n : ℝ) - 1) / (n : ℝ))
        ≤ γ * ∑ i : Fin n, ∫ x : E n, |f x| ^ (γ - 1) * |pderiv i f x| := hlim_ineq
      _ ≤ γ * ∑ i : Fin n, ((∫ x : E n, |f x| ^ q) ^ ((p - 1) / p) *
            (∫ x : E n, |pderiv i f x| ^ p) ^ (1 / p)) := by
          gcongr with i _; exact hholder_term i
      _ = _ := by rw [← 𝓆             ]; ring
  set I := ∫ x : E n, |f x| ^ q
  have hI_nonneg : 0 ≤ I := 𝒢                             fun _ => by positivity
  rcases hI_nonneg.eq_or_lt with hI0 | hI_pos
  · rw [← hI0, 𝓙              (by positivity)]
    exact mul_nonneg hγ_pos.le (𝒲                 fun _ _ => by positivity)
  · have hexp : ((n : ℝ) - 1) / (n : ℝ) = (p - 1) / p + ((n : ℝ) - p) / ((n : ℝ) * p) := by
      field_simp; ring
    rw [hexp, 𝔴             hI_pos] at hcombined
    exact le_of_mul_le_mul_left hcombined (𝕄                    hI_pos _)

lemma euclideanBest_nonempty {n : ℕ} (hn : 6 < n) :
    {K : ℝ | 0 ≤ K ∧ ∀ f : E n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      OMA.S_mo_68893.normSq volume (OMA.S_mo_68893.critical n) f ≤
        K * ∫ x, ‖gradient (Laplacian.laplacian f) x‖ ^ 2}.Nonempty := by
  have hn2 : 2 ≤ n := by omega
  have hn_gt6 : (6 : ℝ) < n := 𝕲.mpr           hn
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by decide
  set p1 : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2)
  set p2 : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 4)
  set q : ℝ := OMA.S_mo_68893.critical n
  have hp1_gt1 : 1 < p1 := by dsimp [p1]; rw [one_lt_div (by linarith)]; linarith
  have hp1_ltn : p1 < n := by dsimp [p1]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hp2_gt1 : 1 < p2 := by dsimp [p2]; rw [one_lt_div (by linarith)]; linarith
  have hp2_ltn : p2 < n := by dsimp [p2]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  have h2_ltn : (2 : ℝ) < n := by linarith
  set C1 : ℝ := 2 * ((n : ℝ) - 1) / ((n : ℝ) - 2)
  set C2 : ℝ := p1 * ((n : ℝ) - 1) / ((n : ℝ) - p1)
  set C3 : ℝ := p2 * ((n : ℝ) - 1) / ((n : ℝ) - p2)
  have hC1_pos : 0 ≤ C1 := div_nonneg (by linarith) (by linarith)
  have hC2_pos : 0 ≤ C2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hC3_pos : 0 ≤ C3 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  refine ⟨(C3 * C2 * C1) ^ 2 * ((n : ℝ) ^ 3), by positivity, fun f hf_cd hf_cs => ?_⟩
  have hq_eq : (n : ℝ) * p2 / ((n : ℝ) - p2) = q := by
    have h4 : (n : ℝ) - 4 ≠ 0 := by linarith
    have h6 : (n : ℝ) - 6 ≠ 0 := by linarith
    have hnp2 : (n : ℝ) - p2 ≠ 0 := by linarith
    rw [div_eq_iff hnp2]
    dsimp only [p2, q, OMA.S_mo_68893.critical]
    field_simp
    ring
  have hp2_eq : (n : ℝ) * p1 / ((n : ℝ) - p1) = p2 := by
    have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have h4 : (n : ℝ) - 4 ≠ 0 := by linarith
    have hnp1 : (n : ℝ) - p1 ≠ 0 := by linarith
    rw [div_eq_iff hnp1]
    dsimp only [p1, p2]
    field_simp
    ring
  have hp1_eq : (n : ℝ) * 2 / ((n : ℝ) - 2) = p1 := by
    dsimp only [p1]; ring
  have hstep3 := gns_p hn2 hp2_gt1 hp2_ltn (hf_cd.of_le h1le) hf_cs
  have hinv_q : ((n : ℝ) - p2) / ((n : ℝ) * p2) = 1 / q := by
    rw [← hq_eq]; field_simp
  rw [hq_eq, hinv_q] at hstep3
  have hstep2 : ∀ k : Fin n,
      (∫ x, |pderiv k f x| ^ p2) ^ (1 / p2) ≤
        C2 * ∑ j : Fin n, (∫ x, |pderiv j (pderiv k f) x| ^ p1) ^ (1 / p1) := by
    intro k
    have h := gns_p hn2 hp1_gt1 hp1_ltn ((pderiv_contDiff_top k hf_cd).of_le h1le)
      (pderiv_hasCompactSupport k hf_cs)
    have hinv : ((n : ℝ) - p1) / ((n : ℝ) * p1) = 1 / p2 := by rw [← hp2_eq]; field_simp
    rwa [hp2_eq, hinv] at h
  have hstep1 : ∀ k j : Fin n,
      (∫ x, |pderiv j (pderiv k f) x| ^ p1) ^ (1 / p1) ≤
        C1 * ∑ i : Fin n, (∫ x, |pderiv i (pderiv j (pderiv k f)) x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    intro k j
    have h := gns_p hn2 (by norm_num : (1 : ℝ) < 2) h2_ltn
      ((pderiv_contDiff_top j (pderiv_contDiff_top k hf_cd)).of_le h1le)
      (pderiv_hasCompactSupport j (pderiv_hasCompactSupport k hf_cs))
    have hinv : ((n : ℝ) - 2) / ((n : ℝ) * 2) = 1 / p1 := by rw [← hp1_eq]; field_simp
    rwa [hp1_eq, hinv] at h
  have hchain : (∫ x, |f x| ^ q) ^ (1 / q) ≤
      (C3 * C2 * C1) * ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
        (∫ x, (pderiv i (pderiv j (pderiv k f)) x) ^ 2) ^ (1 / (2 : ℝ)) := by
    calc (∫ x, |f x| ^ q) ^ (1 / q)
        ≤ C3 * ∑ k : Fin n, (∫ x, |pderiv k f x| ^ p2) ^ (1 / p2) := hstep3
      _ ≤ C3 * ∑ k : Fin n, (C2 * ∑ j : Fin n, (∫ x, |pderiv j (pderiv k f) x| ^ p1) ^ (1 / p1)) := by
          gcongr with k _; exact hstep2 k
      _ ≤ C3 * ∑ k : Fin n, (C2 * ∑ j : Fin n, (C1 * ∑ i : Fin n,
            (∫ x, |pderiv i (pderiv j (pderiv k f)) x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))) := by
          gcongr with k _ j _; exact hstep1 k j
      _ = (C3 * C2 * C1) * ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
            (∫ x, (pderiv i (pderiv j (pderiv k f)) x) ^ 2) ^ (1 / (2 : ℝ)) := by
          simp_rw [← 𝓆             ]
          have hsq2 : ∀ a : ℝ, |a| ^ (2 : ℝ) = a ^ 2 := fun a => by
            rw [𝔃            , sq_abs]
          simp_rw [hsq2]
          ring
  have hsq_lhs : OMA.S_mo_68893.normSq volume q f = ((∫ x, |f x| ^ q) ^ (1 / q)) ^ 2 := by
    dsimp only [OMA.S_mo_68893.normSq]
    rw [← 𝓣                 _ 2, ← 𝓦             (𝒢                             fun _ => by positivity)]
    congr 1; ring
  rw [hsq_lhs]
  have hcs_sum : (∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
      (∫ x, (pderiv i (pderiv j (pderiv k f)) x) ^ 2) ^ (1 / (2 : ℝ))) ^ 2 ≤
      ((n : ℝ) ^ 3) * ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
        ∫ x, (pderiv i (pderiv j (pderiv k f)) x) ^ 2 := by
    let g3 : Fin n × Fin n × Fin n → ℝ := fun p =>
      (∫ x, (pderiv p.2.2 (pderiv p.2.1 (pderiv p.1 f)) x) ^ 2) ^ (1 / (2 : ℝ))
    have hsum_eq : ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
        (∫ x, (pderiv i (pderiv j (pderiv k f)) x) ^ 2) ^ (1 / (2 : ℝ)) =
        ∑ p : Fin n × Fin n × Fin n, g3 p := by
      simp only [g3, 𝓧                    ]
    have hsum_sq : ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
        ∫ x, (pderiv i (pderiv j (pderiv k f)) x) ^ 2 =
        ∑ p : Fin n × Fin n × Fin n, (g3 p) ^ 2 := by
      simp only [g3, 𝓧                    ]
      refine 𝒬                rfl fun k _ => 𝒬                rfl fun j _ =>
        𝒬                rfl fun i _ => ?_
      rw [← 𝓣                 _ 2, ← 𝓦             (𝒢                             fun _ => sq_nonneg _)]
      norm_num
    rw [hsum_eq, hsum_sq]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (𝒯           : Finset (Fin n × Fin n × Fin n))) (f := g3)
    simpa [𝔦                , 𝓮               , pow_three, mul_assoc] using hcs
  have h_lhs_nonneg : 0 ≤ (∫ x, |f x| ^ q) ^ (1 / q) :=
    𝒾                (𝒢                             fun x => 𝒾                (abs_nonneg (f x)) q) (1 / q)
  have h_rhs_nonneg : 0 ≤ (C3 * C2 * C1) * ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
      (∫ x, (pderiv i (pderiv j (pderiv k f)) x) ^ 2) ^ (1 / (2 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC3_pos hC2_pos) hC1_pos)
      (𝒲                 fun k _ => 𝒲                 fun j _ => 𝒲                 fun i _ =>
        𝒾                (𝒢                             fun _ => sq_nonneg _) _)
  calc ((∫ x, |f x| ^ q) ^ (1 / q)) ^ 2
      ≤ ((C3 * C2 * C1) * ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
          (∫ x, (pderiv i (pderiv j (pderiv k f)) x) ^ 2) ^ (1 / (2 : ℝ))) ^ 2 :=
        sq_le_sq' (by linarith) hchain
    _ = (C3 * C2 * C1) ^ 2 * (∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
          (∫ x, (pderiv i (pderiv j (pderiv k f)) x) ^ 2) ^ (1 / (2 : ℝ))) ^ 2 := by ring
    _ ≤ (C3 * C2 * C1) ^ 2 * (((n : ℝ) ^ 3) * ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
          ∫ x, (pderiv i (pderiv j (pderiv k f)) x) ^ 2) := by gcongr
    _ = ((C3 * C2 * C1) ^ 2 * ((n : ℝ) ^ 3)) *
          ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            ∫ x, (pderiv i (pderiv j (pderiv k f)) x) ^ 2 := by
        rw [← mul_assoc]
        have hswap : (∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
            ∫ x : E n, (pderiv i (pderiv j (pderiv k f)) x) ^ 2) =
            ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              ∫ x : E n, (pderiv i (pderiv j (pderiv k f)) x) ^ 2 :=
          𝒬                rfl fun k _ => 𝓴              
        rw [hswap]
    _ = ((C3 * C2 * C1) ^ 2 * ((n : ℝ) ^ 3)) *
          ∫ x, ‖gradient (Laplacian.laplacian f) x‖ ^ 2 := by
        rw [sum_integral_pderiv3_sq hf_cd hf_cs]

lemma euclideanBest_nonneg {n : ℕ} (hn : 6 < n) : 0 ≤ OMA.S_mo_68893.euclideanBest n := by
  exact 𝕓                fun K hK => hK.1

lemma normSq_le_euclideanBest_add {n : ℕ} (hn : 6 < n) {σ : ℝ} (hσ : 0 < σ)
    {f : E n → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    OMA.S_mo_68893.normSq volume (OMA.S_mo_68893.critical n) f ≤
      (OMA.S_mo_68893.euclideanBest n + σ) * ∫ x, ‖gradient (Laplacian.laplacian f) x‖ ^ 2 := by
  have hne := euclideanBest_nonempty hn
  have hlt : OMA.S_mo_68893.euclideanBest n < OMA.S_mo_68893.euclideanBest n + σ := by linarith
  obtain ⟨K, hK, hK_lt⟩ := exists_lt_of_csInf_lt hne hlt
  have hnonneg : 0 ≤ ∫ x : E n, ‖gradient (Laplacian.laplacian f) x‖ ^ 2 :=
    𝒢                             fun x => sq_nonneg ‖gradient (Laplacian.laplacian f) x‖
  calc OMA.S_mo_68893.normSq volume (OMA.S_mo_68893.critical n) f
      ≤ K * ∫ x, ‖gradient (Laplacian.laplacian f) x‖ ^ 2 := hK.2 f hf_cd hf_cs
    _ ≤ (OMA.S_mo_68893.euclideanBest n + σ) *
          ∫ x, ‖gradient (Laplacian.laplacian f) x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hK_lt.le hnonneg

/-! ### Section 3: Mollification, Young's inequality, Friedrichs' commutator, and weak derivatives -/

noncomputable def baseBump (n : ℕ) : ContDiffBump (0 : E n) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def stdMollifier (n : ℕ) (x : E n) : ℝ :=
  ((baseBump n).normed volume x + (baseBump n).normed volume (-x)) / 2

lemma stdMollifier_nonneg (n : ℕ) (x : E n) : 0 ≤ stdMollifier n x := by
  unfold stdMollifier
  have h1 : 0 ≤ (baseBump n).normed volume x :=
    div_nonneg (baseBump n).nonneg (𝒢                             fun _ => (baseBump n).nonneg)
  have h2 : 0 ≤ (baseBump n).normed volume (-x) :=
    div_nonneg (baseBump n).nonneg (𝒢                             fun _ => (baseBump n).nonneg)
  linarith

lemma stdMollifier_contDiff (n : ℕ) : ContDiff ℝ ∞ (stdMollifier n) := by
  unfold stdMollifier
  have h1 : ContDiff ℝ ∞ ((baseBump n).normed volume) := by
    simpa using (baseBump n).contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))
  exact (h1.add (h1.comp contDiff_neg)).div_const 2

lemma stdMollifier_tsupport_subset (n : ℕ) :
    tsupport (stdMollifier n) ⊆ Metric.closedBall (0 : E n) 1 := by
  have hsupp : 𝔊                ((baseBump n).normed volume) = Metric.ball (0 : E n) 1 := by
    simpa [baseBump] using (baseBump n).support_normed_eq (μ := volume)
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  simp only [𝓀                   , stdMollifier] at hx
  have hne : (baseBump n).normed volume x ≠ 0 ∨ (baseBump n).normed volume (-x) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (by simp [h.1, h.2])
  rcases hne with h1 | h2
  · have hm : x ∈ Metric.ball (0 : E n) 1 := hsupp ▸ h1
    exact Metric.ball_subset_closedBall hm
  · have hm : -x ∈ Metric.ball (0 : E n) 1 := hsupp ▸ h2
    have hlt : ‖-x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hm
    rw [norm_neg] at hlt
    simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le

lemma stdMollifier_hasCompactSupport (n : ℕ) : HasCompactSupport (stdMollifier n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) 1)
    ((subset_tsupport _).trans (stdMollifier_tsupport_subset n))

lemma stdMollifier_symm (n : ℕ) (x : E n) : stdMollifier n (-x) = stdMollifier n x := by
  unfold stdMollifier; simp [add_comm]

lemma stdMollifier_integral (n : ℕ) : ∫ x : E n, stdMollifier n x = 1 := by
  unfold stdMollifier
  have h1 : ∫ x : E n, (baseBump n).normed volume x = 1 := (baseBump n).integral_normed
  have hint : Integrable ((baseBump n).normed volume) volume :=
    ((baseBump n).contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous.integrable_of_hasCompactSupport
      (baseBump n).hasCompactSupport_normed
  have h2 : ∫ x : E n, (baseBump n).normed volume (-x) = 1 := by
    rw [𝕦                                 ]
    exact h1
  rw [𝕪                         , 𝓃                          hint hint.comp_neg, h1, h2]
  norm_num

noncomputable def moll {n : ℕ} (τ : ℝ) (x : E n) : ℝ :=
  τ⁻¹ ^ n * stdMollifier n (τ⁻¹ • x)

lemma moll_nonneg {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : E n) : 0 ≤ moll τ x :=
  mul_nonneg (by positivity) (stdMollifier_nonneg n _)

lemma moll_contDiff {n : ℕ} (τ : ℝ) : ContDiff ℝ ∞ (moll (n := n) τ) := by
  unfold moll
  exact contDiff_const.mul ((stdMollifier_contDiff n).comp (contDiff_id.const_smul τ⁻¹))

lemma moll_tsupport_subset {n : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    tsupport (moll (n := n) τ) ⊆ Metric.closedBall (0 : E n) τ := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  simp only [𝓀                   , moll, ne_eq, mul_eq_zero, not_or] at hx
  have hm : τ⁻¹ • x ∈ Metric.closedBall (0 : E n) 1 :=
    stdMollifier_tsupport_subset n (subset_tsupport _ hx.2)
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, 𝒩               ,
    abs_of_pos (inv_pos.mpr hτ)] at hm ⊢
  calc ‖x‖ = τ * (τ⁻¹ * ‖x‖) := by field_simp
    _ ≤ τ * 1 := mul_le_mul_of_nonneg_left hm hτ.le
    _ = τ := mul_one τ

lemma moll_hasCompactSupport {n : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    HasCompactSupport (moll (n := n) τ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) τ)
    ((subset_tsupport _).trans (moll_tsupport_subset hτ))

lemma moll_symm {n : ℕ} (τ : ℝ) (x : E n) : moll (n := n) τ (-x) = moll τ x := by
  simp [moll, smul_neg, stdMollifier_symm]

lemma moll_integral {n : ℕ} {τ : ℝ} (hτ : 0 < τ) : ∫ x : E n, moll (n := n) τ x = 1 := by
  unfold moll
  rw [𝒰                               ,
    𝔄                                        volume (stdMollifier n) τ⁻¹]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv,
    abs_of_pos (pow_pos hτ n), stdMollifier_integral n, mul_one]
  exact inv_mul_cancel₀ (pow_pos hτ n).ne'

lemma pderiv_moll {n : ℕ} (i : Fin n) {τ : ℝ} (x : E n) :
    pderiv i (moll (n := n) τ) x = τ⁻¹ ^ (n + 1) * pderiv i (stdMollifier n) (τ⁻¹ • x) := by
  have h1 : HasFDerivAt (fun y : E n => τ⁻¹ • y)
      (τ⁻¹ • ContinuousLinearMap.id ℝ (E n)) x :=
    (hasFDerivAt_id x).const_smul τ⁻¹
  have h2 : HasFDerivAt (stdMollifier n) (fderiv ℝ (stdMollifier n) (τ⁻¹ • x)) (τ⁻¹ • x) :=
    ((stdMollifier_contDiff n).differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt (moll (n := n) τ)
      (τ⁻¹ ^ n • ((fderiv ℝ (stdMollifier n) (τ⁻¹ • x)).comp
        (τ⁻¹ • ContinuousLinearMap.id ℝ (E n)))) x :=
    (h2.comp x h1).const_mul (τ⁻¹ ^ n)
  unfold pderiv
  rw [h3.fderiv]
  simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]

lemma integral_abs_pderiv_moll_mul_norm {n : ℕ} (i : Fin n) {τ : ℝ} (hτ : 0 < τ) :
    ∫ z : E n, |pderiv i (moll (n := n) τ) z| * ‖z‖ =
      ∫ w : E n, |pderiv i (stdMollifier n) w| * ‖w‖ := by
  have hpt : ∀ z : E n, |pderiv i (moll (n := n) τ) z| * ‖z‖ =
      τ⁻¹ ^ n * (|pderiv i (stdMollifier n) (τ⁻¹ • z)| * ‖τ⁻¹ • z‖) := by
    intro z
    rw [pderiv_moll i z, abs_mul, abs_of_pos (by positivity : 0 < τ⁻¹ ^ (n + 1)),
      norm_smul, 𝒩               , abs_of_pos (inv_pos.mpr hτ), pow_succ]
    ring
  simp_rw [hpt]
  rw [𝒰                               ,
    𝔄                                        volume
      (fun w : E n => |pderiv i (stdMollifier n) w| * ‖w‖) τ⁻¹]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv,
    abs_of_pos (pow_pos hτ n)]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hτ n).ne', one_mul]

noncomputable def J {n : ℕ} (τ : ℝ) (f : E n → ℝ) (x : E n) : ℝ :=
  ∫ y : E n, moll τ (x - y) * f y

lemma J_eq_convolution {n : ℕ} (τ : ℝ) (f : E n → ℝ) :
    J τ f = 𝕱                         (moll τ) f (ContinuousLinearMap.mul ℝ ℝ) volume := by
  ext x
  simp only [J, 𝔟                            , ContinuousLinearMap.mul_apply']
  have h := 𝓅                                       (fun t : E n => moll τ t * f (x - t)) volume x
  simpa using h

lemma J_contDiff_top {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {f : E n → ℝ}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (J τ f) := by
  rw [J_eq_convolution]
  simpa using (moll_hasCompactSupport hτ).contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) (moll_contDiff τ) hf (n := (⊤ : ℕ∞))

lemma J_hasCompactSupport_of_subset_ball {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {f : E n → ℝ}
    {z₀ : E n} {R : ℝ} (hsupp : ∀ y, y ∉ Metric.closedBall z₀ R → f y = 0) :
    tsupport (J τ f) ⊆ Metric.closedBall z₀ (R + τ) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  simp only [𝓀                   , J] at hx
  by_contra hnot
  apply hx
  refine 𝕩                                    (𝒞                           fun y => ?_)
  by_cases hy : y ∈ Metric.closedBall z₀ R
  · have hdist : τ < dist (x - y) 0 := by
      simp only [Metric.mem_closedBall] at hy hnot
      rw [dist_zero_right, ← dist_eq_norm]
      have htri := dist_triangle x y z₀
      linarith [dist_comm y z₀]
    have hm0 : moll τ (x - y) = 0 := by
      by_contra hne
      have hmem := moll_tsupport_subset hτ (subset_tsupport _ hne)
      simp only [Metric.mem_closedBall] at hmem
      linarith
    simp [hm0]
  · simp [hsupp y hy]

lemma integrable_continuous_hasCompactSupport_mul_locallyIntegrable {n : ℕ}
    {g f : E n → ℝ} (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
    (hf : LocallyIntegrable f volume) :
    Integrable (fun y : E n => g y * f y) volume := by
  have hf_on : IntegrableOn f (tsupport g) volume := hf.integrableOn_isCompact hg_cs.isCompact
  obtain ⟨M, hM⟩ := hg_cs.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
  have hprod_on : IntegrableOn (fun y : E n => g y * f y) (tsupport g) volume := by
    refine (hf_on.norm.const_mul (max M 0)).mono'
      (hg_cont.aestronglyMeasurable.restrict.mul hf.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem hg_cs.isCompact.isClosed.measurableSet] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left M 0)) (norm_nonneg _)
  have hind : (tsupport g).indicator (fun y : E n => g y * f y) = fun y => g y * f y := by
    ext y
    by_cases hy : y ∈ tsupport g
    · simp [hy]
    · have h0 : g y = 0 := by by_contra hne; exact hy (subset_tsupport g hne)
      simp [hy, h0]
  rw [← hind]
  exact hprod_on.integrable_indicator hg_cs.isCompact.isClosed.measurableSet

lemma integrable_moll_mul {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {f : E n → ℝ}
    (hf : LocallyIntegrable f volume) (x : E n) :
    Integrable (fun y : E n => moll τ (x - y) * f y) volume := by
  refine integrable_continuous_hasCompactSupport_mul_locallyIntegrable
    ((moll_contDiff τ).continuous.comp (continuous_const.sub continuous_id)) ?_ hf
  exact HasCompactSupport.of_support_subset_isCompact
    ((Homeomorph.subLeft x).isCompact_preimage.mpr (moll_hasCompactSupport hτ).isCompact)
    fun y hy => subset_tsupport _ hy

lemma pderiv_J {n : ℕ} (i : Fin n) {τ : ℝ} (hτ : 0 < τ) {f : E n → ℝ}
    (hf : LocallyIntegrable f volume) (x : E n) :
    pderiv i (J τ f) x = ∫ y : E n, pderiv i (moll τ) (x - y) * f y := by
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by decide
  have hfd := (moll_hasCompactSupport hτ).hasFDerivAt_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) ((moll_contDiff τ).of_le h1le) hf x
  rw [← J_eq_convolution] at hfd
  unfold pderiv
  rw [hfd.fderiv]
  simp only [𝔟                            ]
  have heval : (∫ t : E n,
      (ContinuousLinearMap.precompL (E n) (ContinuousLinearMap.mul ℝ ℝ))
        (fderiv ℝ (moll τ) t) (f (x - t))) (EuclideanSpace.single i (1 : ℝ)) =
      ∫ t : E n, pderiv i (moll τ) t * f (x - t) := by
    have hrew : (fun t : E n =>
        (ContinuousLinearMap.precompL (E n) (ContinuousLinearMap.mul ℝ ℝ))
          (fderiv ℝ (moll τ) t) (f (x - t))) =
        fun t : E n => f (x - t) • fderiv ℝ (moll τ) t := by
      ext t v
      simp [ContinuousLinearMap.precompL, mul_comm]
    rw [hrew]
    have hint : Integrable (fun t : E n => f (x - t) • fderiv ℝ (moll τ) t) volume := by
      have hcd1 : Continuous (fderiv ℝ (moll (n := n) τ)) :=
        ((moll_contDiff (n := n) τ).fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuous
      have hcs1 : HasCompactSupport (fderiv ℝ (moll (n := n) τ)) := (moll_hasCompactSupport hτ).fderiv ℝ
      have hf_sub : LocallyIntegrable (fun t : E n => f (x - t)) volume := by
        intro z
        have hmp : MeasurePreserving (fun t : E n => x - t) volume volume :=
          Measure.measurePreserving_sub_left volume x
        obtain ⟨s, hs, hfs⟩ := hf (x - z)
        refine ⟨(fun t : E n => x - t) ⁻¹' s,
          (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds hs, ?_⟩
        exact (hmp.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).mpr hfs
      have hf_sub_abs : LocallyIntegrable (fun t : E n => |f (x - t)|) volume := fun z =>
        let ⟨s, hs, hfs⟩ := hf_sub z; ⟨s, hs, hfs.abs⟩
      have h_norm_int : Integrable (fun t : E n => ‖fderiv ℝ (moll (n := n) τ) t‖ * |f (x - t)|) volume :=
        integrable_continuous_hasCompactSupport_mul_locallyIntegrable
          hcd1.norm (HasCompactSupport.comp_left (g := norm) hcs1 norm_zero) hf_sub_abs
      refine h_norm_int.mono' (hf_sub.aestronglyMeasurable.smul hcd1.aestronglyMeasurable) ?_
      refine 𝒞                           fun t => ?_
      rw [norm_smul, 𝒩               , mul_comm]
    rw [ContinuousLinearMap.integral_apply hint]
    refine 𝒪                               (𝒞                           fun t => ?_)
    simp [pderiv, mul_comm]
  rw [heval]
  have hsub := 𝓅                                      
    (fun t : E n => pderiv i (moll τ) t * f (x - t)) volume x
  have hsub' : (∫ y : E n, pderiv i (moll τ) (x - y) * f y) =
      ∫ t : E n, pderiv i (moll τ) t * f (x - t) := by
    simpa using hsub
  exact hsub'.symm

lemma pderiv_J_eq_J_weak {n : ℕ} (i : Fin n) {τ : ℝ} (hτ : 0 < τ) {f g : E n → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hweak : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y : E n, g y * φ y = -(∫ y : E n, f y * pderiv i φ y)) (x : E n) :
    pderiv i (J τ f) x = J τ g x := by
  rw [pderiv_J i hτ hf x]
  let φ : E n → ℝ := fun y => moll τ (x - y)
  have hφ_cd : ContDiff ℝ ∞ φ := (moll_contDiff τ).comp (contDiff_const.sub contDiff_id)
  have hφ_cs : HasCompactSupport φ := by
    have hcomp : IsCompact ((fun y : E n => x - y) ⁻¹' tsupport (moll τ)) :=
      (Homeomorph.subLeft x).isCompact_preimage.mpr (moll_hasCompactSupport hτ).isCompact
    refine HasCompactSupport.of_support_subset_isCompact hcomp fun y hy => ?_
    exact subset_tsupport _ hy
  have hpd_φ : ∀ y : E n, pderiv i φ y = -(pderiv i (moll τ) (x - y)) := by
    intro y
    have h1 : HasFDerivAt (fun z : E n => x - z) (-(ContinuousLinearMap.id ℝ (E n))) y :=
      (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have h2 : HasFDerivAt (moll τ) (fderiv ℝ (moll τ) (x - y)) (x - y) :=
      ((moll_contDiff τ).differentiable (by simp) _).hasFDerivAt
    have h3 : HasFDerivAt φ ((fderiv ℝ (moll τ) (x - y)).comp (-(ContinuousLinearMap.id ℝ (E n)))) y :=
      h2.comp y h1
    unfold pderiv
    rw [h3.fderiv]
    simp
  have hw := hweak φ hφ_cd hφ_cs
  simp_rw [hpd_φ, mul_neg, 𝕧                         , neg_neg] at hw
  unfold J
  have hl : (∫ y : E n, pderiv i (moll τ) (x - y) * f y) =
      ∫ y : E n, f y * pderiv i (moll τ) (x - y) := by
    refine 𝒪                               (𝒞                           fun y => mul_comm _ _)
  have hr : (∫ y : E n, moll τ (x - y) * g y) = ∫ y : E n, g y * φ y := by
    refine 𝒪                               (𝒞                           fun y => mul_comm _ _)
  rw [hl, hr, hw]

lemma young_L1_L2 {n : ℕ} {K f : E n → ℝ}
    (hK_cont : Continuous K) (hK_cs : HasCompactSupport K)
    (hf : MemLp f 2 volume) :
    MemLp (fun x : E n => ∫ y : E n, K (x - y) * f y) 2 volume ∧
    ∫ x : E n, (∫ y : E n, K (x - y) * f y) ^ 2 ≤
      (∫ z : E n, |K z|) ^ 2 * ∫ y : E n, (f y) ^ 2 := by
  have hK_int : Integrable (fun z : E n => |K z|) volume :=
    hK_cont.abs.integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left (g := abs) hK_cs abs_zero)
  have hf_sq_int : Integrable (fun y : E n => (f y) ^ 2) volume := by
    simpa [𝒩               , sq_abs] using hf.integrable_sq
  have hK_nonneg : 0 ≤ ∫ z : E n, |K z| := 𝒢                             fun _ => abs_nonneg _
  -- Pointwise Cauchy-Schwarz in y: (∫ K(x - y) f(y) dy)^2 ≤ (∫ |K|) * (∫ |K(x - y)| f(y)^2 dy)
  have hpt : ∀ x : E n,
      (∫ y : E n, K (x - y) * f y) ^ 2 ≤
        (∫ z : E n, |K z|) * ∫ y : E n, |K (x - y)| * (f y) ^ 2 := by
    intro x
    have hK_x_int : Integrable (fun y : E n => |K (x - y)|) volume := by
      have := hK_int.comp_sub_left x
      exact this
    have hK_x_eq : ∫ y : E n, |K (x - y)| = ∫ z : E n, |K z| :=
      𝓅                                       (fun z => |K z|) volume x
    have hK_bd : ∃ M : ℝ, ∀ z, |K z| ≤ M := by
      obtain ⟨M, hM⟩ := hK_cs.isCompact.exists_bound_of_continuousOn hK_cont.continuousOn
      refine ⟨max M 0, fun z => ?_⟩
      by_cases hz : z ∈ tsupport K
      · have hMz : |K z| ≤ M := by simpa [𝒩               ] using hM z hz
        exact hMz.trans (le_max_left M 0)
      · have h0 : K z = 0 := by by_contra hne; exact hz (subset_tsupport K hne)
        simp [h0]
    obtain ⟨M, hM⟩ := hK_bd
    have hM0 : 0 ≤ M := (abs_nonneg (K 0)).trans (hM 0)
    have hprod_int : Integrable (fun y : E n => |K (x - y)| * (f y) ^ 2) volume := by
      refine hf_sq_int.const_mul M |>.mono'
        (((hK_cont.abs.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          (hf.aestronglyMeasurable.pow 2)) ?_
      refine 𝒞                           fun y => ?_
      rw [𝒩               , abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hM (x - y)) (sq_nonneg _)
    have hmul_int : Integrable (fun y : E n => |K (x - y)| * |f y|) volume := by
      have ha : MemLp (fun y : E n => 𝒜         |K (x - y)|) 2 volume := by
        refine (memLp_two_iff_integrable_sq
          ((hK_cont.abs.comp (continuous_const.sub continuous_id)).sqrt.aestronglyMeasurable)).mpr ?_
        simpa [𝓐            (abs_nonneg _)] using hK_x_int
      have hb : MemLp (fun y : E n => 𝒜         |K (x - y)| * |f y|) 2 volume := by
        refine (memLp_two_iff_integrable_sq
          (((hK_cont.abs.comp (continuous_const.sub continuous_id)).sqrt.aestronglyMeasurable).mul
            hf.abs.aestronglyMeasurable)).mpr ?_
        refine hprod_int.congr (𝒞                           fun y => ?_)
        symm
        dsimp only [Pi.mul_apply, 𝓶                  , Pi.sub_apply, id_eq, Pi.abs_apply]
        rw [mul_pow, 𝓐            (abs_nonneg _), sq_abs]
      have hprod := ha.integrable_mul hb
      refine hprod.congr (𝒞                           fun y => ?_)
      dsimp only [Pi.mul_apply]
      rw [← mul_assoc, 𝕍                  (abs_nonneg _)]
    -- Use the quadratic discriminant trick: ∀ t, 0 ≤ ∫ (t * √|K| - √|K| * |f|)^2
    have hcs : (∫ y : E n, |K (x - y)| * |f y|) ^ 2 ≤
        (∫ y : E n, |K (x - y)|) * ∫ y : E n, |K (x - y)| * (f y) ^ 2 := by
      set A := ∫ y : E n, |K (x - y)|
      set B := ∫ y : E n, |K (x - y)| * |f y|
      set C := ∫ y : E n, |K (x - y)| * (f y) ^ 2
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
        intro t
        have h1 : Integrable (fun y : E n => t ^ 2 * |K (x - y)|) volume :=
          hK_x_int.const_mul (t ^ 2)
        have h2 : Integrable (fun y : E n => 2 * t * (|K (x - y)| * |f y|)) volume :=
          hmul_int.const_mul (2 * t)
        have h12 : Integrable (fun y : E n =>
            t ^ 2 * |K (x - y)| - 2 * t * (|K (x - y)| * |f y|)) volume := h1.sub h2
        have hnn : 0 ≤ ∫ y : E n,
            ((t ^ 2 * |K (x - y)| - 2 * t * (|K (x - y)| * |f y|)) + |K (x - y)| * (f y) ^ 2) := by
          refine 𝒢                             fun y => ?_
          have hfac : (t ^ 2 * |K (x - y)| - 2 * t * (|K (x - y)| * |f y|)) +
              |K (x - y)| * (f y) ^ 2 = |K (x - y)| * (t - |f y|) ^ 2 := by
            rw [sub_sq, sq_abs]; ring
          rw [hfac]
          exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
        rw [𝓃                          h12 hprod_int, 𝓓                          h1 h2,
          𝒰                               , 𝒰                               ] at hnn
        exact hnn
      have hA_nn : 0 ≤ A := 𝒢                             fun _ => abs_nonneg _
      rcases hA_nn.eq_or_lt with hA0 | hA_pos
      · have hB0 : B = 0 := by
          by_contra hBne
          have hq := hquad (-(C + 1) / (2 * B))
          rw [← hA0] at hq
          have : -(C + 1) / (2 * B) * (2 * B) = -(C + 1) := div_mul_cancel₀ _ (by positivity)
          have hsimp : (-(C + 1) / (2 * B)) ^ 2 * 0 - 2 * (-(C + 1) / (2 * B)) * B + C =
              2 * C + 1 := by
            have h2B : 2 * B ≠ 0 := by intro h; apply hBne; linarith
            field_simp [h2B]; ring
          -- actually try t = (C + 1) / (2 * B)
          have hq' := hquad ((C + 1) / (2 * B))
          rw [← hA0] at hq'
          have h2B : 2 * B ≠ 0 := by intro h; apply hBne; linarith
          have hsimp' : ((C + 1) / (2 * B)) ^ 2 * 0 - 2 * ((C + 1) / (2 * B)) * B + C = -1 := by
            field_simp [h2B]; ring
          linarith
        simp [hB0, ← hA0]
      · have hq := hquad (B / A)
        have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
          field_simp [hA_pos.ne']; ring
        rw [hcalc] at hq
        have : B ^ 2 / A ≤ C := by linarith
        rwa [div_le_iff₀ hA_pos, mul_comm] at this
    rw [hK_x_eq] at hcs
    have habs : |∫ y : E n, K (x - y) * f y| ≤ ∫ y : E n, |K (x - y)| * |f y| := by
      calc |∫ y : E n, K (x - y) * f y|
          ≤ ∫ y : E n, |K (x - y) * f y| := by
            simpa [𝒩               ] using
              𝓍                                            (fun y => K (x - y) * f y)
        _ = ∫ y : E n, |K (x - y)| * |f y| := by
            refine 𝒪                               (𝒞                           fun y => abs_mul _ _)
    have hsq : (∫ y : E n, K (x - y) * f y) ^ 2 ≤ (∫ y : E n, |K (x - y)| * |f y|) ^ 2 := by
      rw [← sq_abs]
      have hnn_r : 0 ≤ ∫ y : E n, |K (x - y)| * |f y| :=
        𝒢                             fun y => mul_nonneg (abs_nonneg _) (abs_nonneg _)
      exact sq_le_sq' (by linarith [abs_nonneg (∫ y : E n, K (x - y) * f y)]) habs
    exact hsq.trans hcs
  -- Tonelli for ∫_x ∫_y |K(x - y)| f(y)^2 dy dx = (∫ |K|) * (∫ f^2)
  have htonelli_int : Integrable (fun x : E n => ∫ y : E n, |K (x - y)| * (f y) ^ 2) volume ∧
      ∫ x : E n, ∫ y : E n, |K (x - y)| * (f y) ^ 2 =
        (∫ z : E n, |K z|) * ∫ y : E n, (f y) ^ 2 := by
    have hprod_meas : AEStronglyMeasurable
        (fun p : E n × E n => |K (p.1 - p.2)| * (f p.2) ^ 2) (volume.prod volume) := by
      have hm1 : Continuous (fun p : E n × E n => |K (p.1 - p.2)|) :=
        hK_cont.abs.comp (continuous_fst.sub continuous_snd)
      have hm2 : AEStronglyMeasurable (fun p : E n × E n => (f p.2) ^ 2) (volume.prod volume) :=
        (hf_sq_int.aestronglyMeasurable).comp_snd
      exact hm1.aestronglyMeasurable.mul hm2
    have hprod_int : Integrable (fun p : E n × E n => |K (p.1 - p.2)| * (f p.2) ^ 2)
        (volume.prod volume) := by
      refine (𝕬                                  hprod_meas).mpr ⟨?_, ?_⟩
      · refine 𝒞                           fun y => ?_
        exact (hK_int.comp_sub_right y).mul_const ((f y) ^ 2)
      · have hnorm_eq : ∀ y : E n, ∫ x : E n, ‖|K (x - y)| * (f y) ^ 2‖ =
            (∫ z : E n, |K z|) * (f y) ^ 2 := by
          intro y
          have hnn : ∀ x, ‖|K (x - y)| * (f y) ^ 2‖ = |K (x - y)| * (f y) ^ 2 := fun x => by
            rw [𝒩               , abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
          simp_rw [hnn]
          rw [𝓉                               ,
            𝔉                                        (fun z => |K z|) y]
        simp_rw [hnorm_eq]
        exact hf_sq_int.const_mul _
    refine ⟨hprod_int.integral_prod_left, ?_⟩
    rw [← 𝔥                           _ hprod_int, 𝓺                                _ hprod_int]
    have hinner : ∀ y : E n, ∫ x : E n, |K (x - y)| * (f y) ^ 2 =
        (∫ z : E n, |K z|) * (f y) ^ 2 := by
      intro y
      rw [𝓉                               ,
        𝔉                                        (fun z => |K z|) y]
    simp_rw [hinner, 𝒰                               ]
  have hconv_aem : AEStronglyMeasurable (fun x : E n => ∫ y : E n, K (x - y) * f y) volume := by
    have h1 : AEStronglyMeasurable (fun p : E n × E n => K (p.1 - p.2) * f p.2)
        (volume.prod volume) :=
      (hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable.comp_snd
    exact h1.integral_prod_right'
  have hsq_int : Integrable (fun x : E n => (∫ y : E n, K (x - y) * f y) ^ 2) volume := by
    refine (htonelli_int.1.const_mul (∫ z : E n, |K z|)).mono' (hconv_aem.pow 2) ?_
    refine 𝒞                           fun x => ?_
    rw [𝒩               , abs_of_nonneg (sq_nonneg _)]
    exact hpt x
  refine ⟨(memLp_two_iff_integrable_sq hconv_aem).mpr hsq_int, ?_⟩
  calc ∫ x : E n, (∫ y : E n, K (x - y) * f y) ^ 2
      ≤ ∫ x : E n, (∫ z : E n, |K z|) * ∫ y : E n, |K (x - y)| * (f y) ^ 2 :=
        𝒽                           hsq_int (htonelli_int.1.const_mul _) hpt
    _ = (∫ z : E n, |K z|) * ∫ x : E n, ∫ y : E n, |K (x - y)| * (f y) ^ 2 :=
        𝒰                                _ _
    _ = (∫ z : E n, |K z|) ^ 2 * ∫ y : E n, (f y) ^ 2 := by
        rw [htonelli_int.2, sq, mul_assoc]

lemma J_memLp_and_sq_le {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {f : E n → ℝ} (hf : MemLp f 2 volume) :
    MemLp (J τ f) 2 volume ∧ ∫ x : E n, (J τ f x) ^ 2 ≤ ∫ y : E n, (f y) ^ 2 := by
  have hy := young_L1_L2 (moll_contDiff τ).continuous (moll_hasCompactSupport hτ) hf
  have hK1 : ∫ z : E n, |moll (n := n) τ z| = 1 := by
    have : ∀ z : E n, |moll τ z| = moll τ z := fun z => abs_of_nonneg (moll_nonneg hτ z)
    simp_rw [this]
    exact moll_integral hτ
  rw [hK1, one_pow, one_mul] at hy
  exact hy

lemma friedrichs_commutator {n : ℕ} (j : Fin n) {b : E n → ℝ}
    (hb_cd : ContDiff ℝ 1 b) (hb_cs : HasCompactSupport b) :
    ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ {f : E n → ℝ}, MemLp f 2 volume → ∀ τ : ℝ, 0 < τ →
      MemLp (fun x : E n => pderiv j (J τ (fun y => b y * f y)) x - b x * pderiv j (J τ f) x)
        2 volume ∧
      ∫ x : E n, (pderiv j (J τ (fun y => b y * f y)) x - b x * pderiv j (J τ f) x) ^ 2 ≤
        C_b * ∫ y : E n, (f y) ^ 2 := by
  have hcont_fd : Continuous (fderiv ℝ b) :=
    (hb_cd.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hcs_fd : HasCompactSupport (fderiv ℝ b) := hb_cs.fderiv ℝ
  obtain ⟨L, hL⟩ := hcs_fd.isCompact.exists_bound_of_continuousOn hcont_fd.continuousOn
  set L1 : ℝ := max L 0
  have hL1_nn : 0 ≤ L1 := le_max_right L 0
  have hfd_bd : ∀ x : E n, ‖fderiv ℝ b x‖ ≤ L1 := by
    intro x
    by_cases hx : x ∈ tsupport (fderiv ℝ b)
    · exact (hL x hx).trans (le_max_left L 0)
    · have h0 : fderiv ℝ b x = 0 := by by_contra hne; exact hx (subset_tsupport _ hne)
      simp [h0, hL1_nn]
  have hlip : ∀ x y : E n, |b y - b x| ≤ L1 * ‖x - y‖ := by
    intro x y
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := 𝕚       )
      (fun z _ => hb_cd.differentiable (by simp) z) (fun z _ => hfd_bd z) convex_univ
      (𝕁            x) (𝕁            y)
    rw [𝒩               , norm_sub_rev] at hmv
    exact hmv
  set K₀ : ℝ := ∫ w : E n, |pderiv j (stdMollifier n) w| * ‖w‖
  have hK₀_nn : 0 ≤ K₀ := 𝒢                             fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  refine ⟨(L1 * K₀) ^ 2, sq_nonneg _, fun {f} hf τ hτ => ?_⟩
  have hbf_lp : MemLp (fun y => b y * f y) 2 volume := by
    obtain ⟨Mb, hMb⟩ := hb_cs.isCompact.exists_bound_of_continuousOn hb_cd.continuous.continuousOn
    refine (hf.const_mul (max Mb 0)).mono
      (hb_cd.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    refine 𝒞                           fun y => ?_
    rw [norm_mul, norm_mul, 𝒩                (max Mb 0), abs_of_nonneg (le_max_right Mb 0)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hy : y ∈ tsupport b
    · exact (hMb y hy).trans (le_max_left Mb 0)
    · have h0 : b y = 0 := by by_contra hne; exact hy (subset_tsupport b hne)
      simp [h0]
  have hf_loc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hbf_loc : LocallyIntegrable (fun y => b y * f y) volume := hbf_lp.locallyIntegrable (by norm_num)
  have hpm_cont : Continuous (pderiv j (moll (n := n) τ)) :=
    (pderiv_contDiff_top j (moll_contDiff τ)).continuous
  have hpm_cs : HasCompactSupport (pderiv j (moll (n := n) τ)) :=
    pderiv_hasCompactSupport j (moll_hasCompactSupport hτ)
  have hcomm_eq : ∀ x : E n,
      pderiv j (J τ (fun y => b y * f y)) x - b x * pderiv j (J τ f) x =
        ∫ y : E n, pderiv j (moll τ) (x - y) * (b y - b x) * f y := by
    intro x
    rw [pderiv_J j hτ hbf_loc x, pderiv_J j hτ hf_loc x, ← 𝒰                               ]
    have hpm_sub_cs : HasCompactSupport (fun y : E n => pderiv j (moll τ) (x - y)) :=
      HasCompactSupport.of_support_subset_isCompact
        ((Homeomorph.subLeft x).isCompact_preimage.mpr hpm_cs.isCompact)
        fun y hy => subset_tsupport _ hy
    have hint1 : Integrable (fun y : E n => pderiv j (moll τ) (x - y) * (b y * f y)) volume :=
      integrable_continuous_hasCompactSupport_mul_locallyIntegrable
        (hpm_cont.comp (continuous_const.sub continuous_id)) hpm_sub_cs hbf_loc
    have hint2 : Integrable (fun y : E n => b x * (pderiv j (moll τ) (x - y) * f y)) volume :=
      (integrable_continuous_hasCompactSupport_mul_locallyIntegrable
        (hpm_cont.comp (continuous_const.sub continuous_id)) hpm_sub_cs hf_loc).const_mul (b x)
    rw [← 𝓓                          hint1 hint2]
    refine 𝒪                               (𝒞                           fun y => by ring)
  let K : E n → ℝ := fun z => L1 * (|pderiv j (moll τ) z| * ‖z‖)
  have hK_cont : Continuous K := continuous_const.mul (hpm_cont.abs.mul continuous_norm)
  have hK_cs : HasCompactSupport K := by
    refine HasCompactSupport.of_support_subset_isCompact hpm_cs.isCompact fun z hz => ?_
    simp only [K, 𝓀                   , ne_eq, mul_eq_zero, abs_eq_zero, not_or] at hz
    exact subset_tsupport _ hz.2.1
  have hy := young_L1_L2 hK_cont hK_cs hf.abs
  have hK_int_eq : ∫ z : E n, |K z| = L1 * K₀ := by
    have hnn : ∀ z : E n, |K z| = L1 * (|pderiv j (moll τ) z| * ‖z‖) := fun z =>
      abs_of_nonneg (mul_nonneg hL1_nn (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
    simp_rw [hnn]
    rw [𝒰                               , integral_abs_pderiv_moll_mul_norm j hτ]
  have hpt_bd : ∀ x : E n,
      |pderiv j (J τ (fun y => b y * f y)) x - b x * pderiv j (J τ f) x| ≤
        ∫ y : E n, K (x - y) * |f y| := by
    intro x
    rw [hcomm_eq x]
    have hK_sub_cs : HasCompactSupport (fun y : E n => K (x - y)) :=
      HasCompactSupport.of_support_subset_isCompact
        ((Homeomorph.subLeft x).isCompact_preimage.mpr hK_cs.isCompact)
        fun y hy => subset_tsupport _ hy
    have hint_r : Integrable (fun y : E n => K (x - y) * |f y|) volume :=
      integrable_continuous_hasCompactSupport_mul_locallyIntegrable
        (hK_cont.comp (continuous_const.sub continuous_id)) hK_sub_cs
        (hf.abs.locallyIntegrable (by norm_num))
    have h1 : |∫ y : E n, pderiv j (moll τ) (x - y) * (b y - b x) * f y| ≤
        ∫ y : E n, |pderiv j (moll τ) (x - y) * (b y - b x) * f y| := by
      simpa [𝒩               ] using 𝓍                                           
        (fun y : E n => pderiv j (moll τ) (x - y) * (b y - b x) * f y)
    refine h1.trans (𝒽                           ?_ hint_r fun y => ?_)
    · refine hint_r.mono' (((hpm_cont.comp (continuous_const.sub continuous_id)).mul
        (hb_cd.continuous.sub continuous_const)).aestronglyMeasurable.mul hf.aestronglyMeasurable).norm ?_
      refine 𝒞                           fun y => ?_
      rw [𝒩               , abs_abs, abs_mul, abs_mul]
      dsimp only [K]
      calc |pderiv j (moll τ) (x - y)| * |b y - b x| * |f y|
          ≤ |pderiv j (moll τ) (x - y)| * (L1 * ‖x - y‖) * |f y| := by gcongr; exact hlip x y
        _ = L1 * (|pderiv j (moll τ) (x - y)| * ‖x - y‖) * |f y| := by ring
    · rw [abs_mul, abs_mul]
      dsimp only [K]
      calc |pderiv j (moll τ) (x - y)| * |b y - b x| * |f y|
          ≤ |pderiv j (moll τ) (x - y)| * (L1 * ‖x - y‖) * |f y| := by gcongr; exact hlip x y
        _ = L1 * (|pderiv j (moll τ) (x - y)| * ‖x - y‖) * |f y| := by ring
  have hcomm_cont : Continuous (fun x : E n =>
      pderiv j (J τ (fun y => b y * f y)) x - b x * pderiv j (J τ f) x) :=
    (pderiv_contDiff_top j (J_contDiff_top hτ hbf_loc)).continuous.sub
      (hb_cd.continuous.mul (pderiv_contDiff_top j (J_contDiff_top hτ hf_loc)).continuous)
  have hcomm_lp : MemLp (fun x : E n =>
      pderiv j (J τ (fun y => b y * f y)) x - b x * pderiv j (J τ f) x) 2 volume := by
    refine hy.1.mono hcomm_cont.aestronglyMeasurable ?_
    refine 𝒞                           fun x => ?_
    rw [𝒩               , 𝒩               ,
      abs_of_nonneg (𝒢                             fun y =>
        mul_nonneg (mul_nonneg hL1_nn (mul_nonneg (abs_nonneg _) (norm_nonneg _))) (abs_nonneg _))]
    exact hpt_bd x
  refine ⟨hcomm_lp, ?_⟩
  have hsq_le : ∫ x : E n, (pderiv j (J τ (fun y => b y * f y)) x - b x * pderiv j (J τ f) x) ^ 2 ≤
      ∫ x : E n, (∫ y : E n, K (x - y) * |f y|) ^ 2 := by
    refine 𝒽                          
      (by simpa [𝒩               , sq_abs] using hcomm_lp.integrable_sq)
      (by simpa [𝒩               , sq_abs] using hy.1.integrable_sq) fun x => ?_
    rw [← sq_abs]
    have hbd := hpt_bd x
    have hnn := abs_nonneg (pderiv j (J τ (fun y => b y * f y)) x - b x * pderiv j (J τ f) x)
    exact sq_le_sq' (by linarith) hbd
  refine hsq_le.trans ?_
  have hy2 := hy.2
  rw [hK_int_eq] at hy2
  simpa [sq_abs] using hy2

lemma J_symm_integral {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {f φ : E n → ℝ}
    (hf : MemLp f 2 volume) (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    ∫ x : E n, J τ f x * φ x = ∫ y : E n, f y * J τ φ y := by
  have hprod_meas : AEStronglyMeasurable
      (fun p : E n × E n => moll τ (p.1 - p.2) * f p.2 * φ p.1) (volume.prod volume) :=
    (((moll_contDiff τ).continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_snd).mul hφ_cont.aestronglyMeasurable.comp_fst
  have hφ_lp : MemLp φ 2 volume := hφ_cont.memLp_of_hasCompactSupport hφ_cs
  have hprod_int : Integrable (fun p : E n × E n => moll τ (p.1 - p.2) * f p.2 * φ p.1)
      (volume.prod volume) := by
    refine (𝕭                                 hprod_meas).mpr ⟨?_, ?_⟩
    · refine 𝒞                           fun x => ?_
      exact (integrable_moll_mul hτ (hf.locallyIntegrable (by norm_num)) x).mul_const (φ x)
    · have hbd : ∀ x : E n, ∫ y : E n, ‖moll τ (x - y) * f y * φ x‖ =
          (∫ y : E n, moll τ (x - y) * |f y|) * |φ x| := by
        intro x
        have hpt : ∀ y : E n, ‖moll τ (x - y) * f y * φ x‖ =
            moll τ (x - y) * |f y| * |φ x| := fun y => by
          rw [𝒩               , abs_mul, abs_mul, abs_of_nonneg (moll_nonneg hτ _)]
        simp_rw [hpt, 𝓉                               ]
      simp_rw [hbd]
      have hy := (J_memLp_and_sq_le hτ hf.abs).1
      exact hy.integrable_mul hφ_lp.abs
  calc ∫ x : E n, J τ f x * φ x
      = ∫ x : E n, ∫ y : E n, moll τ (x - y) * f y * φ x := by
        refine 𝒪                               (𝒞                           fun x => ?_)
        simp only [J, 𝓉                               ]
    _ = ∫ p : E n × E n, moll τ (p.1 - p.2) * f p.2 * φ p.1 ∂(volume.prod volume) :=
        (𝔥                           _ hprod_int).symm
    _ = ∫ y : E n, ∫ x : E n, moll τ (x - y) * f y * φ x :=
        𝓺                                _ hprod_int
    _ = ∫ y : E n, f y * J τ φ y := by
        refine 𝒪                               (𝒞                           fun y => ?_)
        have heq : ∀ x : E n, moll τ (x - y) * f y * φ x =
            f y * (moll τ (y - x) * φ x) := by
          intro x
          have hsym : moll τ (x - y) = moll τ (y - x) := by
            rw [← neg_sub y x, moll_symm]
          rw [hsym]; ring
        simp_rw [heq]
        exact 𝒰                                (f y) _

lemma J_tendsto_L2_of_continuous_hasCompactSupport {n : ℕ} {g : E n → ℝ}
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) :
    Tendsto (fun k : ℕ => ∫ x : E n, (J (1 / ((k : ℝ) + 1)) g x - g x) ^ 2) atTop (nhds 0) := by
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k => by positivity
  have hδ_le1 : ∀ k, δ k ≤ 1 := fun k => by dsimp [δ]; rw [div_le_one (by positivity)]; linarith
  have hδ_tend : Tendsto δ atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨R, hR⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : E n)
  have hg_supp : ∀ y, y ∉ Metric.closedBall (0 : E n) R → g y = 0 := by
    intro y hy; by_contra hne; exact hy (hR (subset_tsupport g hne))
  obtain ⟨M, hM⟩ := hg_cs.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
  set M1 : ℝ := max M 0
  have hg_bd : ∀ y, |g y| ≤ M1 := by
    intro y
    by_cases hy : y ∈ tsupport g
    · have h1 : |g y| ≤ M := by simpa [𝒩               ] using hM y hy
      exact h1.trans (le_max_left M 0)
    · have h0 : g y = 0 := by by_contra hne; exact hy (subset_tsupport g hne)
      simp [h0, M1]
  let Kset : Set (E n) := Metric.closedBall (0 : E n) (R + 1)
  let bound : E n → ℝ := Kset.indicator (fun _ => (2 * M1) ^ 2)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := (isCompact_closedBall (0 : E n) (R + 1)).measure_lt_top.ne)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hzero_int : (0 : ℝ) = ∫ _ : E n, (0 : ℝ) := by simp
  rw [hzero_int]
  refine 𝓛                                                       bound ?_ hbound_int ?_ ?_
  · intro k
    have hloc : LocallyIntegrable g volume := hg_cont.locallyIntegrable
    exact (((J_contDiff_top (hδ_pos k) hloc).continuous.sub hg_cont).pow 2).aestronglyMeasurable
  · intro k
    refine 𝒞                           fun x => ?_
    rw [𝒩               , abs_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ Kset
    · simp only [bound, 𝒵                    hx]
      have hJ_bd : |J (δ k) g x| ≤ M1 := by
        have h1 : |∫ y : E n, moll (δ k) (x - y) * g y| ≤
            ∫ y : E n, |moll (δ k) (x - y) * g y| := by
          simpa [𝒩               ] using 𝓍                                           
            (fun y : E n => moll (δ k) (x - y) * g y)
        have hint_r : Integrable (fun y : E n => moll (δ k) (x - y) * M1) volume :=
          integrable_moll_mul (hδ_pos k) (locallyIntegrable_const M1) x
        have hint_l : Integrable (fun y : E n => |moll (δ k) (x - y) * g y|) volume :=
          (integrable_moll_mul (hδ_pos k) hg_cont.locallyIntegrable x).abs
        calc |J (δ k) g x|
            ≤ ∫ y : E n, |moll (δ k) (x - y) * g y| := h1
          _ ≤ ∫ y : E n, moll (δ k) (x - y) * M1 :=
              𝒽                           hint_l hint_r fun y => by
                rw [abs_mul, abs_of_nonneg (moll_nonneg (hδ_pos k) _)]
                exact mul_le_mul_of_nonneg_left (hg_bd y) (moll_nonneg (hδ_pos k) _)
          _ = M1 := by
              rw [𝓉                               ,
                𝓅                                       (moll (δ k)) volume x,
                moll_integral (hδ_pos k), one_mul]
      have hdiff_bd : |J (δ k) g x - g x| ≤ 2 * M1 := by
        calc |J (δ k) g x - g x| ≤ |J (δ k) g x| + |g x| := abs_sub _ _
          _ ≤ M1 + M1 := add_le_add hJ_bd (hg_bd x)
          _ = 2 * M1 := by ring
      rw [← sq_abs]
      have hM1_nn : 0 ≤ M1 := le_max_right M 0
      exact sq_le_sq' (by linarith [abs_nonneg (J (δ k) g x - g x)]) hdiff_bd
    · simp only [bound, 𝒷                       hx]
      have hJ0 : J (δ k) g x = 0 := by
        by_contra hne
        have hm := J_hasCompactSupport_of_subset_ball (hδ_pos k) hg_supp (subset_tsupport _ hne)
        apply hx
        exact Metric.closedBall_subset_closedBall (by linarith [hδ_le1 k]) hm
      have hg0 : g x = 0 := hg_supp x fun hmem => hx (Metric.closedBall_subset_closedBall (by linarith) hmem)
      rw [hJ0, hg0]
      norm_num
  · refine 𝒞                           fun x => ?_
    have hpt_tend : Tendsto (fun k : ℕ => J (δ k) g x - g x) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := x)) (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hδ_tend) r hr_pos
      refine ⟨N, fun k hk => ?_⟩
      have hδr : δ k < r := by
        have h1 := hN k hk
        simpa [𝓸           , abs_of_pos (hδ_pos k)] using h1
      rw [𝓸           , sub_zero]
      have hrew : J (δ k) g x - g x = ∫ y : E n, moll (δ k) (x - y) * (g y - g x) := by
        have hconst : g x = ∫ y : E n, moll (δ k) (x - y) * g x := by
          rw [𝓉                               ,
            𝓅                                       (moll (δ k)) volume x,
            moll_integral (hδ_pos k), one_mul]
        have hint1 := integrable_moll_mul (hδ_pos k) hg_cont.locallyIntegrable x
        have hint2 := integrable_moll_mul (hδ_pos k) (locallyIntegrable_const (g x)) x
        conv_lhs => rw [hconst]
        unfold J
        rw [← 𝓓                          hint1 hint2]
        refine 𝒪                               (𝒞                           fun y => by ring)
      rw [hrew]
      have h1 : |∫ y : E n, moll (δ k) (x - y) * (g y - g x)| ≤
          ∫ y : E n, |moll (δ k) (x - y) * (g y - g x)| := by
        simpa [𝒩               ] using 𝓍                                           
          (fun y : E n => moll (δ k) (x - y) * (g y - g x))
      have hint_r := integrable_moll_mul (hδ_pos k) (locallyIntegrable_const (ε / 2)) x
      have hbound_ε : ∀ y : E n, |moll (δ k) (x - y) * (g y - g x)| ≤ moll (δ k) (x - y) * (ε / 2) := by
        intro y
        by_cases hm : moll (δ k) (x - y) = 0
        · simp [hm]
        · have hmem := moll_tsupport_subset (hδ_pos k) (subset_tsupport _ hm)
          have hdist : dist y x < r := by
            simp only [Metric.mem_closedBall, dist_zero_right] at hmem
            rw [dist_comm, dist_eq_norm]
            exact hmem.trans_lt hδr
          have hgx : |g y - g x| < ε / 2 := by simpa [𝓸           ] using hr hdist
          rw [abs_mul, abs_of_nonneg (moll_nonneg (hδ_pos k) _)]
          exact mul_le_mul_of_nonneg_left hgx.le (moll_nonneg (hδ_pos k) _)
      have hint_l : Integrable (fun y : E n => |moll (δ k) (x - y) * (g y - g x)|) volume :=
        (integrable_moll_mul (hδ_pos k) (hg_cont.sub continuous_const).locallyIntegrable x).abs
      calc |∫ y : E n, moll (δ k) (x - y) * (g y - g x)|
          ≤ ∫ y : E n, |moll (δ k) (x - y) * (g y - g x)| := h1
        _ ≤ ∫ y : E n, moll (δ k) (x - y) * (ε / 2) :=
            𝒽                           hint_l hint_r hbound_ε
        _ = ε / 2 := by
            rw [𝓉                               ,
              𝓅                                       (moll (δ k)) volume x,
              moll_integral (hδ_pos k), one_mul]
        _ < ε := half_lt_self hε
    have hsq0 : Tendsto (fun k : ℕ => (J (δ k) g x - g x) ^ 2) atTop (nhds ((0 : ℝ) ^ 2)) :=
      hpt_tend.pow 2
    rw [zero_pow two_ne_zero] at hsq0
    exact hsq0

lemma J_tendsto_L2 {n : ℕ} {f : E n → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun k : ℕ => ∫ x : E n, (J (1 / ((k : ℝ) + 1)) f x - f x) ^ 2) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε9 : (0 : ℝ) < 𝒜         (ε / 9) := 𝔎.mpr             (by positivity)
  obtain ⟨g, hg_cs, hg_dist, hg_cont, hg_lp⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num)
      (ε := 𝒥              (𝒜         (ε / 9))) (by positivity)
  have hfg_sq : ∫ x : E n, (f x - g x) ^ 2 ≤ ε / 9 := by
    have hsub : MemLp (f - g) 2 volume := hf.sub hg_lp
    have h1 : (∫⁻ x : E n, 𝒥              ((f x - g x) ^ 2)) ^ ((1 : ℝ) / 2) =
        eLpNorm (f - g) 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      simp only [𝔚                   , one_div]
      congr 1
      refine 𝒹                             fun x => ?_
      rw [Pi.sub_apply, 𝓭                       ,
        𝒻                             (abs_nonneg _) (by norm_num),
        𝔃            , sq_abs]
    have h2 : 𝒥              (∫ x : E n, (f x - g x) ^ 2) =
        ∫⁻ x : E n, 𝒥              ((f x - g x) ^ 2) :=
      𝒶                                                
        (by simpa [𝒩               , sq_abs] using hsub.integrable_sq)
        (𝒞                           fun _ => sq_nonneg _)
    have h3 : 𝒥              (∫ x : E n, (f x - g x) ^ 2) ^ ((1 : ℝ) / 2) ≤
        𝒥              (𝒜         (ε / 9)) := by
      rw [h2, h1]; exact hg_dist
    have h4 : (𝒥              (∫ x : E n, (f x - g x) ^ 2) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) ≤
        (𝒥              (𝒜         (ε / 9))) ^ (2 : ℝ) :=
      𝔛                    h3 (by norm_num)
    rw [← 𝓏               , show ((1 : ℝ) / 2) * 2 = 1 by norm_num, 𝓯               ,
      𝒻                             (𝒳                _) (by norm_num),
      𝔃            , 𝓐            (by positivity)] at h4
    exact (𝓢                            (by positivity)).mp h4
  have hg_tend := J_tendsto_L2_of_continuous_hasCompactSupport hg_cont hg_cs
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hg_tend) (ε / 9) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  let τ : ℝ := 1 / ((k : ℝ) + 1)
  have hτ : 0 < τ := by positivity
  have hJfg : ∀ x : E n, J τ f x - J τ g x = J τ (fun y => f y - g y) x := by
    intro x
    have hint_f := integrable_moll_mul hτ (hf.locallyIntegrable (by norm_num)) x
    have hint_g := integrable_moll_mul hτ (hg_lp.locallyIntegrable (by norm_num)) x
    unfold J
    rw [← 𝓓                          hint_f hint_g]
    refine 𝒪                               (𝒞                           fun y => by ring)
  have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h1 := J_memLp_and_sq_le hτ (hf.sub hg_lp)
  have h2 := J_memLp_and_sq_le hτ hg_lp
  have h3 := J_memLp_and_sq_le hτ hf
  have hint_l : Integrable (fun x : E n => (J τ f x - f x) ^ 2) volume := by
    simpa [𝒩               , sq_abs] using (h3.1.sub hf).integrable_sq
  have hint_a : Integrable (fun x : E n => (J τ (fun y => f y - g y) x) ^ 2) volume := by
    have h1' : Integrable (fun x : E n => (J τ (f - g) x) ^ 2) volume := by
      simpa [𝒩               , sq_abs] using h1.1.integrable_sq
    exact h1'
  have hint_b : Integrable (fun x : E n => (J τ g x - g x) ^ 2) volume := by
    simpa [𝒩               , sq_abs] using (h2.1.sub hg_lp).integrable_sq
  have hint_c : Integrable (fun x : E n => (f x - g x) ^ 2) volume := by
    simpa [𝒩               , sq_abs] using (hf.sub hg_lp).integrable_sq
  have hint_ab : Integrable (fun x : E n => (J τ (fun y => f y - g y) x) ^ 2 +
      (J τ g x - g x) ^ 2) volume := hint_a.add hint_b
  have hint_abc : Integrable (fun x : E n => ((J τ (fun y => f y - g y) x) ^ 2 +
      (J τ g x - g x) ^ 2) + (f x - g x) ^ 2) volume := hint_ab.add hint_c
  have hle : ∫ x : E n, (J τ f x - f x) ^ 2 ≤
      3 * ((∫ x : E n, (J τ (fun y => f y - g y) x) ^ 2) +
        (∫ x : E n, (J τ g x - g x) ^ 2) + ∫ x : E n, (f x - g x) ^ 2) := by
    rw [← 𝓃                          hint_a hint_b,
      ← 𝓃                          hint_ab hint_c,
      ← 𝒰                               ]
    refine 𝒽                           hint_l (hint_abc.const_mul 3) fun x => ?_
    have heq : J τ f x - f x =
        J τ (fun y => f y - g y) x + (J τ g x - g x) + -(f x - g x) := by
      rw [← hJfg x]; ring
    rw [heq]
    have hq := hsq3 (J τ (fun y => f y - g y) x) (J τ g x - g x) (-(f x - g x))
    have hns : (-(f x - g x)) ^ 2 = (f x - g x) ^ 2 := neg_sq _
    linarith
  have hJg_lt : ∫ x : E n, (J τ g x - g x) ^ 2 < ε / 9 := by
    have h := hN k hk
    rw [𝓸           , sub_zero, abs_of_nonneg (𝒢                             fun _ => sq_nonneg _)] at h
    exact h
  rw [𝓸           , sub_zero, abs_of_nonneg (𝒢                             fun _ => sq_nonneg _)]
  have hJfg_le : ∫ x : E n, (J τ (fun y => f y - g y) x) ^ 2 ≤ ∫ y : E n, (f y - g y) ^ 2 := h1.2
  linarith

lemma weak_pderiv_functional_bound {n : ℕ} (j : Fin n) {f : E n → ℝ}
    (hf : MemLp f 2 volume) {M τ₀ : ℝ} (hM : 0 ≤ M) (hτ₀ : 0 < τ₀)
    (hbd : ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      MemLp (pderiv j (J τ f)) 2 volume ∧ ∫ x : E n, (pderiv j (J τ f) x) ^ 2 ≤ M ^ 2)
    (φ : E n → ℝ) (hcd : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    |-(∫ x : E n, f x * pderiv j φ x)| ≤
      M * ‖(hcd.continuous.memLp_of_hasCompactSupport hcs (p := 2) (μ := volume)).toLp φ‖ := by
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by decide
  have hmem : ∀ g : E n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → MemLp g 2 volume :=
    fun g hg_cd hg_cs => hg_cd.continuous.memLp_of_hasCompactSupport hg_cs
  let ψ : E n → ℝ := pderiv j φ
  have hψ_cd : ContDiff ℝ ∞ ψ := pderiv_contDiff_top j hcd
  have hψ_cs : HasCompactSupport ψ := pderiv_hasCompactSupport j hcs
  have hψ_lp : MemLp ψ 2 volume := hmem ψ hψ_cd hψ_cs
  have hφ_lp : MemLp φ 2 volume := hmem φ hcd hcs
  have hτ_le : ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      |-(∫ y : E n, f y * J τ ψ y)| ≤ M * ‖hφ_lp.toLp φ‖ := by
    intro τ hτ hτlt
    have hJ_cd := J_contDiff_top hτ (hf.locallyIntegrable (by norm_num))
    have hbdτ := hbd τ hτ hτlt
    have hibp : ∫ x : E n, pderiv j (J τ f) x * φ x = -(∫ x : E n, J τ f x * ψ x) := by
      have h := integral_mul_pderiv j (hJ_cd.of_le h1le) (hcd.of_le h1le) hcs.mul_left
      linarith
    have hsym : ∫ x : E n, J τ f x * ψ x = ∫ y : E n, f y * J τ ψ y :=
      J_symm_integral hτ hf hψ_cd.continuous hψ_cs
    rw [← hsym, ← hibp]
    have hinner : inner ℝ (hbdτ.1.toLp (pderiv j (J τ f))) (hφ_lp.toLp φ) =
        ∫ x : E n, pderiv j (J τ f) x * φ x := by
      rw [L2.inner_def]
      refine 𝒪                               ?_
      filter_upwards [hbdτ.1.coeFn_toLp, hφ_lp.coeFn_toLp] with x hx1 hx2
      simp [hx1, hx2, mul_comm]
    have hnorm_p : ‖hbdτ.1.toLp (pderiv j (J τ f))‖ ≤ M := by
      have hsq : ‖hbdτ.1.toLp (pderiv j (J τ f))‖ ^ 2 =
          ∫ x : E n, (pderiv j (J τ f) x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine 𝒪                               ?_
        filter_upwards [hbdτ.1.coeFn_toLp] with x hx
        simp [hx, sq]
      have hle2 : ‖hbdτ.1.toLp (pderiv j (J τ f))‖ ^ 2 ≤ M ^ 2 := by rw [hsq]; exact hbdτ.2
      nlinarith [norm_nonneg (hbdτ.1.toLp (pderiv j (J τ f)))]
    calc |∫ x : E n, pderiv j (J τ f) x * φ x|
        = |inner ℝ (hbdτ.1.toLp (pderiv j (J τ f))) (hφ_lp.toLp φ)| := by rw [hinner]
      _ ≤ ‖hbdτ.1.toLp (pderiv j (J τ f))‖ * ‖hφ_lp.toLp φ‖ := abs_real_inner_le_norm _ _
      _ ≤ M * ‖hφ_lp.toLp φ‖ := mul_le_mul_of_nonneg_right hnorm_p (norm_nonneg _)
  have htend_sq := J_tendsto_L2 hψ_lp
  have htend_int : Tendsto (fun k : ℕ => -(∫ y : E n, f y * J (1 / ((k : ℝ) + 1)) ψ y))
      atTop (nhds (-(∫ y : E n, f y * ψ y))) := by
    refine Tendsto.neg ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    set F := 𝒜         (∫ y : E n, (f y) ^ 2) + 1
    have hF_pos : 0 < F := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_sq) ((ε / F) ^ 2) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    let τ : ℝ := 1 / ((k : ℝ) + 1)
    have hτ : 0 < τ := by positivity
    have hJψ_lp := (J_memLp_and_sq_le hτ hψ_lp).1
    have hdiff_lp : MemLp (fun y => J τ ψ y - ψ y) 2 volume := hJψ_lp.sub hψ_lp
    have hsub_eq : (∫ y : E n, f y * J τ ψ y) - (∫ y : E n, f y * ψ y) =
        ∫ y : E n, f y * (J τ ψ y - ψ y) := by
      have hm1 : Integrable (fun y : E n => f y * J τ ψ y) volume := hf.integrable_mul hJψ_lp
      have hm2 : Integrable (fun y : E n => f y * ψ y) volume := hf.integrable_mul hψ_lp
      rw [← 𝓓                          hm1 hm2]
      refine 𝒪                               (𝒞                           fun y => by ring)
    rw [𝓸           , hsub_eq]
    have hcs : |∫ y : E n, f y * (J τ ψ y - ψ y)| ≤
        ‖hf.toLp f‖ * ‖hdiff_lp.toLp (fun y => J τ ψ y - ψ y)‖ := by
      have hinner : inner ℝ (hf.toLp f) (hdiff_lp.toLp (fun y => J τ ψ y - ψ y)) =
          ∫ y : E n, f y * (J τ ψ y - ψ y) := by
        rw [L2.inner_def]
        refine 𝒪                               ?_
        filter_upwards [hf.coeFn_toLp, hdiff_lp.coeFn_toLp] with y hy1 hy2
        simp [hy1, hy2, mul_comm]
      rw [← hinner]
      exact abs_real_inner_le_norm _ _
    have hf_norm : ‖hf.toLp f‖ = 𝒜         (∫ y : E n, (f y) ^ 2) := by
      have hsq : ‖hf.toLp f‖ ^ 2 = ∫ y : E n, (f y) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine 𝒪                               ?_
        filter_upwards [hf.coeFn_toLp] with y hy
        simp [hy, sq]
      rw [← hsq, 𝓲            (norm_nonneg _)]
    have hd_lt : ‖hdiff_lp.toLp (fun y => J τ ψ y - ψ y)‖ < ε / F := by
      have hsq : ‖hdiff_lp.toLp (fun y => J τ ψ y - ψ y)‖ ^ 2 =
          ∫ y : E n, (J τ ψ y - ψ y) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine 𝒪                               ?_
        filter_upwards [hdiff_lp.coeFn_toLp] with y hy
        simp [hy, sq]
      have hNk := hN k hk
      rw [𝓸           , sub_zero, abs_of_nonneg (𝒢                             fun _ => sq_nonneg _)] at hNk
      rw [← hsq] at hNk
      have hlt2 : ‖hdiff_lp.toLp (fun y => J τ ψ y - ψ y)‖ ^ 2 < (ε / F) ^ 2 := hNk
      nlinarith [norm_nonneg (hdiff_lp.toLp (fun y => J τ ψ y - ψ y)), div_pos hε hF_pos]
    calc |∫ y : E n, f y * (J τ ψ y - ψ y)|
        ≤ ‖hf.toLp f‖ * ‖hdiff_lp.toLp (fun y => J τ ψ y - ψ y)‖ := hcs
      _ ≤ F * ‖hdiff_lp.toLp (fun y => J τ ψ y - ψ y)‖ := by
          rw [hf_norm]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < F * (ε / F) := mul_lt_mul_of_pos_left hd_lt hF_pos
      _ = ε := mul_div_cancel₀ ε hF_pos.ne'
  have hev : ∀ᶠ k : ℕ in atTop,
      |-(∫ y : E n, f y * J (1 / ((k : ℝ) + 1)) ψ y)| ≤ M * ‖hφ_lp.toLp φ‖ := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) τ₀ hτ₀
    filter_upwards [eventually_ge_atTop N] with k hk
    have hτlt : 1 / ((k : ℝ) + 1) < τ₀ := by
      have h := hN k hk
      rw [𝓸           , sub_zero, one_div, abs_inv, abs_of_pos (𝔡                    k)] at h
      rwa [one_div]
    exact hτ_le (1 / ((k : ℝ) + 1)) (one_div_pos.mpr (𝔡                    k)) hτlt
  exact le_of_tendsto (htend_int.abs) hev

noncomputable def smoothCompactSubspace (n : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume : Measure (E n))) where
  carrier := {v | ∃ (φ : E n → ℝ) (hcd : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ),
    v = (hcd.continuous.memLp_of_hasCompactSupport hcs (p := 2) (μ := volume)).toLp φ}
  add_mem' := by
    rintro _ _ ⟨φ₁, hcd₁, hcs₁, rfl⟩ ⟨φ₂, hcd₂, hcs₂, rfl⟩
    refine ⟨fun x => φ₁ x + φ₂ x, hcd₁.add hcd₂, hcs₁.add hcs₂, ?_⟩
    exact ((hcd₁.continuous.memLp_of_hasCompactSupport hcs₁).toLp_add
      (hcd₂.continuous.memLp_of_hasCompactSupport hcs₂)).symm
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_⟩
    refine Lp.ext ?_
    exact (Lp.coeFn_zero ℝ 2 (volume : Measure (E n))).trans
      (continuous_const.memLp_of_hasCompactSupport HasCompactSupport.zero).coeFn_toLp.symm
  smul_mem' := by
    rintro c _ ⟨φ, hcd, hcs, rfl⟩
    refine ⟨fun x => c * φ x, contDiff_const.mul hcd, hcs.mul_left, ?_⟩
    exact ((hcd.continuous.memLp_of_hasCompactSupport hcs).toLp_const_smul c).symm

lemma exists_weak_pderiv_of_moll_L2_bound {n : ℕ} (j : Fin n) {f : E n → ℝ}
    (hf : MemLp f 2 volume) {M τ₀ : ℝ} (hM : 0 ≤ M) (hτ₀ : 0 < τ₀)
    (hbd : ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      MemLp (pderiv j (J τ f)) 2 volume ∧ ∫ x : E n, (pderiv j (J τ f) x) ^ 2 ≤ M ^ 2) :
    ∃ h : E n → ℝ, MemLp h 2 volume ∧
      ∫ x : E n, (h x) ^ 2 ≤ M ^ 2 ∧
      ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x : E n, h x * φ x = -(∫ x : E n, f x * pderiv j φ x) := by
  have hmem : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → MemLp φ 2 volume :=
    fun φ hcd hcs => hcd.continuous.memLp_of_hasCompactSupport hcs
  have huniq : ∀ φ₁ φ₂ : E n → ℝ, Continuous φ₁ → Continuous φ₂ →
      φ₁ =ᵐ[volume] φ₂ → φ₁ = φ₂ := fun φ₁ φ₂ h1 h2 hae =>
    h1.ae_eq_iff_eq volume h2 |>.mp hae
  have hL_bound : ∀ φ : E n → ℝ, ∀ (hcd : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ),
      |-(∫ x : E n, f x * pderiv j φ x)| ≤ M * ‖(hmem φ hcd hcs).toLp φ‖ :=
    fun φ hcd hcs => weak_pderiv_functional_bound j hf hM hτ₀ hbd φ hcd hcs
  have hex_clm : ∃ L_clm : smoothCompactSubspace n →L[ℝ] ℝ,
      ‖L_clm‖ ≤ M ∧ ∀ (φ : E n → ℝ) (hcd : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ),
        L_clm ⟨(hmem φ hcd hcs).toLp φ, ⟨φ, hcd, hcs, rfl⟩⟩ = -(∫ x : E n, f x * pderiv j φ x) := by
    let L_fun : smoothCompactSubspace n → ℝ := fun v =>
      -(∫ x : E n, f x * pderiv j (Classical.choose v.2) x)
    have hL_eq : ∀ (v : smoothCompactSubspace n) (φ : E n → ℝ) (hcd : ContDiff ℝ ∞ φ)
        (hcs : HasCompactSupport φ),
        (v : Lp ℝ 2 volume) = (hmem φ hcd hcs).toLp φ →
        L_fun v = -(∫ x : E n, f x * pderiv j φ x) := by
      intro v φ hcd hcs hv
      obtain ⟨hcd0, hcs0, hv0⟩ := Classical.choose_spec v.2
      have hae : (Classical.choose v.2) =ᵐ[volume] φ := by
        have h1 : ((hmem _ hcd0 hcs0).toLp (Classical.choose v.2) : E n → ℝ) =ᵐ[volume]
            Classical.choose v.2 := (hmem _ hcd0 hcs0).coeFn_toLp
        have h2 : ((hmem φ hcd hcs).toLp φ : E n → ℝ) =ᵐ[volume] φ := (hmem φ hcd hcs).coeFn_toLp
        have heq_lp : (hmem _ hcd0 hcs0).toLp (Classical.choose v.2) = (hmem φ hcd hcs).toLp φ :=
          hv0.symm.trans hv
        rw [heq_lp] at h1
        exact h1.symm.trans h2
      have heq : Classical.choose v.2 = φ := huniq _ _ hcd0.continuous hcd.continuous hae
      simp only [L_fun, heq]
    let L_lin : smoothCompactSubspace n →ₗ[ℝ] ℝ :=
      { toFun := L_fun
        map_add' := by
          rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
          obtain ⟨φ₁, hcd₁, hcs₁, rfl⟩ := hv₁
          obtain ⟨φ₂, hcd₂, hcs₂, rfl⟩ := hv₂
          have h1 := hL_eq ⟨_, ⟨φ₁, hcd₁, hcs₁, rfl⟩⟩ φ₁ hcd₁ hcs₁ rfl
          have h2 := hL_eq ⟨_, ⟨φ₂, hcd₂, hcs₂, rfl⟩⟩ φ₂ hcd₂ hcs₂ rfl
          have h12 := hL_eq ⟨_, (smoothCompactSubspace n).add_mem
            ⟨φ₁, hcd₁, hcs₁, rfl⟩ ⟨φ₂, hcd₂, hcs₂, rfl⟩⟩
            (fun x => φ₁ x + φ₂ x) (hcd₁.add hcd₂) (hcs₁.add hcs₂)
            ((hmem φ₁ hcd₁ hcs₁).toLp_add (hmem φ₂ hcd₂ hcs₂)).symm
          change L_fun ⟨_, (smoothCompactSubspace n).add_mem
            ⟨φ₁, hcd₁, hcs₁, rfl⟩ ⟨φ₂, hcd₂, hcs₂, rfl⟩⟩ = _
          rw [h12, h1, h2]
          have hpt : ∀ x, f x * pderiv j (fun y => φ₁ y + φ₂ y) x =
              f x * pderiv j φ₁ x + f x * pderiv j φ₂ x := fun x => by
            rw [pderiv_add j (hcd₁.differentiable (by simp) x) (hcd₂.differentiable (by simp) x)]
            ring
          simp_rw [hpt]
          have hm1 : Integrable (fun x : E n => f x * pderiv j φ₁ x) volume :=
            hf.integrable_mul (hmem _ (pderiv_contDiff_top j hcd₁) (pderiv_hasCompactSupport j hcs₁))
          have hm2 : Integrable (fun x : E n => f x * pderiv j φ₂ x) volume :=
            hf.integrable_mul (hmem _ (pderiv_contDiff_top j hcd₂) (pderiv_hasCompactSupport j hcs₂))
          rw [𝓃                          hm1 hm2]
          ring
        map_smul' := by
          rintro c ⟨v, hv⟩
          obtain ⟨φ, hcd, hcs, rfl⟩ := hv
          have h1 := hL_eq ⟨_, ⟨φ, hcd, hcs, rfl⟩⟩ φ hcd hcs rfl
          have hc := hL_eq ⟨_, (smoothCompactSubspace n).smul_mem c ⟨φ, hcd, hcs, rfl⟩⟩
            (fun x => c * φ x) (contDiff_const.mul hcd) hcs.mul_left
            ((hmem φ hcd hcs).toLp_const_smul c).symm
          change L_fun ⟨_, (smoothCompactSubspace n).smul_mem c ⟨φ, hcd, hcs, rfl⟩⟩ = _
          rw [hc, h1]
          have hpt : ∀ x, f x * pderiv j (fun y => c * φ y) x = c * (f x * pderiv j φ x) := fun x => by
            rw [pderiv_const_mul j c (hcd.differentiable (by simp) x)]; ring
          simp_rw [hpt, 𝒰                               , RingHom.id_apply, smul_eq_mul]
          ring }
    have hL_bd : ∀ v : smoothCompactSubspace n, ‖L_lin v‖ ≤ M * ‖v‖ := by
      intro v
      obtain ⟨φ, hcd, hcs, hv⟩ := v.2
      rw [𝒩               , ← Submodule.norm_coe]
      have h1 : L_lin v = L_fun v := rfl
      rw [h1, hL_eq v φ hcd hcs hv, hv]
      exact hL_bound φ hcd hcs
    let L_clm : smoothCompactSubspace n →L[ℝ] ℝ := L_lin.mkContinuous M hL_bd
    refine ⟨L_clm, LinearMap.mkContinuous_norm_le L_lin hM hL_bd, fun φ hcd hcs => ?_⟩
    exact hL_eq ⟨(hmem φ hcd hcs).toLp φ, ⟨φ, hcd, hcs, rfl⟩⟩ φ hcd hcs rfl
  obtain ⟨L_clm, hL_norm, hL_apply⟩ := hex_clm
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := exists_extension_norm_eq (smoothCompactSubspace n) L_clm
  let h_Lp : Lp ℝ 2 (volume : Measure (E n)) :=
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure (E n)))).symm Λ
  refine ⟨(h_Lp : E n → ℝ), Lp.memLp h_Lp, ?_, ?_⟩
  · have hsq : ∫ x : E n, ((h_Lp : E n → ℝ) x) ^ 2 = ‖h_Lp‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine 𝒪                               (𝒞                           fun x => by simp [sq])
    have hnorm_h : ‖h_Lp‖ ≤ M := by
      have : ‖h_Lp‖ = ‖Λ‖ := LinearIsometryEquiv.norm_map _ Λ
      linarith
    rw [hsq]
    exact sq_le_sq' (by linarith [norm_nonneg h_Lp]) hnorm_h
  · intro φ hcd hcs
    let v : smoothCompactSubspace n := ⟨(hmem φ hcd hcs).toLp φ, ⟨φ, hcd, hcs, rfl⟩⟩
    have h1 : inner ℝ h_Lp (v : Lp ℝ 2 volume) = Λ (v : Lp ℝ 2 volume) := by
      simp [h_Lp, InnerProductSpace.toDual_symm_apply]
    have h2 : Λ (v : Lp ℝ 2 volume) = -(∫ x : E n, f x * pderiv j φ x) := by
      rw [hΛ_ext v]
      exact hL_apply φ hcd hcs
    have h3 : inner ℝ h_Lp (v : Lp ℝ 2 volume) = ∫ x : E n, (h_Lp : E n → ℝ) x * φ x := by
      rw [L2.inner_def]
      refine 𝒪                               ?_
      filter_upwards [(hmem φ hcd hcs).coeFn_toLp] with x hx
      simp [v, hx, mul_comm]
    linarith

/-! ### Section 4: Local elliptic H² regularity and sharp local L^q estimate on a ball -/

/-- L² norm triangle inequality for sums of functions. -/
lemma sqrt_integral_add_sq_le {n : ℕ} {f g : E n → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    𝒜         (∫ x : E n, (f x + g x) ^ 2) ≤
      𝒜         (∫ x : E n, (f x) ^ 2) + 𝒜         (∫ x : E n, (g x) ^ 2) := by
  have hnorm : ∀ (h : E n → ℝ) (hh : MemLp h 2 volume),
      𝒜         (∫ x : E n, (h x) ^ 2) = ‖hh.toLp h‖ := by
    intro h hh
    have hsq : ‖hh.toLp h‖ ^ 2 = ∫ x : E n, (h x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine 𝒪                               ?_
      filter_upwards [hh.coeFn_toLp] with x hx
      simp [hx, sq]
    rw [← hsq, 𝓲            (norm_nonneg _)]
  have hadd_lp : MemLp (fun x => f x + g x) 2 volume := hf.add hg
  rw [hnorm (fun x => f x + g x) hadd_lp, hnorm f hf, hnorm g hg]
  have htoLp : hadd_lp.toLp (fun x => f x + g x) = hf.toLp f + hg.toLp g := by
    refine Lp.ext ?_
    filter_upwards [hadd_lp.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
      hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3 h4
    simp only [Pi.add_apply] at h2 ⊢
    rw [h1, h2, h3, h4]
  rw [htoLp]
  exact norm_add_le _ _

lemma sqrt_integral_sum_sq_le {n : ℕ} {ι : Type*} (s : Finset ι) {f : ι → E n → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    𝒜         (∫ x : E n, (∑ i ∈ s, f i x) ^ 2) ≤
      ∑ i ∈ s, 𝒜         (∫ x : E n, (f i x) ^ 2) := by
  classical
  induction s using 𝔅                   with
  | empty => simp
  | @insert a t hat ih =>
    have hfa : MemLp (f a) 2 volume := hf a (𝔔                      a t)
    have hft : MemLp (fun x => ∑ i ∈ t, f i x) 2 volume := by
      simpa using memLp_finset_sum t fun i hi => hf i (𝓫                        hi)
    have hrew : (fun x : E n => (∑ i ∈ insert a t, f i x) ^ 2) =
        fun x => (f a x + ∑ i ∈ t, f i x) ^ 2 := by
      ext x; rw [𝕊                 hat]
    rw [hrew, 𝕊                 hat]
    exact (sqrt_integral_add_sq_le hfa hft).trans
      (add_le_add le_rfl (ih fun i hi => hf i (𝓫                        hi)))

lemma memLp_mul_smooth {n : ℕ} {ψ f : E n → ℝ}
    (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ) (hf : MemLp f 2 volume) :
    MemLp (fun x => ψ x * f x) 2 volume := by
  obtain ⟨M, hM⟩ := hψ_cs.isCompact.exists_bound_of_continuousOn hψ_cont.continuousOn
  set M1 := max M 0
  have hM1 : 0 ≤ M1 := le_max_right M 0
  have hbd : ∀ x : E n, |ψ x| ≤ M1 := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have h1 : |ψ x| ≤ M := by simpa [𝒩               ] using hM x hx
      exact h1.trans (le_max_left M 0)
    · have h0 : ψ x = 0 := by by_contra hne; exact hx (subset_tsupport ψ hne)
      simp [h0, hM1]
  refine (hf.const_mul M1).mono (hψ_cont.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  refine 𝒞                           fun x => ?_
  rw [norm_mul, norm_mul, 𝒩                M1, abs_of_nonneg hM1, 𝒩                (ψ x)]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)

lemma exists_bound_mul_smooth {n : ℕ} {ψ : E n → ℝ}
    (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E n → ℝ}, MemLp f 2 volume →
      ∫ x : E n, (ψ x * f x) ^ 2 ≤ C * ∫ x : E n, (f x) ^ 2 := by
  obtain ⟨M, hM⟩ := hψ_cs.isCompact.exists_bound_of_continuousOn hψ_cont.continuousOn
  set M1 := max M 0
  have hM1 : 0 ≤ M1 := le_max_right M 0
  have hbd : ∀ x : E n, |ψ x| ≤ M1 := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have h1 : |ψ x| ≤ M := by simpa [𝒩               ] using hM x hx
      exact h1.trans (le_max_left M 0)
    · have h0 : ψ x = 0 := by by_contra hne; exact hx (subset_tsupport ψ hne)
      simp [h0, hM1]
  refine ⟨M1 ^ 2, sq_nonneg _, fun {f} hf => ?_⟩
  have hlp := memLp_mul_smooth hψ_cont hψ_cs hf
  have hint_l : Integrable (fun x : E n => (ψ x * f x) ^ 2) volume := by
    simpa [𝒩               , sq_abs] using hlp.integrable_sq
  have hint_r : Integrable (fun x : E n => M1 ^ 2 * (f x) ^ 2) volume :=
    (by simpa [𝒩               , sq_abs] using hf.integrable_sq :
      Integrable (fun x : E n => (f x) ^ 2) volume).const_mul (M1 ^ 2)
  rw [← 𝒰                               ]
  refine 𝒽                           hint_l hint_r fun x => ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact sq_le_sq' (by linarith [abs_nonneg (ψ x)]) (hbd x)

lemma weak_mul_smooth {n : ℕ} {B : Set (E n)} (i : Fin n) {f g ψ : E n → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hweak : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∫ y : E n, g y * φ y = -(∫ y : E n, f y * pderiv i φ y))
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ B) :
    ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y : E n, (ψ y * g y + pderiv i ψ y * f y) * φ y =
        -(∫ y : E n, (ψ y * f y) * pderiv i φ y) := by
  intro φ hφ_cd hφ_cs
  have hprod_cd : ContDiff ℝ ∞ (fun y => ψ y * φ y) := hψ_cd.mul hφ_cd
  have hprod_cs : HasCompactSupport (fun y => ψ y * φ y) := hψ_cs.mul_right
  have hprod_sub : tsupport (fun y => ψ y * φ y) ⊆ B :=
    (tsupport_mul_subset_left (f := ψ) (g := φ)).trans hψ_sub
  have hw := hweak (fun y => ψ y * φ y) hprod_cd hprod_cs hprod_sub
  have hpt_r : ∀ y : E n, f y * pderiv i (fun z => ψ z * φ z) y =
      (pderiv i ψ y * f y) * φ y + (ψ y * f y) * pderiv i φ y := fun y => by
    rw [pderiv_mul i (hψ_cd.differentiable (by simp) y) (hφ_cd.differentiable (by simp) y)]
    ring
  simp_rw [hpt_r] at hw
  have hφ_lp : MemLp φ 2 volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs
  have hpφ_lp : MemLp (pderiv i φ) 2 volume :=
    (pderiv_contDiff_top i hφ_cd).continuous.memLp_of_hasCompactSupport
      (pderiv_hasCompactSupport i hφ_cs)
  have h1_lp := memLp_mul_smooth
    (pderiv_contDiff_top i hψ_cd).continuous (pderiv_hasCompactSupport i hψ_cs) hf
  have h2_lp := memLp_mul_smooth hψ_cd.continuous hψ_cs hf
  have h3_lp := memLp_mul_smooth hψ_cd.continuous hψ_cs hg
  have hint1 : Integrable (fun y : E n => (pderiv i ψ y * f y) * φ y) volume :=
    h1_lp.integrable_mul hφ_lp
  have hint2 : Integrable (fun y : E n => (ψ y * f y) * pderiv i φ y) volume :=
    h2_lp.integrable_mul hpφ_lp
  have hint3 : Integrable (fun y : E n => (ψ y * g y) * φ y) volume :=
    h3_lp.integrable_mul hφ_lp
  rw [𝓃                          hint1 hint2] at hw
  have hlhs : (∫ y : E n, (ψ y * g y + pderiv i ψ y * f y) * φ y) =
      (∫ y : E n, (ψ y * g y) * φ y) + ∫ y : E n, (pderiv i ψ y * f y) * φ y := by
    have hadd : ∀ y, (ψ y * g y + pderiv i ψ y * f y) * φ y =
        (ψ y * g y) * φ y + (pderiv i ψ y * f y) * φ y := fun y => by ring
    simp_rw [hadd]
    exact 𝓃                          hint3 hint1
  have hrew : (∫ y : E n, g y * (ψ y * φ y)) = ∫ y : E n, (ψ y * g y) * φ y :=
    𝒪                               (𝒞                           fun y => by ring)
  rw [hrew] at hw
  linarith

lemma pderiv_J_mul_smooth {n : ℕ} {B : Set (E n)} (i : Fin n) {τ : ℝ} (hτ : 0 < τ)
    {f g ψ : E n → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hweak : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∫ y : E n, g y * φ y = -(∫ y : E n, f y * pderiv i φ y))
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ B)
    (x : E n) :
    pderiv i (J τ (fun y => ψ y * f y)) x =
      J τ (fun y => ψ y * g y) x + J τ (fun y => pderiv i ψ y * f y) x := by
  have h1_lp := memLp_mul_smooth hψ_cd.continuous hψ_cs hf
  have h2_lp := memLp_mul_smooth hψ_cd.continuous hψ_cs hg
  have h3_lp := memLp_mul_smooth
    (pderiv_contDiff_top i hψ_cd).continuous (pderiv_hasCompactSupport i hψ_cs) hf
  have hsum_lp : MemLp (fun y => ψ y * g y + pderiv i ψ y * f y) 2 volume := h2_lp.add h3_lp
  rw [pderiv_J_eq_J_weak i hτ (h1_lp.locallyIntegrable (by norm_num))
    (hsum_lp.locallyIntegrable (by norm_num)) (weak_mul_smooth i hf hg hweak hψ_cd hψ_cs hψ_sub) x]
  unfold J
  have hi1 := integrable_moll_mul hτ (h2_lp.locallyIntegrable (by norm_num)) x
  have hi2 := integrable_moll_mul hτ (h3_lp.locallyIntegrable (by norm_num)) x
  rw [← 𝓃                          hi1 hi2]
  refine 𝒪                               (𝒞                           fun y => by ring)

/-- Exact mollified PDE identity for `v_τ = J τ (χ * u)`. -/
lemma mollified_laplacian_eq {n : ℕ} {B : Set (E n)} {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin n → Fin n → E n → ℝ} {w χ u d : E n → ℝ} {X : Fin n → E n → ℝ}
    (ha_cd : ∀ i j, ContDiff ℝ ∞ (a i j)) (ha_cs : ∀ i j, HasCompactSupport (a i j))
    (hb_cd : ∀ i j, ContDiff ℝ ∞ (b i j)) (hb_cs : ∀ i j, HasCompactSupport (b i j))
    (hab : ∀ i j y, y ∈ tsupport χ → a i j y = (if i = j then (1 : ℝ) else 0) + b i j y)
    (hw_cd : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ B)
    (hu_lp : MemLp u 2 volume) (hd_lp : MemLp d 2 volume) (hX_lp : ∀ i, MemLp (X i) 2 volume)
    (hu_weak : ∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∫ y : E n, X i y * φ y = -(∫ y : E n, u y * pderiv i φ y))
    (hpde : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∫ y : E n, w y * d y * ψ y =
        ∫ y : E n, ∑ i : Fin n, ∑ j : Fin n, a i j y * X i y * pderiv j ψ y)
    (x : E n) :
    Laplacian.laplacian (J τ (fun y => χ y * u y)) x =
      -(J τ (fun y => w y * χ y * d y) x) +
      (∑ i : Fin n, ∑ j : Fin n, J τ (fun y => a i j y * pderiv j χ y * X i y) x) +
      (∑ i : Fin n, J τ (fun y => pderiv i χ y * X i y) x) +
      (∑ i : Fin n, J τ (fun y => pderiv i (pderiv i χ) y * u y) x) -
      (∑ i : Fin n, ∑ j : Fin n, pderiv j (J τ (fun y => b i j y * (χ y * X i y))) x) := by
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by decide
  have hχu_lp := memLp_mul_smooth hχ_cd.continuous hχ_cs hu_lp
  have hJv_cd : ContDiff ℝ ∞ (J τ (fun y => χ y * u y)) :=
    J_contDiff_top hτ (hχu_lp.locallyIntegrable (by norm_num))
  rw [laplacian_eq_sum_pderiv (hJv_cd.of_le h2le) x]
  -- Compute ∑ i, pderiv i (pderiv i (J τ (χ * u))) x
  have hlap_expand : (∑ i : Fin n, pderiv i (pderiv i (J τ (fun y => χ y * u y))) x) =
      (∑ i : Fin n, pderiv i (J τ (fun y => χ y * X i y)) x) +
      (∑ i : Fin n, J τ (fun y => pderiv i χ y * X i y) x) +
      (∑ i : Fin n, J τ (fun y => pderiv i (pderiv i χ) y * u y) x) := by
    have hstep1 : ∀ i : Fin n, pderiv i (pderiv i (J τ (fun y => χ y * u y))) x =
        pderiv i (J τ (fun y => χ y * X i y)) x +
        J τ (fun y => pderiv i χ y * X i y) x +
        J τ (fun y => pderiv i (pderiv i χ) y * u y) x := by
      intro i
      have heq1 : pderiv i (J τ (fun y => χ y * u y)) =
          fun z => J τ (fun y => χ y * X i y) z + J τ (fun y => pderiv i χ y * u y) z := by
        ext z
        exact pderiv_J_mul_smooth i hτ hu_lp (hX_lp i) (hu_weak i) hχ_cd hχ_cs hχ_sub z
      rw [heq1]
      have hlp1 := memLp_mul_smooth hχ_cd.continuous hχ_cs (hX_lp i)
      have hlp2 := memLp_mul_smooth
        (pderiv_contDiff_top i hχ_cd).continuous (pderiv_hasCompactSupport i hχ_cs) hu_lp
      rw [pderiv_add i
        ((J_contDiff_top hτ (hlp1.locallyIntegrable (by norm_num))).differentiable (by simp) x)
        ((J_contDiff_top hτ (hlp2.locallyIntegrable (by norm_num))).differentiable (by simp) x)]
      have hsub_p : tsupport (pderiv i χ) ⊆ B := by
        refine (closure_minimal ?_ (isClosed_tsupport χ)).trans hχ_sub
        intro y hy
        simp only [𝓀                   , pderiv] at hy
        by_contra hnot
        have h0 : χ =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with z hz
          by_contra hne; exact hz (subset_tsupport χ hne)
        have hf0 : fderiv ℝ χ y = 0 := by rw [h0.fderiv_eq]; simp
        exact hy (by simp [hf0])
      rw [pderiv_J_mul_smooth i hτ hu_lp (hX_lp i) (hu_weak i)
        (pderiv_contDiff_top i hχ_cd) (pderiv_hasCompactSupport i hχ_cs) hsub_p x]
      ring
    simp_rw [hstep1, 𝓗                     ]
  -- Test the weak PDE against ψ(y) = χ(y) * moll τ (x - y)
  let ψ : E n → ℝ := fun y => χ y * moll τ (x - y)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    hχ_cd.mul ((moll_contDiff τ).comp (contDiff_const.sub contDiff_id))
  have hψ_cs : HasCompactSupport ψ := hχ_cs.mul_right
  have hψ_sub : tsupport ψ ⊆ B := (tsupport_mul_subset_left (f := χ)).trans hχ_sub
  have hp := hpde ψ hψ_cd hψ_cs hψ_sub
  have hlhs_p : (∫ y : E n, w y * d y * ψ y) = J τ (fun y => w y * χ y * d y) x := by
    unfold J
    refine 𝒪                               (𝒞                           fun y => by dsimp [ψ]; ring)
  have hpd_ψ : ∀ j : Fin n, ∀ y : E n,
      pderiv j ψ y = pderiv j χ y * moll τ (x - y) - χ y * pderiv j (moll τ) (x - y) := by
    intro j y
    have hdiff_m : DifferentiableAt ℝ (fun z => moll τ (x - z)) y :=
      ((moll_contDiff τ).comp (contDiff_const.sub contDiff_id)).differentiable (by simp) y
    rw [pderiv_mul j (hχ_cd.differentiable (by simp) y) hdiff_m]
    have h1 : HasFDerivAt (fun z : E n => x - z) (-(ContinuousLinearMap.id ℝ (E n))) y :=
      (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have h2 : HasFDerivAt (moll τ) (fderiv ℝ (moll τ) (x - y)) (x - y) :=
      ((moll_contDiff τ).differentiable (by simp) _).hasFDerivAt
    have hpm : pderiv j (fun z => moll τ (x - z)) y = -(pderiv j (moll τ) (x - y)) := by
      have h3 : HasFDerivAt (fun z => moll τ (x - z))
          ((fderiv ℝ (moll τ) (x - y)).comp (-(ContinuousLinearMap.id ℝ (E n)))) y := h2.comp y h1
      unfold pderiv; rw [h3.fderiv]; simp
    rw [hpm]; ring
  have hint_term1 : ∀ i j : Fin n,
      Integrable (fun y : E n => moll τ (x - y) * (a i j y * pderiv j χ y * X i y)) volume := by
    intro i j
    have hlp := memLp_mul_smooth
      ((ha_cd i j).continuous.mul (pderiv_contDiff_top j hχ_cd).continuous)
      ((ha_cs i j).mul_right) (hX_lp i)
    exact (integrable_moll_mul hτ (hlp.locallyIntegrable (by norm_num)) x).congr
      (𝒞                           fun y => by simp only [Pi.mul_apply])
  have hint_term2 : ∀ i j : Fin n,
      Integrable (fun y : E n => pderiv j (moll τ) (x - y) * (a i j y * χ y * X i y)) volume := by
    intro i j
    have hlp := memLp_mul_smooth
      ((ha_cd i j).continuous.mul hχ_cd.continuous) ((ha_cs i j).mul_right) (hX_lp i)
    have hpm_cs : HasCompactSupport (fun y : E n => pderiv j (moll τ) (x - y)) :=
      HasCompactSupport.of_support_subset_isCompact
        ((Homeomorph.subLeft x).isCompact_preimage.mpr
          (pderiv_hasCompactSupport j (moll_hasCompactSupport hτ)).isCompact)
        fun y hy => subset_tsupport _ hy
    exact (integrable_continuous_hasCompactSupport_mul_locallyIntegrable
      ((pderiv_contDiff_top j (moll_contDiff τ)).continuous.comp (continuous_const.sub continuous_id))
      hpm_cs (hlp.locallyIntegrable (by norm_num))).congr
      (𝒞                           fun y => by
        change pderiv j (moll τ) (x - y) * ((a i j y * χ y) * X i y) =
          pderiv j (moll τ) (x - y) * (a i j y * χ y * X i y)
        ring)
  have hrhs_p : (∫ y : E n, ∑ i : Fin n, ∑ j : Fin n, a i j y * X i y * pderiv j ψ y) =
      (∑ i : Fin n, ∑ j : Fin n, J τ (fun y => a i j y * pderiv j χ y * X i y) x) -
      (∑ i : Fin n, ∑ j : Fin n, pderiv j (J τ (fun y => a i j y * χ y * X i y)) x) := by
    have hpt_sum : ∀ y : E n, (∑ i : Fin n, ∑ j : Fin n, a i j y * X i y * pderiv j ψ y) =
        ∑ i : Fin n, ∑ j : Fin n,
          (moll τ (x - y) * (a i j y * pderiv j χ y * X i y) -
           pderiv j (moll τ) (x - y) * (a i j y * χ y * X i y)) := by
      intro y
      refine 𝒬                rfl fun i _ => 𝒬                rfl fun j _ => ?_
      rw [hpd_ψ j y]; ring
    simp_rw [hpt_sum]
    have hint_sub : ∀ i j : Fin n,
        Integrable (fun y : E n =>
          moll τ (x - y) * (a i j y * pderiv j χ y * X i y) -
          pderiv j (moll τ) (x - y) * (a i j y * χ y * X i y)) volume :=
      fun i j => (hint_term1 i j).sub (hint_term2 i j)
    have hint_outer : ∀ i : Fin n,
        Integrable (fun y : E n => ∑ j : Fin n,
          (moll τ (x - y) * (a i j y * pderiv j χ y * X i y) -
           pderiv j (moll τ) (x - y) * (a i j y * χ y * X i y))) volume :=
      fun i => integrable_finset_sum 𝒯           fun j _ => hint_sub i j
    rw [𝓁                                 𝒯           fun i _ => hint_outer i]
    have hinner_sum : ∀ i : Fin n,
        (∫ y : E n, ∑ j : Fin n,
          (moll τ (x - y) * (a i j y * pderiv j χ y * X i y) -
           pderiv j (moll τ) (x - y) * (a i j y * χ y * X i y))) =
        ∑ j : Fin n, ∫ y : E n,
          (moll τ (x - y) * (a i j y * pderiv j χ y * X i y) -
           pderiv j (moll τ) (x - y) * (a i j y * χ y * X i y)) := fun i =>
      𝓁                                 𝒯           fun j _ => hint_sub i j
    simp_rw [hinner_sum]
    have hsub_ij : ∀ i j : Fin n,
        (∫ y : E n, (moll τ (x - y) * (a i j y * pderiv j χ y * X i y) -
          pderiv j (moll τ) (x - y) * (a i j y * χ y * X i y))) =
        J τ (fun y => a i j y * pderiv j χ y * X i y) x -
        pderiv j (J τ (fun y => a i j y * χ y * X i y)) x := by
      intro i j
      rw [𝓓                          (hint_term1 i j) (hint_term2 i j)]
      congr 1
      have hlp := memLp_mul_smooth
        ((ha_cd i j).continuous.mul hχ_cd.continuous) ((ha_cs i j).mul_right) (hX_lp i)
      have hloc : LocallyIntegrable (fun y : E n => a i j y * χ y * X i y) volume :=
        (hlp.locallyIntegrable (by norm_num)).congr (𝒞                           fun y => by
          simp only [Pi.mul_apply])
      exact (pderiv_J j hτ hloc x).symm
    simp_rw [hsub_ij, 𝔸                     ]
  -- Split a i j * χ * X i = δ_{ij} * (χ * X i) + b i j * (χ * X i)
  have hsplit_ab : (∑ i : Fin n, ∑ j : Fin n, pderiv j (J τ (fun y => a i j y * χ y * X i y)) x) =
      (∑ i : Fin n, pderiv i (J τ (fun y => χ y * X i y)) x) +
      (∑ i : Fin n, ∑ j : Fin n, pderiv j (J τ (fun y => b i j y * (χ y * X i y))) x) := by
    have hterm : ∀ i j : Fin n,
        pderiv j (J τ (fun y => a i j y * χ y * X i y)) x =
        (if i = j then pderiv j (J τ (fun y => χ y * X i y)) x else 0) +
        pderiv j (J τ (fun y => b i j y * (χ y * X i y))) x := by
      intro i j
      have hfun_eq : (fun y : E n => a i j y * χ y * X i y) =
          fun y => (if i = j then χ y * X i y else 0) + b i j y * (χ y * X i y) := by
        ext y
        by_cases hy : y ∈ tsupport χ
        · rw [hab i j y hy]; split_ifs <;> ring
        · have hχ0 : χ y = 0 := by by_contra hne; exact hy (subset_tsupport χ hne)
          simp [hχ0]
      have hJ_add : J τ (fun y => a i j y * χ y * X i y) =
          fun z => (if i = j then J τ (fun y => χ y * X i y) z else 0) +
            J τ (fun y => b i j y * (χ y * X i y)) z := by
        ext z
        rw [hfun_eq]
        unfold J
        by_cases hij : i = j
        · subst hij
          simp only [if_true]
          have hlp1 := memLp_mul_smooth hχ_cd.continuous hχ_cs (hX_lp i)
          have hlp2 := memLp_mul_smooth (hb_cd i i).continuous (hb_cs i i) hlp1
          have hi1 := integrable_moll_mul hτ (hlp1.locallyIntegrable (by norm_num)) z
          have hi2 := integrable_moll_mul hτ (hlp2.locallyIntegrable (by norm_num)) z
          rw [← 𝓃                          hi1 hi2]
          refine 𝒪                               (𝒞                           fun y => by ring)
        · simp [hij]
      rw [hJ_add]
      have hlp1 := memLp_mul_smooth hχ_cd.continuous hχ_cs (hX_lp i)
      have hlp2 := memLp_mul_smooth (hb_cd i j).continuous (hb_cs i j) hlp1
      have hd1 : DifferentiableAt ℝ (fun z => if i = j then J τ (fun y => χ y * X i y) z else 0) x := by
        split_ifs
        · exact (J_contDiff_top hτ (hlp1.locallyIntegrable (by norm_num))).differentiable (by simp) x
        · exact differentiableAt_const 0
      have hd2 : DifferentiableAt ℝ (J τ (fun y => b i j y * (χ y * X i y))) x :=
        (J_contDiff_top hτ (hlp2.locallyIntegrable (by norm_num))).differentiable (by simp) x
      rw [pderiv_add j hd1 hd2]
      congr 1
      split_ifs with hij
      · rfl
      · simp [pderiv]
    simp_rw [hterm, 𝓗                     , 𝖌                , 𝓚              , if_true]
  rw [hlhs_p, hrhs_p, hsplit_ab] at hp
  rw [hlap_expand]
  linarith

lemma tsupport_pderiv_subset {n : ℕ} (i : Fin n) {f : E n → ℝ} :
    tsupport (pderiv i f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro y hy
  simp only [𝓀                   , pderiv] at hy
  by_contra hnot
  have h0 : f =ᶠ[𝓝 y] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with z hz
    by_contra hne; exact hz (subset_tsupport f hne)
  have hf0 : fderiv ℝ f y = 0 := by rw [h0.fderiv_eq]; simp
  exact hy (by simp [hf0])

lemma local_H2_regularity {n : ℕ} {B : Set (E n)}
    {a b : Fin n → Fin n → E n → ℝ} {w χ₁ : E n → ℝ} {η : ℝ}
    (hη_nn : 0 ≤ η) (hη : (n : ℝ) * η ≤ 1 / 2)
    (ha_cd : ∀ i j, ContDiff ℝ ∞ (a i j)) (ha_cs : ∀ i j, HasCompactSupport (a i j))
    (hb_cd : ∀ i j, ContDiff ℝ ∞ (b i j)) (hb_cs : ∀ i j, HasCompactSupport (b i j))
    (hb_bd : ∀ i j y, |b i j y| ≤ η)
    (hab : ∀ i j y, y ∈ tsupport χ₁ → a i j y = (if i = j then (1 : ℝ) else 0) + b i j y)
    (hw_cd : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u d : E n → ℝ) (X : Fin n → E n → ℝ),
        MemLp u 2 volume → MemLp d 2 volume → (∀ i, MemLp (X i) 2 volume) →
        (∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
          ∫ y : E n, X i y * φ y = -(∫ y : E n, u y * pderiv i φ y)) →
        (∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
          ∫ y : E n, w y * d y * ψ y =
            ∫ y : E n, ∑ i : Fin n, ∑ j : Fin n, a i j y * X i y * pderiv j ψ y) →
        ∃ h : Fin n → Fin n → E n → ℝ,
          (∀ k i, MemLp (h k i) 2 volume) ∧
          (∀ k i, ∫ x : E n, (h k i x) ^ 2 ≤
            C * ((∫ x : E n, (d x) ^ 2) + (∑ m : Fin n, ∫ x : E n, (X m x) ^ 2) +
              ∫ x : E n, (u x) ^ 2)) ∧
          (∀ k i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            ∫ x : E n, h k i x * φ x = -(∫ x : E n, (χ₁ x * X i x) * pderiv k φ x)) := by
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by decide
  -- Collect all constants independent of u, d, X
  obtain ⟨Cwχ, hCwχ_nn, hCwχ⟩ := exists_bound_mul_smooth (hw_cd.continuous.mul hχ₁_cd.continuous)
    (hw_cs.mul_right)
  have hCa_ex : ∀ i j : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E n → ℝ}, MemLp f 2 volume →
      ∫ x : E n, ((a i j x * pderiv j χ₁ x) * f x) ^ 2 ≤ C * ∫ x : E n, (f x) ^ 2 := fun i j =>
    exists_bound_mul_smooth ((ha_cd i j).continuous.mul (pderiv_contDiff_top j hχ₁_cd).continuous)
      ((ha_cs i j).mul_right)
  choose Ca hCa_nn hCa using hCa_ex
  have hCp1_ex : ∀ i : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E n → ℝ}, MemLp f 2 volume →
      ∫ x : E n, (pderiv i χ₁ x * f x) ^ 2 ≤ C * ∫ x : E n, (f x) ^ 2 := fun i =>
    exists_bound_mul_smooth (pderiv_contDiff_top i hχ₁_cd).continuous (pderiv_hasCompactSupport i hχ₁_cs)
  choose Cp1 hCp1_nn hCp1 using hCp1_ex
  have hCp2_ex : ∀ i j : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E n → ℝ}, MemLp f 2 volume →
      ∫ x : E n, (pderiv j (pderiv i χ₁) x * f x) ^ 2 ≤ C * ∫ x : E n, (f x) ^ 2 := fun i j =>
    exists_bound_mul_smooth
      (pderiv_contDiff_top j (pderiv_contDiff_top i hχ₁_cd)).continuous
      (pderiv_hasCompactSupport j (pderiv_hasCompactSupport i hχ₁_cs))
  choose Cp2 hCp2_nn hCp2 using hCp2_ex
  obtain ⟨Cχ, hCχ_nn, hCχ⟩ := exists_bound_mul_smooth hχ₁_cd.continuous hχ₁_cs
  have hCb_ex : ∀ i j : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E n → ℝ}, MemLp f 2 volume →
      ∀ τ : ℝ, 0 < τ →
      MemLp (fun x : E n => pderiv j (J τ (fun y => b i j y * f y)) x - b i j x * pderiv j (J τ f) x)
        2 volume ∧
      ∫ x : E n, (pderiv j (J τ (fun y => b i j y * f y)) x - b i j x * pderiv j (J τ f) x) ^ 2 ≤
        C * ∫ y : E n, (f y) ^ 2 := fun i j =>
    friedrichs_commutator j ((hb_cd i j).of_le h1le) (hb_cs i j)
  choose Cb hCb_nn hCb using hCb_ex
  -- Build an explicit combined L² bound constant K_R for the RHS of Δ v_τ + ∑ b^{ij} ∂_j ∂_i v_τ = R_τ
  set K_R : ℝ :=
    𝒜         Cwχ +
    (∑ i : Fin n, ∑ j : Fin n, 𝒜         (Ca i j)) +
    (∑ i : Fin n, 𝒜         (Cp1 i)) +
    (∑ i : Fin n, 𝒜         (Cp2 i i)) +
    (∑ i : Fin n, ∑ j : Fin n, 𝒜         (Cb i j * Cχ)) +
    (∑ i : Fin n, ∑ j : Fin n, η * (𝒜         (Cp1 i) + 𝒜         (Cp2 i j)))
  have hKR_nn : 0 ≤ K_R := by
    dsimp only [K_R]
    have s1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, 𝒜         (Ca i j) :=
      𝒲                 fun _ _ => 𝒲                 fun _ _ => 𝒳                _
    have s2 : 0 ≤ ∑ i : Fin n, 𝒜         (Cp1 i) := 𝒲                 fun _ _ => 𝒳                _
    have s3 : 0 ≤ ∑ i : Fin n, 𝒜         (Cp2 i i) := 𝒲                 fun _ _ => 𝒳                _
    have s4 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, 𝒜         (Cb i j * Cχ) :=
      𝒲                 fun _ _ => 𝒲                 fun _ _ => 𝒳                _
    have s5 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, η * (𝒜         (Cp1 i) + 𝒜         (Cp2 i j)) :=
      𝒲                 fun _ _ => 𝒲                 fun _ _ =>
        mul_nonneg hη_nn (add_nonneg (𝒳                _) (𝒳                _))
    linarith [𝒳                Cwχ]
  set K_p : ℝ := (∑ i : Fin n, 𝒜         (Cp1 i)) + (∑ i : Fin n, ∑ k : Fin n, 𝒜         (Cp2 i k))
  have hKp_nn : 0 ≤ K_p := add_nonneg
    (𝒲                 fun _ _ => 𝒳                _)
    (𝒲                 fun _ _ => 𝒲                 fun _ _ => 𝒳                _)
  set M_coeff : ℝ := 2 * K_R + K_p
  have hMc_nn : 0 ≤ M_coeff := by linarith
  refine ⟨M_coeff ^ 2, sq_nonneg _, fun u d X hu_lp hd_lp hX_lp hu_weak hpde => ?_⟩
  set E₀ : ℝ := (∫ x : E n, (d x) ^ 2) + (∑ m : Fin n, ∫ x : E n, (X m x) ^ 2) +
    ∫ x : E n, (u x) ^ 2
  have hE₀_nn : 0 ≤ E₀ := by
    have h1 : 0 ≤ ∫ x : E n, (d x) ^ 2 := 𝒢                             fun _ => sq_nonneg _
    have h2 : 0 ≤ ∑ m : Fin n, ∫ x : E n, (X m x) ^ 2 :=
      𝒲                 fun _ _ => 𝒢                             fun _ => sq_nonneg _
    have h3 : 0 ≤ ∫ x : E n, (u x) ^ 2 := 𝒢                             fun _ => sq_nonneg _
    linarith
  have hd_le_E₀ : ∫ x : E n, (d x) ^ 2 ≤ E₀ := by
    have h2 : 0 ≤ ∑ m : Fin n, ∫ x : E n, (X m x) ^ 2 :=
      𝒲                 fun _ _ => 𝒢                             fun _ => sq_nonneg _
    have h3 : 0 ≤ ∫ x : E n, (u x) ^ 2 := 𝒢                             fun _ => sq_nonneg _
    linarith
  have hX_le_E₀ : ∀ m : Fin n, ∫ x : E n, (X m x) ^ 2 ≤ E₀ := fun m => by
    have h1 : 0 ≤ ∫ x : E n, (d x) ^ 2 := 𝒢                             fun _ => sq_nonneg _
    have h2 : ∫ x : E n, (X m x) ^ 2 ≤ ∑ l : Fin n, ∫ x : E n, (X l x) ^ 2 :=
      𝓌                    (f := fun l : Fin n => ∫ x : E n, (X l x) ^ 2)
        (fun l _ => 𝒢                             fun _ => sq_nonneg _) (𝓚               m)
    have h3 : 0 ≤ ∫ x : E n, (u x) ^ 2 := 𝒢                             fun _ => sq_nonneg _
    linarith
  have hu_le_E₀ : ∫ x : E n, (u x) ^ 2 ≤ E₀ := by
    have h1 : 0 ≤ ∫ x : E n, (d x) ^ 2 := 𝒢                             fun _ => sq_nonneg _
    have h2 : 0 ≤ ∑ m : Fin n, ∫ x : E n, (X m x) ^ 2 :=
      𝒲                 fun _ _ => 𝒢                             fun _ => sq_nonneg _
    linarith
  -- Uniform L² bound on pderiv k (J τ (χ₁ * X i)) for all τ > 0
  have h_unif : ∀ (k i : Fin n) (τ : ℝ), 0 < τ →
      MemLp (pderiv k (J τ (fun y => χ₁ y * X i y))) 2 volume ∧
      ∫ x : E n, (pderiv k (J τ (fun y => χ₁ y * X i y)) x) ^ 2 ≤ (M_coeff * 𝒜         E₀) ^ 2 := by
    intro k i τ hτ
    let v : E n → ℝ := J τ (fun y => χ₁ y * u y)
    have hχu_lp := memLp_mul_smooth hχ₁_cd.continuous hχ₁_cs hu_lp
    have hv_cd : ContDiff ℝ ∞ v := J_contDiff_top hτ (hχu_lp.locallyIntegrable (by norm_num))
    obtain ⟨Rχ, hRχ⟩ := hχ₁_cs.isCompact.isBounded.subset_closedBall (0 : E n)
    have hv_cs : HasCompactSupport v := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) (Rχ + τ)) ?_
      refine (subset_tsupport _).trans (J_hasCompactSupport_of_subset_ball hτ fun y hy => ?_)
      have hχ0 : χ₁ y = 0 := by
        by_contra hne; exact hy (hRχ (subset_tsupport χ₁ hne))
      simp [hχ0]
    have hlap_lp : MemLp (Laplacian.laplacian v) 2 volume := by
      have heq : Laplacian.laplacian v = fun x => ∑ m : Fin n, pderiv m (pderiv m v) x := by
        ext x; exact laplacian_eq_sum_pderiv (hv_cd.of_le (by decide)) x
      rw [heq]
      have hcd_s : ContDiff ℝ ∞ (fun x => ∑ m : Fin n, pderiv m (pderiv m v) x) :=
        ContDiff.sum fun m _ => pderiv_contDiff_top m (pderiv_contDiff_top m hv_cd)
      refine hcd_s.continuous.memLp_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact fun x hx => ?_
      simp only [𝓀                   ] at hx
      by_contra hnot
      apply hx
      refine 𝔤                  fun m _ => ?_
      by_contra hne
      exact hnot (tsupport_pderiv_subset m (tsupport_pderiv_subset m (subset_tsupport _ hne)))
    have hp2_lp : ∀ a1 a2 : Fin n, MemLp (pderiv a1 (pderiv a2 v)) 2 volume := fun a1 a2 =>
      (pderiv_contDiff_top a1 (pderiv_contDiff_top a2 hv_cd)).continuous.memLp_of_hasCompactSupport
        (pderiv_hasCompactSupport a1 (pderiv_hasCompactSupport a2 hv_cs))
    -- Express pderiv j (J τ (χ₁ * X m)) in terms of pderiv j (pderiv m v)
    have hpd_X : ∀ m j : Fin n, ∀ x : E n,
        pderiv j (J τ (fun y => χ₁ y * X m y)) x =
          pderiv j (pderiv m v) x -
          (J τ (fun y => pderiv m χ₁ y * X j y) x + J τ (fun y => pderiv j (pderiv m χ₁) y * u y) x) := by
      intro m j x
      have h1 : pderiv m v = fun z => J τ (fun y => χ₁ y * X m y) z +
          J τ (fun y => pderiv m χ₁ y * u y) z := by
        ext z; exact pderiv_J_mul_smooth m hτ hu_lp (hX_lp m) (hu_weak m) hχ₁_cd hχ₁_cs hχ₁_sub z
      have hlp1 := memLp_mul_smooth hχ₁_cd.continuous hχ₁_cs (hX_lp m)
      have hlp2 := memLp_mul_smooth
        (pderiv_contDiff_top m hχ₁_cd).continuous (pderiv_hasCompactSupport m hχ₁_cs) hu_lp
      rw [h1, pderiv_add j
        ((J_contDiff_top hτ (hlp1.locallyIntegrable (by norm_num))).differentiable (by simp) x)
        ((J_contDiff_top hτ (hlp2.locallyIntegrable (by norm_num))).differentiable (by simp) x)]
      rw [pderiv_J_mul_smooth j hτ hu_lp (hX_lp j) (hu_weak j)
        (pderiv_contDiff_top m hχ₁_cd) (pderiv_hasCompactSupport m hχ₁_cs)
        ((tsupport_pderiv_subset m).trans hχ₁_sub) x]
      ring
    -- Helper: L² bound on ∑_{m,j} b^{mj} ∂_j ∂_m v ≤ (n * η) * ‖Δ v‖₂
    have hb_main_lp : MemLp (fun x : E n => ∑ m : Fin n, ∑ j : Fin n,
        b m j x * pderiv j (pderiv m v) x) 2 volume := by
      have h1 : ∀ m j : Fin n, MemLp (fun x : E n => b m j x * pderiv j (pderiv m v) x) 2 volume :=
        fun m j => memLp_mul_smooth (hb_cd m j).continuous (hb_cs m j) (hp2_lp j m)
      have h2 : ∀ m : Fin n, MemLp (fun x : E n => ∑ j : Fin n,
          b m j x * pderiv j (pderiv m v) x) 2 volume := fun m => by
        simpa using memLp_finset_sum 𝒯           fun j _ => h1 m j
      simpa using memLp_finset_sum 𝒯           fun m _ => h2 m
    have hb_main_bd : 𝒜         (∫ x : E n, (∑ m : Fin n, ∑ j : Fin n,
        b m j x * pderiv j (pderiv m v) x) ^ 2) ≤
        ((n : ℝ) * η) * 𝒜         (∫ x : E n, (Laplacian.laplacian v x) ^ 2) := by
      have hpt_cs : ∀ x : E n,
          (∑ m : Fin n, ∑ j : Fin n, b m j x * pderiv j (pderiv m v) x) ^ 2 ≤
            ((n : ℝ) * η) ^ 2 * ∑ m : Fin n, ∑ j : Fin n, (pderiv j (pderiv m v) x) ^ 2 := by
        intro x
        let f2 : Fin n × Fin n → ℝ := fun p => b p.1 p.2 x * pderiv p.2 (pderiv p.1 v) x
        have hsum_eq : (∑ m : Fin n, ∑ j : Fin n, b m j x * pderiv j (pderiv m v) x) =
            ∑ p : Fin n × Fin n, f2 p := by simp [f2, 𝓧                    ]
        rw [hsum_eq]
        have hcs := sq_sum_le_card_mul_sum_sq (s := (𝒯           : Finset (Fin n × Fin n))) (f := f2)
        have hcard : ((𝒯           : Finset (Fin n × Fin n)).card : ℝ) = (n : ℝ) ^ 2 := by
          simp [𝔦                , 𝓮               , sq]
        rw [hcard] at hcs
        refine hcs.trans ?_
        have hsq_p : ∑ p : Fin n × Fin n, (f2 p) ^ 2 ≤
            η ^ 2 * ∑ m : Fin n, ∑ j : Fin n, (pderiv j (pderiv m v) x) ^ 2 := by
          rw [𝓧                    , 𝓆             ]
          refine 𝒴                 fun m _ => ?_
          rw [𝓆             ]
          refine 𝒴                 fun j _ => ?_
          dsimp only [f2]
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (b m j x)]) (hb_bd m j x)
        calc (n : ℝ) ^ 2 * ∑ p : Fin n × Fin n, (f2 p) ^ 2
            ≤ (n : ℝ) ^ 2 * (η ^ 2 * ∑ m : Fin n, ∑ j : Fin n, (pderiv j (pderiv m v) x) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_p (sq_nonneg _)
          _ = ((n : ℝ) * η) ^ 2 * ∑ m : Fin n, ∑ j : Fin n, (pderiv j (pderiv m v) x) ^ 2 := by ring
      have hint_l : Integrable (fun x : E n => (∑ m : Fin n, ∑ j : Fin n,
          b m j x * pderiv j (pderiv m v) x) ^ 2) volume := by
        simpa [𝒩               , sq_abs] using hb_main_lp.integrable_sq
      have hint_r : Integrable (fun x : E n =>
          ∑ m : Fin n, ∑ j : Fin n, (pderiv j (pderiv m v) x) ^ 2) volume :=
        integrable_finset_sum 𝒯           fun m _ =>
          integrable_finset_sum 𝒯           fun j _ => by
            simpa [𝒩               , sq_abs] using (hp2_lp j m).integrable_sq
      have hint_sq : ∫ x : E n, (∑ m : Fin n, ∑ j : Fin n,
          b m j x * pderiv j (pderiv m v) x) ^ 2 ≤
          ((n : ℝ) * η) ^ 2 * ∫ x : E n, (Laplacian.laplacian v x) ^ 2 := by
        calc ∫ x : E n, (∑ m : Fin n, ∑ j : Fin n, b m j x * pderiv j (pderiv m v) x) ^ 2
            ≤ ∫ x : E n, ((n : ℝ) * η) ^ 2 *
                ∑ m : Fin n, ∑ j : Fin n, (pderiv j (pderiv m v) x) ^ 2 :=
              𝒽                           hint_l (hint_r.const_mul _) hpt_cs
          _ = ((n : ℝ) * η) ^ 2 * ∫ x : E n,
                ∑ m : Fin n, ∑ j : Fin n, (pderiv j (pderiv m v) x) ^ 2 :=
              𝒰                                _ _
          _ = ((n : ℝ) * η) ^ 2 * ∑ m : Fin n, ∑ j : Fin n,
                ∫ x : E n, (pderiv j (pderiv m v) x) ^ 2 := by
              congr 1
              rw [𝓁                                 𝒯           fun m _ =>
                integrable_finset_sum 𝒯           fun j _ => by
                  simpa [𝒩               , sq_abs] using (hp2_lp j m).integrable_sq]
              refine 𝒬                rfl fun m _ => ?_
              rw [𝓁                                 𝒯           fun j _ => by
                simpa [𝒩               , sq_abs] using (hp2_lp j m).integrable_sq]
          _ = ((n : ℝ) * η) ^ 2 * ∫ x : E n, (Laplacian.laplacian v x) ^ 2 := by
              congr 1
              rw [𝓴              ]
              exact sum_integral_pderiv2_sq hv_cd hv_cs
      calc 𝒜         (∫ x : E n, (∑ m : Fin n, ∑ j : Fin n, b m j x * pderiv j (pderiv m v) x) ^ 2)
          ≤ 𝒜         (((n : ℝ) * η) ^ 2 * ∫ x : E n, (Laplacian.laplacian v x) ^ 2) :=
            𝒿                 hint_sq
        _ = ((n : ℝ) * η) * 𝒜         (∫ x : E n, (Laplacian.laplacian v x) ^ 2) := by
            rw [𝓈             (sq_nonneg _), 𝓲            (mul_nonneg (𝕙               n) hη_nn)]
    -- Assemble all remainder terms from mollified_laplacian_eq and bound ‖Δ v‖₂ ≤ 2 * K_R * √E₀
    have hlap_bd : 𝒜         (∫ x : E n, (Laplacian.laplacian v x) ^ 2) ≤ 2 * K_R * 𝒜         E₀ := by
      let T1 : E n → ℝ := fun x => -(J τ (fun y => w y * χ₁ y * d y) x)
      let T2 : Fin n → Fin n → E n → ℝ := fun m j x => J τ (fun y => a m j y * pderiv j χ₁ y * X m y) x
      let T3 : Fin n → E n → ℝ := fun m x => J τ (fun y => pderiv m χ₁ y * X m y) x
      let T4 : Fin n → E n → ℝ := fun m x => J τ (fun y => pderiv m (pderiv m χ₁) y * u y) x
      let T5 : Fin n → Fin n → E n → ℝ := fun m j x =>
        -(pderiv j (J τ (fun y => b m j y * (χ₁ y * X m y))) x -
          b m j x * pderiv j (J τ (fun y => χ₁ y * X m y)) x)
      let T6 : Fin n → Fin n → E n → ℝ := fun m j x =>
        b m j x * (J τ (fun y => pderiv m χ₁ y * X j y) x +
          J τ (fun y => pderiv j (pderiv m χ₁) y * u y) x)
      have hdecomp : ∀ x : E n, Laplacian.laplacian v x =
          (-(∑ m : Fin n, ∑ j : Fin n, b m j x * pderiv j (pderiv m v) x)) +
          T1 x +
          (∑ m : Fin n, ∑ j : Fin n, T2 m j x) +
          (∑ m : Fin n, T3 m x) +
          (∑ m : Fin n, T4 m x) +
          (∑ m : Fin n, ∑ j : Fin n, T5 m j x) +
          (∑ m : Fin n, ∑ j : Fin n, T6 m j x) := by
        intro x
        rw [mollified_laplacian_eq hτ ha_cd ha_cs hb_cd hb_cs hab hw_cd hw_cs
          hχ₁_cd hχ₁_cs hχ₁_sub hu_lp hd_lp hX_lp hu_weak hpde x]
        have hsum_b : (∑ m : Fin n, ∑ j : Fin n, pderiv j (J τ (fun y => b m j y * (χ₁ y * X m y))) x) =
            (∑ m : Fin n, ∑ j : Fin n, b m j x * pderiv j (pderiv m v) x) -
            (∑ m : Fin n, ∑ j : Fin n, T5 m j x) -
            (∑ m : Fin n, ∑ j : Fin n, T6 m j x) := by
          simp only [T5, T6, ← 𝔸                     ]
          refine 𝒬                rfl fun m _ => 𝒬                rfl fun j _ => ?_
          rw [hpd_X m j x]; ring
        rw [hsum_b]
        dsimp only [T1, T2, T3, T4]
        ring
      -- MemLp and L² bounds for T1..T6
      have hT1_lp : MemLp T1 2 volume := by
        have h1 : MemLp (fun y => w y * χ₁ y * d y) 2 volume :=
          memLp_mul_smooth (hw_cd.continuous.mul hχ₁_cd.continuous) (hw_cs.mul_right) hd_lp
        exact (J_memLp_and_sq_le hτ h1).1.neg
      have hT1_bd : 𝒜         (∫ x : E n, (T1 x) ^ 2) ≤ 𝒜         Cwχ * 𝒜         E₀ := by
        have h1 : MemLp (fun y => w y * χ₁ y * d y) 2 volume :=
          memLp_mul_smooth (hw_cd.continuous.mul hχ₁_cd.continuous) (hw_cs.mul_right) hd_lp
        have hsq : ∫ x : E n, (T1 x) ^ 2 ≤ Cwχ * E₀ := by
          have hneg : (fun x : E n => (T1 x) ^ 2) = fun x => (J τ (fun y => w y * χ₁ y * d y) x) ^ 2 := by
            ext x; simp [T1]
          rw [hneg]
          refine (J_memLp_and_sq_le hτ h1).2.trans ?_
          exact (hCwχ hd_lp).trans (mul_le_mul_of_nonneg_left hd_le_E₀ hCwχ_nn)
        calc 𝒜         (∫ x : E n, (T1 x) ^ 2) ≤ 𝒜         (Cwχ * E₀) := 𝒿                 hsq
          _ = 𝒜         Cwχ * 𝒜         E₀ := 𝓈             hCwχ_nn E₀
      have hT2_lp : ∀ m j : Fin n, MemLp (T2 m j) 2 volume := fun m j =>
        (J_memLp_and_sq_le hτ (memLp_mul_smooth
          ((ha_cd m j).continuous.mul (pderiv_contDiff_top j hχ₁_cd).continuous)
          ((ha_cs m j).mul_right) (hX_lp m))).1
      have hT2_bd : ∀ m j : Fin n, 𝒜         (∫ x : E n, (T2 m j x) ^ 2) ≤
          𝒜         (Ca m j) * 𝒜         E₀ := fun m j => by
        have h1 : MemLp (fun y => a m j y * pderiv j χ₁ y * X m y) 2 volume :=
          memLp_mul_smooth ((ha_cd m j).continuous.mul (pderiv_contDiff_top j hχ₁_cd).continuous)
            ((ha_cs m j).mul_right) (hX_lp m)
        have hsq : ∫ x : E n, (T2 m j x) ^ 2 ≤ Ca m j * E₀ :=
          (J_memLp_and_sq_le hτ h1).2.trans
            ((hCa m j (hX_lp m)).trans (mul_le_mul_of_nonneg_left (hX_le_E₀ m) (hCa_nn m j)))
        calc 𝒜         (∫ x : E n, (T2 m j x) ^ 2) ≤ 𝒜         (Ca m j * E₀) := 𝒿                 hsq
          _ = 𝒜         (Ca m j) * 𝒜         E₀ := 𝓈             (hCa_nn m j) E₀
      have hT3_lp : ∀ m : Fin n, MemLp (T3 m) 2 volume := fun m =>
        (J_memLp_and_sq_le hτ (memLp_mul_smooth (pderiv_contDiff_top m hχ₁_cd).continuous
          (pderiv_hasCompactSupport m hχ₁_cs) (hX_lp m))).1
      have hT3_bd : ∀ m : Fin n, 𝒜         (∫ x : E n, (T3 m x) ^ 2) ≤
          𝒜         (Cp1 m) * 𝒜         E₀ := fun m => by
        have hsq : ∫ x : E n, (T3 m x) ^ 2 ≤ Cp1 m * E₀ :=
          (J_memLp_and_sq_le hτ (memLp_mul_smooth (pderiv_contDiff_top m hχ₁_cd).continuous
            (pderiv_hasCompactSupport m hχ₁_cs) (hX_lp m))).2.trans
            ((hCp1 m (hX_lp m)).trans (mul_le_mul_of_nonneg_left (hX_le_E₀ m) (hCp1_nn m)))
        calc 𝒜         (∫ x : E n, (T3 m x) ^ 2) ≤ 𝒜         (Cp1 m * E₀) := 𝒿                 hsq
          _ = 𝒜         (Cp1 m) * 𝒜         E₀ := 𝓈             (hCp1_nn m) E₀
      have hT4_lp : ∀ m : Fin n, MemLp (T4 m) 2 volume := fun m =>
        (J_memLp_and_sq_le hτ (memLp_mul_smooth
          (pderiv_contDiff_top m (pderiv_contDiff_top m hχ₁_cd)).continuous
          (pderiv_hasCompactSupport m (pderiv_hasCompactSupport m hχ₁_cs)) hu_lp)).1
      have hT4_bd : ∀ m : Fin n, 𝒜         (∫ x : E n, (T4 m x) ^ 2) ≤
          𝒜         (Cp2 m m) * 𝒜         E₀ := fun m => by
        have hsq : ∫ x : E n, (T4 m x) ^ 2 ≤ Cp2 m m * E₀ :=
          (J_memLp_and_sq_le hτ (memLp_mul_smooth
            (pderiv_contDiff_top m (pderiv_contDiff_top m hχ₁_cd)).continuous
            (pderiv_hasCompactSupport m (pderiv_hasCompactSupport m hχ₁_cs)) hu_lp)).2.trans
            ((hCp2 m m hu_lp).trans (mul_le_mul_of_nonneg_left hu_le_E₀ (hCp2_nn m m)))
        calc 𝒜         (∫ x : E n, (T4 m x) ^ 2) ≤ 𝒜         (Cp2 m m * E₀) := 𝒿                 hsq
          _ = 𝒜         (Cp2 m m) * 𝒜         E₀ := 𝓈             (hCp2_nn m m) E₀
      have hT5_lp : ∀ m j : Fin n, MemLp (T5 m j) 2 volume := fun m j =>
        (hCb m j (memLp_mul_smooth hχ₁_cd.continuous hχ₁_cs (hX_lp m)) τ hτ).1.neg
      have hT5_bd : ∀ m j : Fin n, 𝒜         (∫ x : E n, (T5 m j x) ^ 2) ≤
          𝒜         (Cb m j * Cχ) * 𝒜         E₀ := fun m j => by
        have hχX := memLp_mul_smooth hχ₁_cd.continuous hχ₁_cs (hX_lp m)
        have hsq : ∫ x : E n, (T5 m j x) ^ 2 ≤ (Cb m j * Cχ) * E₀ := by
          have hneg : (fun x : E n => (T5 m j x) ^ 2) = fun x =>
              (pderiv j (J τ (fun y => b m j y * (χ₁ y * X m y))) x -
                b m j x * pderiv j (J τ (fun y => χ₁ y * X m y)) x) ^ 2 := by
            ext x; exact neg_sq _
          rw [hneg]
          calc ∫ x, (pderiv j (J τ (fun y => b m j y * (χ₁ y * X m y))) x -
                  b m j x * pderiv j (J τ (fun y => χ₁ y * X m y)) x) ^ 2
              ≤ Cb m j * ∫ y, (χ₁ y * X m y) ^ 2 := (hCb m j hχX τ hτ).2
            _ ≤ Cb m j * (Cχ * ∫ y, (X m y) ^ 2) := mul_le_mul_of_nonneg_left (hCχ (hX_lp m)) (hCb_nn m j)
            _ = (Cb m j * Cχ) * ∫ y, (X m y) ^ 2 := by ring
            _ ≤ (Cb m j * Cχ) * E₀ := mul_le_mul_of_nonneg_left (hX_le_E₀ m) (mul_nonneg (hCb_nn m j) hCχ_nn)
        calc 𝒜         (∫ x : E n, (T5 m j x) ^ 2) ≤ 𝒜         ((Cb m j * Cχ) * E₀) := 𝒿                 hsq
          _ = 𝒜         (Cb m j * Cχ) * 𝒜         E₀ := 𝓈             (mul_nonneg (hCb_nn m j) hCχ_nn) E₀
      have hT6_lp : ∀ m j : Fin n, MemLp (T6 m j) 2 volume := fun m j => by
        have ha := (J_memLp_and_sq_le hτ (memLp_mul_smooth (pderiv_contDiff_top m hχ₁_cd).continuous
          (pderiv_hasCompactSupport m hχ₁_cs) (hX_lp j))).1
        have hb := (J_memLp_and_sq_le hτ (memLp_mul_smooth
          (pderiv_contDiff_top j (pderiv_contDiff_top m hχ₁_cd)).continuous
          (pderiv_hasCompactSupport j (pderiv_hasCompactSupport m hχ₁_cs)) hu_lp)).1
        exact memLp_mul_smooth (hb_cd m j).continuous (hb_cs m j) (ha.add hb)
      have hT6_bd : ∀ m j : Fin n, 𝒜         (∫ x : E n, (T6 m j x) ^ 2) ≤
          η * (𝒜         (Cp1 m) + 𝒜         (Cp2 m j)) * 𝒜         E₀ := fun m j => by
        have ha_lp := (J_memLp_and_sq_le hτ (memLp_mul_smooth (pderiv_contDiff_top m hχ₁_cd).continuous
          (pderiv_hasCompactSupport m hχ₁_cs) (hX_lp j))).1
        have hb_lp := (J_memLp_and_sq_le hτ (memLp_mul_smooth
          (pderiv_contDiff_top j (pderiv_contDiff_top m hχ₁_cd)).continuous
          (pderiv_hasCompactSupport j (pderiv_hasCompactSupport m hχ₁_cs)) hu_lp)).1
        have hsq_b : ∫ x : E n, (T6 m j x) ^ 2 ≤ η ^ 2 * ∫ x : E n,
            (J τ (fun y => pderiv m χ₁ y * X j y) x +
              J τ (fun y => pderiv j (pderiv m χ₁) y * u y) x) ^ 2 := by
          rw [← 𝒰                               ]
          refine 𝒽                          
            (by simpa [𝒩               , sq_abs] using (hT6_lp m j).integrable_sq)
            ((by simpa [𝒩               , sq_abs] using (ha_lp.add hb_lp).integrable_sq :
              Integrable _ volume).const_mul (η ^ 2)) fun x => ?_
          dsimp only [T6]
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (b m j x)]) (hb_bd m j x)
        have ha_bd : 𝒜         (∫ x, (J τ (fun y => pderiv m χ₁ y * X j y) x) ^ 2) ≤
            𝒜         (Cp1 m) * 𝒜         E₀ := by
          have hsq : ∫ x, (J τ (fun y => pderiv m χ₁ y * X j y) x) ^ 2 ≤ Cp1 m * E₀ :=
            (J_memLp_and_sq_le hτ (memLp_mul_smooth (pderiv_contDiff_top m hχ₁_cd).continuous
              (pderiv_hasCompactSupport m hχ₁_cs) (hX_lp j))).2.trans
              ((hCp1 m (hX_lp j)).trans (mul_le_mul_of_nonneg_left (hX_le_E₀ j) (hCp1_nn m)))
          calc _ ≤ 𝒜         (Cp1 m * E₀) := 𝒿                 hsq
            _ = 𝒜         (Cp1 m) * 𝒜         E₀ := 𝓈             (hCp1_nn m) E₀
        have hb_bd' : 𝒜         (∫ x, (J τ (fun y => pderiv j (pderiv m χ₁) y * u y) x) ^ 2) ≤
            𝒜         (Cp2 m j) * 𝒜         E₀ := by
          have hsq : ∫ x, (J τ (fun y => pderiv j (pderiv m χ₁) y * u y) x) ^ 2 ≤ Cp2 m j * E₀ :=
            (J_memLp_and_sq_le hτ (memLp_mul_smooth
              (pderiv_contDiff_top j (pderiv_contDiff_top m hχ₁_cd)).continuous
              (pderiv_hasCompactSupport j (pderiv_hasCompactSupport m hχ₁_cs)) hu_lp)).2.trans
              ((hCp2 m j hu_lp).trans (mul_le_mul_of_nonneg_left hu_le_E₀ (hCp2_nn m j)))
          calc _ ≤ 𝒜         (Cp2 m j * E₀) := 𝒿                 hsq
            _ = 𝒜         (Cp2 m j) * 𝒜         E₀ := 𝓈             (hCp2_nn m j) E₀
        calc 𝒜         (∫ x, (T6 m j x) ^ 2)
            ≤ 𝒜         (η ^ 2 * ∫ x, (J τ (fun y => pderiv m χ₁ y * X j y) x +
                J τ (fun y => pderiv j (pderiv m χ₁) y * u y) x) ^ 2) := 𝒿                 hsq_b
          _ = η * 𝒜         (∫ x, (J τ (fun y => pderiv m χ₁ y * X j y) x +
                J τ (fun y => pderiv j (pderiv m χ₁) y * u y) x) ^ 2) := by
              rw [𝓈             (sq_nonneg _), 𝓲            hη_nn]
          _ ≤ η * (𝒜         (∫ x, (J τ (fun y => pderiv m χ₁ y * X j y) x) ^ 2) +
                𝒜         (∫ x, (J τ (fun y => pderiv j (pderiv m χ₁) y * u y) x) ^ 2)) :=
              mul_le_mul_of_nonneg_left (sqrt_integral_add_sq_le ha_lp hb_lp) hη_nn
          _ ≤ η * (𝒜         (Cp1 m) * 𝒜         E₀ + 𝒜         (Cp2 m j) * 𝒜         E₀) :=
              mul_le_mul_of_nonneg_left (add_le_add ha_bd hb_bd') hη_nn
          _ = η * (𝒜         (Cp1 m) + 𝒜         (Cp2 m j)) * 𝒜         E₀ := by ring
      -- Apply L² triangle inequality across the 7 summands in hdecomp
      have hS2_lp : MemLp (fun x => ∑ m : Fin n, ∑ j : Fin n, T2 m j x) 2 volume := by
        simpa using memLp_finset_sum 𝒯           fun m _ =>
          (by simpa using memLp_finset_sum 𝒯           fun j _ => hT2_lp m j :
            MemLp (fun x => ∑ j : Fin n, T2 m j x) 2 volume)
      have hS3_lp : MemLp (fun x => ∑ m : Fin n, T3 m x) 2 volume := by
        simpa using memLp_finset_sum 𝒯           fun m _ => hT3_lp m
      have hS4_lp : MemLp (fun x => ∑ m : Fin n, T4 m x) 2 volume := by
        simpa using memLp_finset_sum 𝒯           fun m _ => hT4_lp m
      have hS5_lp : MemLp (fun x => ∑ m : Fin n, ∑ j : Fin n, T5 m j x) 2 volume := by
        simpa using memLp_finset_sum 𝒯           fun m _ =>
          (by simpa using memLp_finset_sum 𝒯           fun j _ => hT5_lp m j :
            MemLp (fun x => ∑ j : Fin n, T5 m j x) 2 volume)
      have hS6_lp : MemLp (fun x => ∑ m : Fin n, ∑ j : Fin n, T6 m j x) 2 volume := by
        simpa using memLp_finset_sum 𝒯           fun m _ =>
          (by simpa using memLp_finset_sum 𝒯           fun j _ => hT6_lp m j :
            MemLp (fun x => ∑ j : Fin n, T6 m j x) 2 volume)
      have hS2_bd : 𝒜         (∫ x, (∑ m : Fin n, ∑ j : Fin n, T2 m j x) ^ 2) ≤
          (∑ m : Fin n, ∑ j : Fin n, 𝒜         (Ca m j)) * 𝒜         E₀ := by
        calc _ ≤ ∑ m : Fin n, 𝒜         (∫ x, (∑ j : Fin n, T2 m j x) ^ 2) :=
              sqrt_integral_sum_sq_le 𝒯           fun m _ => by
                simpa using memLp_finset_sum 𝒯           fun j _ => hT2_lp m j
          _ ≤ ∑ m : Fin n, ∑ j : Fin n, 𝒜         (∫ x, (T2 m j x) ^ 2) :=
              𝒴                 fun m _ => sqrt_integral_sum_sq_le 𝒯           fun j _ => hT2_lp m j
          _ ≤ ∑ m : Fin n, ∑ j : Fin n, 𝒜         (Ca m j) * 𝒜         E₀ :=
              𝒴                 fun m _ => 𝒴                 fun j _ => hT2_bd m j
          _ = _ := by simp_rw [← 𝓂             ]
      have hS3_bd : 𝒜         (∫ x, (∑ m : Fin n, T3 m x) ^ 2) ≤
          (∑ m : Fin n, 𝒜         (Cp1 m)) * 𝒜         E₀ := by
        calc _ ≤ ∑ m : Fin n, 𝒜         (∫ x, (T3 m x) ^ 2) :=
              sqrt_integral_sum_sq_le 𝒯           fun m _ => hT3_lp m
          _ ≤ ∑ m : Fin n, 𝒜         (Cp1 m) * 𝒜         E₀ :=
              𝒴                 fun m _ => hT3_bd m
          _ = _ := by rw [← 𝓂             ]
      have hS4_bd : 𝒜         (∫ x, (∑ m : Fin n, T4 m x) ^ 2) ≤
          (∑ m : Fin n, 𝒜         (Cp2 m m)) * 𝒜         E₀ := by
        calc _ ≤ ∑ m : Fin n, 𝒜         (∫ x, (T4 m x) ^ 2) :=
              sqrt_integral_sum_sq_le 𝒯           fun m _ => hT4_lp m
          _ ≤ ∑ m : Fin n, 𝒜         (Cp2 m m) * 𝒜         E₀ :=
              𝒴                 fun m _ => hT4_bd m
          _ = _ := by rw [← 𝓂             ]
      have hS5_bd : 𝒜         (∫ x, (∑ m : Fin n, ∑ j : Fin n, T5 m j x) ^ 2) ≤
          (∑ m : Fin n, ∑ j : Fin n, 𝒜         (Cb m j * Cχ)) * 𝒜         E₀ := by
        calc _ ≤ ∑ m : Fin n, 𝒜         (∫ x, (∑ j : Fin n, T5 m j x) ^ 2) :=
              sqrt_integral_sum_sq_le 𝒯           fun m _ => by
                simpa using memLp_finset_sum 𝒯           fun j _ => hT5_lp m j
          _ ≤ ∑ m : Fin n, ∑ j : Fin n, 𝒜         (∫ x, (T5 m j x) ^ 2) :=
              𝒴                 fun m _ => sqrt_integral_sum_sq_le 𝒯           fun j _ => hT5_lp m j
          _ ≤ ∑ m : Fin n, ∑ j : Fin n, 𝒜         (Cb m j * Cχ) * 𝒜         E₀ :=
              𝒴                 fun m _ => 𝒴                 fun j _ => hT5_bd m j
          _ = _ := by simp_rw [← 𝓂             ]
      have hS6_bd : 𝒜         (∫ x, (∑ m : Fin n, ∑ j : Fin n, T6 m j x) ^ 2) ≤
          (∑ m : Fin n, ∑ j : Fin n, η * (𝒜         (Cp1 m) + 𝒜         (Cp2 m j))) * 𝒜         E₀ := by
        calc _ ≤ ∑ m : Fin n, 𝒜         (∫ x, (∑ j : Fin n, T6 m j x) ^ 2) :=
              sqrt_integral_sum_sq_le 𝒯           fun m _ => by
                simpa using memLp_finset_sum 𝒯           fun j _ => hT6_lp m j
          _ ≤ ∑ m : Fin n, ∑ j : Fin n, 𝒜         (∫ x, (T6 m j x) ^ 2) :=
              𝒴                 fun m _ => sqrt_integral_sum_sq_le 𝒯           fun j _ => hT6_lp m j
          _ ≤ ∑ m : Fin n, ∑ j : Fin n,
                η * (𝒜         (Cp1 m) + 𝒜         (Cp2 m j)) * 𝒜         E₀ :=
              𝒴                 fun m _ => 𝒴                 fun j _ => hT6_bd m j
          _ = _ := by simp_rw [← 𝓂             ]
      have hneg_b_eq : 𝒜         (∫ x : E n, (-(∑ m : Fin n, ∑ j : Fin n,
          b m j x * pderiv j (pderiv m v) x)) ^ 2) =
          𝒜         (∫ x : E n, (∑ m : Fin n, ∑ j : Fin n,
            b m j x * pderiv j (pderiv m v) x) ^ 2) := by
        congr 1; refine 𝒪                               (𝒞                           fun x => neg_sq _)
      have htri : 𝒜         (∫ x : E n, (Laplacian.laplacian v x) ^ 2) ≤
          ((n : ℝ) * η) * 𝒜         (∫ x : E n, (Laplacian.laplacian v x) ^ 2) +
            K_R * 𝒜         E₀ := by
        have hrew : (fun x : E n => (Laplacian.laplacian v x) ^ 2) = fun x =>
            ((((((-(∑ m : Fin n, ∑ j : Fin n, b m j x * pderiv j (pderiv m v) x)) + T1 x) +
              (∑ m : Fin n, ∑ j : Fin n, T2 m j x)) + (∑ m : Fin n, T3 m x)) +
              (∑ m : Fin n, T4 m x)) + (∑ m : Fin n, ∑ j : Fin n, T5 m j x) +
              (∑ m : Fin n, ∑ j : Fin n, T6 m j x)) ^ 2 := by
          ext x; rw [hdecomp x]
        conv_lhs => rw [hrew]
        have h0 : MemLp (fun x : E n => -(∑ m : Fin n, ∑ j : Fin n,
            b m j x * pderiv j (pderiv m v) x)) 2 volume := hb_main_lp.neg
        have h01 : MemLp (fun x : E n => (-(∑ m : Fin n, ∑ j : Fin n,
            b m j x * pderiv j (pderiv m v) x)) + T1 x) 2 volume := h0.add hT1_lp
        have h02 : MemLp (fun x : E n => ((-(∑ m : Fin n, ∑ j : Fin n,
            b m j x * pderiv j (pderiv m v) x)) + T1 x) +
            (∑ m : Fin n, ∑ j : Fin n, T2 m j x)) 2 volume := h01.add hS2_lp
        have h03 : MemLp (fun x : E n => (((-(∑ m : Fin n, ∑ j : Fin n,
            b m j x * pderiv j (pderiv m v) x)) + T1 x) +
            (∑ m : Fin n, ∑ j : Fin n, T2 m j x)) + (∑ m : Fin n, T3 m x)) 2 volume := h02.add hS3_lp
        have h04 : MemLp (fun x : E n => ((((-(∑ m : Fin n, ∑ j : Fin n,
            b m j x * pderiv j (pderiv m v) x)) + T1 x) +
            (∑ m : Fin n, ∑ j : Fin n, T2 m j x)) + (∑ m : Fin n, T3 m x)) +
            (∑ m : Fin n, T4 m x)) 2 volume := h03.add hS4_lp
        have h05 : MemLp (fun x : E n => (((((-(∑ m : Fin n, ∑ j : Fin n,
            b m j x * pderiv j (pderiv m v) x)) + T1 x) +
            (∑ m : Fin n, ∑ j : Fin n, T2 m j x)) + (∑ m : Fin n, T3 m x)) +
            (∑ m : Fin n, T4 m x)) + (∑ m : Fin n, ∑ j : Fin n, T5 m j x)) 2 volume := h04.add hS5_lp
        have t6 := sqrt_integral_add_sq_le h05 hS6_lp
        have t5 := sqrt_integral_add_sq_le h04 hS5_lp
        have t4 := sqrt_integral_add_sq_le h03 hS4_lp
        have t3 := sqrt_integral_add_sq_le h02 hS3_lp
        have t2 := sqrt_integral_add_sq_le h01 hS2_lp
        have t1 := sqrt_integral_add_sq_le h0 hT1_lp
        rw [hneg_b_eq] at t1
        have hchain : 𝒜         (∫ x : E n,
            ((((((-(∑ m : Fin n, ∑ j : Fin n, b m j x * pderiv j (pderiv m v) x)) + T1 x) +
              (∑ m : Fin n, ∑ j : Fin n, T2 m j x)) + (∑ m : Fin n, T3 m x)) +
              (∑ m : Fin n, T4 m x)) + (∑ m : Fin n, ∑ j : Fin n, T5 m j x) +
              (∑ m : Fin n, ∑ j : Fin n, T6 m j x)) ^ 2) ≤
            𝒜         (∫ x : E n, (∑ m : Fin n, ∑ j : Fin n, b m j x * pderiv j (pderiv m v) x) ^ 2) +
            𝒜         (∫ x : E n, (T1 x) ^ 2) +
            𝒜         (∫ x : E n, (∑ m : Fin n, ∑ j : Fin n, T2 m j x) ^ 2) +
            𝒜         (∫ x : E n, (∑ m : Fin n, T3 m x) ^ 2) +
            𝒜         (∫ x : E n, (∑ m : Fin n, T4 m x) ^ 2) +
            𝒜         (∫ x : E n, (∑ m : Fin n, ∑ j : Fin n, T5 m j x) ^ 2) +
            𝒜         (∫ x : E n, (∑ m : Fin n, ∑ j : Fin n, T6 m j x) ^ 2) :=
          t6.trans (add_le_add (t5.trans (add_le_add (t4.trans (add_le_add
            (t3.trans (add_le_add (t2.trans (add_le_add t1 le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
        have hbound_sum :
            𝒜         (∫ x : E n, (∑ m : Fin n, ∑ j : Fin n, b m j x * pderiv j (pderiv m v) x) ^ 2) +
            𝒜         (∫ x : E n, (T1 x) ^ 2) +
            𝒜         (∫ x : E n, (∑ m : Fin n, ∑ j : Fin n, T2 m j x) ^ 2) +
            𝒜         (∫ x : E n, (∑ m : Fin n, T3 m x) ^ 2) +
            𝒜         (∫ x : E n, (∑ m : Fin n, T4 m x) ^ 2) +
            𝒜         (∫ x : E n, (∑ m : Fin n, ∑ j : Fin n, T5 m j x) ^ 2) +
            𝒜         (∫ x : E n, (∑ m : Fin n, ∑ j : Fin n, T6 m j x) ^ 2) ≤
            ((n : ℝ) * η) * 𝒜         (∫ x : E n, (Laplacian.laplacian v x) ^ 2) +
            𝒜         Cwχ * 𝒜         E₀ +
            (∑ m : Fin n, ∑ j : Fin n, 𝒜         (Ca m j)) * 𝒜         E₀ +
            (∑ m : Fin n, 𝒜         (Cp1 m)) * 𝒜         E₀ +
            (∑ m : Fin n, 𝒜         (Cp2 m m)) * 𝒜         E₀ +
            (∑ m : Fin n, ∑ j : Fin n, 𝒜         (Cb m j * Cχ)) * 𝒜         E₀ +
            (∑ m : Fin n, ∑ j : Fin n, η * (𝒜         (Cp1 m) + 𝒜         (Cp2 m j))) * 𝒜         E₀ :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (add_le_add hb_main_bd hT1_bd) hS2_bd) hS3_bd) hS4_bd) hS5_bd) hS6_bd
        have hKR_mul : K_R * 𝒜         E₀ =
            𝒜         Cwχ * 𝒜         E₀ +
            (∑ m : Fin n, ∑ j : Fin n, 𝒜         (Ca m j)) * 𝒜         E₀ +
            (∑ m : Fin n, 𝒜         (Cp1 m)) * 𝒜         E₀ +
            (∑ m : Fin n, 𝒜         (Cp2 m m)) * 𝒜         E₀ +
            (∑ m : Fin n, ∑ j : Fin n, 𝒜         (Cb m j * Cχ)) * 𝒜         E₀ +
            (∑ m : Fin n, ∑ j : Fin n, η * (𝒜         (Cp1 m) + 𝒜         (Cp2 m j))) * 𝒜         E₀ := by
          dsimp only [K_R]; ring
        refine (hchain.trans hbound_sum).trans (le_of_eq ?_)
        rw [hKR_mul]
        simp only [add_assoc]
      have hlap_nn : 0 ≤ 𝒜         (∫ x : E n, (Laplacian.laplacian v x) ^ 2) := 𝒳                _
      nlinarith
    -- Now bound ‖pderiv k (J τ (χ₁ * X i))‖₂ via hpd_X and sum_integral_pderiv2_sq
    have hki_lp : MemLp (pderiv k (J τ (fun y => χ₁ y * X i y))) 2 volume := by
      have ha := (J_memLp_and_sq_le hτ (memLp_mul_smooth (pderiv_contDiff_top i hχ₁_cd).continuous
        (pderiv_hasCompactSupport i hχ₁_cs) (hX_lp k))).1
      have hb := (J_memLp_and_sq_le hτ (memLp_mul_smooth
        (pderiv_contDiff_top k (pderiv_contDiff_top i hχ₁_cd)).continuous
        (pderiv_hasCompactSupport k (pderiv_hasCompactSupport i hχ₁_cs)) hu_lp)).1
      exact ((hp2_lp k i).sub (ha.add hb)).ae_eq (𝒞                           fun x => (hpd_X i k x).symm)
    refine ⟨hki_lp, ?_⟩
    have hle_lap : ∫ x : E n, (pderiv k (pderiv i v) x) ^ 2 ≤
        ∫ x : E n, (Laplacian.laplacian v x) ^ 2 := by
      rw [← sum_integral_pderiv2_sq hv_cd hv_cs]
      have h1 : ∫ x : E n, (pderiv k (pderiv i v) x) ^ 2 ≤
          ∑ j : Fin n, ∫ x : E n, (pderiv k (pderiv j v) x) ^ 2 :=
        𝓌                    (f := fun j : Fin n => ∫ x : E n, (pderiv k (pderiv j v) x) ^ 2)
          (fun j _ => 𝒢                             fun _ => sq_nonneg _) (𝓚               i)
      have h2 : (∑ j : Fin n, ∫ x : E n, (pderiv k (pderiv j v) x) ^ 2) ≤
          ∑ m : Fin n, ∑ j : Fin n, ∫ x : E n, (pderiv m (pderiv j v) x) ^ 2 :=
        𝓌                    (f := fun m : Fin n => ∑ j : Fin n, ∫ x : E n, (pderiv m (pderiv j v) x) ^ 2)
          (fun m _ => 𝒲                 fun _ _ =>
            𝒢                             fun _ => sq_nonneg _) (𝓚               k)
      exact h1.trans h2
    have ha_lp := (J_memLp_and_sq_le hτ (memLp_mul_smooth (pderiv_contDiff_top i hχ₁_cd).continuous
      (pderiv_hasCompactSupport i hχ₁_cs) (hX_lp k))).1
    have hb_lp := (J_memLp_and_sq_le hτ (memLp_mul_smooth
      (pderiv_contDiff_top k (pderiv_contDiff_top i hχ₁_cd)).continuous
      (pderiv_hasCompactSupport k (pderiv_hasCompactSupport i hχ₁_cs)) hu_lp)).1
    have hsqrt_le : 𝒜         (∫ x : E n, (pderiv k (J τ (fun y => χ₁ y * X i y)) x) ^ 2) ≤
        M_coeff * 𝒜         E₀ := by
      have hrew : (fun x : E n => (pderiv k (J τ (fun y => χ₁ y * X i y)) x) ^ 2) =
          fun x => (pderiv k (pderiv i v) x +
            (-(J τ (fun y => pderiv i χ₁ y * X k y) x) +
             -(J τ (fun y => pderiv k (pderiv i χ₁) y * u y) x))) ^ 2 := by
        ext x; rw [hpd_X i k x]; ring
      rw [hrew]
      have ha_neg : MemLp (fun x : E n => -(J τ (fun y => pderiv i χ₁ y * X k y) x)) 2 volume := ha_lp.neg
      have hb_neg : MemLp (fun x : E n => -(J τ (fun y => pderiv k (pderiv i χ₁) y * u y) x)) 2 volume := hb_lp.neg
      have t1 := sqrt_integral_add_sq_le (hp2_lp k i) (ha_neg.add hb_neg)
      have t2 := sqrt_integral_add_sq_le ha_neg hb_neg
      have hneg_a : ∫ x : E n, (-(J τ (fun y => pderiv i χ₁ y * X k y) x)) ^ 2 =
          ∫ x : E n, (J τ (fun y => pderiv i χ₁ y * X k y) x) ^ 2 :=
        𝒪                               (𝒞                           fun _ => neg_sq _)
      have hneg_b : ∫ x : E n, (-(J τ (fun y => pderiv k (pderiv i χ₁) y * u y) x)) ^ 2 =
          ∫ x : E n, (J τ (fun y => pderiv k (pderiv i χ₁) y * u y) x) ^ 2 :=
        𝒪                               (𝒞                           fun _ => neg_sq _)
      rw [hneg_a, hneg_b] at t2
      have ha_bd : 𝒜         (∫ x, (J τ (fun y => pderiv i χ₁ y * X k y) x) ^ 2) ≤
          𝒜         (Cp1 i) * 𝒜         E₀ := by
        have hsq : ∫ x, (J τ (fun y => pderiv i χ₁ y * X k y) x) ^ 2 ≤ Cp1 i * E₀ :=
          (J_memLp_and_sq_le hτ (memLp_mul_smooth (pderiv_contDiff_top i hχ₁_cd).continuous
            (pderiv_hasCompactSupport i hχ₁_cs) (hX_lp k))).2.trans
            ((hCp1 i (hX_lp k)).trans (mul_le_mul_of_nonneg_left (hX_le_E₀ k) (hCp1_nn i)))
        calc _ ≤ 𝒜         (Cp1 i * E₀) := 𝒿                 hsq
          _ = 𝒜         (Cp1 i) * 𝒜         E₀ := 𝓈             (hCp1_nn i) E₀
      have hb_bd' : 𝒜         (∫ x, (J τ (fun y => pderiv k (pderiv i χ₁) y * u y) x) ^ 2) ≤
          𝒜         (Cp2 i k) * 𝒜         E₀ := by
        have hsq : ∫ x, (J τ (fun y => pderiv k (pderiv i χ₁) y * u y) x) ^ 2 ≤ Cp2 i k * E₀ :=
          (J_memLp_and_sq_le hτ (memLp_mul_smooth
            (pderiv_contDiff_top k (pderiv_contDiff_top i hχ₁_cd)).continuous
            (pderiv_hasCompactSupport k (pderiv_hasCompactSupport i hχ₁_cs)) hu_lp)).2.trans
            ((hCp2 i k hu_lp).trans (mul_le_mul_of_nonneg_left hu_le_E₀ (hCp2_nn i k)))
        calc _ ≤ 𝒜         (Cp2 i k * E₀) := 𝒿                 hsq
          _ = 𝒜         (Cp2 i k) * 𝒜         E₀ := 𝓈             (hCp2_nn i k) E₀
      have hCp1_le : 𝒜         (Cp1 i) ≤ ∑ m : Fin n, 𝒜         (Cp1 m) :=
        𝓌                    (fun _ _ => 𝒳                _) (𝓚               i)
      have hCp2_le : 𝒜         (Cp2 i k) ≤ ∑ m : Fin n, ∑ l : Fin n, 𝒜         (Cp2 m l) :=
        (𝓌                    (fun _ _ => 𝒳                _) (𝓚               k)).trans
          (𝓌                    (fun _ _ => 𝒲                 fun _ _ => 𝒳                _) (𝓚               i))
      have h1 : 𝒜         (∫ x, (pderiv k (pderiv i v) x) ^ 2) ≤ 2 * K_R * 𝒜         E₀ :=
        (𝒿                 hle_lap).trans hlap_bd
      have hcomb : 𝒜         (∫ x : E n, (pderiv k (pderiv i v) x +
          (-(J τ (fun y => pderiv i χ₁ y * X k y) x) +
           -(J τ (fun y => pderiv k (pderiv i χ₁) y * u y) x))) ^ 2) ≤
          2 * K_R * 𝒜         E₀ + (𝒜         (Cp1 i) * 𝒜         E₀ +
            𝒜         (Cp2 i k) * 𝒜         E₀) :=
        t1.trans (add_le_add h1 (t2.trans (add_le_add ha_bd hb_bd')))
      have hM_eq : M_coeff * 𝒜         E₀ =
          2 * K_R * 𝒜         E₀ + (∑ m : Fin n, 𝒜         (Cp1 m)) * 𝒜         E₀ +
          (∑ m : Fin n, ∑ l : Fin n, 𝒜         (Cp2 m l)) * 𝒜         E₀ := by
        dsimp only [M_coeff, K_p]; ring
      have h1' : 𝒜         (Cp1 i) * 𝒜         E₀ ≤ (∑ m : Fin n, 𝒜         (Cp1 m)) * 𝒜         E₀ :=
        mul_le_mul_of_nonneg_right hCp1_le (𝒳                E₀)
      have h2' : 𝒜         (Cp2 i k) * 𝒜         E₀ ≤
          (∑ m : Fin n, ∑ l : Fin n, 𝒜         (Cp2 m l)) * 𝒜         E₀ :=
        mul_le_mul_of_nonneg_right hCp2_le (𝒳                E₀)
      linarith
    have hnn_l : 0 ≤ 𝒜         (∫ x : E n, (pderiv k (J τ (fun y => χ₁ y * X i y)) x) ^ 2) :=
      𝒳                _
    have hnn_r : 0 ≤ M_coeff * 𝒜         E₀ := mul_nonneg hMc_nn (𝒳                E₀)
    calc ∫ x : E n, (pderiv k (J τ (fun y => χ₁ y * X i y)) x) ^ 2
        = (𝒜         (∫ x : E n, (pderiv k (J τ (fun y => χ₁ y * X i y)) x) ^ 2)) ^ 2 :=
          (𝓐            (𝒢                             fun _ => sq_nonneg _)).symm
      _ ≤ (M_coeff * 𝒜         E₀) ^ 2 := sq_le_sq' (by linarith) hsqrt_le
  -- Extract weak derivatives h k i via exists_weak_pderiv_of_moll_L2_bound
  have hex_h : ∀ k i : Fin n, ∃ hki : E n → ℝ, MemLp hki 2 volume ∧
      ∫ x : E n, (hki x) ^ 2 ≤ M_coeff ^ 2 * E₀ ∧
      ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x : E n, hki x * φ x = -(∫ x : E n, (χ₁ x * X i x) * pderiv k φ x) := by
    intro k i
    have hχX := memLp_mul_smooth hχ₁_cd.continuous hχ₁_cs (hX_lp i)
    obtain ⟨hki, hlp, hbd, hweak⟩ := exists_weak_pderiv_of_moll_L2_bound k hχX
      (M := M_coeff * 𝒜         E₀) (τ₀ := 1) (mul_nonneg hMc_nn (𝒳                E₀))
      one_pos (fun τ hτ _ => h_unif k i τ hτ)
    refine ⟨hki, hlp, ?_, hweak⟩
    rw [mul_pow, 𝓐            hE₀_nn] at hbd
    exact hbd
  choose h hh_lp hh_bd hh_weak using hex_h
  exact ⟨h, hh_lp, hh_bd, hh_weak⟩

lemma sqrt_sum_integral_add_sq_le {n : ℕ} {f g : Fin n → E n → ℝ}
    (hf : ∀ k, MemLp (f k) 2 volume) (hg : ∀ k, MemLp (g k) 2 volume) :
    𝒜         (∑ k : Fin n, ∫ x : E n, (f k x + g k x) ^ 2) ≤
      𝒜         (∑ k : Fin n, ∫ x : E n, (f k x) ^ 2) +
      𝒜         (∑ k : Fin n, ∫ x : E n, (g k x) ^ 2) := by
  let a : Fin n → ℝ := fun k => 𝒜         (∫ x : E n, (f k x) ^ 2)
  let b : Fin n → ℝ := fun k => 𝒜         (∫ x : E n, (g k x) ^ 2)
  have ha_sq : ∀ k, (a k) ^ 2 = ∫ x : E n, (f k x) ^ 2 := fun k =>
    𝓐            (𝒢                             fun _ => sq_nonneg _)
  have hb_sq : ∀ k, (b k) ^ 2 = ∫ x : E n, (g k x) ^ 2 := fun k =>
    𝓐            (𝒢                             fun _ => sq_nonneg _)
  have hterm : ∀ k, ∫ x : E n, (f k x + g k x) ^ 2 ≤ (a k + b k) ^ 2 := by
    intro k
    have h1 := sqrt_integral_add_sq_le (hf k) (hg k)
    calc ∫ x : E n, (f k x + g k x) ^ 2
        = (𝒜         (∫ x : E n, (f k x + g k x) ^ 2)) ^ 2 :=
          (𝓐            (𝒢                             fun _ => sq_nonneg _)).symm
      _ ≤ (a k + b k) ^ 2 :=
          sq_le_sq' (by linarith [𝒳                (∫ x : E n, (f k x + g k x) ^ 2),
            𝒳                (∫ x : E n, (f k x) ^ 2), 𝒳                (∫ x : E n, (g k x) ^ 2)]) h1
  have hcs : (∑ k : Fin n, a k * b k) ^ 2 ≤ (∑ k : Fin n, (a k) ^ 2) * (∑ k : Fin n, (b k) ^ 2) :=
    𝖋                              𝒯           a b
  have hcs_sqrt : ∑ k : Fin n, a k * b k ≤
      𝒜         (∑ k : Fin n, (a k) ^ 2) * 𝒜         (∑ k : Fin n, (b k) ^ 2) := by
    rw [← 𝓈             (𝒲                 fun _ _ => sq_nonneg _)]
    exact 𝖘                     hcs
  have hsum_le : ∑ k : Fin n, ∫ x : E n, (f k x + g k x) ^ 2 ≤
      (𝒜         (∑ k : Fin n, ∫ x : E n, (f k x) ^ 2) +
       𝒜         (∑ k : Fin n, ∫ x : E n, (g k x) ^ 2)) ^ 2 := by
    have hA : (𝒜         (∑ k : Fin n, ∫ x : E n, (f k x) ^ 2)) ^ 2 = ∑ k : Fin n, (a k) ^ 2 := by
      simp_rw [ha_sq]; exact 𝓐            (𝒲                 fun _ _ => 𝒢                             fun _ => sq_nonneg _)
    have hB : (𝒜         (∑ k : Fin n, ∫ x : E n, (g k x) ^ 2)) ^ 2 = ∑ k : Fin n, (b k) ^ 2 := by
      simp_rw [hb_sq]; exact 𝓐            (𝒲                 fun _ _ => 𝒢                             fun _ => sq_nonneg _)
    have hcross : 𝒜         (∑ k : Fin n, (a k) ^ 2) * 𝒜         (∑ k : Fin n, (b k) ^ 2) =
        𝒜         (∑ k : Fin n, ∫ x : E n, (f k x) ^ 2) *
        𝒜         (∑ k : Fin n, ∫ x : E n, (g k x) ^ 2) := by
      simp_rw [ha_sq, hb_sq]
    calc ∑ k : Fin n, ∫ x : E n, (f k x + g k x) ^ 2
        ≤ ∑ k : Fin n, (a k + b k) ^ 2 := 𝒴                 fun k _ => hterm k
      _ = (∑ k : Fin n, (a k) ^ 2) + 2 * (∑ k : Fin n, a k * b k) + ∑ k : Fin n, (b k) ^ 2 := by
          simp_rw [add_sq, 𝓗                     , 𝓆             ]
          congr 1; congr 1
          refine 𝒬                rfl fun k _ => by ring
      _ ≤ (∑ k : Fin n, (a k) ^ 2) +
          2 * (𝒜         (∑ k : Fin n, (a k) ^ 2) * 𝒜         (∑ k : Fin n, (b k) ^ 2)) +
          ∑ k : Fin n, (b k) ^ 2 := by linarith
      _ = _ := by rw [hcross, ← hA, ← hB]; ring
  calc 𝒜         (∑ k : Fin n, ∫ x : E n, (f k x + g k x) ^ 2)
      ≤ 𝒜         ((𝒜         (∑ k : Fin n, ∫ x : E n, (f k x) ^ 2) +
          𝒜         (∑ k : Fin n, ∫ x : E n, (g k x) ^ 2)) ^ 2) := 𝒿                 hsum_le
    _ = _ := 𝓲            (add_nonneg (𝒳                _) (𝒳                _))

lemma memLp_and_normSq_of_moll_bound {n : ℕ} (hn : 6 < n) {f : E n → ℝ}
    (hf : MemLp f 2 volume) {R : ℝ} (hR_nn : 0 ≤ R)
    (hbd : ∀ τ : ℝ, 0 < τ →
      OMA.S_mo_68893.normSq volume (OMA.S_mo_68893.critical n) (J τ f) ≤ R) :
    MemLp f (𝒥              (OMA.S_mo_68893.critical n)) volume ∧
    OMA.S_mo_68893.normSq volume (OMA.S_mo_68893.critical n) f ≤ R := by
  set q : ℝ := OMA.S_mo_68893.critical n
  have hn_gt6 : (6 : ℝ) < n := 𝕲.mpr           hn
  have hq_pos : 0 < q := by dsimp [q, OMA.S_mo_68893.critical]; exact div_pos (by linarith) (by linarith)
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k => one_div_pos.mpr (𝔡                    k)
  -- J (δ k) f → f in L² implies convergence in measure, hence a.e. along a subsequence
  have htend_sq := J_tendsto_L2 hf
  have htend_lp : Tendsto (fun k : ℕ => eLpNorm (fun x => J (δ k) f x - f x) 2 volume)
      atTop (nhds 0) := by
    have hrew : ∀ k : ℕ, eLpNorm (fun x => J (δ k) f x - f x) 2 volume =
        𝒥              (𝒜         (∫ x : E n, (J (δ k) f x - f x) ^ 2)) := by
      intro k
      have hdiff_lp : MemLp (fun x => J (δ k) f x - f x) 2 volume :=
        (J_memLp_and_sq_le (hδ_pos k) hf).1.sub hf
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      simp only [𝔚                   , one_div]
      rw [𝕏                , one_div,
        ← 𝒻                             (𝒢                             fun _ => sq_nonneg _) (by norm_num)]
      congr 1
      rw [𝒶                                                
        (by simpa [𝒩               , sq_abs] using hdiff_lp.integrable_sq)
        (𝒞                           fun _ => sq_nonneg _)]
      refine 𝒹                             fun x => ?_
      rw [𝓭                       , 𝒻                             (abs_nonneg _) (by norm_num),
        𝔃            , sq_abs]
    simp_rw [hrew]
    have hsqrt0 : Tendsto (fun k : ℕ => 𝒜         (∫ x : E n, (J (δ k) f x - f x) ^ 2))
        atTop (nhds 0) := by
      have h := htend_sq.sqrt
      rw [𝖔             ] at h
      exact h
    rw [← 𝕷                  ]
    exact (𝔯.tendsto                         0).comp hsqrt0
  have htend_meas : TendstoInMeasure volume (fun k : ℕ => J (δ k) f) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun k => (J_memLp_and_sq_le (hδ_pos k) hf).1.aestronglyMeasurable)
      hf.aestronglyMeasurable htend_lp
  obtain ⟨ns, _, hae_tend⟩ := htend_meas.exists_seq_tendsto_ae
  -- Bound each lintegral by ENNReal.ofReal (R ^ (q / 2))
  have hlint_bd : ∀ k : ℕ, ∫⁻ x : E n, 𝒥              (|J (δ (ns k)) f x| ^ q) ≤
      𝒥              (R ^ (q / 2)) := by
    intro k
    have hτ := hδ_pos (ns k)
    have hJk := hbd (δ (ns k)) hτ
    have hJk_nonneg : 0 ≤ ∫ x : E n, |J (δ (ns k)) f x| ^ q :=
      𝒢                             fun _ => 𝒾                (abs_nonneg _) q
    have hpow : ∫ x : E n, |J (δ (ns k)) f x| ^ q ≤ R ^ (q / 2) := by
      have h1 : ((∫ x : E n, |J (δ (ns k)) f x| ^ q) ^ (2 / q)) ^ (q / 2) ≤ R ^ (q / 2) :=
        𝓪                 (𝒾                hJk_nonneg _) hJk (by positivity)
      rw [← 𝓦             hJk_nonneg, show (2 / q) * (q / 2) = 1 by field_simp, 𝔳            ] at h1
      exact h1
    -- Need Integrable (|J τ f|^q) — actually J τ f is C^∞ AND bounded + in L² so |J τ f|^q is integrable!
    -- Wait: |J τ f x| ≤ ‖moll τ‖₂ * ‖f‖₂ = M_τ, and q > 2, so |J τ f x|^q ≤ M_τ^{q-2} * |J τ f x|^2!
    have hJ_cont : Continuous (J (δ (ns k)) f) :=
      (J_contDiff_top hτ (hf.locallyIntegrable (by norm_num))).continuous
    have hJ_lp2 : MemLp (J (δ (ns k)) f) 2 volume := (J_memLp_and_sq_le hτ hf).1
    have hJ_sup : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E n, |J (δ (ns k)) f x| ≤ M := by
      have hm_lp : MemLp (moll (n := n) (δ (ns k))) 2 volume :=
        (moll_contDiff _).continuous.memLp_of_hasCompactSupport (moll_hasCompactSupport hτ)
      set Mm := 𝒜         (∫ z : E n, (moll (n := n) (δ (ns k)) z) ^ 2)
      set Mf := 𝒜         (∫ y : E n, (f y) ^ 2)
      refine ⟨Mm * Mf, mul_nonneg (𝒳                _) (𝒳                _), fun x => ?_⟩
      have hmx_lp : MemLp (fun y : E n => moll (δ (ns k)) (x - y)) 2 volume := by
        have hmp : MeasurePreserving (fun y : E n => x - y) volume volume :=
          Measure.measurePreserving_sub_left volume x
        exact hm_lp.comp_measurePreserving hmp
      have hinner : inner ℝ (hmx_lp.toLp (fun y => moll (δ (ns k)) (x - y))) (hf.toLp f) =
          J (δ (ns k)) f x := by
        rw [L2.inner_def]
        refine 𝒪                               ?_
        filter_upwards [hmx_lp.coeFn_toLp, hf.coeFn_toLp] with y hy1 hy2
        simp [hy1, hy2, mul_comm]
      have hnorm_m : ‖hmx_lp.toLp (fun y => moll (δ (ns k)) (x - y))‖ = Mm := by
        have hsq : ‖hmx_lp.toLp (fun y => moll (δ (ns k)) (x - y))‖ ^ 2 =
            ∫ z : E n, (moll (n := n) (δ (ns k)) z) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have h1 : ∫ y : E n, inner ℝ (hmx_lp.toLp (fun y => moll (δ (ns k)) (x - y)) y)
              (hmx_lp.toLp (fun y => moll (δ (ns k)) (x - y)) y) =
              ∫ y : E n, (moll (δ (ns k)) (x - y)) ^ 2 := by
            refine 𝒪                               ?_
            filter_upwards [hmx_lp.coeFn_toLp] with y hy
            simp [hy, sq]
          rw [h1]
          exact 𝓅                                       (fun z => (moll (δ (ns k)) z) ^ 2) volume x
        dsimp only [Mm]
        rw [← hsq, 𝓲            (norm_nonneg _)]
      have hnorm_f : ‖hf.toLp f‖ = Mf := by
        have hsq : ‖hf.toLp f‖ ^ 2 = ∫ y : E n, (f y) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine 𝒪                               ?_
          filter_upwards [hf.coeFn_toLp] with y hy
          simp [hy, sq]
        dsimp only [Mf]
        rw [← hsq, 𝓲            (norm_nonneg _)]
      calc |J (δ (ns k)) f x|
          = |inner ℝ (hmx_lp.toLp (fun y => moll (δ (ns k)) (x - y))) (hf.toLp f)| := by rw [hinner]
        _ ≤ ‖hmx_lp.toLp (fun y => moll (δ (ns k)) (x - y))‖ * ‖hf.toLp f‖ := abs_real_inner_le_norm _ _
        _ = Mm * Mf := by rw [hnorm_m, hnorm_f]
    obtain ⟨M, hM_nn, hM_bd⟩ := hJ_sup
    have hq_gt2 : 2 < q := by dsimp [q, OMA.S_mo_68893.critical]; rw [lt_div_iff₀ (by linarith)]; linarith
    have hint_q : Integrable (fun x : E n => |J (δ (ns k)) f x| ^ q) volume := by
      have hsq_int : Integrable (fun x : E n => (J (δ (ns k)) f x) ^ 2) volume := by
        simpa [𝒩               , sq_abs] using hJ_lp2.integrable_sq
      refine (hsq_int.const_mul (M ^ (q - 2))).mono'
        (hJ_cont.abs.rpow_const (fun _ => Or.inr hq_pos.le)).aestronglyMeasurable ?_
      refine 𝒞                           fun x => ?_
      rw [𝒩               , abs_of_nonneg (𝒾                (abs_nonneg _) q)]
      by_cases hx0 : J (δ (ns k)) f x = 0
      · simp [hx0, 𝓙              hq_pos.ne']
      · have habs_pos : 0 < |J (δ (ns k)) f x| := abs_pos.mpr hx0
        have hsplit : |J (δ (ns k)) f x| ^ q = |J (δ (ns k)) f x| ^ (q - 2) * (J (δ (ns k)) f x) ^ 2 := by
          rw [← sq_abs, ← 𝓣                 |J (δ (ns k)) f x| 2, ← 𝔴             habs_pos]
          congr 1; norm_num
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right
          (𝓪                 (abs_nonneg _) (hM_bd x) (by linarith)) (sq_nonneg _)
    rw [← 𝒶                                                 hint_q
      (𝒞                           fun _ => 𝒾                (abs_nonneg _) q)]
    exact 𝔱                        hpow
  -- Fatou's lemma
  have hfatou : ∫⁻ x : E n, 𝒥              (|f x| ^ q) ≤ 𝒥              (R ^ (q / 2)) := by
    have hae_eq : (fun x : E n => 𝒥              (|f x| ^ q)) =ᵐ[volume]
        fun x => liminf (fun k : ℕ => 𝒥              (|J (δ (ns k)) f x| ^ q)) atTop := by
      filter_upwards [hae_tend] with x hx
      have ht : Tendsto (fun k : ℕ => 𝒥              (|J (δ (ns k)) f x| ^ q)) atTop
          (nhds (𝒥              (|f x| ^ q))) :=
        (𝔯.tendsto                         _).comp ((hx.abs).rpow_const (Or.inr hq_pos.le))
      exact ht.liminf_eq.symm
    rw [𝕤                                hae_eq]
    have hmeas_k : ∀ k : ℕ, Measurable (fun x : E n => 𝒥              (|J (δ (ns k)) f x| ^ q)) := fun k =>
      𝔈.comp                        
        (((J_contDiff_top (hδ_pos (ns k)) (hf.locallyIntegrable (by norm_num))).continuous.abs.rpow_const
          (fun _ => Or.inr hq_pos.le)).measurable)
    refine (𝕢                                 hmeas_k).trans ?_
    exact liminf_le_of_frequently_le' (Filter.Frequently.of_forall hlint_bd)
  have hmem_q : MemLp f (𝒥              q) volume := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by simp [hq_pos]) (by simp)]
    simp only [𝓒                     hq_pos.le, one_div]
    have hrew : (∫⁻ x : E n, ‖f x‖ₑ ^ q) = ∫⁻ x : E n, 𝒥              (|f x| ^ q) := by
      refine 𝒹                             fun x => ?_
      rw [𝓭                       , 𝒻                             (abs_nonneg _) hq_pos.le]
    rw [hrew]
    calc (∫⁻ x : E n, 𝒥              (|f x| ^ q)) ^ q⁻¹
        ≤ (𝒥              (R ^ (q / 2))) ^ q⁻¹ := 𝔛                    hfatou (by positivity)
      _ < ⊤ := 𝔨                             (by positivity) 𝔖                    
  refine ⟨hmem_q, ?_⟩
  have hint_fq : Integrable (fun x : E n => |f x| ^ q) volume := by
    have haesm : AEStronglyMeasurable (fun x : E n => |f x| ^ q) volume :=
      (continuous_abs.rpow_const (fun _ => Or.inr hq_pos.le)).comp_aestronglyMeasurable
        hf.aestronglyMeasurable
    refine ⟨haesm, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : (∫⁻ x : E n, ‖|f x| ^ q‖ₑ) = ∫⁻ x : E n, 𝒥              (|f x| ^ q) := by
      refine 𝒹                             fun x => ?_
      rw [𝖚                    (𝒾                (abs_nonneg _) q)]
    rw [hrew]
    exact hfatou.trans_lt 𝔗                    
  have hint_le : ∫ x : E n, |f x| ^ q ≤ R ^ (q / 2) := by
    rw [← 𝓢                            (𝒾                hR_nn _),
      𝒶                                                 hint_fq
        (𝒞                           fun _ => 𝒾                (abs_nonneg _) q)]
    exact hfatou
  dsimp only [OMA.S_mo_68893.normSq]
  calc (∫ x : E n, |f x| ^ q) ^ (2 / q)
      ≤ (R ^ (q / 2)) ^ (2 / q) :=
        𝓪                 (𝒢                             fun _ => 𝒾                (abs_nonneg _) q)
          hint_le (by positivity)
    _ = R := by rw [← 𝓦             hR_nn, show (q / 2) * (2 / q) = 1 by field_simp, 𝔳            ]

/-- Helper: differentiating `J τ (ψ * X i)` when `χ₁ = 1` on `tsupport ψ` and `h k i = ∂_k (χ₁ * X i)`. -/
lemma pderiv_J_mul_X_of_H2 {n : ℕ} (k i : Fin n) {τ : ℝ} (hτ : 0 < τ)
    {ψ χ₁ Xi hki : E n → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hψ_one : ∀ y ∈ tsupport ψ, χ₁ y = 1)
    (hXi_lp : MemLp Xi 2 volume) (hhki_lp : MemLp hki 2 volume)
    (hh_weak : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x : E n, hki x * φ x = -(∫ x : E n, (χ₁ x * Xi x) * pderiv k φ x))
    (x : E n) :
    pderiv k (J τ (fun y => ψ y * Xi y)) x =
      J τ (fun y => ψ y * hki y) x + J τ (fun y => pderiv k ψ y * Xi y) x := by
  have hχX_lp := memLp_mul_smooth hχ₁_cd.continuous hχ₁_cs hXi_lp
  have heq1 : (fun y : E n => ψ y * Xi y) = fun y => ψ y * (χ₁ y * Xi y) := by
    ext y
    by_cases hy : y ∈ tsupport ψ
    · rw [hψ_one y hy]; ring
    · have h0 : ψ y = 0 := by by_contra hne; exact hy (subset_tsupport ψ hne)
      simp [h0]
  have heq2 : (fun y : E n => pderiv k ψ y * Xi y) = fun y => pderiv k ψ y * (χ₁ y * Xi y) := by
    ext y
    by_cases hy : y ∈ tsupport ψ
    · rw [hψ_one y hy]; ring
    · have h0 : pderiv k ψ y = 0 := by
        by_contra hne; exact hy (tsupport_pderiv_subset k (subset_tsupport _ hne))
      simp [h0]
  rw [heq1, heq2]
  exact pderiv_J_mul_smooth (B := 𝕚       ) k hτ hχX_lp hhki_lp
    (fun φ hcd hcs _ => hh_weak φ hcd hcs) hψ_cd hψ_cs (Set.subset_univ _) x

/-- Exact pointwise decomposition of `pderiv k (Laplacian.laplacian (J τ (χ * u)))`. -/
lemma mollified_pderiv_laplacian_eq {n : ℕ} {B : Set (E n)} {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin n → Fin n → E n → ℝ} {w χ χ₁ u d : E n → ℝ}
    {X Y : Fin n → E n → ℝ} {h : Fin n → Fin n → E n → ℝ}
    (ha_cd : ∀ i j, ContDiff ℝ ∞ (a i j)) (ha_cs : ∀ i j, HasCompactSupport (a i j))
    (hb_cd : ∀ i j, ContDiff ℝ ∞ (b i j)) (hb_cs : ∀ i j, HasCompactSupport (b i j))
    (hab : ∀ i j y, y ∈ tsupport χ₁ → a i j y = (if i = j then (1 : ℝ) else 0) + b i j y)
    (hw_cd : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ B)
    (hχ_one : ∀ y ∈ tsupport χ, χ₁ y = 1)
    (hu_lp : MemLp u 2 volume) (hd_lp : MemLp d 2 volume)
    (hX_lp : ∀ i, MemLp (X i) 2 volume) (hY_lp : ∀ i, MemLp (Y i) 2 volume)
    (hh_lp : ∀ k i, MemLp (h k i) 2 volume)
    (hu_weak : ∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∫ y : E n, X i y * φ y = -(∫ y : E n, u y * pderiv i φ y))
    (hd_weak : ∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∫ y : E n, Y i y * φ y = -(∫ y : E n, d y * pderiv i φ y))
    (hpde : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∫ y : E n, w y * d y * ψ y =
        ∫ y : E n, ∑ i : Fin n, ∑ j : Fin n, a i j y * X i y * pderiv j ψ y)
    (hh_weak : ∀ k i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x : E n, h k i x * φ x = -(∫ x : E n, (χ₁ x * X i x) * pderiv k φ x))
    (k : Fin n) (x : E n) :
    let v := J τ (fun y => χ y * u y)
    pderiv k (Laplacian.laplacian v) x +
      (∑ i : Fin n, ∑ j : Fin n, b i j x * pderiv j (pderiv k (pderiv i v)) x) =
      -(J τ (fun y => w y * χ y * Y k y) x) -
      J τ (fun y => pderiv k (fun z => w z * χ z) y * d y) x +
      (∑ i : Fin n, ∑ j : Fin n,
        (J τ (fun y => (a i j y * pderiv j χ y) * h k i y) x +
         J τ (fun y => pderiv k (fun z => a i j z * pderiv j χ z) y * X i y) x)) +
      (∑ i : Fin n,
        (J τ (fun y => pderiv i χ y * h k i y) x +
         J τ (fun y => pderiv k (pderiv i χ) y * X i y) x)) +
      (∑ i : Fin n,
        (J τ (fun y => pderiv i (pderiv i χ) y * X k y) x +
         J τ (fun y => pderiv k (pderiv i (pderiv i χ)) y * u y) x)) -
      (∑ i : Fin n, ∑ j : Fin n,
        (pderiv j (J τ (fun y => b i j y * (χ y * h k i y))) x -
         b i j x * pderiv j (J τ (fun y => χ y * h k i y)) x)) -
      (∑ i : Fin n, ∑ j : Fin n,
        (J τ (fun y => pderiv k (fun z => b i j z * χ z) y * h j i y) x +
         J τ (fun y => pderiv j (pderiv k (fun z => b i j z * χ z)) y * X i y) x)) +
      (∑ i : Fin n, ∑ j : Fin n, b i j x *
        (J τ (fun y => pderiv k χ y * h j i y) x +
         J τ (fun y => pderiv j (pderiv k χ) y * X i y) x +
         J τ (fun y => pderiv i χ y * h j k y) x +
         J τ (fun y => pderiv j (pderiv i χ) y * X k y) x +
         J τ (fun y => pderiv k (pderiv i χ) y * X j y) x +
         J τ (fun y => pderiv j (pderiv k (pderiv i χ)) y * u y) x)) := by
  intro v
  have hχ_sub_χ₁ : tsupport χ ⊆ tsupport χ₁ := fun y hy =>
    subset_tsupport χ₁ (𝓀.mpr                    (by rw [hχ_one y hy]; exact one_ne_zero))
  have hχ_sub : tsupport χ ⊆ B := hχ_sub_χ₁.trans hχ₁_sub
  have hab_χ : ∀ i j y, y ∈ tsupport χ → a i j y = (if i = j then (1 : ℝ) else 0) + b i j y :=
    fun i j y hy => hab i j y (hχ_sub_χ₁ hy)
  have hdiff_J : ∀ {f : E n → ℝ}, MemLp f 2 volume → DifferentiableAt ℝ (J τ f) x :=
    fun hf => (J_contDiff_top hτ (hf.locallyIntegrable (by norm_num))).differentiable (by simp) x
  have hcd_J : ∀ {f : E n → ℝ}, MemLp f 2 volume → ContDiff ℝ ∞ (J τ f) :=
    fun hf => J_contDiff_top hτ (hf.locallyIntegrable (by norm_num))
  -- Step 1: Differentiate mollified_laplacian_eq in direction k
  have hlap_fn : Laplacian.laplacian v = fun z =>
      -(J τ (fun y => w y * χ y * d y) z) +
      (∑ i : Fin n, ∑ j : Fin n, J τ (fun y => a i j y * pderiv j χ y * X i y) z) +
      (∑ i : Fin n, J τ (fun y => pderiv i χ y * X i y) z) +
      (∑ i : Fin n, J τ (fun y => pderiv i (pderiv i χ) y * u y) z) -
      (∑ i : Fin n, ∑ j : Fin n, pderiv j (J τ (fun y => b i j y * (χ y * X i y))) z) := by
    ext z
    exact mollified_laplacian_eq hτ ha_cd ha_cs hb_cd hb_cs hab_χ hw_cd hw_cs
      hχ_cd hχ_cs hχ_sub hu_lp hd_lp hX_lp hu_weak hpde z
  -- Differentiability of the 5 blocks
  have hd_b1 : DifferentiableAt ℝ (fun z => -(J τ (fun y => w y * χ y * d y) z)) x :=
    (hdiff_J (memLp_mul_smooth (hw_cd.continuous.mul hχ_cd.continuous) (hw_cs.mul_right) hd_lp)).neg
  have hd_ij2 : ∀ i j : Fin n,
      DifferentiableAt ℝ (J τ (fun y => a i j y * pderiv j χ y * X i y)) x := fun i j => by
    have hlp : MemLp (fun y => a i j y * pderiv j χ y * X i y) 2 volume :=
      memLp_mul_smooth ((ha_cd i j).continuous.mul (pderiv_contDiff_top j hχ_cd).continuous)
        ((ha_cs i j).mul_right) (hX_lp i)
    exact hdiff_J hlp
  have hd_b2 : DifferentiableAt ℝ (fun z => ∑ i : Fin n, ∑ j : Fin n,
      J τ (fun y => a i j y * pderiv j χ y * X i y) z) x :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => hd_ij2 i j
  have hd_b3 : DifferentiableAt ℝ (fun z => ∑ i : Fin n, J τ (fun y => pderiv i χ y * X i y) z) x :=
    DifferentiableAt.fun_sum fun i _ =>
      hdiff_J (memLp_mul_smooth (pderiv_contDiff_top i hχ_cd).continuous
        (pderiv_hasCompactSupport i hχ_cs) (hX_lp i))
  have hd_b4 : DifferentiableAt ℝ (fun z => ∑ i : Fin n,
      J τ (fun y => pderiv i (pderiv i χ) y * u y) z) x :=
    DifferentiableAt.fun_sum fun i _ =>
      hdiff_J (memLp_mul_smooth (pderiv_contDiff_top i (pderiv_contDiff_top i hχ_cd)).continuous
        (pderiv_hasCompactSupport i (pderiv_hasCompactSupport i hχ_cs)) hu_lp)
  have hd_ij5 : ∀ i j : Fin n,
      DifferentiableAt ℝ (pderiv j (J τ (fun y => b i j y * (χ y * X i y)))) x := fun i j =>
    (pderiv_contDiff_top j (hcd_J (memLp_mul_smooth (hb_cd i j).continuous (hb_cs i j)
      (memLp_mul_smooth hχ_cd.continuous hχ_cs (hX_lp i))))).differentiable (by simp) x
  have hd_b5 : DifferentiableAt ℝ (fun z => ∑ i : Fin n, ∑ j : Fin n,
      pderiv j (J τ (fun y => b i j y * (χ y * X i y))) z) x :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => hd_ij5 i j
  have hpd_lap : pderiv k (Laplacian.laplacian v) x =
      -(pderiv k (J τ (fun y => w y * χ y * d y)) x) +
      (∑ i : Fin n, ∑ j : Fin n, pderiv k (J τ (fun y => a i j y * pderiv j χ y * X i y)) x) +
      (∑ i : Fin n, pderiv k (J τ (fun y => pderiv i χ y * X i y)) x) +
      (∑ i : Fin n, pderiv k (J τ (fun y => pderiv i (pderiv i χ) y * u y)) x) -
      (∑ i : Fin n, ∑ j : Fin n, pderiv k (pderiv j (J τ (fun y => b i j y * (χ y * X i y)))) x) := by
    rw [hlap_fn]
    rw [pderiv_sub k (((hd_b1.fun_add hd_b2).fun_add hd_b3).fun_add hd_b4) hd_b5,
      pderiv_add k ((hd_b1.fun_add hd_b2).fun_add hd_b3) hd_b4,
      pderiv_add k (hd_b1.fun_add hd_b2) hd_b3,
      pderiv_add k hd_b1 hd_b2]
    have hp_neg : pderiv k (fun z => -(J τ (fun y => w y * χ y * d y) z)) x =
        -(pderiv k (J τ (fun y => w y * χ y * d y)) x) := by
      unfold pderiv; rw [fderiv_fun_neg]; simp
    rw [hp_neg,
      pderiv_sum 𝒯           k (fun i _ => DifferentiableAt.fun_sum fun j _ => hd_ij2 i j),
      pderiv_sum 𝒯           k (fun i _ =>
        hdiff_J (memLp_mul_smooth (pderiv_contDiff_top i hχ_cd).continuous
          (pderiv_hasCompactSupport i hχ_cs) (hX_lp i))),
      pderiv_sum 𝒯           k (fun i _ =>
        hdiff_J (memLp_mul_smooth (pderiv_contDiff_top i (pderiv_contDiff_top i hχ_cd)).continuous
          (pderiv_hasCompactSupport i (pderiv_hasCompactSupport i hχ_cs)) hu_lp)),
      pderiv_sum 𝒯           k (fun i _ => DifferentiableAt.fun_sum fun j _ => hd_ij5 i j)]
    congr 1
    · congr 1; congr 1; congr 1
      refine 𝒬                rfl fun i _ => pderiv_sum 𝒯           k fun j _ => hd_ij2 i j
    · refine 𝒬                rfl fun i _ => pderiv_sum 𝒯           k fun j _ => hd_ij5 i j
  -- Step 2: Evaluate each of the 5 terms
  have ht1 : pderiv k (J τ (fun y => w y * χ y * d y)) x =
      J τ (fun y => w y * χ y * Y k y) x + J τ (fun y => pderiv k (fun z => w z * χ z) y * d y) x :=
    pderiv_J_mul_smooth k hτ hd_lp (hY_lp k) (hd_weak k) (hw_cd.mul hχ_cd) (hw_cs.mul_right)
      ((tsupport_mul_subset_right (f := w) (g := χ)).trans hχ_sub) x
  have ht2 : ∀ i j : Fin n,
      pderiv k (J τ (fun y => a i j y * pderiv j χ y * X i y)) x =
        J τ (fun y => (a i j y * pderiv j χ y) * h k i y) x +
        J τ (fun y => pderiv k (fun z => a i j z * pderiv j χ z) y * X i y) x := fun i j =>
    pderiv_J_mul_X_of_H2 k i hτ ((ha_cd i j).mul (pderiv_contDiff_top j hχ_cd))
      ((ha_cs i j).mul_right) hχ₁_cd hχ₁_cs
      (fun y hy => hχ_one y (tsupport_pderiv_subset j (tsupport_mul_subset_right hy)))
      (hX_lp i) (hh_lp k i) (hh_weak k i) x
  have ht3 : ∀ i : Fin n,
      pderiv k (J τ (fun y => pderiv i χ y * X i y)) x =
        J τ (fun y => pderiv i χ y * h k i y) x +
        J τ (fun y => pderiv k (pderiv i χ) y * X i y) x := fun i =>
    pderiv_J_mul_X_of_H2 k i hτ (pderiv_contDiff_top i hχ_cd) (pderiv_hasCompactSupport i hχ_cs)
      hχ₁_cd hχ₁_cs (fun y hy => hχ_one y (tsupport_pderiv_subset i hy))
      (hX_lp i) (hh_lp k i) (hh_weak k i) x
  have ht4 : ∀ i : Fin n,
      pderiv k (J τ (fun y => pderiv i (pderiv i χ) y * u y)) x =
        J τ (fun y => pderiv i (pderiv i χ) y * X k y) x +
        J τ (fun y => pderiv k (pderiv i (pderiv i χ)) y * u y) x := fun i =>
    pderiv_J_mul_smooth k hτ hu_lp (hX_lp k) (hu_weak k)
      (pderiv_contDiff_top i (pderiv_contDiff_top i hχ_cd))
      (pderiv_hasCompactSupport i (pderiv_hasCompactSupport i hχ_cs))
      ((tsupport_pderiv_subset i).trans ((tsupport_pderiv_subset i).trans hχ_sub)) x
  -- Step 3: Evaluate term 5 and pderiv j (pderiv k (pderiv i v))
  have ht5 : ∀ i j : Fin n,
      pderiv k (pderiv j (J τ (fun y => b i j y * (χ y * X i y)))) x =
        pderiv j (J τ (fun y => b i j y * (χ y * h k i y))) x +
        J τ (fun y => pderiv k (fun z => b i j z * χ z) y * h j i y) x +
        J τ (fun y => pderiv j (pderiv k (fun z => b i j z * χ z)) y * X i y) x := by
    intro i j
    have hlp_bχX := memLp_mul_smooth (hb_cd i j).continuous (hb_cs i j)
      (memLp_mul_smooth hχ_cd.continuous hχ_cs (hX_lp i))
    rw [pderiv_comm k j ((hcd_J hlp_bχX).of_le (by decide)).contDiffAt]
    have hinner_k : pderiv k (J τ (fun y => b i j y * (χ y * X i y))) =
        fun z => J τ (fun y => b i j y * (χ y * h k i y)) z +
          J τ (fun y => pderiv k (fun w => b i j w * χ w) y * X i y) z := by
      ext z
      have hassoc : (fun y : E n => b i j y * (χ y * X i y)) =
          fun y => (b i j y * χ y) * X i y := by ext y; ring
      have hassoc2 : (fun y : E n => (b i j y * χ y) * h k i y) =
          fun y => b i j y * (χ y * h k i y) := by ext y; ring
      rw [hassoc, ← hassoc2]
      exact pderiv_J_mul_X_of_H2 k i hτ ((hb_cd i j).mul hχ_cd) ((hb_cs i j).mul_right)
        hχ₁_cd hχ₁_cs (fun y hy => hχ_one y (tsupport_mul_subset_right hy))
        (hX_lp i) (hh_lp k i) (hh_weak k i) z
    rw [hinner_k]
    have hlp1 := memLp_mul_smooth (hb_cd i j).continuous (hb_cs i j)
      (memLp_mul_smooth hχ_cd.continuous hχ_cs (hh_lp k i))
    have hlp2 := memLp_mul_smooth (pderiv_contDiff_top k ((hb_cd i j).mul hχ_cd)).continuous
      (pderiv_hasCompactSupport k ((hb_cs i j).mul_right)) (hX_lp i)
    rw [pderiv_add j (hdiff_J hlp1) (hdiff_J hlp2)]
    rw [pderiv_J_mul_X_of_H2 j i hτ (pderiv_contDiff_top k ((hb_cd i j).mul hχ_cd))
      (pderiv_hasCompactSupport k ((hb_cs i j).mul_right)) hχ₁_cd hχ₁_cs
      (fun y hy => hχ_one y (tsupport_mul_subset_right (tsupport_pderiv_subset k hy)))
      (hX_lp i) (hh_lp j i) (hh_weak j i) x]
    ring
  have hpd3_v : ∀ i j : Fin n,
      pderiv j (pderiv k (pderiv i v)) x =
        pderiv j (J τ (fun y => χ y * h k i y)) x +
        J τ (fun y => pderiv k χ y * h j i y) x +
        J τ (fun y => pderiv j (pderiv k χ) y * X i y) x +
        J τ (fun y => pderiv i χ y * h j k y) x +
        J τ (fun y => pderiv j (pderiv i χ) y * X k y) x +
        J τ (fun y => pderiv k (pderiv i χ) y * X j y) x +
        J τ (fun y => pderiv j (pderiv k (pderiv i χ)) y * u y) x := by
    intro i j
    have h1 : pderiv i v = fun z =>
        J τ (fun y => χ y * X i y) z + J τ (fun y => pderiv i χ y * u y) z := by
      ext z; exact pderiv_J_mul_smooth i hτ hu_lp (hX_lp i) (hu_weak i) hχ_cd hχ_cs hχ_sub z
    have h2 : pderiv k (pderiv i v) = fun z =>
        (J τ (fun y => χ y * h k i y) z + J τ (fun y => pderiv k χ y * X i y) z) +
        (J τ (fun y => pderiv i χ y * X k y) z + J τ (fun y => pderiv k (pderiv i χ) y * u y) z) := by
      ext z
      rw [h1]
      have hd1 : DifferentiableAt ℝ (J τ (fun y => χ y * X i y)) z :=
        (hcd_J (memLp_mul_smooth hχ_cd.continuous hχ_cs (hX_lp i))).differentiable (by simp) z
      have hd2 : DifferentiableAt ℝ (J τ (fun y => pderiv i χ y * u y)) z :=
        (hcd_J (memLp_mul_smooth (pderiv_contDiff_top i hχ_cd).continuous
          (pderiv_hasCompactSupport i hχ_cs) hu_lp)).differentiable (by simp) z
      rw [pderiv_add k hd1 hd2,
        pderiv_J_mul_X_of_H2 k i hτ hχ_cd hχ_cs hχ₁_cd hχ₁_cs hχ_one (hX_lp i) (hh_lp k i) (hh_weak k i) z,
        pderiv_J_mul_smooth k hτ hu_lp (hX_lp k) (hu_weak k)
          (pderiv_contDiff_top i hχ_cd) (pderiv_hasCompactSupport i hχ_cs)
          ((tsupport_pderiv_subset i).trans hχ_sub) z]
    rw [h2]
    have ha1 := hdiff_J (memLp_mul_smooth hχ_cd.continuous hχ_cs (hh_lp k i))
    have ha2 := hdiff_J (memLp_mul_smooth (pderiv_contDiff_top k hχ_cd).continuous
      (pderiv_hasCompactSupport k hχ_cs) (hX_lp i))
    have ha3 := hdiff_J (memLp_mul_smooth (pderiv_contDiff_top i hχ_cd).continuous
      (pderiv_hasCompactSupport i hχ_cs) (hX_lp k))
    have ha4 := hdiff_J (memLp_mul_smooth (pderiv_contDiff_top k (pderiv_contDiff_top i hχ_cd)).continuous
      (pderiv_hasCompactSupport k (pderiv_hasCompactSupport i hχ_cs)) hu_lp)
    rw [pderiv_add j (ha1.fun_add ha2) (ha3.fun_add ha4), pderiv_add j ha1 ha2, pderiv_add j ha3 ha4,
      pderiv_J_mul_X_of_H2 j i hτ (pderiv_contDiff_top k hχ_cd) (pderiv_hasCompactSupport k hχ_cs)
        hχ₁_cd hχ₁_cs (fun y hy => hχ_one y (tsupport_pderiv_subset k hy))
        (hX_lp i) (hh_lp j i) (hh_weak j i) x,
      pderiv_J_mul_X_of_H2 j k hτ (pderiv_contDiff_top i hχ_cd) (pderiv_hasCompactSupport i hχ_cs)
        hχ₁_cd hχ₁_cs (fun y hy => hχ_one y (tsupport_pderiv_subset i hy))
        (hX_lp k) (hh_lp j k) (hh_weak j k) x,
      pderiv_J_mul_smooth j hτ hu_lp (hX_lp j) (hu_weak j)
        (pderiv_contDiff_top k (pderiv_contDiff_top i hχ_cd))
        (pderiv_hasCompactSupport k (pderiv_hasCompactSupport i hχ_cs))
        ((tsupport_pderiv_subset k).trans ((tsupport_pderiv_subset i).trans hχ_sub)) x]
    ring
  rw [hpd_lap, ht1]
  simp_rw [ht2, ht3, ht4, ht5, hpd3_v]
  have hdiff_sum :
      (∑ i : Fin n, ∑ j : Fin n, b i j x *
        (pderiv j (J τ (fun y => χ y * h k i y)) x +
         J τ (fun y => pderiv k χ y * h j i y) x +
         J τ (fun y => pderiv j (pderiv k χ) y * X i y) x +
         J τ (fun y => pderiv i χ y * h j k y) x +
         J τ (fun y => pderiv j (pderiv i χ) y * X k y) x +
         J τ (fun y => pderiv k (pderiv i χ) y * X j y) x +
         J τ (fun y => pderiv j (pderiv k (pderiv i χ)) y * u y) x)) -
      (∑ i : Fin n, ∑ j : Fin n,
        (pderiv j (J τ (fun y => b i j y * (χ y * h k i y))) x +
         J τ (fun y => pderiv k (fun z => b i j z * χ z) y * h j i y) x +
         J τ (fun y => pderiv j (pderiv k (fun z => b i j z * χ z)) y * X i y) x)) =
      -(∑ i : Fin n, ∑ j : Fin n,
        (pderiv j (J τ (fun y => b i j y * (χ y * h k i y))) x -
         b i j x * pderiv j (J τ (fun y => χ y * h k i y)) x)) -
      (∑ i : Fin n, ∑ j : Fin n,
        (J τ (fun y => pderiv k (fun z => b i j z * χ z) y * h j i y) x +
         J τ (fun y => pderiv j (pderiv k (fun z => b i j z * χ z)) y * X i y) x)) +
      (∑ i : Fin n, ∑ j : Fin n, b i j x *
        (J τ (fun y => pderiv k χ y * h j i y) x +
         J τ (fun y => pderiv j (pderiv k χ) y * X i y) x +
         J τ (fun y => pderiv i χ y * h j k y) x +
         J τ (fun y => pderiv j (pderiv i χ) y * X k y) x +
         J τ (fun y => pderiv k (pderiv i χ) y * X j y) x +
         J τ (fun y => pderiv j (pderiv k (pderiv i χ)) y * u y) x)) := by
    simp only [sub_eq_add_neg, ← 𝔹                     , ← 𝓗                     ]
    refine 𝒬                rfl fun i _ => 𝒬                rfl fun j _ => by ring
  linarith

lemma exists_J_mul_bound {n : ℕ} {ψ : E n → ℝ}
    (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E n → ℝ}, MemLp f 2 volume → ∀ τ : ℝ, 0 < τ →
      MemLp (J τ (fun y => ψ y * f y)) 2 volume ∧
      𝒜         (∫ x : E n, (J τ (fun y => ψ y * f y) x) ^ 2) ≤
        C * 𝒜         (∫ x : E n, (f x) ^ 2) := by
  obtain ⟨C0, hC0_nn, hC0⟩ := exists_bound_mul_smooth hψ_cont hψ_cs
  refine ⟨𝒜         C0, 𝒳                _, fun {f} hf τ hτ => ?_⟩
  have hlp := memLp_mul_smooth hψ_cont hψ_cs hf
  have hJ := J_memLp_and_sq_le hτ hlp
  refine ⟨hJ.1, ?_⟩
  calc 𝒜         (∫ x : E n, (J τ (fun y => ψ y * f y) x) ^ 2)
      ≤ 𝒜         (C0 * ∫ x : E n, (f x) ^ 2) := 𝒿                 (hJ.2.trans (hC0 hf))
    _ = 𝒜         C0 * 𝒜         (∫ x : E n, (f x) ^ 2) := 𝓈             hC0_nn _

lemma local_sharp_Lq_estimate {n : ℕ} (hn : 6 < n) {B : Set (E n)}
    {a b : Fin n → Fin n → E n → ℝ} {w χ χ₁ : E n → ℝ} {η σ δ : ℝ}
    (hη_nn : 0 ≤ η) (hη : (n : ℝ) * η < 1 / 2) (hσ : 0 < σ) (hδ : 0 < δ)
    (ha_cd : ∀ i j, ContDiff ℝ ∞ (a i j)) (ha_cs : ∀ i j, HasCompactSupport (a i j))
    (hb_cd : ∀ i j, ContDiff ℝ ∞ (b i j)) (hb_cs : ∀ i j, HasCompactSupport (b i j))
    (hb_bd : ∀ i j y, |b i j y| ≤ η)
    (hab : ∀ i j y, y ∈ tsupport χ₁ → a i j y = (if i = j then (1 : ℝ) else 0) + b i j y)
    (hw_cd : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ B)
    (hχ_one : ∀ y ∈ tsupport χ, χ₁ y = 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u d : E n → ℝ) (X Y : Fin n → E n → ℝ),
        MemLp u 2 volume → MemLp d 2 volume →
        (∀ i, MemLp (X i) 2 volume) → (∀ i, MemLp (Y i) 2 volume) →
        (∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
          ∫ y : E n, X i y * φ y = -(∫ y : E n, u y * pderiv i φ y)) →
        (∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
          ∫ y : E n, Y i y * φ y = -(∫ y : E n, d y * pderiv i φ y)) →
        (∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
          ∫ y : E n, w y * d y * ψ y =
            ∫ y : E n, ∑ i : Fin n, ∑ j : Fin n, a i j y * X i y * pderiv j ψ y) →
        MemLp (fun x => χ x * u x) (𝒥              (OMA.S_mo_68893.critical n)) volume ∧
        OMA.S_mo_68893.normSq volume (OMA.S_mo_68893.critical n) (fun x => χ x * u x) ≤
          (OMA.S_mo_68893.euclideanBest n + σ) *
            ((1 + δ) / (1 - (n : ℝ) * η) ^ 2) *
            (∑ k : Fin n, ∫ x : E n, (w x * χ x * Y k x) ^ 2) +
          C * ((∫ x : E n, (d x) ^ 2) + (∑ m : Fin n, ∫ x : E n, (X m x) ^ 2) +
            ∫ x : E n, (u x) ^ 2) := by
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by decide
  obtain ⟨C_H2, hCH2_nn, hH2⟩ := local_H2_regularity hη_nn hη.le ha_cd ha_cs hb_cd hb_cs hb_bd
    hab hw_cd hw_cs hχ₁_cd hχ₁_cs hχ₁_sub
  set sH2 : ℝ := 𝒜         C_H2
  have hsH2_nn : 0 ≤ sH2 := 𝒳                _
  -- Collect smooth-multiplier and Friedrichs constants independent of u, d, X, Y
  choose C_dwχ hCdwχ_nn hCdwχ using fun k : Fin n =>
    exists_J_mul_bound (pderiv_contDiff_top k (hw_cd.mul hχ_cd)).continuous
      (pderiv_hasCompactSupport k (hw_cs.mul_right))
  choose C_adχ hCadχ_nn hCadχ using fun i j : Fin n =>
    exists_J_mul_bound ((ha_cd i j).continuous.mul (pderiv_contDiff_top j hχ_cd).continuous)
      ((ha_cs i j).mul_right)
  choose C_dadχ hCdadχ_nn hCdadχ using fun k i j : Fin n =>
    exists_J_mul_bound (pderiv_contDiff_top k ((ha_cd i j).mul (pderiv_contDiff_top j hχ_cd))).continuous
      (pderiv_hasCompactSupport k ((ha_cs i j).mul_right))
  choose C_d1 hCd1_nn hCd1 using fun i : Fin n =>
    exists_J_mul_bound (pderiv_contDiff_top i hχ_cd).continuous (pderiv_hasCompactSupport i hχ_cs)
  choose C_d2 hCd2_nn hCd2 using fun k i : Fin n =>
    exists_J_mul_bound (pderiv_contDiff_top k (pderiv_contDiff_top i hχ_cd)).continuous
      (pderiv_hasCompactSupport k (pderiv_hasCompactSupport i hχ_cs))
  choose C_d3 hCd3_nn hCd3 using fun j k i : Fin n =>
    exists_J_mul_bound
      (pderiv_contDiff_top j (pderiv_contDiff_top k (pderiv_contDiff_top i hχ_cd))).continuous
      (pderiv_hasCompactSupport j (pderiv_hasCompactSupport k (pderiv_hasCompactSupport i hχ_cs)))
  choose C_dbχ hCdbχ_nn hCdbχ using fun k i j : Fin n =>
    exists_J_mul_bound (pderiv_contDiff_top k ((hb_cd i j).mul hχ_cd)).continuous
      (pderiv_hasCompactSupport k ((hb_cs i j).mul_right))
  choose C_ddbχ hCddbχ_nn hCddbχ using fun j k i : Fin n =>
    exists_J_mul_bound
      (pderiv_contDiff_top j (pderiv_contDiff_top k ((hb_cd i j).mul hχ_cd))).continuous
      (pderiv_hasCompactSupport j (pderiv_hasCompactSupport k ((hb_cs i j).mul_right)))
  obtain ⟨C_χ, hCχ_nn, hCχ⟩ := exists_bound_mul_smooth hχ_cd.continuous hχ_cs
  choose C_fr hCfr_nn hCfr using fun i j : Fin n =>
    friedrichs_commutator j ((hb_cd i j).of_le h1le) (hb_cs i j)
  -- Per-coordinate remainder constant K_rem k
  let K_rem : Fin n → ℝ := fun k =>
    C_dwχ k +
    (∑ i : Fin n, ∑ j : Fin n, (C_adχ i j * sH2 + C_dadχ k i j)) +
    (∑ i : Fin n, (C_d1 i * sH2 + C_d2 k i)) +
    (∑ i : Fin n, (C_d2 i i + C_d3 k i i)) +
    (∑ i : Fin n, ∑ j : Fin n, 𝒜         (C_fr i j * C_χ) * sH2) +
    (∑ i : Fin n, ∑ j : Fin n, (C_dbχ k i j * sH2 + C_ddbχ j k i)) +
    (∑ i : Fin n, ∑ j : Fin n, η * (C_d1 k * sH2 + C_d2 j k + C_d1 i * sH2 +
      C_d2 j i + C_d2 k i + C_d3 j k i))
  have hKrem_nn : ∀ k, 0 ≤ K_rem k := fun k => by
    dsimp only [K_rem]
    have h1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (C_adχ i j * sH2 + C_dadχ k i j) :=
      𝒲                 fun i _ => 𝒲                 fun j _ =>
        add_nonneg (mul_nonneg (hCadχ_nn i j) hsH2_nn) (hCdadχ_nn k i j)
    have h2 : 0 ≤ ∑ i : Fin n, (C_d1 i * sH2 + C_d2 k i) :=
      𝒲                 fun i _ => add_nonneg (mul_nonneg (hCd1_nn i) hsH2_nn) (hCd2_nn k i)
    have h3 : 0 ≤ ∑ i : Fin n, (C_d2 i i + C_d3 k i i) :=
      𝒲                 fun i _ => add_nonneg (hCd2_nn i i) (hCd3_nn k i i)
    have h4 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, 𝒜         (C_fr i j * C_χ) * sH2 :=
      𝒲                 fun _ _ => 𝒲                 fun _ _ => mul_nonneg (𝒳                _) hsH2_nn
    have h5 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (C_dbχ k i j * sH2 + C_ddbχ j k i) :=
      𝒲                 fun i _ => 𝒲                 fun j _ =>
        add_nonneg (mul_nonneg (hCdbχ_nn k i j) hsH2_nn) (hCddbχ_nn j k i)
    have h6 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, η * (C_d1 k * sH2 + C_d2 j k + C_d1 i * sH2 +
        C_d2 j i + C_d2 k i + C_d3 j k i) :=
      𝒲                 fun i _ => 𝒲                 fun j _ => by
        have p1 : 0 ≤ C_d1 k * sH2 := mul_nonneg (hCd1_nn k) hsH2_nn
        have p2 : 0 ≤ C_d2 j k := hCd2_nn j k
        have p3 : 0 ≤ C_d1 i * sH2 := mul_nonneg (hCd1_nn i) hsH2_nn
        have p4 : 0 ≤ C_d2 j i := hCd2_nn j i
        have p5 : 0 ≤ C_d2 k i := hCd2_nn k i
        have p6 : 0 ≤ C_d3 j k i := hCd3_nn j k i
        exact mul_nonneg hη_nn (by linarith)
    linarith [hCdwχ_nn k]
  set K_tot_sq : ℝ := ∑ k : Fin n, (K_rem k) ^ 2
  have hKtot_nn : 0 ≤ K_tot_sq := 𝒲                 fun _ _ => sq_nonneg _
  have h1mη_pos : 0 < 1 - (n : ℝ) * η := by linarith
  have hbest_pos : 0 < OMA.S_mo_68893.euclideanBest n + σ :=
    add_pos_of_nonneg_of_pos (euclideanBest_nonneg hn) hσ
  set C_final : ℝ := (OMA.S_mo_68893.euclideanBest n + σ) *
    ((1 + δ⁻¹) / (1 - (n : ℝ) * η) ^ 2) * K_tot_sq
  have hCfinal_nn : 0 ≤ C_final := by
    dsimp only [C_final]
    exact mul_nonneg (mul_nonneg hbest_pos.le (div_nonneg (by positivity) (sq_nonneg _))) hKtot_nn
  refine ⟨C_final, hCfinal_nn, fun u d X Y hu_lp hd_lp hX_lp hY_lp hu_weak hd_weak hpde => ?_⟩
  set E₀ : ℝ := (∫ x : E n, (d x) ^ 2) + (∑ m : Fin n, ∫ x : E n, (X m x) ^ 2) +
    ∫ x : E n, (u x) ^ 2
  have hE₀_nn : 0 ≤ E₀ := by
    have h1 : 0 ≤ ∫ x : E n, (d x) ^ 2 := 𝒢                             fun _ => sq_nonneg _
    have h2 : 0 ≤ ∑ m : Fin n, ∫ x : E n, (X m x) ^ 2 :=
      𝒲                 fun _ _ => 𝒢                             fun _ => sq_nonneg _
    have h3 : 0 ≤ ∫ x : E n, (u x) ^ 2 := 𝒢                             fun _ => sq_nonneg _
    linarith
  have hd_le : 𝒜         (∫ x : E n, (d x) ^ 2) ≤ 𝒜         E₀ :=
    𝒿                 (by
      have h2 : 0 ≤ ∑ m : Fin n, ∫ x : E n, (X m x) ^ 2 :=
        𝒲                 fun _ _ => 𝒢                             fun _ => sq_nonneg _
      have h3 : 0 ≤ ∫ x : E n, (u x) ^ 2 := 𝒢                             fun _ => sq_nonneg _
      linarith)
  have hX_le : ∀ m : Fin n, 𝒜         (∫ x : E n, (X m x) ^ 2) ≤ 𝒜         E₀ := fun m =>
    𝒿                 (by
      have h1 : 0 ≤ ∫ x : E n, (d x) ^ 2 := 𝒢                             fun _ => sq_nonneg _
      have h2 : ∫ x : E n, (X m x) ^ 2 ≤ ∑ l : Fin n, ∫ x : E n, (X l x) ^ 2 :=
        𝓌                    (f := fun l : Fin n => ∫ x : E n, (X l x) ^ 2)
          (fun _ _ => 𝒢                             fun _ => sq_nonneg _) (𝓚               m)
      have h3 : 0 ≤ ∫ x : E n, (u x) ^ 2 := 𝒢                             fun _ => sq_nonneg _
      linarith)
  have hu_le : 𝒜         (∫ x : E n, (u x) ^ 2) ≤ 𝒜         E₀ :=
    𝒿                 (by
      have h1 : 0 ≤ ∫ x : E n, (d x) ^ 2 := 𝒢                             fun _ => sq_nonneg _
      have h2 : 0 ≤ ∑ m : Fin n, ∫ x : E n, (X m x) ^ 2 :=
        𝒲                 fun _ _ => 𝒢                             fun _ => sq_nonneg _
      linarith)
  obtain ⟨h, hh_lp, hh_bd, hh_weak⟩ := hH2 u d X hu_lp hd_lp hX_lp hu_weak hpde
  have hh_sqrt : ∀ k i : Fin n, 𝒜         (∫ x : E n, (h k i x) ^ 2) ≤ sH2 * 𝒜         E₀ := fun k i => by
    calc 𝒜         (∫ x : E n, (h k i x) ^ 2)
        ≤ 𝒜         (C_H2 * E₀) := 𝒿                 (hh_bd k i)
      _ = sH2 * 𝒜         E₀ := 𝓈             hCH2_nn E₀
  have hχu_lp : MemLp (fun x => χ x * u x) 2 volume := memLp_mul_smooth hχ_cd.continuous hχ_cs hu_lp
  set RHS : ℝ := (OMA.S_mo_68893.euclideanBest n + σ) *
    ((1 + δ) / (1 - (n : ℝ) * η) ^ 2) * (∑ k : Fin n, ∫ x : E n, (w x * χ x * Y k x) ^ 2) +
    C_final * E₀
  have hRHS_nn : 0 ≤ RHS := add_nonneg
    (mul_nonneg (mul_nonneg hbest_pos.le (div_nonneg (by linarith) (sq_nonneg _)))
      (𝒲                 fun _ _ => 𝒢                             fun _ => sq_nonneg _))
    (mul_nonneg hCfinal_nn hE₀_nn)
  refine memLp_and_normSq_of_moll_bound hn hχu_lp hRHS_nn fun τ hτ => ?_
  let v : E n → ℝ := J τ (fun y => χ y * u y)
  have hv_cd : ContDiff ℝ ∞ v := J_contDiff_top hτ (hχu_lp.locallyIntegrable (by norm_num))
  obtain ⟨Rχ, hRχ⟩ := hχ_cs.isCompact.isBounded.subset_closedBall (0 : E n)
  have hv_cs : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) (Rχ + τ)) ?_
    refine (subset_tsupport _).trans (J_hasCompactSupport_of_subset_ball hτ fun y hy => ?_)
    have hχ0 : χ y = 0 := by by_contra hne; exact hy (hRχ (subset_tsupport χ hne))
    simp [hχ0]
  -- Apply normSq_le_euclideanBest_add to v ∈ C_c^∞(E n)
  refine (normSq_le_euclideanBest_add hn hσ hv_cd hv_cs).trans ?_
  -- Bound ∫ ‖gradient (Laplacian.laplacian v) x‖^2 using mollified_pderiv_laplacian_eq
  have hgrad_eq : ∫ x : E n, ‖gradient (Laplacian.laplacian v) x‖ ^ 2 =
      ∑ k : Fin n, ∫ x : E n, (pderiv k (Laplacian.laplacian v) x) ^ 2 := by
    have hlap_eq : Laplacian.laplacian v = fun x => ∑ i : Fin n, pderiv i (pderiv i v) x := by
      ext x; exact laplacian_eq_sum_pderiv (hv_cd.of_le (by decide)) x
    have hlap_cd : ContDiff ℝ ∞ (Laplacian.laplacian v) := by
      rw [hlap_eq]; exact ContDiff.sum fun i _ => pderiv_contDiff_top i (pderiv_contDiff_top i hv_cd)
    have hlap_cs : HasCompactSupport (Laplacian.laplacian v) := by
      refine HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact fun x hx => ?_
      rw [hlap_eq] at hx; simp only [𝓀                   ] at hx
      by_contra hnot; apply hx
      refine 𝔤                  fun i _ => ?_
      by_contra hne
      exact hnot (tsupport_pderiv_subset i (tsupport_pderiv_subset i (subset_tsupport _ hne)))
    have hint_k : ∀ k : Fin n, Integrable (fun x : E n => (pderiv k (Laplacian.laplacian v) x) ^ 2) volume :=
      fun k => ((pderiv_contDiff_top k hlap_cd).continuous.pow 2).integrable_of_hasCompactSupport
        (by simpa [sq] using (pderiv_hasCompactSupport k hlap_cs).mul_left)
    rw [← 𝓁                                 𝒯           fun k _ => hint_k k]
    exact 𝒪                               (𝒞                           fun _ => gradient_norm_sq_eq_sum_pderiv)
  -- Define the 3 vector-valued blocks: Bvec (b ∂^3 v), Yvec (-J τ (w χ Y)), Rem
  let Bvec : Fin n → E n → ℝ := fun k x =>
    -(∑ i : Fin n, ∑ j : Fin n, b i j x * pderiv j (pderiv k (pderiv i v)) x)
  let Yvec : Fin n → E n → ℝ := fun k x => -(J τ (fun y => w y * χ y * Y k y) x)
  let R1 : Fin n → E n → ℝ := fun k x => -(J τ (fun y => pderiv k (fun z => w z * χ z) y * d y) x)
  let R2 : Fin n → E n → ℝ := fun k x => ∑ i : Fin n, ∑ j : Fin n,
    (J τ (fun y => (a i j y * pderiv j χ y) * h k i y) x +
     J τ (fun y => pderiv k (fun z => a i j z * pderiv j χ z) y * X i y) x)
  let R3 : Fin n → E n → ℝ := fun k x => ∑ i : Fin n,
    (J τ (fun y => pderiv i χ y * h k i y) x + J τ (fun y => pderiv k (pderiv i χ) y * X i y) x)
  let R4 : Fin n → E n → ℝ := fun k x => ∑ i : Fin n,
    (J τ (fun y => pderiv i (pderiv i χ) y * X k y) x +
     J τ (fun y => pderiv k (pderiv i (pderiv i χ)) y * u y) x)
  let R5 : Fin n → E n → ℝ := fun k x => -(∑ i : Fin n, ∑ j : Fin n,
    (pderiv j (J τ (fun y => b i j y * (χ y * h k i y))) x -
     b i j x * pderiv j (J τ (fun y => χ y * h k i y)) x))
  let R6 : Fin n → E n → ℝ := fun k x => -(∑ i : Fin n, ∑ j : Fin n,
    (J τ (fun y => pderiv k (fun z => b i j z * χ z) y * h j i y) x +
     J τ (fun y => pderiv j (pderiv k (fun z => b i j z * χ z)) y * X i y) x))
  let R7 : Fin n → E n → ℝ := fun k x => ∑ i : Fin n, ∑ j : Fin n, b i j x *
    (J τ (fun y => pderiv k χ y * h j i y) x +
     J τ (fun y => pderiv j (pderiv k χ) y * X i y) x +
     J τ (fun y => pderiv i χ y * h j k y) x +
     J τ (fun y => pderiv j (pderiv i χ) y * X k y) x +
     J τ (fun y => pderiv k (pderiv i χ) y * X j y) x +
     J τ (fun y => pderiv j (pderiv k (pderiv i χ)) y * u y) x)
  let Rem : Fin n → E n → ℝ := fun k x =>
    ((((((R1 k x + R2 k x) + R3 k x) + R4 k x) + R5 k x) + R6 k x) + R7 k x)
  have hpt_k : ∀ k : Fin n, ∀ x : E n,
      pderiv k (Laplacian.laplacian v) x = (Bvec k x + Yvec k x) + Rem k x := by
    intro k x
    have hm := mollified_pderiv_laplacian_eq hτ ha_cd ha_cs hb_cd hb_cs hab hw_cd hw_cs
      hχ_cd hχ_cs hχ₁_cd hχ₁_cs hχ₁_sub hχ_one hu_lp hd_lp hX_lp hY_lp hh_lp
      hu_weak hd_weak hpde hh_weak k x
    dsimp only [Bvec, Yvec, Rem, R1, R2, R3, R4, R5, R6, R7]
    linarith
  -- Bound Bvec in L²(E n, ℝ^n) by (n * η) * √(∫ ‖∇ Δ v‖^2)
  have hp3_lp : ∀ j k i : Fin n, MemLp (pderiv j (pderiv k (pderiv i v))) 2 volume := fun j k i =>
    (pderiv_contDiff_top j (pderiv_contDiff_top k (pderiv_contDiff_top i hv_cd))).continuous.memLp_of_hasCompactSupport
      (pderiv_hasCompactSupport j (pderiv_hasCompactSupport k (pderiv_hasCompactSupport i hv_cs)))
  have hBvec_lp : ∀ k : Fin n, MemLp (Bvec k) 2 volume := fun k => by
    have h1 : MemLp (fun x => ∑ i : Fin n, ∑ j : Fin n,
        b i j x * pderiv j (pderiv k (pderiv i v)) x) 2 volume := by
      simpa using memLp_finset_sum 𝒯           fun i _ =>
        (by simpa using memLp_finset_sum 𝒯           fun j _ =>
          memLp_mul_smooth (hb_cd i j).continuous (hb_cs i j) (hp3_lp j k i) :
          MemLp (fun x => ∑ j : Fin n, b i j x * pderiv j (pderiv k (pderiv i v)) x) 2 volume)
    exact h1.neg
  have hBvec_bd : 𝒜         (∑ k : Fin n, ∫ x : E n, (Bvec k x) ^ 2) ≤
      ((n : ℝ) * η) * 𝒜         (∫ x : E n, ‖gradient (Laplacian.laplacian v) x‖ ^ 2) := by
    have hterm_k : ∀ k : Fin n, ∫ x : E n, (Bvec k x) ^ 2 ≤
        ((n : ℝ) * η) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          ∫ x : E n, (pderiv j (pderiv k (pderiv i v)) x) ^ 2 := by
      intro k
      have hpt : ∀ x : E n, (Bvec k x) ^ 2 ≤
          ((n : ℝ) * η) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (pderiv j (pderiv k (pderiv i v)) x) ^ 2 := by
        intro x
        dsimp only [Bvec]
        rw [neg_sq]
        let f2 : Fin n × Fin n → ℝ := fun p => b p.1 p.2 x * pderiv p.2 (pderiv k (pderiv p.1 v)) x
        have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, b i j x * pderiv j (pderiv k (pderiv i v)) x) =
            ∑ p : Fin n × Fin n, f2 p := by simp [f2, 𝓧                    ]
        rw [hsum_eq]
        have hcs := sq_sum_le_card_mul_sum_sq (s := (𝒯           : Finset (Fin n × Fin n))) (f := f2)
        have hcard : ((𝒯           : Finset (Fin n × Fin n)).card : ℝ) = (n : ℝ) ^ 2 := by
          simp [𝔦                , 𝓮               , sq]
        rw [hcard] at hcs
        refine hcs.trans ?_
        have hsq_p : ∑ p : Fin n × Fin n, (f2 p) ^ 2 ≤
            η ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (pderiv j (pderiv k (pderiv i v)) x) ^ 2 := by
          rw [𝓧                    , 𝓆             ]
          refine 𝒴                 fun i _ => ?_
          rw [𝓆             ]
          refine 𝒴                 fun j _ => ?_
          dsimp only [f2]; rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (b i j x)]) (hb_bd i j x)
        calc (n : ℝ) ^ 2 * ∑ p : Fin n × Fin n, (f2 p) ^ 2
            ≤ (n : ℝ) ^ 2 * (η ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (pderiv j (pderiv k (pderiv i v)) x) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_p (sq_nonneg _)
          _ = ((n : ℝ) * η) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (pderiv j (pderiv k (pderiv i v)) x) ^ 2 := by ring
      have hint_r : Integrable (fun x : E n =>
          ∑ i : Fin n, ∑ j : Fin n, (pderiv j (pderiv k (pderiv i v)) x) ^ 2) volume :=
        integrable_finset_sum 𝒯           fun i _ =>
          integrable_finset_sum 𝒯           fun j _ => by
            simpa [𝒩               , sq_abs] using (hp3_lp j k i).integrable_sq
      calc ∫ x : E n, (Bvec k x) ^ 2
          ≤ ∫ x : E n, ((n : ℝ) * η) ^ 2 *
              ∑ i : Fin n, ∑ j : Fin n, (pderiv j (pderiv k (pderiv i v)) x) ^ 2 :=
            𝒽                          
              (by simpa [𝒩               , sq_abs] using (hBvec_lp k).integrable_sq)
              (hint_r.const_mul _) hpt
        _ = ((n : ℝ) * η) ^ 2 * ∫ x : E n,
              ∑ i : Fin n, ∑ j : Fin n, (pderiv j (pderiv k (pderiv i v)) x) ^ 2 :=
            𝒰                                _ _
        _ = ((n : ℝ) * η) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
              ∫ x : E n, (pderiv j (pderiv k (pderiv i v)) x) ^ 2 := by
            congr 1
            rw [𝓁                                 𝒯           fun i _ =>
              integrable_finset_sum 𝒯           fun j _ => by
                simpa [𝒩               , sq_abs] using (hp3_lp j k i).integrable_sq]
            refine 𝒬                rfl fun i _ => ?_
            rw [𝓁                                 𝒯           fun j _ => by
              simpa [𝒩               , sq_abs] using (hp3_lp j k i).integrable_sq]
    have hsum_3 : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        ∫ x : E n, (pderiv j (pderiv k (pderiv i v)) x) ^ 2 =
        ∫ x : E n, ‖gradient (Laplacian.laplacian v) x‖ ^ 2 := by
      have hcomm3 : ∀ k i j : Fin n, ∀ x : E n,
          pderiv j (pderiv k (pderiv i v)) x = pderiv j (pderiv i (pderiv k v)) x := by
        intro k i j x
        have heq : pderiv k (pderiv i v) = pderiv i (pderiv k v) := by
          ext y; exact pderiv_comm k i (hv_cd.of_le (by decide)).contDiffAt
        rw [heq]
      have hrew : (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ∫ x : E n, (pderiv j (pderiv k (pderiv i v)) x) ^ 2) =
          ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            ∫ x : E n, (pderiv j (pderiv i (pderiv k v)) x) ^ 2 :=
        𝒬                rfl fun k _ => 𝒬                rfl fun i _ =>
          𝒬                rfl fun j _ =>
            𝒪                               (𝒞                           fun x => by
              dsimp only; rw [hcomm3 k i j x])
      rw [hrew]
      have hsw : (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ∫ x : E n, (pderiv j (pderiv i (pderiv k v)) x) ^ 2) =
          ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
            ∫ x : E n, (pderiv j (pderiv i (pderiv k v)) x) ^ 2 :=
        𝒬                rfl fun k _ => 𝓴              
      rw [hsw]
      exact sum_integral_pderiv3_sq hv_cd hv_cs
    have hsq_le : ∑ k : Fin n, ∫ x : E n, (Bvec k x) ^ 2 ≤
        ((n : ℝ) * η) ^ 2 * ∫ x : E n, ‖gradient (Laplacian.laplacian v) x‖ ^ 2 := by
      calc ∑ k : Fin n, ∫ x : E n, (Bvec k x) ^ 2
          ≤ ∑ k : Fin n, (((n : ℝ) * η) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
              ∫ x : E n, (pderiv j (pderiv k (pderiv i v)) x) ^ 2) :=
            𝒴                 fun k _ => hterm_k k
        _ = ((n : ℝ) * η) ^ 2 * ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              ∫ x : E n, (pderiv j (pderiv k (pderiv i v)) x) ^ 2 := by rw [← 𝓆             ]
        _ = _ := by rw [hsum_3]
    calc 𝒜         (∑ k : Fin n, ∫ x : E n, (Bvec k x) ^ 2)
        ≤ 𝒜         (((n : ℝ) * η) ^ 2 * ∫ x : E n, ‖gradient (Laplacian.laplacian v) x‖ ^ 2) :=
          𝒿                 hsq_le
      _ = ((n : ℝ) * η) * 𝒜         (∫ x : E n, ‖gradient (Laplacian.laplacian v) x‖ ^ 2) := by
          rw [𝓈             (sq_nonneg _), 𝓲            (mul_nonneg (𝕙               n) hη_nn)]
  -- Bound Yvec in L²(E n, ℝ^n) by √(∑ k, ∫ (w * χ * Y k)^2)
  have hYvec_lp : ∀ k : Fin n, MemLp (Yvec k) 2 volume := fun k =>
    (J_memLp_and_sq_le hτ (memLp_mul_smooth (hw_cd.continuous.mul hχ_cd.continuous)
      (hw_cs.mul_right) (hY_lp k))).1.neg
  have hYvec_bd : 𝒜         (∑ k : Fin n, ∫ x : E n, (Yvec k x) ^ 2) ≤
      𝒜         (∑ k : Fin n, ∫ x : E n, (w x * χ x * Y k x) ^ 2) := by
    refine 𝒿                 (𝒴                 fun k _ => ?_)
    have hneg : (fun x : E n => (Yvec k x) ^ 2) = fun x => (J τ (fun y => w y * χ y * Y k y) x) ^ 2 := by
      ext x; exact neg_sq _
    rw [hneg]
    exact (J_memLp_and_sq_le hτ (memLp_mul_smooth (hw_cd.continuous.mul hχ_cd.continuous)
      (hw_cs.mul_right) (hY_lp k))).2
  -- Bound Rem k in L² by K_rem k * √E₀
  have hRem_lp_bd : ∀ k : Fin n, MemLp (Rem k) 2 volume ∧
      𝒜         (∫ x : E n, (Rem k x) ^ 2) ≤ K_rem k * 𝒜         E₀ := by
    intro k
    have hR1_lp : MemLp (R1 k) 2 volume := (hCdwχ k hd_lp τ hτ).1.neg
    have hR1_bd : 𝒜         (∫ x, (R1 k x) ^ 2) ≤ C_dwχ k * 𝒜         E₀ := by
      have hneg : (fun x : E n => (R1 k x) ^ 2) = fun x => (J τ (fun y => pderiv k (fun z => w z * χ z) y * d y) x) ^ 2 := by
        ext x; exact neg_sq _
      rw [hneg]
      exact (hCdwχ k hd_lp τ hτ).2.trans (mul_le_mul_of_nonneg_left hd_le (hCdwχ_nn k))
    have hR2_lp : MemLp (R2 k) 2 volume := by
      simpa using memLp_finset_sum 𝒯           fun i _ =>
        (by simpa using memLp_finset_sum 𝒯           fun j _ =>
          (hCadχ i j (hh_lp k i) τ hτ).1.add (hCdadχ k i j (hX_lp i) τ hτ).1 :
          MemLp (fun x => ∑ j : Fin n, _) 2 volume)
    have hR2_bd : 𝒜         (∫ x, (R2 k x) ^ 2) ≤
        (∑ i : Fin n, ∑ j : Fin n, (C_adχ i j * sH2 + C_dadχ k i j)) * 𝒜         E₀ := by
      calc 𝒜         (∫ x, (R2 k x) ^ 2)
          ≤ ∑ i : Fin n, ∑ j : Fin n, 𝒜         (∫ x,
              (J τ (fun y => (a i j y * pderiv j χ y) * h k i y) x +
               J τ (fun y => pderiv k (fun z => a i j z * pderiv j χ z) y * X i y) x) ^ 2) :=
            (sqrt_integral_sum_sq_le 𝒯           fun i _ => by
              simpa using memLp_finset_sum 𝒯           fun j _ =>
                (hCadχ i j (hh_lp k i) τ hτ).1.add (hCdadχ k i j (hX_lp i) τ hτ).1).trans
              (𝒴                 fun i _ => sqrt_integral_sum_sq_le 𝒯           fun j _ =>
                (hCadχ i j (hh_lp k i) τ hτ).1.add (hCdadχ k i j (hX_lp i) τ hτ).1)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, (C_adχ i j * sH2 + C_dadχ k i j) * 𝒜         E₀ := by
            refine 𝒴                 fun i _ => 𝒴                 fun j _ => ?_
            have t := sqrt_integral_add_sq_le (hCadχ i j (hh_lp k i) τ hτ).1 (hCdadχ k i j (hX_lp i) τ hτ).1
            have b1 : 𝒜         (∫ x, (J τ (fun y => (a i j y * pderiv j χ y) * h k i y) x) ^ 2) ≤
                C_adχ i j * (sH2 * 𝒜         E₀) :=
              (hCadχ i j (hh_lp k i) τ hτ).2.trans (mul_le_mul_of_nonneg_left (hh_sqrt k i) (hCadχ_nn i j))
            have b2 : 𝒜         (∫ x, (J τ (fun y => pderiv k (fun z => a i j z * pderiv j χ z) y * X i y) x) ^ 2) ≤
                C_dadχ k i j * 𝒜         E₀ :=
              (hCdadχ k i j (hX_lp i) τ hτ).2.trans (mul_le_mul_of_nonneg_left (hX_le i) (hCdadχ_nn k i j))
            refine (t.trans (add_le_add b1 b2)).trans (le_of_eq (by ring))
        _ = _ := by simp_rw [← 𝓂             ]
    have hR3_lp : MemLp (R3 k) 2 volume := by
      simpa using memLp_finset_sum 𝒯           fun i _ =>
        (hCd1 i (hh_lp k i) τ hτ).1.add (hCd2 k i (hX_lp i) τ hτ).1
    have hR3_bd : 𝒜         (∫ x, (R3 k x) ^ 2) ≤
        (∑ i : Fin n, (C_d1 i * sH2 + C_d2 k i)) * 𝒜         E₀ := by
      calc 𝒜         (∫ x, (R3 k x) ^ 2)
          ≤ ∑ i : Fin n, 𝒜         (∫ x,
              (J τ (fun y => pderiv i χ y * h k i y) x +
               J τ (fun y => pderiv k (pderiv i χ) y * X i y) x) ^ 2) :=
            sqrt_integral_sum_sq_le 𝒯           fun i _ =>
              (hCd1 i (hh_lp k i) τ hτ).1.add (hCd2 k i (hX_lp i) τ hτ).1
        _ ≤ ∑ i : Fin n, (C_d1 i * sH2 + C_d2 k i) * 𝒜         E₀ := by
            refine 𝒴                 fun i _ => ?_
            have t := sqrt_integral_add_sq_le (hCd1 i (hh_lp k i) τ hτ).1 (hCd2 k i (hX_lp i) τ hτ).1
            have b1 := (hCd1 i (hh_lp k i) τ hτ).2.trans (mul_le_mul_of_nonneg_left (hh_sqrt k i) (hCd1_nn i))
            have b2 := (hCd2 k i (hX_lp i) τ hτ).2.trans (mul_le_mul_of_nonneg_left (hX_le i) (hCd2_nn k i))
            refine (t.trans (add_le_add b1 b2)).trans (le_of_eq (by ring))
        _ = _ := by rw [← 𝓂             ]
    have hR4_lp : MemLp (R4 k) 2 volume := by
      simpa using memLp_finset_sum 𝒯           fun i _ =>
        (hCd2 i i (hX_lp k) τ hτ).1.add (hCd3 k i i hu_lp τ hτ).1
    have hR4_bd : 𝒜         (∫ x, (R4 k x) ^ 2) ≤
        (∑ i : Fin n, (C_d2 i i + C_d3 k i i)) * 𝒜         E₀ := by
      calc 𝒜         (∫ x, (R4 k x) ^ 2)
          ≤ ∑ i : Fin n, 𝒜         (∫ x,
              (J τ (fun y => pderiv i (pderiv i χ) y * X k y) x +
               J τ (fun y => pderiv k (pderiv i (pderiv i χ)) y * u y) x) ^ 2) :=
            sqrt_integral_sum_sq_le 𝒯           fun i _ =>
              (hCd2 i i (hX_lp k) τ hτ).1.add (hCd3 k i i hu_lp τ hτ).1
        _ ≤ ∑ i : Fin n, (C_d2 i i + C_d3 k i i) * 𝒜         E₀ := by
            refine 𝒴                 fun i _ => ?_
            have t := sqrt_integral_add_sq_le (hCd2 i i (hX_lp k) τ hτ).1 (hCd3 k i i hu_lp τ hτ).1
            have b1 := (hCd2 i i (hX_lp k) τ hτ).2.trans (mul_le_mul_of_nonneg_left (hX_le k) (hCd2_nn i i))
            have b2 := (hCd3 k i i hu_lp τ hτ).2.trans (mul_le_mul_of_nonneg_left hu_le (hCd3_nn k i i))
            refine (t.trans (add_le_add b1 b2)).trans (le_of_eq (by ring))
        _ = _ := by rw [← 𝓂             ]
    have hR5_lp : MemLp (R5 k) 2 volume := by
      have h1 : MemLp (fun x => ∑ i : Fin n, ∑ j : Fin n,
          (pderiv j (J τ (fun y => b i j y * (χ y * h k i y))) x -
           b i j x * pderiv j (J τ (fun y => χ y * h k i y)) x)) 2 volume := by
        simpa using memLp_finset_sum 𝒯           fun i _ =>
          (by simpa using memLp_finset_sum 𝒯           fun j _ =>
            (hCfr i j (memLp_mul_smooth hχ_cd.continuous hχ_cs (hh_lp k i)) τ hτ).1 :
            MemLp (fun x => ∑ j : Fin n,
              (pderiv j (J τ (fun y => b i j y * (χ y * h k i y))) x -
               b i j x * pderiv j (J τ (fun y => χ y * h k i y)) x)) 2 volume)
      exact h1.neg
    have hR5_bd : 𝒜         (∫ x, (R5 k x) ^ 2) ≤
        (∑ i : Fin n, ∑ j : Fin n, 𝒜         (C_fr i j * C_χ) * sH2) * 𝒜         E₀ := by
      have hneg : (fun x : E n => (R5 k x) ^ 2) = fun x =>
          (∑ i : Fin n, ∑ j : Fin n,
            (pderiv j (J τ (fun y => b i j y * (χ y * h k i y))) x -
             b i j x * pderiv j (J τ (fun y => χ y * h k i y)) x)) ^ 2 := by
        ext x; exact neg_sq _
      rw [hneg]
      calc 𝒜         (∫ x, (∑ i : Fin n, ∑ j : Fin n, _) ^ 2)
          ≤ ∑ i : Fin n, ∑ j : Fin n, 𝒜         (∫ x,
              (pderiv j (J τ (fun y => b i j y * (χ y * h k i y))) x -
               b i j x * pderiv j (J τ (fun y => χ y * h k i y)) x) ^ 2) :=
            (sqrt_integral_sum_sq_le 𝒯           fun i _ => by
              simpa using memLp_finset_sum 𝒯           fun j _ =>
                (hCfr i j (memLp_mul_smooth hχ_cd.continuous hχ_cs (hh_lp k i)) τ hτ).1).trans
              (𝒴                 fun i _ => sqrt_integral_sum_sq_le 𝒯           fun j _ =>
                (hCfr i j (memLp_mul_smooth hχ_cd.continuous hχ_cs (hh_lp k i)) τ hτ).1)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, 𝒜         (C_fr i j * C_χ) * sH2 * 𝒜         E₀ := by
            refine 𝒴                 fun i _ => 𝒴                 fun j _ => ?_
            have hχh := memLp_mul_smooth hχ_cd.continuous hχ_cs (hh_lp k i)
            have hsq : ∫ x, (pderiv j (J τ (fun y => b i j y * (χ y * h k i y))) x -
                b i j x * pderiv j (J τ (fun y => χ y * h k i y)) x) ^ 2 ≤
                (C_fr i j * C_χ) * (C_H2 * E₀) := by
              calc _ ≤ C_fr i j * ∫ y, (χ y * h k i y) ^ 2 := (hCfr i j hχh τ hτ).2
                _ ≤ C_fr i j * (C_χ * ∫ y, (h k i y) ^ 2) :=
                    mul_le_mul_of_nonneg_left (hCχ (hh_lp k i)) (hCfr_nn i j)
                _ = (C_fr i j * C_χ) * ∫ y, (h k i y) ^ 2 := by ring
                _ ≤ (C_fr i j * C_χ) * (C_H2 * E₀) :=
                    mul_le_mul_of_nonneg_left (hh_bd k i) (mul_nonneg (hCfr_nn i j) hCχ_nn)
            calc _ ≤ 𝒜         ((C_fr i j * C_χ) * (C_H2 * E₀)) := 𝒿                 hsq
              _ = 𝒜         (C_fr i j * C_χ) * (sH2 * 𝒜         E₀) := by
                  rw [𝓈             (mul_nonneg (hCfr_nn i j) hCχ_nn), 𝓈             hCH2_nn]
              _ = _ := by ring
        _ = _ := by simp_rw [← 𝓂             ]
    have hR6_lp : MemLp (R6 k) 2 volume := by
      have h1 : MemLp (fun x => ∑ i : Fin n, ∑ j : Fin n,
          (J τ (fun y => pderiv k (fun z => b i j z * χ z) y * h j i y) x +
           J τ (fun y => pderiv j (pderiv k (fun z => b i j z * χ z)) y * X i y) x)) 2 volume := by
        simpa using memLp_finset_sum 𝒯           fun i _ =>
          (by simpa using memLp_finset_sum 𝒯           fun j _ =>
            (hCdbχ k i j (hh_lp j i) τ hτ).1.add (hCddbχ j k i (hX_lp i) τ hτ).1 :
            MemLp (fun x => ∑ j : Fin n, _) 2 volume)
      exact h1.neg
    have hR6_bd : 𝒜         (∫ x, (R6 k x) ^ 2) ≤
        (∑ i : Fin n, ∑ j : Fin n, (C_dbχ k i j * sH2 + C_ddbχ j k i)) * 𝒜         E₀ := by
      have hneg : (fun x : E n => (R6 k x) ^ 2) = fun x =>
          (∑ i : Fin n, ∑ j : Fin n,
            (J τ (fun y => pderiv k (fun z => b i j z * χ z) y * h j i y) x +
             J τ (fun y => pderiv j (pderiv k (fun z => b i j z * χ z)) y * X i y) x)) ^ 2 := by
        ext x; exact neg_sq _
      rw [hneg]
      calc 𝒜         (∫ x, (∑ i : Fin n, ∑ j : Fin n, _) ^ 2)
          ≤ ∑ i : Fin n, ∑ j : Fin n, 𝒜         (∫ x,
              (J τ (fun y => pderiv k (fun z => b i j z * χ z) y * h j i y) x +
               J τ (fun y => pderiv j (pderiv k (fun z => b i j z * χ z)) y * X i y) x) ^ 2) :=
            (sqrt_integral_sum_sq_le 𝒯           fun i _ => by
              simpa using memLp_finset_sum 𝒯           fun j _ =>
                (hCdbχ k i j (hh_lp j i) τ hτ).1.add (hCddbχ j k i (hX_lp i) τ hτ).1).trans
              (𝒴                 fun i _ => sqrt_integral_sum_sq_le 𝒯           fun j _ =>
                (hCdbχ k i j (hh_lp j i) τ hτ).1.add (hCddbχ j k i (hX_lp i) τ hτ).1)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, (C_dbχ k i j * sH2 + C_ddbχ j k i) * 𝒜         E₀ := by
            refine 𝒴                 fun i _ => 𝒴                 fun j _ => ?_
            have t := sqrt_integral_add_sq_le (hCdbχ k i j (hh_lp j i) τ hτ).1 (hCddbχ j k i (hX_lp i) τ hτ).1
            have b1 := (hCdbχ k i j (hh_lp j i) τ hτ).2.trans (mul_le_mul_of_nonneg_left (hh_sqrt j i) (hCdbχ_nn k i j))
            have b2 := (hCddbχ j k i (hX_lp i) τ hτ).2.trans (mul_le_mul_of_nonneg_left (hX_le i) (hCddbχ_nn j k i))
            refine (t.trans (add_le_add b1 b2)).trans (le_of_eq (by ring))
        _ = _ := by simp_rw [← 𝓂             ]
    have hR7_term : ∀ i j : Fin n,
        let Q : E n → ℝ := fun x =>
          J τ (fun y => pderiv k χ y * h j i y) x +
          J τ (fun y => pderiv j (pderiv k χ) y * X i y) x +
          J τ (fun y => pderiv i χ y * h j k y) x +
          J τ (fun y => pderiv j (pderiv i χ) y * X k y) x +
          J τ (fun y => pderiv k (pderiv i χ) y * X j y) x +
          J τ (fun y => pderiv j (pderiv k (pderiv i χ)) y * u y) x
        MemLp (fun x => b i j x * Q x) 2 volume ∧
        𝒜         (∫ x, (b i j x * Q x) ^ 2) ≤
          η * (C_d1 k * sH2 + C_d2 j k + C_d1 i * sH2 + C_d2 j i + C_d2 k i + C_d3 j k i) * 𝒜         E₀ := by
      intro i j Q
      have q1 := hCd1 k (hh_lp j i) τ hτ
      have q2 := hCd2 j k (hX_lp i) τ hτ
      have q3 := hCd1 i (hh_lp j k) τ hτ
      have q4 := hCd2 j i (hX_lp k) τ hτ
      have q5 := hCd2 k i (hX_lp j) τ hτ
      have q6 := hCd3 j k i hu_lp τ hτ
      have hQ_lp : MemLp Q 2 volume := ((((q1.1.add q2.1).add q3.1).add q4.1).add q5.1).add q6.1
      have hbQ_lp : MemLp (fun x => b i j x * Q x) 2 volume :=
        memLp_mul_smooth (hb_cd i j).continuous (hb_cs i j) hQ_lp
      refine ⟨hbQ_lp, ?_⟩
      have hsq_b : ∫ x, (b i j x * Q x) ^ 2 ≤ η ^ 2 * ∫ x, (Q x) ^ 2 := by
        rw [← 𝒰                               ]
        refine 𝒽                          
          (by simpa [𝒩               , sq_abs] using hbQ_lp.integrable_sq)
          ((by simpa [𝒩               , sq_abs] using hQ_lp.integrable_sq :
            Integrable _ volume).const_mul (η ^ 2)) fun x => ?_
        rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (b i j x)]) (hb_bd i j x)
      have hQ_bd : 𝒜         (∫ x, (Q x) ^ 2) ≤
          (C_d1 k * sH2 + C_d2 j k + C_d1 i * sH2 + C_d2 j i + C_d2 k i + C_d3 j k i) * 𝒜         E₀ := by
        have s1 := sqrt_integral_add_sq_le q1.1 q2.1
        have s2 := sqrt_integral_add_sq_le (q1.1.add q2.1) q3.1
        have s3 := sqrt_integral_add_sq_le ((q1.1.add q2.1).add q3.1) q4.1
        have s4 := sqrt_integral_add_sq_le (((q1.1.add q2.1).add q3.1).add q4.1) q5.1
        have s5 := sqrt_integral_add_sq_le ((((q1.1.add q2.1).add q3.1).add q4.1).add q5.1) q6.1
        have b1 := q1.2.trans (mul_le_mul_of_nonneg_left (hh_sqrt j i) (hCd1_nn k))
        have b2 := q2.2.trans (mul_le_mul_of_nonneg_left (hX_le i) (hCd2_nn j k))
        have b3 := q3.2.trans (mul_le_mul_of_nonneg_left (hh_sqrt j k) (hCd1_nn i))
        have b4 := q4.2.trans (mul_le_mul_of_nonneg_left (hX_le k) (hCd2_nn j i))
        have b5 := q5.2.trans (mul_le_mul_of_nonneg_left (hX_le j) (hCd2_nn k i))
        have b6 := q6.2.trans (mul_le_mul_of_nonneg_left hu_le (hCd3_nn j k i))
        have hch := s5.trans (add_le_add (s4.trans (add_le_add (s3.trans (add_le_add
          (s2.trans (add_le_add (s1.trans (add_le_add b1 b2)) b3)) b4)) b5)) b6)
        exact hch.trans (le_of_eq (by ring))
      calc 𝒜         (∫ x, (b i j x * Q x) ^ 2)
          ≤ 𝒜         (η ^ 2 * ∫ x, (Q x) ^ 2) := 𝒿                 hsq_b
        _ = η * 𝒜         (∫ x, (Q x) ^ 2) := by rw [𝓈             (sq_nonneg _), 𝓲            hη_nn]
        _ ≤ η * ((C_d1 k * sH2 + C_d2 j k + C_d1 i * sH2 + C_d2 j i + C_d2 k i + C_d3 j k i) * 𝒜         E₀) :=
            mul_le_mul_of_nonneg_left hQ_bd hη_nn
        _ = _ := by ring
    have hR7_lp : MemLp (R7 k) 2 volume := by
      simpa using memLp_finset_sum 𝒯           fun i _ =>
        (by simpa using memLp_finset_sum 𝒯           fun j _ => (hR7_term i j).1 :
          MemLp (fun x => ∑ j : Fin n, _) 2 volume)
    have hR7_bd : 𝒜         (∫ x, (R7 k x) ^ 2) ≤
        (∑ i : Fin n, ∑ j : Fin n, η * (C_d1 k * sH2 + C_d2 j k + C_d1 i * sH2 +
          C_d2 j i + C_d2 k i + C_d3 j k i)) * 𝒜         E₀ := by
      calc 𝒜         (∫ x, (R7 k x) ^ 2)
          ≤ ∑ i : Fin n, ∑ j : Fin n, 𝒜         (∫ x, (b i j x * _) ^ 2) :=
            (sqrt_integral_sum_sq_le 𝒯           fun i _ => by
              simpa using memLp_finset_sum 𝒯           fun j _ => (hR7_term i j).1).trans
              (𝒴                 fun i _ => sqrt_integral_sum_sq_le 𝒯           fun j _ => (hR7_term i j).1)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
              η * (C_d1 k * sH2 + C_d2 j k + C_d1 i * sH2 + C_d2 j i + C_d2 k i + C_d3 j k i) * 𝒜         E₀ :=
            𝒴                 fun i _ => 𝒴                 fun j _ => (hR7_term i j).2
        _ = _ := by simp_rw [← 𝓂             ]
    have hRem_lp : MemLp (Rem k) 2 volume :=
      (((((hR1_lp.add hR2_lp).add hR3_lp).add hR4_lp).add hR5_lp).add hR6_lp).add hR7_lp
    refine ⟨hRem_lp, ?_⟩
    have u1 := sqrt_integral_add_sq_le hR1_lp hR2_lp
    have u2 := sqrt_integral_add_sq_le (hR1_lp.add hR2_lp) hR3_lp
    have u3 := sqrt_integral_add_sq_le ((hR1_lp.add hR2_lp).add hR3_lp) hR4_lp
    have u4 := sqrt_integral_add_sq_le (((hR1_lp.add hR2_lp).add hR3_lp).add hR4_lp) hR5_lp
    have u5 := sqrt_integral_add_sq_le ((((hR1_lp.add hR2_lp).add hR3_lp).add hR4_lp).add hR5_lp) hR6_lp
    have u6 := sqrt_integral_add_sq_le (((((hR1_lp.add hR2_lp).add hR3_lp).add hR4_lp).add hR5_lp).add hR6_lp) hR7_lp
    have hch := u6.trans (add_le_add (u5.trans (add_le_add (u4.trans (add_le_add
      (u3.trans (add_le_add (u2.trans (add_le_add (u1.trans (add_le_add hR1_bd hR2_bd)) hR3_bd)) hR4_bd)) hR5_bd)) hR6_bd)) hR7_bd)
    exact hch.trans (le_of_eq (by dsimp only [K_rem]; ring))
  -- Combine vector L² norms over k : Fin n
  have hRem_vec_bd : 𝒜         (∑ k : Fin n, ∫ x : E n, (Rem k x) ^ 2) ≤
      𝒜         K_tot_sq * 𝒜         E₀ := by
    have hsum : ∑ k : Fin n, ∫ x : E n, (Rem k x) ^ 2 ≤ K_tot_sq * E₀ := by
      dsimp only [K_tot_sq]
      rw [𝓂             ]
      refine 𝒴                 fun k _ => ?_
      have h1 := (hRem_lp_bd k).2
      have hnn1 : 0 ≤ 𝒜         (∫ x : E n, (Rem k x) ^ 2) := 𝒳                _
      have hnn2 : 0 ≤ K_rem k * 𝒜         E₀ := mul_nonneg (hKrem_nn k) (𝒳                E₀)
      calc ∫ x : E n, (Rem k x) ^ 2
          = (𝒜         (∫ x : E n, (Rem k x) ^ 2)) ^ 2 :=
            (𝓐            (𝒢                             fun _ => sq_nonneg _)).symm
        _ ≤ (K_rem k * 𝒜         E₀) ^ 2 := sq_le_sq' (by linarith) h1
        _ = (K_rem k) ^ 2 * E₀ := by rw [mul_pow, 𝓐            hE₀_nn]
    calc _ ≤ 𝒜         (K_tot_sq * E₀) := 𝒿                 hsum
      _ = 𝒜         K_tot_sq * 𝒜         E₀ := 𝓈             hKtot_nn E₀
  have hgrad_sqrt : 𝒜         (∫ x : E n, ‖gradient (Laplacian.laplacian v) x‖ ^ 2) ≤
      ((n : ℝ) * η) * 𝒜         (∫ x : E n, ‖gradient (Laplacian.laplacian v) x‖ ^ 2) +
      𝒜         (∑ k : Fin n, ∫ x : E n, (w x * χ x * Y k x) ^ 2) +
      𝒜         K_tot_sq * 𝒜         E₀ := by
    conv_lhs => rw [hgrad_eq]
    have hrew : (∑ k : Fin n, ∫ x : E n, (pderiv k (Laplacian.laplacian v) x) ^ 2) =
        ∑ k : Fin n, ∫ x : E n, ((Bvec k x + Yvec k x) + Rem k x) ^ 2 := by
      refine 𝒬                rfl fun k _ =>
        𝒪                               (𝒞                           fun x => by
          dsimp only; rw [hpt_k k x])
    rw [hrew]
    have t1 := sqrt_sum_integral_add_sq_le (fun k => (hBvec_lp k).add (hYvec_lp k)) (fun k => (hRem_lp_bd k).1)
    have t2 := sqrt_sum_integral_add_sq_le hBvec_lp hYvec_lp
    have hch := t1.trans (add_le_add (t2.trans (add_le_add hBvec_bd hYvec_bd)) hRem_vec_bd)
    exact hch.trans (le_of_eq (by ring))
  -- Absorb (n * η) and apply Young's inequality (A + B)^2 ≤ (1 + δ) A^2 + (1 + δ⁻¹) B^2
  set G := 𝒜         (∫ x : E n, ‖gradient (Laplacian.laplacian v) x‖ ^ 2)
  set A := 𝒜         (∑ k : Fin n, ∫ x : E n, (w x * χ x * Y k x) ^ 2)
  set B_rem := 𝒜         K_tot_sq * 𝒜         E₀
  have hG_le : G ≤ (A + B_rem) / (1 - (n : ℝ) * η) := by
    rw [le_div_iff₀ h1mη_pos]
    nlinarith
  have hAB_sq : (A + B_rem) ^ 2 ≤ (1 + δ) * A ^ 2 + (1 + δ⁻¹) * B_rem ^ 2 := by
    have hsq : 0 ≤ (𝒜         δ * A - (𝒜         δ)⁻¹ * B_rem) ^ 2 := sq_nonneg _
    have hs1 : (𝒜         δ) ^ 2 = δ := 𝓐            hδ.le
    have hs2 : ((𝒜         δ)⁻¹) ^ 2 = δ⁻¹ := by rw [inv_pow, hs1]
    have hs3 : 𝒜         δ * (𝒜         δ)⁻¹ = 1 := mul_inv_cancel₀ (𝔎.mpr             hδ).ne'
    have hexp : (𝒜         δ * A - (𝒜         δ)⁻¹ * B_rem) ^ 2 =
        δ * A ^ 2 - 2 * A * B_rem + δ⁻¹ * B_rem ^ 2 := by
      rw [sub_sq, mul_pow, mul_pow, hs1, hs2]
      have hmid : 2 * (𝒜         δ * A) * ((𝒜         δ)⁻¹ * B_rem) =
          2 * (𝒜         δ * (𝒜         δ)⁻¹) * (A * B_rem) := by ring
      rw [hmid, hs3]; ring
    linarith
  have hG_sq : ∫ x : E n, ‖gradient (Laplacian.laplacian v) x‖ ^ 2 ≤
      ((1 + δ) / (1 - (n : ℝ) * η) ^ 2) * (∑ k : Fin n, ∫ x : E n, (w x * χ x * Y k x) ^ 2) +
      ((1 + δ⁻¹) / (1 - (n : ℝ) * η) ^ 2) * (K_tot_sq * E₀) := by
    have hA_sq : A ^ 2 = ∑ k : Fin n, ∫ x : E n, (w x * χ x * Y k x) ^ 2 :=
      𝓐            (𝒲                 fun _ _ => 𝒢                             fun _ => sq_nonneg _)
    have hB_sq : B_rem ^ 2 = K_tot_sq * E₀ := by
      dsimp only [B_rem]; rw [mul_pow, 𝓐            hKtot_nn, 𝓐            hE₀_nn]
    have hG2 : ∫ x : E n, ‖gradient (Laplacian.laplacian v) x‖ ^ 2 = G ^ 2 :=
      (𝓐            (𝒢                             fun _ => sq_nonneg _)).symm
    have hG_nn : 0 ≤ G := 𝒳                _
    have hAB_nn : 0 ≤ (A + B_rem) / (1 - (n : ℝ) * η) :=
      div_nonneg (add_nonneg (𝒳                _) (mul_nonneg (𝒳                _) (𝒳                _))) h1mη_pos.le
    calc ∫ x : E n, ‖gradient (Laplacian.laplacian v) x‖ ^ 2
        = G ^ 2 := hG2
      _ ≤ ((A + B_rem) / (1 - (n : ℝ) * η)) ^ 2 := sq_le_sq' (by linarith) hG_le
      _ = (A + B_rem) ^ 2 / (1 - (n : ℝ) * η) ^ 2 := div_pow _ _ 2
      _ ≤ ((1 + δ) * A ^ 2 + (1 + δ⁻¹) * B_rem ^ 2) / (1 - (n : ℝ) * η) ^ 2 :=
          div_le_div_of_nonneg_right hAB_sq (sq_nonneg _)
      _ = _ := by rw [hA_sq, hB_sq]; ring
  calc (OMA.S_mo_68893.euclideanBest n + σ) * ∫ x : E n, ‖gradient (Laplacian.laplacian v) x‖ ^ 2
      ≤ (OMA.S_mo_68893.euclideanBest n + σ) *
          (((1 + δ) / (1 - (n : ℝ) * η) ^ 2) * (∑ k : Fin n, ∫ x : E n, (w x * χ x * Y k x) ^ 2) +
           ((1 + δ⁻¹) / (1 - (n : ℝ) * η) ^ 2) * (K_tot_sq * E₀)) :=
        mul_le_mul_of_nonneg_left hG_sq hbest_pos.le
    _ = RHS := by dsimp only [RHS, C_final]; ring


/-! ### Section 5: Linear Chart Normalization and Manifold-to-Euclidean Transfer -/

open scoped Matrix

section ManifoldTransfer

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

lemma mfderiv_chart_comp_symm {a : M} {y : E n} (hy : y ∈ (chartAt (E n) a).target) :
    let c := chartAt (E n) a
    (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y)).comp
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c.symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E n) y) := by
  intro c
  have hc_md : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y) :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, E n)) (H := E n) (n := ∞) (x := a)).contMDiffAt
      (c.open_source.mem_nhds (c.map_target hy))).mdifferentiableAt (by simp)
  have hcs_md : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) c.symm y :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E n)) (H := E n) (n := ∞) (x := a)).contMDiffAt
      (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (c ∘ c.symm) y =
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y)).comp
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c.symm y) :=
    mfderiv_comp y hc_md hcs_md
  have hev : (c ∘ c.symm) =ᶠ[𝓝 y] id :=
    𝓠                        (c.open_target.mem_nhds hy) fun z hz => c.right_inv hz
  rw [← hcomp, hev.mfderiv_eq, mfderiv_id]

lemma mfderiv_chart_symm_comp {a : M} {y : E n} (hy : y ∈ (chartAt (E n) a).target) :
    let c := chartAt (E n) a
    (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c.symm y).comp
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E n) (c.symm y)) := by
  intro c
  have hx : c.symm y ∈ c.source := c.map_target hy
  have hc_md : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y) :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, E n)) (H := E n) (n := ∞) (x := a)).contMDiffAt
      (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcs_md : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) c.symm (c (c.symm y)) := by
    rw [c.right_inv hy]
    exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E n)) (H := E n) (n := ∞) (x := a)).contMDiffAt
      (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (c.symm ∘ c) (c.symm y) =
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c.symm (c (c.symm y))).comp
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y)) :=
    mfderiv_comp (c.symm y) hcs_md hc_md
  have hev : (c.symm ∘ c) =ᶠ[𝓝 (c.symm y)] id :=
    𝓠                        (c.open_source.mem_nhds hx) fun z hz => c.left_inv hz
  rw [c.right_inv hy] at hcomp
  rw [← hcomp, hev.mfderiv_eq, mfderiv_id]

lemma euclidean_eq_sum_single (z : E n) :
    z = ∑ i : Fin n, z.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

lemma mfderiv_chart_coordVector {a : M} {y : E n} (hy : y ∈ (chartAt (E n) a).target) (i : Fin n) :
    let c := chartAt (E n) a
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (c.symm y))
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y) (OMA.S_mo_68893.coordVector c y i)) =
      EuclideanSpace.single i (1 : ℝ) := by
  intro c
  unfold OMA.S_mo_68893.coordVector
  have h := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
    (EuclideanSpace.single i (1 : ℝ)))) (mfderiv_chart_comp_symm (a := a) hy)
  change mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y)
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c.symm y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (EuclideanSpace.single i (1 : ℝ)))) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (EuclideanSpace.single i (1 : ℝ)) at h
  exact h

lemma tangent_eq_sum_coordVector {a : M} {y : E n} (hy : y ∈ (chartAt (E n) a).target)
    (v : TangentSpace 𝓘(ℝ, E n) (chartAt (E n) a |>.symm y)) :
    let c := chartAt (E n) a
    v = ∑ i : Fin n,
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (c.symm y)))
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y) v)).ofLp i •
        OMA.S_mo_68893.coordVector c y i := by
  intro c
  set w : E n := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (c.symm y)))
    (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y) v)
  have hw_eq : mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y) v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w := by
    have hcy : c (c.symm y) = y := c.right_inv hy
    dsimp only [w]
    rw [hcy]
    simp
  have hinv := congrArg (fun L => L v) (mfderiv_chart_symm_comp (a := a) hy)
  change mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c.symm y
    (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y) v) = v at hinv
  rw [← hinv, hw_eq]
  conv_lhs => rw [euclidean_eq_sum_single w]
  simp only [map_sum, map_smul, OMA.S_mo_68893.coordVector]

lemma coordVector_linearIndependent {a : M} {y : E n} (hy : y ∈ (chartAt (E n) a).target)
    (α : Fin n → ℝ) (h0 : ∑ i : Fin n, α i • OMA.S_mo_68893.coordVector (chartAt (E n) a) y i = 0) :
    α = 0 := by
  set c := chartAt (E n) a
  have h1 := congrArg (fun v => (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (c.symm y)))
    (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y) v)) h0
  simp only [map_sum, map_smul, map_zero] at h1
  have h2 : ∑ i : Fin n, α i • EuclideanSpace.single i (1 : ℝ) = 0 := by
    refine Eq.trans ?_ h1
    refine 𝒬                rfl fun i _ => ?_
    rw [mfderiv_chart_coordVector (a := a) hy i]
  ext j
  have hj := congrArg (fun z : E n => z.ofLp j) h2
  simpa [Pi.single_apply] using hj

lemma gram_posDef (g : OMA.S_mo_68893.MetricData n M) {a : M} {y : E n}
    (hy : y ∈ (chartAt (E n) a).target) :
    (OMA.S_mo_68893.gram g (chartAt (E n) a) y).PosDef := by
  set c := chartAt (E n) a
  have hHerm : (OMA.S_mo_68893.gram g c y).IsHermitian := by
    ext i j
    simp [OMA.S_mo_68893.gram, g.symm]
  refine 𝔍                                      hHerm fun v hv => ?_
  set w : TangentSpace 𝓘(ℝ, E n) (c.symm y) := ∑ i : Fin n, v i • OMA.S_mo_68893.coordVector c y i
  have hw_ne : w ≠ 0 := fun hw0 => hv (coordVector_linearIndependent hy v hw0)
  have hinner : star v ⬝ᵥ (OMA.S_mo_68893.gram g c y *ᵥ v) = g.inner (c.symm y) w w := by
    dsimp only [w]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      𝓱               , Pi.smul_apply, smul_eq_mul]
    simp only [dotProduct, 𝓵            , OMA.S_mo_68893.gram, 𝔫              , star_trivial,
      𝓆             ]
    refine 𝒬                rfl fun i _ => 𝒬                rfl fun j _ => ?_
    rw [g.symm]
    ring
  rw [hinner]
  exact g.pos (c.symm y) w hw_ne

lemma gram_contDiffOn (g : OMA.S_mo_68893.MetricData n M) (a : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => OMA.S_mo_68893.gram g (chartAt (E n) a) y i j)
      (chartAt (E n) a).target := by
  set c := chartAt (E n) a
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E n) x) := ⟨g.toRiemannianMetric⟩
  have hsec : ∀ k : Fin n,
      ContMDiffOn 𝓘(ℝ, E n) (𝓘(ℝ, E n).prod 𝓘(ℝ, E n)) ∞
        (fun y => TotalSpace.mk' (E n) (c.symm y) (OMA.S_mo_68893.coordVector c y k)) c.target := by
    intro k
    have htmap : ContMDiffOn 𝓘(ℝ, E n).tangent 𝓘(ℝ, E n).tangent ∞
        (tangentMapWithin 𝓘(ℝ, E n) 𝓘(ℝ, E n) c.symm c.target)
        (TotalSpace.proj ⁻¹' c.target) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E n)) (H := E n) (n := ∞) (x := a)).contMDiffOn_tangentMapWithin
        (m := ∞) (by simp) c.open_target.uniqueMDiffOn
    have hconst : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n).tangent ∞
        (fun y : E n => TotalSpace.mk' (E n) y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (EuclideanSpace.single k (1 : ℝ)))) := by
      intro y₀
      rw [contMDiffAt_section]
      have hconst_fn : (fun x : E n =>
          (trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) y₀
            ⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.single k (1 : ℝ))⟩).2) =
          fun _ => EuclideanSpace.single k (1 : ℝ) := by
        funext x; simp; rfl
      rw [hconst_fn]
      exact contMDiffAt_const
    have hcomp : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n).tangent ∞
        (fun y => tangentMapWithin 𝓘(ℝ, E n) 𝓘(ℝ, E n) c.symm c.target
          (TotalSpace.mk' (E n) y
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (EuclideanSpace.single k (1 : ℝ)))))
        c.target :=
      htmap.comp hconst.contMDiffOn (fun y hy => hy)
    refine hcomp.congr fun y hy => ?_
    simp only [tangentMapWithin, TotalSpace.mk', OMA.S_mo_68893.coordVector]
    congr 1
    exact congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
      (EuclideanSpace.single k (1 : ℝ))))
      (mfderivWithin_eq_mfderiv (c.open_target.uniqueMDiffWithinAt hy)
        (((contMDiffOn_chart_symm (I := 𝓘(ℝ, E n)) (H := E n) (n := ∞) (x := a)).contMDiffAt
          (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp))).symm
  have hinner : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞
      (fun y => @inner ℝ (TangentSpace 𝓘(ℝ, E n) (c.symm y)) _
        (OMA.S_mo_68893.coordVector c y i) (OMA.S_mo_68893.coordVector c y j)) c.target :=
    (hsec i).inner_bundle (hsec j)
  exact (contMDiffOn_iff_contDiffOn).mp hinner

lemma contDiffOn_finset_prod {ι : Type*} (s : Finset ι) {f : ι → E n → ℝ} {t : Set (E n)}
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) t) :
    ContDiffOn ℝ ∞ (fun y => ∏ i ∈ s, f i y) t := by
  classical
  induction s using 𝔅                   with
  | empty => simpa using (contDiffOn_const (c := (1 : ℝ)))
  | @insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact 𝓽                  ha
    rw [heq]
    exact (hf a (𝔔                      a s)).mul
      (ih fun i hi => hf i (𝓫                        hi))

lemma gram_det_contDiffOn (g : OMA.S_mo_68893.MetricData n M) (a : M) :
    ContDiffOn ℝ ∞ (fun y => (OMA.S_mo_68893.gram g (chartAt (E n) a) y).det)
      (chartAt (E n) a).target := by
  have heq : (fun y => (OMA.S_mo_68893.gram g (chartAt (E n) a) y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, OMA.S_mo_68893.gram g (chartAt (E n) a) y (σ i) i := by
    ext y
    rw [𝕎               ]
    refine 𝒬                rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (contDiffOn_finset_prod 𝒯           fun i _ => gram_contDiffOn g a (σ i) i)

lemma gram_sqrt_det_contDiffOn (g : OMA.S_mo_68893.MetricData n M) (a : M) :
    ContDiffOn ℝ ∞ (fun y => 𝒜         (OMA.S_mo_68893.gram g (chartAt (E n) a) y).det)
      (chartAt (E n) a).target := by
  have hdet := gram_det_contDiffOn g a
  have hpos : ∀ y ∈ (chartAt (E n) a).target,
      (OMA.S_mo_68893.gram g (chartAt (E n) a) y).det ≠ 0 :=
    fun y hy => (gram_posDef g hy).det_pos.ne'
  exact hdet.sqrt hpos

lemma gram_inv_contDiffOn (g : OMA.S_mo_68893.MetricData n M) (a : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => (OMA.S_mo_68893.gram g (chartAt (E n) a) y)⁻¹ i j)
      (chartAt (E n) a).target := by
  set c := chartAt (E n) a
  have hadj : ContDiffOn ℝ ∞ (fun y => (OMA.S_mo_68893.gram g c y).adjugate i j) c.target := by
    have heq : (fun y => (OMA.S_mo_68893.gram g c y).adjugate i j) =
        fun y => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ k : Fin n, if σ k = j then (if k = i then (1 : ℝ) else 0)
              else OMA.S_mo_68893.gram g c y (σ k) k := by
      ext y
      rw [𝖈                    , 𝕎               ]
      refine 𝒬                rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine 𝓨                 rfl fun k _ => ?_
      by_cases hk : σ k = j
      · simp [hk, 𝕻                    , Pi.single_apply]
      · simp [hk, 𝕼                   hk]
    rw [heq]
    refine ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul (contDiffOn_finset_prod 𝒯           fun k _ => ?_)
    by_cases hk : σ k = j
    · simp only [hk, ↓reduceIte]; exact contDiffOn_const
    · simp only [hk, ↓reduceIte]; exact gram_contDiffOn g a (σ k) k
  have hinv_eq : Set.EqOn (fun y => (OMA.S_mo_68893.gram g c y)⁻¹ i j)
      (fun y => ((OMA.S_mo_68893.gram g c y).det)⁻¹ * (OMA.S_mo_68893.gram g c y).adjugate i j)
      c.target := by
    intro y _
    dsimp only
    rw [𝖁             ]
    simp [Ring.inverse_eq_inv']
  refine ((gram_det_contDiffOn g a).inv (fun y hy => (gram_posDef g hy).det_pos.ne') |>.mul hadj).congr hinv_eq

lemma exists_gram_normalizer {G₀ : Matrix (Fin n) (Fin n) ℝ} (hG₀ : G₀.PosDef) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P.det ∧ Pᵀ * G₀ * P = 1 := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hG₀.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mem := hG₀.isHermitian.eigenvectorUnitary.prop
  have hUTU : Uᵀ * U = 1 := by
    have h := hU_mem.1
    simpa [U, 𝔭                           , 𝓇                                           ] using h
  have hspec : G₀ = U * 𝓳               hG₀.isHermitian.eigenvalues * Uᵀ := by
    have h := hG₀.isHermitian.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, 𝔭                           ,
      𝓇                                           ] using h
  let D : Matrix (Fin n) (Fin n) ℝ := 𝓳               fun i => (𝒜         (hG₀.isHermitian.eigenvalues i))⁻¹
  let P : Matrix (Fin n) (Fin n) ℝ := U * D
  have hPeq : Pᵀ * G₀ * P = 1 := by
    have hDT : Dᵀ = D := 𝖃                         _
    calc Pᵀ * G₀ * P
        = (Dᵀ * Uᵀ) * (U * 𝓳               hG₀.isHermitian.eigenvalues * Uᵀ) * (U * D) := by
            simp only [P, 𝔜                   , hspec]
      _ = D * (Uᵀ * U) * 𝓳               hG₀.isHermitian.eigenvalues * (Uᵀ * U) * D := by
            rw [hDT]; simp only [𝓰               ]
      _ = D * 𝓳               hG₀.isHermitian.eigenvalues * D := by
            rw [hUTU, 𝓾             , 𝓾             ]
      _ = 𝓳               (fun i =>
            ((𝒜         (hG₀.isHermitian.eigenvalues i))⁻¹ * hG₀.isHermitian.eigenvalues i) *
              (𝒜         (hG₀.isHermitian.eigenvalues i))⁻¹) := by
            simp only [D, 𝖅                           ]
      _ = 𝓳               (fun _ => (1 : ℝ)) := by
            congr 1; ext i
            have hpos : 0 < hG₀.isHermitian.eigenvalues i := hG₀.eigenvalues_pos i
            have hsq : 𝒜         (hG₀.isHermitian.eigenvalues i) *
                𝒜         (hG₀.isHermitian.eigenvalues i) = hG₀.isHermitian.eigenvalues i :=
              𝕍                  hpos.le
            have hne : 𝒜         (hG₀.isHermitian.eigenvalues i) ≠ 0 := (𝔎.mpr             hpos).ne'
            field_simp [hne]; linarith
      _ = 1 := 𝖄                  
  have hPdet : IsUnit P.det := by
    have hd := congrArg 𝖇          hPeq
    simp only [𝕔             , 𝔂                   , 𝖆             ] at hd
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0] at hd; norm_num at hd
  exact ⟨P, hPdet, hPeq⟩

noncomputable def matrixToCLE (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    E n ≃L[ℝ] E n :=
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    𝕕             (P : Matrix (Fin n) (Fin n) ℝ) |>.equivOfDetNeZero (by
      rw [LinearMap.det_toLin']; exact hP.ne_zero)
  let eqv := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  (eqv.trans (e.trans eqv.symm)).toContinuousLinearEquiv

lemma matrixToCLE_apply (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (z : E n) (i : Fin n) :
    (matrixToCLE P hP z).ofLp i = ∑ j : Fin n, P i j * z.ofLp j := by
  simp [matrixToCLE, 𝕾                  , 𝓵            , dotProduct]

lemma matrixToCLE_single (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (j : Fin n) :
    matrixToCLE P hP (EuclideanSpace.single j (1 : ℝ)) =
      ∑ i : Fin n, P i j • EuclideanSpace.single i (1 : ℝ) := by
  ext i
  rw [matrixToCLE_apply]
  simp [Pi.single_apply]

lemma matrixToCLE_det (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    (matrixToCLE P hP : E n →L[ℝ] E n).det = P.det := by
  change LinearMap.det ((matrixToCLE P hP).toLinearEquiv.toLinearMap) = P.det
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    (𝕕             P).equivOfDetNeZero (by rw [LinearMap.det_toLin']; exact hP.ne_zero)
  let eqv := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  have h1 : (matrixToCLE P hP).toLinearEquiv.toLinearMap =
      eqv.symm.toLinearMap.comp (e.toLinearMap.comp eqv.symm.symm.toLinearMap) := rfl
  rw [h1, LinearMap.det_conj]
  simp [e, LinearMap.det_toLin']

/-! #### Chunk 5B: Measure/integral transfer, smooth extension, and covariant identities -/

lemma volume_eq_zero_of_chart_measure_eq_zero [MeasurableSpace M] [BorelSpace M]
    {g : OMA.S_mo_68893.MetricData n M} {μ : Measure M} (hvol : OMA.S_mo_68893.IsVolume g μ)
    {a : M} {N : Set (E n)} (hN_sub : N ⊆ (chartAt (E n) a).target) (hN_m : MeasurableSet N)
    (hN0 : (Measure.map (chartAt (E n) a) (μ.restrict (chartAt (E n) a).source)) N = 0) :
    volume N = 0 := by
  set c := chartAt (E n) a
  have hmap := hvol a
  rw [hmap, withDensity_apply _ hN_m] at hN0
  have hrew : (volume.restrict c.target).restrict N = volume.restrict N := by
    rw [Measure.restrict_restrict hN_m, 𝓬                                hN_sub]
  rw [hrew] at hN0
  have hmeas : AEMeasurable (fun y => 𝒥              (𝒜         (OMA.S_mo_68893.gram g c y).det))
      (volume.restrict N) :=
    ((gram_sqrt_det_contDiffOn g a).continuousOn.mono hN_sub).aemeasurable hN_m |>.ennreal_ofReal
  have hae : (fun y => 𝒥              (𝒜         (OMA.S_mo_68893.gram g c y).det)) =ᵐ[volume.restrict N] 0 :=
    (lintegral_eq_zero_iff' hmeas).mp hN0
  have hpos : ∀ y ∈ N, 𝒥              (𝒜         (OMA.S_mo_68893.gram g c y).det) ≠ 0 := by
    intro y hy
    exact (𝕸.mpr                  (𝔎.mpr             (gram_posDef g (hN_sub hy)).det_pos)).ne'
  have hcompl : ∀ᵐ y ∂(volume.restrict N), False := by
    filter_upwards [hae, ae_restrict_mem hN_m] with y hy0 hyN
    exact hpos y hyN hy0
  rw [ae_iff] at hcompl
  simpa [Measure.restrict_apply_univ] using hcompl

lemma measurable_chart_indicator [MeasurableSpace M] [BorelSpace M]
    (a : M) {F₀ : M → ℝ} (hF₀ : Measurable F₀) :
    let c := chartAt (E n) a
    Measurable (c.target.indicator (F₀ ∘ c.symm)) := by
  classical
  intro c
  have h1 : Measurable (c.target.domRestrict c.symm) := c.continuousOn_symm.domRestrict.measurable
  have h2 : Measurable (F₀ ∘ c.target.domRestrict c.symm) := hF₀.comp h1
  have hme : MeasurableEmbedding (Subtype.val : c.target → E n) :=
    MeasurableEmbedding.subtype_coe c.open_target.measurableSet
  intro s hs
  have hpre : (c.target.indicator (F₀ ∘ c.symm)) ⁻¹' s =
      (Subtype.val '' ((F₀ ∘ c.target.domRestrict c.symm) ⁻¹' s)) ∪
        (if (0 : ℝ) ∈ s then c.targetᶜ else ∅) := by
    ext y
    by_cases hy : y ∈ c.target
    · simp only [𝓹               , 𝒵                    hy, 𝓶                  , Set.mem_union,
        𝔒            ]
      constructor
      · intro h; exact Or.inl ⟨⟨y, hy⟩, h, rfl⟩
      · rintro (⟨⟨y', hy'⟩, h, rfl⟩ | h)
        · exact h
        · split_ifs at h
          · exact False.elim (h hy)
          · exact False.elim h
    · simp [𝒷                       hy, hy]
  rw [hpre]
  refine (hme.measurableSet_image.mpr (h2 hs)).union ?_
  split_ifs
  · exact c.open_target.measurableSet.compl
  · exact MeasurableSet.empty

lemma aestronglyMeasurable_chart_comp [MeasurableSpace M] [BorelSpace M]
    {g : OMA.S_mo_68893.MetricData n M} {μ : Measure M} (hvol : OMA.S_mo_68893.IsVolume g μ)
    {a : M} {F : M → ℝ} (hF : AEStronglyMeasurable F μ) :
    let c := chartAt (E n) a
    AEStronglyMeasurable (c.target.indicator (F ∘ c.symm))
      (Measure.map c (μ.restrict c.source)) ∧
    AEStronglyMeasurable (fun y => F (c.symm y)) (volume.restrict c.target) := by
  intro c
  have hF_r : AEStronglyMeasurable F (μ.restrict c.source) := hF.restrict
  set F₀ : M → ℝ := hF_r.mk F
  have hF₀_m : Measurable F₀ := hF_r.stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ x ∂(μ.restrict c.source), F x = F₀ x := hF_r.ae_eq_mk
  rw [ae_iff] at hae
  obtain ⟨N, hN_sub, hN_m, hN0⟩ := exists_measurable_superset_of_null hae
  have hme : MeasurableEmbedding (Subtype.val : c.target → E n) :=
    MeasurableEmbedding.subtype_coe c.open_target.measurableSet
  have h1 : Measurable (c.target.restrict c.symm) := c.continuousOn_symm.restrict.measurable
  let N' : Set (E n) := Subtype.val '' ((c.target.restrict c.symm) ⁻¹' (N ∩ c.source))
  have hN'_eq : N' = c.target ∩ c.symm ⁻¹' (N ∩ c.source) := by
    ext y
    simp only [N', 𝔒            , 𝓹               , Set.restrict_apply, 𝔩                ]
    constructor
    · rintro ⟨⟨y', hy'⟩, hmem, rfl⟩; exact ⟨hy', hmem⟩
    · rintro ⟨hy, hmem⟩; exact ⟨⟨y, hy⟩, hmem, rfl⟩
  have hN'_m : MeasurableSet N' := hme.measurableSet_image.mpr (h1 (hN_m.inter c.open_source.measurableSet))
  have hN'_sub : N' ⊆ c.target := by rw [hN'_eq]; exact 𝕃                    
  have hc_aem : AEMeasurable c (μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have hpre_eq : c ⁻¹' N' ∩ c.source = N ∩ c.source := by
    ext x
    simp only [hN'_eq, 𝔩                , 𝓹               ]
    constructor
    · rintro ⟨⟨_, hxN, _⟩, hxs⟩; rw [c.left_inv hxs] at hxN; exact ⟨hxN, hxs⟩
    · rintro ⟨hxN, hxs⟩
      refine ⟨⟨c.map_source hxs, ?_⟩, hxs⟩
      rw [c.left_inv hxs]; exact ⟨hxN, hxs⟩
  have hmapN' : Measure.map c (μ.restrict c.source) N' = 0 := by
    rw [Measure.map_apply_of_aemeasurable hc_aem hN'_m]
    have hsub : c ⁻¹' N' ∩ c.source = N ∩ c.source := hpre_eq
    have hle : (μ.restrict c.source) (c ⁻¹' N') ≤ (μ.restrict c.source) (c ⁻¹' N' ∩ c.source) := by
      have hae_src : ∀ᵐ x ∂(μ.restrict c.source), x ∈ c.source :=
        ae_restrict_mem c.open_source.measurableSet
      have h1 : (μ.restrict c.source) (c ⁻¹' N' \ (c ⁻¹' N' ∩ c.source)) = 0 := by
        refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hae_src)
        exact fun hxs => hx.2 ⟨hx.1, hxs⟩
      calc (μ.restrict c.source) (c ⁻¹' N')
          ≤ (μ.restrict c.source) ((c ⁻¹' N' ∩ c.source) ∪ (c ⁻¹' N' \ (c ⁻¹' N' ∩ c.source))) :=
            measure_mono (fun x hx => by by_cases h : x ∈ c.source <;> simp [hx, h])
        _ ≤ (μ.restrict c.source) (c ⁻¹' N' ∩ c.source) +
            (μ.restrict c.source) (c ⁻¹' N' \ (c ⁻¹' N' ∩ c.source)) := measure_union_le _ _
        _ = (μ.restrict c.source) (c ⁻¹' N' ∩ c.source) := by rw [h1, add_zero]
    refine le_antisymm (hle.trans ?_) zero_le'
    rw [hsub, Measure.restrict_apply (hN_m.inter c.open_source.measurableSet),
      𝕘              , 𝕝             ]
    simpa [Measure.restrict_apply hN_m] using hN0.le
  have hvolN' : volume N' = 0 := volume_eq_zero_of_chart_measure_eq_zero hvol hN'_sub hN'_m hmapN'
  have hind_m : Measurable (c.target.indicator (F₀ ∘ c.symm)) := measurable_chart_indicator a hF₀_m
  have hdiff_sub : {y : E n | c.target.indicator (F ∘ c.symm) y ≠ c.target.indicator (F₀ ∘ c.symm) y} ⊆ N' := by
    intro y hy
    by_cases hyt : y ∈ c.target
    · simp only [𝔮               , 𝒵                    hyt, 𝓶                  ] at hy
      rw [hN'_eq]
      exact ⟨hyt, hN_sub hy, c.map_target hyt⟩
    · simp only [𝔮               , 𝒷                       hyt, ne_eq, not_true_eq_false] at hy
  have hae_map : c.target.indicator (F ∘ c.symm) =ᵐ[Measure.map c (μ.restrict c.source)]
      c.target.indicator (F₀ ∘ c.symm) := by
    rw [𝖒                  , ae_iff]
    exact measure_mono_null hdiff_sub hmapN'
  have hae_vol : (fun y => F (c.symm y)) =ᵐ[volume.restrict c.target]
      c.target.indicator (F₀ ∘ c.symm) := by
    have hvolN'_r : (volume.restrict c.target) N' = 0 := by
      rw [Measure.restrict_apply hN'_m, 𝓬                                hN'_sub]; exact hvolN'
    have hnot : ∀ᵐ y ∂(volume.restrict c.target), y ∉ N' := by
      rw [ae_iff]; simpa using hvolN'_r
    filter_upwards [ae_restrict_mem c.open_target.measurableSet, hnot] with y hyt hyN'
    by_contra hne
    have hmem : y ∈ {y | c.target.indicator (F ∘ c.symm) y ≠ c.target.indicator (F₀ ∘ c.symm) y} := by
      simpa [𝒵                    hyt] using hne
    exact hyN' (hdiff_sub hmem)
  exact ⟨hind_m.aestronglyMeasurable.congr hae_map.symm,
    hind_m.aestronglyMeasurable.congr hae_vol.symm⟩

lemma w_raw_eq (g : OMA.S_mo_68893.MetricData n M) {a : M}
    (P : Matrix (Fin n) (Fin n) ℝ) (y : E n) :
    𝒜         (Pᵀ * OMA.S_mo_68893.gram g (chartAt (E n) a) y * P).det =
      |P.det| * 𝒜         (OMA.S_mo_68893.gram g (chartAt (E n) a) y).det := by
  have hdet : (Pᵀ * OMA.S_mo_68893.gram g (chartAt (E n) a) y * P).det =
      P.det ^ 2 * (OMA.S_mo_68893.gram g (chartAt (E n) a) y).det := by
    simp [𝕔             , 𝔂                   ]; ring
  rw [hdet, 𝓈             (sq_nonneg _), 𝕆                  ]

lemma integral_restrict_source_eq_normalized [MeasurableSpace M] [BorelSpace M]
    {g : OMA.S_mo_68893.MetricData n M} {μ : Measure M} (hvol : OMA.S_mo_68893.IsVolume g μ)
    {a : M} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det)
    {F : M → ℝ} (hF : AEStronglyMeasurable F μ) :
    let c := chartAt (E n) a
    let A := (matrixToCLE P hP).symm
    let w_raw : E n → ℝ := fun z => 𝒜         (Pᵀ * OMA.S_mo_68893.gram g c (A.symm z) * P).det
    (∫ x in c.source, F x ∂μ = ∫ z in A '' c.target, F (c.symm (A.symm z)) * w_raw z) ∧
    (IntegrableOn F c.source μ ↔
      IntegrableOn (fun z => F (c.symm (A.symm z)) * w_raw z) (A '' c.target) volume) := by
  intro c A w_raw
  have hc_aem : AEMeasurable c (μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have hcomp_asm := (aestronglyMeasurable_chart_comp (a := a) hvol hF).1
  have hae_comp : (fun x => c.target.indicator (F ∘ c.symm) (c x)) =ᵐ[μ.restrict c.source] F := by
    filter_upwards [ae_restrict_mem c.open_source.measurableSet] with x hx
    simp [𝒵                    (c.map_source hx), c.left_inv hx]
  have hdens_aem : AEMeasurable
      (fun y => 𝒥              (𝒜         (OMA.S_mo_68893.gram g c y).det))
      (volume.restrict c.target) :=
    ((gram_sqrt_det_contDiffOn g a).continuousOn.aemeasurable c.open_target.measurableSet).ennreal_ofReal
  have hdens_lt : ∀ᵐ y ∂(volume.restrict c.target),
      𝒥              (𝒜         (OMA.S_mo_68893.gram g c y).det) < ⊤ :=
    𝒞                           fun _ => 𝔗                    
  have hAs_meas : MeasurableSet (A '' c.target) :=
    (A.toHomeomorph.isOpenMap c.target c.open_target).measurableSet
  have hAs_img : A.symm '' (A '' c.target) = c.target := by
    ext y; simp [A.symm_apply_apply]
  have hAs_fd : ∀ z ∈ A '' c.target, HasFDerivWithinAt (A.symm : E n → E n)
      (A.symm : E n →L[ℝ] E n) (A '' c.target) z :=
    fun z _ => A.symm.hasFDerivAt.hasFDerivWithinAt
  have hAs_det : |(A.symm : E n →L[ℝ] E n).det| = |P.det| := by
    change |(matrixToCLE P hP : E n →L[ℝ] E n).det| = |P.det|
    rw [matrixToCLE_det P hP]
  have hint_eq : ∫ x in c.source, F x ∂μ =
      ∫ z in A '' c.target, F (c.symm (A.symm z)) * w_raw z := by
    calc ∫ x in c.source, F x ∂μ
        = ∫ x in c.source, c.target.indicator (F ∘ c.symm) (c x) ∂μ :=
            (𝒪                               hae_comp).symm
      _ = ∫ y, c.target.indicator (F ∘ c.symm) y ∂Measure.map c (μ.restrict c.source) :=
            (𝕨                          hc_aem hcomp_asm).symm
      _ = ∫ y, c.target.indicator (F ∘ c.symm) y ∂
            ((volume.restrict c.target).withDensity
              (fun y => 𝒥              (𝒜         (OMA.S_mo_68893.gram g c y).det))) := by
            rw [hvol a]
      _ = ∫ y in c.target,
            (𝒥              (𝒜         (OMA.S_mo_68893.gram g c y).det)).toReal •
              c.target.indicator (F ∘ c.symm) y :=
            integral_withDensity_eq_integral_toReal_smul₀ hdens_aem hdens_lt _
      _ = ∫ y in c.target, F (c.symm y) * 𝒜         (OMA.S_mo_68893.gram g c y).det := by
            refine 𝓎                                   c.open_target.measurableSet fun y hy => ?_
            rw [𝓒                     (𝒳                _), smul_eq_mul,
              𝒵                    hy, 𝓶                  , mul_comm]
      _ = ∫ y in A.symm '' (A '' c.target),
            F (c.symm y) * 𝒜         (OMA.S_mo_68893.gram g c y).det := by rw [hAs_img]
      _ = ∫ z in A '' c.target,
            |(A.symm : E n →L[ℝ] E n).det| •
              (F (c.symm (A.symm z)) * 𝒜         (OMA.S_mo_68893.gram g c (A.symm z)).det) :=
            𝓖                                                            volume hAs_meas hAs_fd
              A.symm.injective.injOn _
      _ = ∫ z in A '' c.target, F (c.symm (A.symm z)) * w_raw z := by
            refine 𝓎                                   hAs_meas fun z hz => ?_
            have hy : A.symm z ∈ c.target := by
              rcases hz with ⟨y', hy', rfl⟩; simpa using hy'
            dsimp only [w_raw]
            rw [hAs_det, smul_eq_mul, w_raw_eq g (a := a) P (A.symm z)]
            ring
  have hint_iff : IntegrableOn F c.source μ ↔
      IntegrableOn (fun z => F (c.symm (A.symm z)) * w_raw z) (A '' c.target) volume := by
    calc IntegrableOn F c.source μ
        ↔ Integrable (fun x => c.target.indicator (F ∘ c.symm) (c x)) (μ.restrict c.source) :=
            𝕯                              hae_comp.symm
      _ ↔ Integrable (c.target.indicator (F ∘ c.symm)) (Measure.map c (μ.restrict c.source)) :=
            (𝕮                                    hcomp_asm hc_aem).symm
      _ ↔ Integrable (c.target.indicator (F ∘ c.symm))
            ((volume.restrict c.target).withDensity
              (fun y => 𝒥              (𝒜         (OMA.S_mo_68893.gram g c y).det))) := by
            rw [hvol a]
      _ ↔ Integrable (fun y =>
            (𝒥              (𝒜         (OMA.S_mo_68893.gram g c y).det)).toReal •
              c.target.indicator (F ∘ c.symm) y) (volume.restrict c.target) :=
            integrable_withDensity_iff_integrable_smul₀' hdens_aem hdens_lt
      _ ↔ IntegrableOn (fun y => F (c.symm y) * 𝒜         (OMA.S_mo_68893.gram g c y).det)
            c.target volume := by
            refine 𝔓                                    (fun y hy => ?_) c.open_target.measurableSet
            rw [𝓒                     (𝒳                _), smul_eq_mul,
              𝒵                    hy, 𝓶                  , mul_comm]
      _ ↔ IntegrableOn (fun y => F (c.symm y) * 𝒜         (OMA.S_mo_68893.gram g c y).det)
            (A.symm '' (A '' c.target)) volume := by rw [hAs_img]
      _ ↔ IntegrableOn (fun z =>
            |(A.symm : E n →L[ℝ] E n).det| •
              (F (c.symm (A.symm z)) * 𝒜         (OMA.S_mo_68893.gram g c (A.symm z)).det))
            (A '' c.target) volume :=
            𝕰                                                                     volume hAs_meas
              hAs_fd A.symm.injective.injOn _
      _ ↔ IntegrableOn (fun z => F (c.symm (A.symm z)) * w_raw z) (A '' c.target) volume := by
            refine 𝔓                                    (fun z _ => ?_) hAs_meas
            dsimp only [w_raw]
            rw [hAs_det, smul_eq_mul, w_raw_eq g (a := a) P (A.symm z)]
            ring
  exact ⟨hint_eq, hint_iff⟩

noncomputable def extendChart (c : OpenPartialHomeomorph M (E n)) (A : E n ≃L[ℝ] E n)
    (ψ : E n → ℝ) (x : M) : ℝ := by
  classical
  exact if x ∈ c.source then ψ (A (c x)) else 0

lemma extendChart_eq_zero_of_not_mem (c : OpenPartialHomeomorph M (E n)) (A : E n ≃L[ℝ] E n)
    (ψ : E n → ℝ) {x : M} (hx : x ∉ c.source) :
    extendChart c A ψ x = 0 := by
  simp [extendChart, hx]

lemma extendChart_comp_symm (c : OpenPartialHomeomorph M (E n)) (A : E n ≃L[ℝ] E n)
    (ψ : E n → ℝ) {z : E n} (hz : z ∈ A '' c.target) :
    extendChart c A ψ (c.symm (A.symm z)) = ψ z := by
  rcases hz with ⟨y, hy, rfl⟩
  have h1 : A.symm (A y) = y := A.symm_apply_apply y
  rw [h1]
  have hx : c.symm y ∈ c.source := c.map_target hy
  simp [extendChart, hx, c.right_inv hy]

lemma extendChart_contMDiff {a : M} (A : E n ≃L[ℝ] E n) {ψ : E n → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ A '' (chartAt (E n) a).target) :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (extendChart (chartAt (E n) a) A ψ) := by
  set c := chartAt (E n) a
  intro x
  by_cases hx : x ∈ c.source
  · have hcomp : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (fun u => ψ (A (c u))) x := by
      have h1 : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ c x :=
        (contMDiffOn_chart (I := 𝓘(ℝ, E n)) (H := E n) (n := ∞) (x := a)).contMDiffAt
          (c.open_source.mem_nhds hx)
      have h2 : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (ψ ∘ A) (c x) :=
        ((hψ_cd.comp A.contDiff).contMDiff).contMDiffAt
      exact h2.comp x h1
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hx] with u hu
    simp [extendChart, hu]
  · let K : Set M := c.symm '' (A.symm '' tsupport ψ)
    have hA_sub : A.symm '' tsupport ψ ⊆ c.target := by
      rintro y ⟨z, hz, rfl⟩
      rcases hψ_sub hz with ⟨y', hy', rfl⟩
      simpa using hy'
    have hK_cpt : IsCompact K :=
      (hψ_cs.image A.symm.continuous).image_of_continuousOn (c.continuousOn_symm.mono hA_sub)
    have hK_sub : K ⊆ c.source := by
      rintro u ⟨y, hy, rfl⟩
      exact c.map_target (hA_sub hy)
    have hx_not_K : x ∉ K := fun hxK => hx (hK_sub hxK)
    have hK_closed : IsClosed K := hK_cpt.isClosed
    have h0 : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)) x := contMDiffAt_const
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [hK_closed.isOpen_compl.mem_nhds hx_not_K] with u hu
    by_cases hus : u ∈ c.source
    · simp only [extendChart, hus, ↓reduceIte]
      by_contra hne
      have hmem : A (c u) ∈ tsupport ψ := subset_tsupport ψ hne
      have huK : u ∈ K := ⟨c u, ⟨A (c u), hmem, A.symm_apply_apply _⟩, c.left_inv hus⟩
      exact hu huK
    · simp [extendChart, hus]

lemma normGram_posDef (g : OMA.S_mo_68893.MetricData n M) {a : M}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) {y : E n}
    (hy : y ∈ (chartAt (E n) a).target) :
    (Pᵀ * OMA.S_mo_68893.gram g (chartAt (E n) a) y * P).PosDef := by
  have hG := gram_posDef g hy
  have hHerm : (Pᵀ * OMA.S_mo_68893.gram g (chartAt (E n) a) y * P).IsHermitian := by
    rw [𝔇                 , 𝓇                                           ,
      𝔜                   , 𝔜                   , 𝕽                         ]
    have hGT : (OMA.S_mo_68893.gram g (chartAt (E n) a) y)ᵀ =
        OMA.S_mo_68893.gram g (chartAt (E n) a) y := by
      simpa [𝔇                 , 𝓇                                           ] using hG.isHermitian
    rw [hGT, 𝓰               ]
  refine 𝔍                                      hHerm fun v hv => ?_
  have hPv : P *ᵥ v ≠ 0 := by
    intro h0
    have h1 := congrArg (P⁻¹ *ᵥ ·) h0
    rw [𝓩                   , 𝓑                      P hP, 𝓿                , 𝖀                 ] at h1
    exact hv h1
  have hdot : star v ⬝ᵥ ((Pᵀ * OMA.S_mo_68893.gram g (chartAt (E n) a) y * P) *ᵥ v) =
      star (P *ᵥ v) ⬝ᵥ (OMA.S_mo_68893.gram g (chartAt (E n) a) y *ᵥ (P *ᵥ v)) := by
    calc star v ⬝ᵥ ((Pᵀ * OMA.S_mo_68893.gram g (chartAt (E n) a) y * P) *ᵥ v)
        = v ⬝ᵥ (Pᵀ *ᵥ (OMA.S_mo_68893.gram g (chartAt (E n) a) y *ᵥ (P *ᵥ v))) := by
            simp only [star_trivial, 𝓰               , 𝓩                   ]
      _ = (P *ᵥ v) ⬝ᵥ (OMA.S_mo_68893.gram g (chartAt (E n) a) y *ᵥ (P *ᵥ v)) := by
            rw [𝖂                       , 𝕺                      ]
      _ = star (P *ᵥ v) ⬝ᵥ (OMA.S_mo_68893.gram g (chartAt (E n) a) y *ᵥ (P *ᵥ v)) := by
            simp only [star_trivial]
  rw [hdot]
  exact hG.dotProduct_mulVec_pos hPv

lemma inner_eq_inv_normGram (g : OMA.S_mo_68893.MetricData n M) {a : M}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) {y : E n}
    (hy : y ∈ (chartAt (E n) a).target)
    (v : TangentSpace 𝓘(ℝ, E n) ((chartAt (E n) a).symm y)) :
    let c := chartAt (E n) a
    let g_z := Pᵀ * OMA.S_mo_68893.gram g c y * P
    let cov : Fin n → ℝ := fun i =>
      ∑ m : Fin n, P m i * g.inner (c.symm y) v (OMA.S_mo_68893.coordVector c y m)
    g.inner (c.symm y) v v = ∑ i : Fin n, ∑ j : Fin n, g_z⁻¹ i j * cov i * cov j := by
  intro c g_z cov
  let e_z : Fin n → TangentSpace 𝓘(ℝ, E n) (c.symm y) :=
    fun i => ∑ m : Fin n, P m i • OMA.S_mo_68893.coordVector c y m
  have hcov_eq : ∀ i, cov i = g.inner (c.symm y) v (e_z i) := by
    intro i; simp only [cov, e_z, map_sum, map_smul, smul_eq_mul]
  have hez_inner : ∀ i j, g.inner (c.symm y) (e_z i) (e_z j) = g_z i j := by
    intro i j
    simp only [e_z, map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, 𝓱               ,
      Pi.smul_apply, smul_eq_mul]
    simp only [g_z, 𝔏               , 𝔵                     , OMA.S_mo_68893.gram, 𝔫              ,
      𝓂             , 𝓆             ]
    refine 𝒬                rfl fun m _ => 𝒬                rfl fun k _ => ?_
    ring
  -- Express v in the e_z basis: v = ∑ j, α j • e_z j
  let β : Fin n → ℝ := fun m =>
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (c.symm y)))
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y) v)).ofLp m
  let α : Fin n → ℝ := P⁻¹ *ᵥ β
  have hv_eq : v = ∑ j : Fin n, α j • e_z j := by
    have hv0 := tangent_eq_sum_coordVector (a := a) hy v
    conv_lhs => rw [hv0]
    have hPα : P *ᵥ α = β := by
      dsimp only [α]
      rw [𝓩                   , 𝔶                      P hP, 𝓿                ]
    simp only [e_z, 𝕒              , smul_smul]
    rw [𝓴              ]
    refine 𝒬                rfl fun m _ => ?_
    rw [← 𝕐              ]
    congr 1
    have hm := congrFun hPα m
    simp only [𝓵            , dotProduct] at hm
    change β m = ∑ j : Fin n, α j * P m j
    rw [← hm]
    refine 𝒬                rfl fun j _ => mul_comm _ _
  have hcov_gz : cov = g_z *ᵥ α := by
    ext i
    rw [hcov_eq i]
    conv_lhs => rw [hv_eq]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, 𝓱               ,
      Pi.smul_apply, smul_eq_mul, hez_inner, 𝓵            , dotProduct]
    refine 𝒬                rfl fun j _ => ?_
    have hsym : g_z j i = g_z i j := by
      rw [← hez_inner j i, ← hez_inner i j, g.symm]
    rw [hsym, mul_comm]
  have hgz_unit : IsUnit g_z.det := isUnit_iff_ne_zero.mpr (normGram_posDef g hP hy).det_pos.ne'
  have hα_eq : α = g_z⁻¹ *ᵥ cov := by
    rw [hcov_gz, 𝓩                   , 𝓑                      g_z hgz_unit, 𝓿                ]
  calc g.inner (c.symm y) v v
      = ∑ j : Fin n, α j * cov j := by
          have hlin : g.inner (c.symm y) (∑ j : Fin n, α j • e_z j) v =
              ∑ j : Fin n, α j * cov j := by
            simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, 𝓱               ,
              Pi.smul_apply, smul_eq_mul]
            refine 𝒬                rfl fun j _ => ?_
            rw [g.symm, hcov_eq j]
          rw [← hv_eq] at hlin
          exact hlin
    _ = ∑ j : Fin n, (∑ i : Fin n, g_z⁻¹ j i * cov i) * cov j := by
          refine 𝒬                rfl fun j _ => ?_
          rw [congrFun hα_eq j]; simp [𝓵            , dotProduct]
    _ = ∑ i : Fin n, ∑ j : Fin n, g_z⁻¹ i j * cov i * cov j := by
          simp only [𝓂             ]
          rw [𝓴              ]
          refine 𝒬                rfl fun i _ => 𝒬                rfl fun j _ => ?_
          have hinv_sym : g_z⁻¹ j i = g_z⁻¹ i j := by
            have hH := (normGram_posDef g hP hy).inv.isHermitian
            have hT : (g_z⁻¹)ᵀ = g_z⁻¹ := by
              simpa [𝔇                 , 𝓇                                           ] using hH
            exact congrFun (congrFun hT i) j
          rw [hinv_sym]

lemma mfderiv_extendChart_eq (g : OMA.S_mo_68893.MetricData n M) {a : M}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det)
    {ψ : E n → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ (matrixToCLE P hP).symm '' (chartAt (E n) a).target)
    {z : E n} (hz : z ∈ (matrixToCLE P hP).symm '' (chartAt (E n) a).target)
    (v : TangentSpace 𝓘(ℝ, E n) ((chartAt (E n) a).symm (matrixToCLE P hP z))) :
    let c := chartAt (E n) a
    let A := (matrixToCLE P hP).symm
    let y := matrixToCLE P hP z
    let x := c.symm y
    let g_z := Pᵀ * OMA.S_mo_68893.gram g c y * P
    let cov : Fin n → ℝ := fun i =>
      ∑ m : Fin n, P m i * g.inner x v (OMA.S_mo_68893.coordVector c y m)
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (extendChart c A ψ x)
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) (extendChart c A ψ) x v) =
      ∑ i : Fin n, ∑ j : Fin n, g_z⁻¹ i j * cov i * pderiv j ψ z := by
  intro c A y x g_z cov
  have hy : y ∈ c.target := by
    rcases hz with ⟨y', hy', rfl⟩
    simpa [A, y] using hy'
  let e_z : Fin n → TangentSpace 𝓘(ℝ, E n) x :=
    fun j => ∑ m : Fin n, P m j • OMA.S_mo_68893.coordVector c y m
  have hcov_eq : ∀ i, cov i = g.inner x v (e_z i) := by
    intro i; simp only [cov, e_z, map_sum, map_smul, smul_eq_mul]
  have hez_inner : ∀ i j, g.inner x (e_z i) (e_z j) = g_z i j := by
    intro i j
    simp only [e_z, map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, 𝓱               ,
      Pi.smul_apply, smul_eq_mul]
    simp only [g_z, 𝔏               , 𝔵                     , OMA.S_mo_68893.gram, 𝔫              ,
      𝓂             , 𝓆             ]
    refine 𝒬                rfl fun m _ => 𝒬                rfl fun k _ => ?_
    ring
  let β : Fin n → ℝ := fun m =>
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x))
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c x v)).ofLp m
  let α : Fin n → ℝ := P⁻¹ *ᵥ β
  have hv_eq : v = ∑ j : Fin n, α j • e_z j := by
    have hv0 := tangent_eq_sum_coordVector (a := a) hy v
    conv_lhs => rw [hv0]
    have hPα : P *ᵥ α = β := by
      dsimp only [α]
      rw [𝓩                   , 𝔶                      P hP, 𝓿                ]
    simp only [e_z, 𝕒              , smul_smul]
    rw [𝓴              ]
    refine 𝒬                rfl fun m _ => ?_
    rw [← 𝕐              ]
    congr 1
    have hm := congrFun hPα m
    simp only [𝓵            , dotProduct] at hm
    change β m = ∑ j : Fin n, α j * P m j
    rw [← hm]
    refine 𝒬                rfl fun j _ => mul_comm _ _
  have hcov_gz : cov = g_z *ᵥ α := by
    ext i
    rw [hcov_eq i]
    conv_lhs => rw [hv_eq]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, 𝓱               ,
      Pi.smul_apply, smul_eq_mul, hez_inner, 𝓵            , dotProduct]
    refine 𝒬                rfl fun j _ => ?_
    have hsym : g_z j i = g_z i j := by
      rw [← hez_inner j i, ← hez_inner i j, g.symm]
    rw [hsym, mul_comm]
  have hgz_unit : IsUnit g_z.det := isUnit_iff_ne_zero.mpr (normGram_posDef g hP hy).det_pos.ne'
  have hα_eq : α = g_z⁻¹ *ᵥ cov := by
    rw [hcov_gz, 𝓩                   , 𝓑                      g_z hgz_unit, 𝓿                ]
  -- Evaluate mfderiv (extendChart c A ψ) x on each e_z j
  have hmd_ez : ∀ j : Fin n,
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (extendChart c A ψ x)
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) (extendChart c A ψ) x (e_z j)) = pderiv j ψ z := by
    intro j
    have hx_src : x ∈ c.source := c.map_target hy
    have hev : extendChart c A ψ =ᶠ[𝓝 x] (fun u => ψ (A (c u))) :=
      𝓠                        (c.open_source.mem_nhds hx_src) fun u hu => by simp [extendChart, hu]
    have hmd_c : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) c x :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, E n)) (H := E n) (n := ∞) (x := a)).contMDiffAt
        (c.open_source.mem_nhds hx_src)).mdifferentiableAt (by simp)
    have hmd_ψA : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) (ψ ∘ A) (c x) :=
      ((hψ_cd.comp A.contDiff).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp x hmd_ψA hmd_c
    have hrew := congrArg (fun L => L (e_z j)) (hev.mfderiv_eq.trans hcomp)
    change mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) (extendChart c A ψ) x (e_z j) = pderiv j ψ z
    have hrew' : mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) (extendChart c A ψ) x (e_z j) =
        mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) (ψ ∘ A) (c x) (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c x (e_z j)) := hrew
    rw [hrew']
    have hcz : c x = y := c.right_inv hy
    have hvec : NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x)
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c x (e_z j)) = matrixToCLE P hP (EuclideanSpace.single j (1 : ℝ)) := by
      dsimp only [e_z, x]
      simp only [map_sum, map_smul]
      have hsum : ∑ m : Fin n, P m j •
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (c.symm y)))
            (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c (c.symm y) (OMA.S_mo_68893.coordVector c y m)) =
          ∑ m : Fin n, P m j • EuclideanSpace.single m (1 : ℝ) :=
        𝒬                rfl fun m _ => by rw [mfderiv_chart_coordVector (a := a) hy m]
      exact hsum.trans (matrixToCLE_single P hP j).symm
    have hmd_fderiv : mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) (ψ ∘ A) (c x) = fderiv ℝ (ψ ∘ A) (c x) :=
      mfderiv_eq_fderiv
    have hfd_comp : fderiv ℝ (ψ ∘ A) y = (fderiv ℝ ψ (A y)).comp (A : E n →L[ℝ] E n) := by
      have h1 : HasFDerivAt ψ (fderiv ℝ ψ (A y)) (A y) :=
        (hψ_cd.differentiable (by simp) (A y)).hasFDerivAt
      exact (h1.comp y A.hasFDerivAt).fderiv
    have hAy : A y = z := A.apply_symm_apply z
    rw [hmd_fderiv]
    have hvec' : mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c x (e_z j) =
        matrixToCLE P hP (EuclideanSpace.single j (1 : ℝ)) := hvec
    rw [hvec', hcz, hfd_comp]
    change (fderiv ℝ ψ (A y)) (A (matrixToCLE P hP (EuclideanSpace.single j (1 : ℝ)))) = pderiv j ψ z
    have hAA : A (matrixToCLE P hP (EuclideanSpace.single j (1 : ℝ))) = EuclideanSpace.single j (1 : ℝ) :=
      A.apply_symm_apply _
    rw [hAy, hAA]; rfl
  conv_lhs => rw [hv_eq]
  simp only [map_sum, map_smul, smul_eq_mul, hmd_ez]
  calc ∑ j : Fin n, α j * pderiv j ψ z
      = ∑ j : Fin n, (∑ i : Fin n, g_z⁻¹ j i * cov i) * pderiv j ψ z := by
          refine 𝒬                rfl fun j _ => ?_
          rw [congrFun hα_eq j]; simp [𝓵            , dotProduct]
    _ = ∑ i : Fin n, ∑ j : Fin n, g_z⁻¹ i j * cov i * pderiv j ψ z := by
          simp only [𝓂             ]
          rw [𝓴              ]
          refine 𝒬                rfl fun i _ => 𝒬                rfl fun j _ => ?_
          have hinv_sym : g_z⁻¹ j i = g_z⁻¹ i j := by
            have hH := (normGram_posDef g hP hy).inv.isHermitian
            have hT : (g_z⁻¹)ᵀ = g_z⁻¹ := by
              simpa [𝔇                 , 𝓇                                           ] using hH
            exact congrFun (congrFun hT i) j
          rw [hinv_sym]

/-! #### Chunk 5C: Cutoff helpers, normalized weak derivatives/PDE, and quadratic lower bound -/

lemma contDiff_mul_cutoff_of_contDiffOn {U : Set (E n)} (hU : IsOpen U)
    {f κ : E n → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hκ_cd : ContDiff ℝ ∞ κ) (hκ_cs : HasCompactSupport κ) (hκ_sub : tsupport κ ⊆ U) :
    ContDiff ℝ ∞ (fun z => κ z * f z) ∧ HasCompactSupport (fun z => κ z * f z) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_, hκ_cs.mul_right⟩
  by_cases hz : z ∈ U
  · exact hκ_cd.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hz))
  · have hnot : z ∉ tsupport κ := fun h => hz (hκ_sub h)
    have h0 : ContDiffAt ℝ ∞ (fun _ : E n => (0 : ℝ)) z := contDiffAt_const
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport κ).isOpen_compl.mem_nhds hnot] with y hy
    have hκ0 : κ y = 0 := by
      by_contra hne; exact hy (subset_tsupport κ hne)
    simp [hκ0]

lemma chart_pullback_smooth {a : M} (A : E n ≃L[ℝ] E n) {z₀ : E n} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall z₀ (2 * r) ⊆ A '' (chartAt (E n) a).target)
    {η_M : M → ℝ} (hη_cmd : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ η_M)
    (hη_supp : ∀ x, η_M x ≠ 0 → x ∈ (chartAt (E n) a).symm '' (A.symm '' Metric.ball z₀ (2 * r))) :
    let c := chartAt (E n) a
    ∃ χ : E n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.closedBall z₀ (2 * r) ∧
      (∀ x : M, η_M x = extendChart c A χ x) ∧
      (∀ z ∈ A '' c.target, χ z = η_M (c.symm (A.symm z))) := by
  classical
  intro c
  let χ : E n → ℝ := fun z => if z ∈ A '' c.target then η_M (c.symm (A.symm z)) else 0
  have hχ_supp : 𝔊                χ ⊆ Metric.ball z₀ (2 * r) := by
    intro z hz
    simp only [𝓀                   , χ] at hz
    by_cases hzt : z ∈ A '' c.target
    · simp only [hzt, ↓reduceIte] at hz
      rcases hη_supp _ hz with ⟨y, ⟨z', hz', rfl⟩, heq⟩
      have hy : A.symm z ∈ c.target := by
        rcases hzt with ⟨y1, hy1, rfl⟩; simpa using hy1
      have hy' : A.symm z' ∈ c.target := by
        have hmem : z' ∈ A '' c.target := hball (Metric.ball_subset_closedBall hz')
        rcases hmem with ⟨y2, hy2, rfl⟩; simpa using hy2
      have hyeq : A.symm z' = A.symm z := by
        have := congrArg c heq
        rwa [c.right_inv hy', c.right_inv hy] at this
      have hzeq : z' = z := A.symm.injective hyeq
      rwa [← hzeq]
    · simp only [hzt, ↓reduceIte, ne_eq, not_true_eq_false] at hz
  have hχ_tsupp : tsupport χ ⊆ Metric.closedBall z₀ (2 * r) :=
    closure_minimal (hχ_supp.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hχ_cs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ (2 * r))
      (hχ_supp.trans Metric.ball_subset_closedBall)
  have hAt_open : IsOpen (A '' c.target) := A.toHomeomorph.isOpenMap c.target c.open_target
  have hχ_cd : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzt : z ∈ A '' c.target
    · have hy : A.symm z ∈ c.target := by
        rcases hzt with ⟨y1, hy1, rfl⟩
        rw [A.symm_apply_apply]; exact hy1
      have h1 : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ (c.symm ∘ A.symm) z := by
        have ha1 : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ c.symm (A.symm z) :=
          (contMDiffOn_chart_symm (I := 𝓘(ℝ, E n)) (H := E n) (n := ∞) (x := a)).contMDiffAt
            (c.open_target.mem_nhds hy)
        have ha2 : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ A.symm z :=
          A.symm.contDiff.contMDiff.contMDiffAt
        exact ha1.comp z ha2
      have h2 : ContDiffAt ℝ ∞ (fun w => η_M (c.symm (A.symm w))) z :=
        (contMDiffAt_iff_contDiffAt).mp ((hη_cmd.contMDiffAt).comp z h1)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hAt_open.mem_nhds hzt] with w hw
      dsimp only [χ]
      rw [if_pos hw]
    · have hnot : z ∉ Metric.closedBall z₀ (2 * r) := fun h => hzt (hball h)
      have h0 : ContDiffAt ℝ ∞ (fun _ : E n => (0 : ℝ)) z := contDiffAt_const
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
      change χ w = 0
      by_contra hne
      exact hw (hχ_tsupp (subset_tsupport χ hne))
  have hη_eq : ∀ x : M, η_M x = extendChart c A χ x := by
    intro x
    by_cases hx : x ∈ c.source
    · have hzt : A (c x) ∈ A '' c.target := ⟨c x, c.map_source hx, rfl⟩
      simp only [extendChart, if_pos hx, χ, if_pos hzt, A.symm_apply_apply, c.left_inv hx]
    · rw [extendChart_eq_zero_of_not_mem c A χ hx]
      by_contra hne
      rcases hη_supp x hne with ⟨y, ⟨z', hz', rfl⟩, rfl⟩
      have hmem : z' ∈ A '' c.target := hball (Metric.ball_subset_closedBall hz')
      rcases hmem with ⟨y2, hy2, hz'eq⟩
      have hy' : A.symm z' ∈ c.target := by rw [← hz'eq, A.symm_apply_apply]; exact hy2
      exact hx (c.map_target hy')
  have hχ_val : ∀ z ∈ A '' c.target, χ z = η_M (c.symm (A.symm z)) := by
    intro z hz
    dsimp only [χ]
    rw [if_pos hz]
  exact ⟨χ, hχ_cd, hχ_cs, hχ_tsupp, hη_eq, hχ_val⟩

lemma quad_form_lower_bound {M : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    (hM : ∀ i j, |M i j - (if i = j then (1 : ℝ) else 0)| ≤ η) (y : Fin n → ℝ) :
    (1 - (n : ℝ) * η) * (∑ k : Fin n, (y k) ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, M i j * y i * y j := by
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, M i j * y i * y j) =
      (∑ k : Fin n, (y k) ^ 2) +
      ∑ i : Fin n, ∑ j : Fin n, (M i j - (if i = j then (1 : ℝ) else 0)) * y i * y j := by
    have hdiag : (∑ k : Fin n, (y k) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * y i * y j := by
      refine 𝒬                rfl fun i _ => ?_
      simp [sq]
    rw [hdiag, ← 𝓗                     ]
    refine 𝒬                rfl fun i _ => ?_
    rw [← 𝓗                     ]
    refine 𝒬                rfl fun j _ => by ring
  have herr : |∑ i : Fin n, ∑ j : Fin n, (M i j - (if i = j then (1 : ℝ) else 0)) * y i * y j| ≤
      (n : ℝ) * η * (∑ k : Fin n, (y k) ^ 2) := by
    have h1 : |∑ i : Fin n, ∑ j : Fin n, (M i j - (if i = j then (1 : ℝ) else 0)) * y i * y j| ≤
        ∑ i : Fin n, ∑ j : Fin n, η * |y i| * |y j| := by
      calc _ ≤ ∑ i : Fin n, |∑ j : Fin n, (M i j - (if i = j then (1 : ℝ) else 0)) * y i * y j| :=
              𝔰                         _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |(M i j - (if i = j then (1 : ℝ) else 0)) * y i * y j| :=
              𝒴                 fun i _ => 𝔰                         _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, η * |y i| * |y j| := by
              refine 𝒴                 fun i _ => 𝒴                 fun j _ => ?_
              rw [abs_mul, abs_mul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg _)) (abs_nonneg _)
    have h2 : (∑ i : Fin n, ∑ j : Fin n, η * |y i| * |y j|) = η * (∑ k : Fin n, |y k|) ^ 2 := by
      rw [sq, 𝓂             , 𝓆             ]
      refine 𝒬                rfl fun i _ => ?_
      rw [𝓆             , 𝓆             ]
      refine 𝒬                rfl fun j _ => by ring
    have hcs : (∑ k : Fin n, |y k|) ^ 2 ≤ (n : ℝ) * ∑ k : Fin n, (y k) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := 𝒯          ) (f := fun k : Fin n => |y k|)
      simpa [𝔐               , 𝓮               , sq_abs] using h
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hne0 : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      have hη_nn : 0 ≤ η :=
        (abs_nonneg _).trans (hM (Classical.arbitrary (Fin n)) (Classical.arbitrary (Fin n)))
      calc _ ≤ η * (∑ k : Fin n, |y k|) ^ 2 := h2 ▸ h1
        _ ≤ η * ((n : ℝ) * ∑ k : Fin n, (y k) ^ 2) := mul_le_mul_of_nonneg_left hcs hη_nn
        _ = (n : ℝ) * η * ∑ k : Fin n, (y k) ^ 2 := by ring
  have hlow := (abs_le.mp herr).1
  linarith

lemma weakPartial_normalized [MeasurableSpace M] [BorelSpace M]
    {g : OMA.S_mo_68893.MetricData n M} {μ : Measure M}
    {u : M → ℝ} {X : OMA.S_mo_68893.FieldOn n M}
    (hH1 : OMA.S_mo_68893.HasH1Gradient g μ u X)
    {a : M} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det)
    {B : Set (E n)} (hB_open : IsOpen B) (hB_sub : B ⊆ (matrixToCLE P hP).symm '' (chartAt (E n) a).target)
    (i : Fin n) {ψ : E n → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ B) :
    let c := chartAt (E n) a
    let A := (matrixToCLE P hP).symm
    let u_z : E n → ℝ := B.indicator (fun z => u (c.symm (A.symm z)))
    let X_z : Fin n → E n → ℝ := fun k =>
      B.indicator (fun z => ∑ m : Fin n, P m k *
        g.inner (c.symm (A.symm z)) (X (c.symm (A.symm z))) (OMA.S_mo_68893.coordVector c (A.symm z) m))
    ∫ z : E n, X_z i z * ψ z = -(∫ z : E n, u_z z * pderiv i ψ z) := by
  intro c A u_z X_z
  let φ : E n → ℝ := fun y => ψ (A y)
  have hφ_cd : ContDiff ℝ ∞ φ := hψ_cd.comp A.contDiff
  have hφ_cs : HasCompactSupport φ := hψ_cs.comp_homeomorph A.toHomeomorph
  have hφ_tsupp : tsupport φ ⊆ c.target := by
    have h1 : tsupport φ = A.symm '' tsupport ψ := by
      have h2 : 𝔊                φ = A.toHomeomorph ⁻¹' 𝔊                ψ := rfl
      rw [tsupport, h2, ← A.toHomeomorph.preimage_closure]
      ext y
      simp only [𝓹               , 𝔒            , Homeomorph.coe_toEquiv]
      constructor
      · intro hy; exact ⟨A y, hy, A.symm_apply_apply y⟩
      · rintro ⟨z, hz, rfl⟩
        change A (A.symm z) ∈ tsupport ψ
        rwa [A.apply_symm_apply]
    rw [h1]
    rintro y ⟨z, hz, rfl⟩
    rcases hB_sub (hψ_sub hz) with ⟨y', hy', hzy'⟩
    rw [← hzy', A.symm_apply_apply]
    exact hy'
  -- Chain rule: pderiv i ψ z = ∑ m, P m i * pderiv m φ (A.symm z)
  have hpderiv_chain : ∀ z : E n, pderiv i ψ z = ∑ m : Fin n, P m i * pderiv m φ (A.symm z) := by
    intro z
    have hcomp : ψ = φ ∘ A.symm := by ext w; simp [φ]
    have hfd : fderiv ℝ ψ z = (fderiv ℝ φ (A.symm z)).comp (A.symm : E n →L[ℝ] E n) := by
      have h1 : HasFDerivAt φ (fderiv ℝ φ (A.symm z)) (A.symm z) :=
        (hφ_cd.differentiable (by simp) (A.symm z)).hasFDerivAt
      have h2 : HasFDerivAt (φ ∘ A.symm) ((fderiv ℝ φ (A.symm z)).comp (A.symm : E n →L[ℝ] E n)) z :=
        h1.comp z A.symm.hasFDerivAt
      rw [← hcomp] at h2
      exact h2.fderiv
    change fderiv ℝ ψ z (EuclideanSpace.single i (1 : ℝ)) = _
    rw [hfd, ContinuousLinearMap.comp_apply]
    change fderiv ℝ φ (A.symm z) (matrixToCLE P hP (EuclideanSpace.single i (1 : ℝ))) = _
    rw [matrixToCLE_single P hP i, map_sum]
    refine 𝒬                rfl fun m _ => ?_
    rw [map_smul, smul_eq_mul]; rfl
  -- Integrability of each term on c.target
  have hAs_meas : MeasurableSet (A '' c.target) :=
    (A.toHomeomorph.isOpenMap c.target c.open_target).measurableSet
  have hAs_img : A.symm '' (A '' c.target) = c.target := by ext y; simp
  have hAs_fd : ∀ z ∈ A '' c.target, HasFDerivWithinAt (A.symm : E n → E n)
      (A.symm : E n →L[ℝ] E n) (A '' c.target) z :=
    fun z _ => A.symm.hasFDerivAt.hasFDerivWithinAt
  have hAs_det : |(A.symm : E n →L[ℝ] E n).det| = |P.det| := by
    change |(matrixToCLE P hP : E n →L[ℝ] E n).det| = |P.det|
    rw [matrixToCLE_det P hP]
  have hP_pos : 0 < |P.det| := abs_pos.mpr hP.ne_zero
  -- Summing the coordinate WeakPartial identities over m with weights P m i
  have hwm : ∀ m : Fin n,
      (∫ y in c.target, g.inner (c.symm y) (X (c.symm y)) (OMA.S_mo_68893.coordVector c y m) * φ y) =
      -(∫ y in c.target, u (c.symm y) * pderiv m φ y) := by
    intro m
    exact (hH1.2.2 a m).2.2 φ hφ_cd hφ_cs hφ_tsupp
  have hsum_y :
      (∫ y in c.target, ∑ m : Fin n, P m i *
        (g.inner (c.symm y) (X (c.symm y)) (OMA.S_mo_68893.coordVector c y m) * φ y)) =
      -(∫ y in c.target, ∑ m : Fin n, P m i * (u (c.symm y) * pderiv m φ y)) := by
    have hintL : ∀ m : Fin n, IntegrableOn
        (fun y => g.inner (c.symm y) (X (c.symm y)) (OMA.S_mo_68893.coordVector c y m) * φ y)
        c.target volume := by
      intro m
      have hloc := (hH1.2.2 a m).2.1
      have h1 : IntegrableOn (fun y => g.inner (c.symm y) (X (c.symm y)) (OMA.S_mo_68893.coordVector c y m))
          (tsupport φ) volume := hloc.integrableOn_compact_subset hφ_tsupp hφ_cs
      obtain ⟨Cφ, hCφ⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
      have h2 : IntegrableOn
          (fun y => g.inner (c.symm y) (X (c.symm y)) (OMA.S_mo_68893.coordVector c y m) * φ y)
          (tsupport φ) volume := by
        have hmul := h1.bdd_mul hφ_cd.continuous.aestronglyMeasurable
          (𝒞                           fun y => by simpa [𝒩               ] using hCφ y)
        exact hmul.congr (𝒞                           fun y => mul_comm _ _)
      have hind : Integrable ((tsupport φ).indicator
          (fun y => g.inner (c.symm y) (X (c.symm y)) (OMA.S_mo_68893.coordVector c y m) * φ y))
          (volume.restrict c.target) := by
        rw [𝓊                                      (isClosed_tsupport φ).measurableSet,
          𝔧                         ,
          Measure.restrict_restrict (isClosed_tsupport φ).measurableSet,
          𝓬                                hφ_tsupp]
        exact h2
      refine hind.congr (𝒞                           fun y => ?_)
      by_cases hy : y ∈ tsupport φ
      · simp [𝒵                    hy]
      · have hφ0 : φ y = 0 := by by_contra hne; exact hy (subset_tsupport φ hne)
        simp [𝒷                       hy, hφ0]
    have hintR : ∀ m : Fin n, IntegrableOn (fun y => u (c.symm y) * pderiv m φ y) c.target volume := by
      intro m
      have hloc := (hH1.2.2 a m).1
      have hp_cs : HasCompactSupport (pderiv m φ) := by
        refine (hφ_cs.fderiv ℝ).mono fun y hy => ?_
        simp only [𝓀                   , pderiv] at hy ⊢
        intro h0; exact hy (by simp [h0])
      have hp_sub : tsupport (pderiv m φ) ⊆ tsupport φ := by
        refine closure_minimal ?_ (isClosed_tsupport φ)
        intro y hy
        by_contra hnot
        have hev : φ =ᶠ[𝓝 y] 0 :=
          𝓠                        ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
            fun w hw => by by_contra hne; exact hw (subset_tsupport φ hne)
        have h0 : fderiv ℝ φ y = 0 := hev.fderiv_eq.trans (by simp)
        exact hy (by simp [pderiv, h0])
      have h1 : IntegrableOn (fun y => u (c.symm y)) (tsupport φ) volume :=
        hloc.integrableOn_compact_subset hφ_tsupp hφ_cs
      have hcont_p : Continuous (pderiv m φ) :=
        ((hφ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      obtain ⟨Cp, hCp⟩ := hcont_p.bounded_above_of_compact_support hp_cs
      have h2 : IntegrableOn (fun y => u (c.symm y) * pderiv m φ y) (tsupport φ) volume := by
        have hmul := h1.bdd_mul hcont_p.aestronglyMeasurable
          (𝒞                           fun y => by simpa [𝒩               ] using hCp y)
        exact hmul.congr (𝒞                           fun y => mul_comm _ _)
      have hind : Integrable ((tsupport φ).indicator (fun y => u (c.symm y) * pderiv m φ y))
          (volume.restrict c.target) := by
        rw [𝓊                                      (isClosed_tsupport φ).measurableSet,
          𝔧                         ,
          Measure.restrict_restrict (isClosed_tsupport φ).measurableSet,
          𝓬                                hφ_tsupp]
        exact h2
      refine hind.congr (𝒞                           fun y => ?_)
      by_cases hy : y ∈ tsupport φ
      · simp [𝒵                    hy]
      · have hp0 : pderiv m φ y = 0 := by
          by_contra hne; exact hy (hp_sub (subset_tsupport _ hne))
        dsimp only
        rw [𝒷                       hy, hp0, mul_zero]
    rw [𝓔                                𝒯           fun m _ => (hintL m).const_mul (P m i),
      𝓔                                𝒯           fun m _ => (hintR m).const_mul (P m i),
      ← 𝔹                     ]
    refine 𝒬                rfl fun m _ => ?_
    rw [𝒰                               , 𝒰                               , hwm m]
    ring
  -- Change variables y = A.symm z on both sides of hsum_y
  have hL_chg :
      (∫ y in c.target, ∑ m : Fin n, P m i *
        (g.inner (c.symm y) (X (c.symm y)) (OMA.S_mo_68893.coordVector c y m) * φ y)) =
      |P.det| * ∫ z : E n, X_z i z * ψ z := by
    have h1 : ∫ y in c.target, ∑ m : Fin n, P m i *
        (g.inner (c.symm y) (X (c.symm y)) (OMA.S_mo_68893.coordVector c y m) * φ y) =
        ∫ z in A '' c.target, |P.det| * (X_z i z * ψ z) := by
      calc ∫ y in c.target, ∑ m : Fin n, P m i *
              (g.inner (c.symm y) (X (c.symm y)) (OMA.S_mo_68893.coordVector c y m) * φ y)
          = ∫ y in A.symm '' (A '' c.target), ∑ m : Fin n, P m i *
              (g.inner (c.symm y) (X (c.symm y)) (OMA.S_mo_68893.coordVector c y m) * φ y) := by
            rw [hAs_img]
        _ = ∫ z in A '' c.target, |(A.symm : E n →L[ℝ] E n).det| •
              (∑ m : Fin n, P m i *
                (g.inner (c.symm (A.symm z)) (X (c.symm (A.symm z)))
                  (OMA.S_mo_68893.coordVector c (A.symm z) m) * φ (A.symm z))) :=
            𝓖                                                            volume hAs_meas hAs_fd
              A.symm.injective.injOn _
        _ = ∫ z in A '' c.target, |P.det| * (X_z i z * ψ z) := by
            refine 𝓎                                   hAs_meas fun z _ => ?_
            rw [hAs_det, smul_eq_mul]
            congr 1
            by_cases hzB : z ∈ B
            · simp only [X_z, 𝒵                    hzB, φ, A.apply_symm_apply, 𝓂             ]
              refine 𝒬                rfl fun m _ => by ring
            · have hψ0 : ψ z = 0 := by by_contra hne; exact hzB (hψ_sub (subset_tsupport ψ hne))
              simp [X_z, 𝒷                       hzB, φ, A.apply_symm_apply, hψ0]
    rw [h1, 𝒰                               ]
    congr 1
    refine (𝒸                                                             fun z hz => ?_)
    have hzB : z ∉ B := fun h => hz (hB_sub h)
    simp [X_z, 𝒷                       hzB]
  have hR_chg :
      (∫ y in c.target, ∑ m : Fin n, P m i * (u (c.symm y) * pderiv m φ y)) =
      |P.det| * ∫ z : E n, u_z z * pderiv i ψ z := by
    have h1 : ∫ y in c.target, ∑ m : Fin n, P m i * (u (c.symm y) * pderiv m φ y) =
        ∫ z in A '' c.target, |P.det| * (u_z z * pderiv i ψ z) := by
      calc ∫ y in c.target, ∑ m : Fin n, P m i * (u (c.symm y) * pderiv m φ y)
          = ∫ y in A.symm '' (A '' c.target), ∑ m : Fin n, P m i * (u (c.symm y) * pderiv m φ y) := by
            rw [hAs_img]
        _ = ∫ z in A '' c.target, |(A.symm : E n →L[ℝ] E n).det| •
              (∑ m : Fin n, P m i * (u (c.symm (A.symm z)) * pderiv m φ (A.symm z))) :=
            𝓖                                                            volume hAs_meas hAs_fd
              A.symm.injective.injOn _
        _ = ∫ z in A '' c.target, |P.det| * (u_z z * pderiv i ψ z) := by
            refine 𝓎                                   hAs_meas fun z _ => ?_
            rw [hAs_det, smul_eq_mul]
            congr 1
            by_cases hzB : z ∈ B
            · simp only [u_z, 𝒵                    hzB, hpderiv_chain z, 𝓆             ]
              refine 𝒬                rfl fun m _ => by ring
            · have hp0 : pderiv i ψ z = 0 := by
                have hnot : z ∉ tsupport ψ := fun h => hzB (hψ_sub h)
                have hev : ψ =ᶠ[𝓝 z] 0 :=
                  𝓠                        ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot)
                    fun w hw => by by_contra h; exact hw (subset_tsupport ψ h)
                have hfd0 : fderiv ℝ ψ z = 0 := hev.fderiv_eq.trans (by simp)
                simp [pderiv, hfd0]
              have hpm0 : ∀ m, pderiv m φ (A.symm z) = 0 := by
                intro m
                have hnot : z ∉ tsupport ψ := fun h => hzB (hψ_sub h)
                have hev : φ =ᶠ[𝓝 (A.symm z)] 0 := by
                  have hopen : IsOpen (A ⁻¹' (tsupport ψ)ᶜ) :=
                    (isClosed_tsupport ψ).isOpen_compl.preimage A.continuous
                  filter_upwards [hopen.mem_nhds (by simpa [A.apply_symm_apply] using hnot)] with w hw
                  by_contra hne; exact hw (subset_tsupport ψ hne)
                have hfd0 : fderiv ℝ φ (A.symm z) = 0 := hev.fderiv_eq.trans (by simp)
                simp [pderiv, hfd0]
              simp [u_z, 𝒷                       hzB, hp0, hpm0]
    rw [h1, 𝒰                               ]
    congr 1
    refine (𝒸                                                             fun z hz => ?_)
    have hzB : z ∉ B := fun h => hz (hB_sub h)
    simp [u_z, 𝒷                       hzB]
  rw [hL_chg, hR_chg] at hsum_y
  exact mul_left_cancel₀ hP_pos.ne' (by linarith)

lemma weakPDE_normalized [MeasurableSpace M] [BorelSpace M]
    {g : OMA.S_mo_68893.MetricData n M} {μ : Measure M} (hvol : OMA.S_mo_68893.IsVolume g μ)
    {u d : M → ℝ} {X Y : OMA.S_mo_68893.FieldOn n M}
    (hH3 : OMA.S_mo_68893.HasH3Data g μ u d X Y)
    {a : M} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det)
    {B : Set (E n)} (hB_sub : B ⊆ (matrixToCLE P hP).symm '' (chartAt (E n) a).target)
    {w : E n → ℝ} {a_c : Fin n → Fin n → E n → ℝ}
    (hw_eq : ∀ z ∈ B, w z = 𝒜         (Pᵀ * OMA.S_mo_68893.gram g (chartAt (E n) a) (matrixToCLE P hP z) * P).det)
    (ha_eq : ∀ i j, ∀ z ∈ B, a_c i j z =
      𝒜         (Pᵀ * OMA.S_mo_68893.gram g (chartAt (E n) a) (matrixToCLE P hP z) * P).det *
      (Pᵀ * OMA.S_mo_68893.gram g (chartAt (E n) a) (matrixToCLE P hP z) * P)⁻¹ i j)
    {ψ : E n → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ B) :
    let c := chartAt (E n) a
    let A := (matrixToCLE P hP).symm
    let d_z : E n → ℝ := B.indicator (fun z => d (c.symm (A.symm z)))
    let X_z : Fin n → E n → ℝ := fun k =>
      B.indicator (fun z => ∑ m : Fin n, P m k *
        g.inner (c.symm (A.symm z)) (X (c.symm (A.symm z))) (OMA.S_mo_68893.coordVector c (A.symm z) m))
    ∫ z : E n, w z * d_z z * ψ z =
      ∫ z : E n, ∑ i : Fin n, ∑ j : Fin n, a_c i j z * X_z i z * pderiv j ψ z := by
  intro c A d_z X_z
  let φ_M : M → ℝ := extendChart c A ψ
  have hφ_cmd : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ φ_M :=
    extendChart_contMDiff A hψ_cd hψ_cs (hψ_sub.trans hB_sub)
  have hpde := hH3.2.2 φ_M hφ_cmd
  have hAs_meas : MeasurableSet (A '' c.target) :=
    (A.toHomeomorph.isOpenMap c.target c.open_target).measurableSet
  -- LHS: ∫ x, d x * φ_M x ∂μ = ∫ z, w z * d_z z * ψ z
  have hLHS : (∫ x, d x * φ_M x ∂μ) = ∫ z : E n, w z * d_z z * ψ z := by
    have hF_asm : AEStronglyMeasurable (fun x => d x * φ_M x) μ :=
      hH3.2.1.1.aestronglyMeasurable.mul hφ_cmd.continuous.aestronglyMeasurable
    have hsrc : (∫ x, d x * φ_M x ∂μ) = ∫ x in c.source, d x * φ_M x ∂μ :=
      (𝒸                                                             fun x hx => by
        simp [φ_M, extendChart_eq_zero_of_not_mem c A ψ hx]).symm
    rw [hsrc, (integral_restrict_source_eq_normalized (a := a) hvol hP hF_asm).1]
    have hcongr : ∫ z in A '' c.target,
        d (c.symm (A.symm z)) * φ_M (c.symm (A.symm z)) *
          𝒜         (Pᵀ * OMA.S_mo_68893.gram g c (A.symm z) * P).det =
        ∫ z in A '' c.target, w z * d_z z * ψ z := by
      refine 𝓎                                   hAs_meas fun z hz => ?_
      dsimp only [φ_M]
      rw [extendChart_comp_symm c A ψ hz]
      by_cases hzB : z ∈ B
      · simp only [d_z, 𝒵                    hzB]
        rw [hw_eq z hzB]
        change d (c.symm (matrixToCLE P hP z)) * ψ z *
            𝒜         (Pᵀ * OMA.S_mo_68893.gram g (chartAt (E n) a) (matrixToCLE P hP z) * P).det =
          𝒜         (Pᵀ * OMA.S_mo_68893.gram g (chartAt (E n) a) (matrixToCLE P hP z) * P).det *
            d (c.symm (matrixToCLE P hP z)) * ψ z
        ring
      · have hψ0 : ψ z = 0 := by by_contra hne; exact hzB (hψ_sub (subset_tsupport ψ hne))
        simp [d_z, 𝒷                       hzB, hψ0]
    rw [hcongr]
    exact 𝒸                                                             fun z hz => by
      have hzB : z ∉ B := fun h => hz (hB_sub h)
      simp [d_z, 𝒷                       hzB]
  -- RHS: ∫ x, fromTangentSpace (φ_M x) (mfderiv φ_M x (X x)) ∂μ = ∫ z, ∑ i, ∑ j, a_c i j z * X_z i z * pderiv j ψ z
  have hRHS : (∫ x, NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ_M x)
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) φ_M x (X x)) ∂μ) =
      ∫ z : E n, ∑ i : Fin n, ∑ j : Fin n, a_c i j z * X_z i z * pderiv j ψ z := by
    let G : M → ℝ := fun x => NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ_M x)
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) φ_M x (X x))
    have hG_zero : ∀ x ∉ c.source, G x = 0 := by
      intro x hx
      let K : Set M := c.symm '' (A.symm '' tsupport ψ)
      have hA_sub : A.symm '' tsupport ψ ⊆ c.target := by
        rintro y ⟨z, hz, rfl⟩
        rcases hB_sub (hψ_sub hz) with ⟨y', hy', hzy'⟩
        rw [← hzy', A.symm_apply_apply]; exact hy'
      have hK_closed : IsClosed K :=
        ((hψ_cs.image A.symm.continuous).image_of_continuousOn
          (c.continuousOn_symm.mono hA_sub)).isClosed
      have hx_not_K : x ∉ K := by
        rintro ⟨y, hy, rfl⟩; exact hx (c.map_target (hA_sub hy))
      have hev0 : φ_M =ᶠ[𝓝 x] (fun _ : M => (0 : ℝ)) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hx_not_K] with u hu
        by_cases hus : u ∈ c.source
        · simp only [φ_M, extendChart, hus, ↓reduceIte]
          by_contra hne
          exact hu ⟨c u, ⟨A (c u), subset_tsupport ψ hne, A.symm_apply_apply _⟩, c.left_inv hus⟩
        · exact extendChart_eq_zero_of_not_mem c A ψ hus
      have hmd0 : mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) φ_M x = 0 :=
        hev0.mfderiv_eq.trans (mfderiv_const (c := (0 : ℝ)))
      simp [G, hmd0]
    -- Show AEStronglyMeasurable G μ from measurability in coordinates
    have hG_asm : AEStronglyMeasurable G μ := by
      -- On c.source, G equals ∑ i, ∑ j, ((g_z)⁻¹ i j * pderiv j ψ) ∘ A ∘ c * (X_z i ∘ A ∘ c),
      -- and each coordinate component X_c m is LocallyIntegrableOn hence AEStronglyMeasurable on c.target!
      have hXc_asm : ∀ m : Fin n, AEStronglyMeasurable
          (fun y => g.inner (c.symm y) (X (c.symm y)) (OMA.S_mo_68893.coordVector c y m))
          (volume.restrict c.target) :=
        fun m => (hH3.1.2.2 a m).2.1.aestronglyMeasurable
      -- Pull back from volume.restrict c.target to μ.restrict c.source via IsVolume!
      have hG_src : AEStronglyMeasurable G (μ.restrict c.source) := by
        -- Write G x on c.source as a finite sum of continuous functions times X_c m (c x)
        have hcomp_m : ∀ m : Fin n, AEStronglyMeasurable
            (fun x => g.inner (c.symm (c x)) (X (c.symm (c x))) (OMA.S_mo_68893.coordVector c (c x) m))
            (μ.restrict c.source) := by
          intro m
          set fm : E n → ℝ := fun y => g.inner (c.symm y) (X (c.symm y)) (OMA.S_mo_68893.coordVector c y m)
          set gm : E n → ℝ := (hXc_asm m).mk fm
          have hgm_m : Measurable gm := (hXc_asm m).stronglyMeasurable_mk.measurable
          have hae_v : ∀ᵐ y ∂(volume.restrict c.target), fm y = gm y := (hXc_asm m).ae_eq_mk
          rw [ae_iff] at hae_v
          obtain ⟨N, hN_sub, hN_m, hN0⟩ := exists_measurable_superset_of_null hae_v
          have hdens_zero : Measure.map c (μ.restrict c.source) (N ∩ c.target) = 0 := by
            rw [hvol a, withDensity_apply _ (hN_m.inter c.open_target.measurableSet)]
            have hvol0 : (volume.restrict c.target) (N ∩ c.target) = 0 := by
              rw [Measure.restrict_apply (hN_m.inter c.open_target.measurableSet),
                𝕘              , 𝕝             ]
              simpa [Measure.restrict_apply hN_m] using hN0
            exact setLIntegral_measure_zero (N ∩ c.target) _ hvol0
          have hc_aem : AEMeasurable c (μ.restrict c.source) :=
            c.continuousOn.aemeasurable c.open_source.measurableSet
          have hμ0 : (μ.restrict c.source) (c ⁻¹' (N ∩ c.target)) = 0 := by
            rwa [Measure.map_apply_of_aemeasurable hc_aem (hN_m.inter c.open_target.measurableSet)] at hdens_zero
          have hcomp_asm : AEStronglyMeasurable (gm ∘ c) (μ.restrict c.source) :=
            (hgm_m.comp_aemeasurable hc_aem).aestronglyMeasurable
          refine hcomp_asm.congr ?_
          have hnot : ∀ᵐ x ∂(μ.restrict c.source), x ∉ c ⁻¹' (N ∩ c.target) := by
            rw [ae_iff]
            have hset : {x | ¬x ∉ c ⁻¹' (N ∩ c.target)} = c ⁻¹' (N ∩ c.target) := by
              ext x; simp
            rw [hset]; exact hμ0
          filter_upwards [ae_restrict_mem c.open_source.measurableSet, hnot] with x hxs hxN
          have hcx_t : c x ∈ c.target := c.map_source hxs
          have hnotN : c x ∉ N := fun h => hxN ⟨h, hcx_t⟩
          have heq : fm (c x) = gm (c x) := by
            by_contra hne; exact hnotN (hN_sub hne)
          exact heq.symm
        -- On c.source, G x = ∑ i, ∑ j, ∑ m, coeff i j m (c x) * (X_c m (c x))
        have hG_eq_src : ∀ x ∈ c.source,
            G x = ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
              ((Pᵀ * OMA.S_mo_68893.gram g c (c x) * P)⁻¹ i j * pderiv j ψ (A (c x)) * P m i) *
                g.inner (c.symm (c x)) (X (c.symm (c x))) (OMA.S_mo_68893.coordVector c (c x) m) := by
          intro x hxs
          have hzt : A (c x) ∈ A '' c.target := ⟨c x, c.map_source hxs, rfl⟩
          have h1' : G (c.symm (c x)) =
              ∑ i : Fin n, ∑ j : Fin n,
                (Pᵀ * OMA.S_mo_68893.gram g c (c x) * P)⁻¹ i j *
                  (∑ m : Fin n, P m i * g.inner (c.symm (c x)) (X (c.symm (c x)))
                    (OMA.S_mo_68893.coordVector c (c x) m)) *
                  pderiv j ψ (A (c x)) := by
            have h2 := mfderiv_extendChart_eq g hP hψ_cd hψ_cs (hψ_sub.trans hB_sub)
              (z := A (c x)) hzt (X (c.symm (matrixToCLE P hP (A (c x)))))
            have hAac : matrixToCLE P hP (A (c x)) = c x := A.symm_apply_apply (c x)
            have h2' : G (c.symm (matrixToCLE P hP (A (c x)))) =
                ∑ i : Fin n, ∑ j : Fin n,
                  (Pᵀ * OMA.S_mo_68893.gram g c (matrixToCLE P hP (A (c x))) * P)⁻¹ i j *
                    (∑ m : Fin n, P m i *
                      g.inner (c.symm (matrixToCLE P hP (A (c x))))
                        (X (c.symm (matrixToCLE P hP (A (c x)))))
                        (OMA.S_mo_68893.coordVector c (matrixToCLE P hP (A (c x))) m)) *
                    pderiv j ψ (A (c x)) := h2
            rw [hAac] at h2'
            exact h2'
          conv_lhs => rw [← c.left_inv hxs, h1']
          refine 𝒬                rfl fun i _ => 𝒬                rfl fun j _ => ?_
          rw [𝓆             , 𝓂             ]
          refine 𝒬                rfl fun m _ => by ring
        have hcoeff_cont : ∀ i j m : Fin n, ContinuousOn
            (fun x => (Pᵀ * OMA.S_mo_68893.gram g c (c x) * P)⁻¹ i j * pderiv j ψ (A (c x)) * P m i)
            c.source := by
          intro i j m
          have hinv_eq : ∀ y ∈ c.target, (Pᵀ * OMA.S_mo_68893.gram g c y * P)⁻¹ =
              P⁻¹ * (OMA.S_mo_68893.gram g c y)⁻¹ * (Pᵀ)⁻¹ := by
            intro y hy
            have hGu : IsUnit (OMA.S_mo_68893.gram g c y).det :=
              isUnit_iff_ne_zero.mpr (gram_posDef g hy).det_pos.ne'
            have hPTu : IsUnit (Pᵀ).det := by simpa [𝔂                   ] using hP
            refine 𝔷                      ?_
            calc (P⁻¹ * (OMA.S_mo_68893.gram g c y)⁻¹ * (Pᵀ)⁻¹) *
                  (Pᵀ * OMA.S_mo_68893.gram g c y * P)
                = P⁻¹ * (OMA.S_mo_68893.gram g c y)⁻¹ * ((Pᵀ)⁻¹ * Pᵀ) *
                  OMA.S_mo_68893.gram g c y * P := by simp only [𝓰               ]
              _ = P⁻¹ * ((OMA.S_mo_68893.gram g c y)⁻¹ * OMA.S_mo_68893.gram g c y) * P := by
                  rw [𝓑                      _ hPTu, 𝓾             ]; simp only [𝓰               ]
              _ = P⁻¹ * P := by rw [𝓑                      _ hGu, 𝓾             ]
              _ = 1 := 𝓑                      _ hP
          have hginv_cont : ContinuousOn (fun y => (Pᵀ * OMA.S_mo_68893.gram g c y * P)⁻¹ i j) c.target := by
            have hpoly : ContinuousOn (fun y =>
                (P⁻¹ * (OMA.S_mo_68893.gram g c y)⁻¹ * (Pᵀ)⁻¹) i j) c.target := by
              simp only [𝔏               ]
              exact continuousOn_finsetSum 𝒯           fun k _ =>
                (continuousOn_finsetSum 𝒯           fun l _ =>
                  continuousOn_const.mul (gram_inv_contDiffOn g a l k).continuousOn).mul continuousOn_const
            exact hpoly.congr fun y hy => by rw [hinv_eq y hy]
          have hp_cont : Continuous (fun y => pderiv j ψ (A y)) :=
            (((hψ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).comp A.continuous
          exact ((hginv_cont.comp c.continuousOn (fun x hx => c.map_source hx)).mul
            (hp_cont.continuousOn.comp c.continuousOn (fun x hx => c.map_source hx))).mul continuousOn_const
        have hsum_asm : AEStronglyMeasurable
            (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
              ((Pᵀ * OMA.S_mo_68893.gram g c (c x) * P)⁻¹ i j * pderiv j ψ (A (c x)) * P m i) *
                g.inner (c.symm (c x)) (X (c.symm (c x))) (OMA.S_mo_68893.coordVector c (c x) m))
            (μ.restrict c.source) :=
          𝓥                                   𝒯           fun i _ =>
            𝓥                                   𝒯           fun j _ =>
              𝓥                                   𝒯           fun m _ =>
                ((hcoeff_cont i j m).aestronglyMeasurable c.open_source.measurableSet).mul (hcomp_m m)
        refine hsum_asm.congr ?_
        filter_upwards [ae_restrict_mem c.open_source.measurableSet] with x hxs
        exact (hG_eq_src x hxs).symm
      have hG_ind : G = c.source.indicator G := by
        ext x
        by_cases hx : x ∈ c.source
        · simp [𝒵                    hx]
        · simp [𝒷                       hx, hG_zero x hx]
      rw [hG_ind]
      have hmk_m : Measurable (c.source.indicator (hG_src.mk G)) :=
        hG_src.stronglyMeasurable_mk.measurable.indicator c.open_source.measurableSet
      refine hmk_m.aestronglyMeasurable.congr ?_
      have hae : ∀ᵐ x ∂(μ.restrict c.source), hG_src.mk G x = G x := hG_src.ae_eq_mk.symm
      rw [ae_restrict_iff' c.open_source.measurableSet] at hae
      filter_upwards [hae] with x hx
      by_cases hxs : x ∈ c.source
      · simp [𝒵                    hxs, hx hxs]
      · simp [𝒷                       hxs]
    have hsrc : ∫ x, G x ∂μ = ∫ x in c.source, G x ∂μ :=
      (𝒸                                                             hG_zero).symm
    change ∫ x, G x ∂μ = _
    rw [hsrc, (integral_restrict_source_eq_normalized (a := a) hvol hP hG_asm).1]
    have hcongr : ∫ z in A '' c.target,
        G (c.symm (A.symm z)) * 𝒜         (Pᵀ * OMA.S_mo_68893.gram g c (A.symm z) * P).det =
        ∫ z in A '' c.target, ∑ i : Fin n, ∑ j : Fin n, a_c i j z * X_z i z * pderiv j ψ z := by
      refine 𝓎                                   hAs_meas fun z hz => ?_
      have hmd := mfderiv_extendChart_eq g hP hψ_cd hψ_cs (hψ_sub.trans hB_sub) hz
        (X (c.symm (matrixToCLE P hP z)))
      change G (c.symm (A.symm z)) * _ = _
      have hGz : G (c.symm (A.symm z)) =
          ∑ i : Fin n, ∑ j : Fin n,
            (Pᵀ * OMA.S_mo_68893.gram g c (A.symm z) * P)⁻¹ i j *
              (∑ m : Fin n, P m i * g.inner (c.symm (A.symm z)) (X (c.symm (A.symm z)))
                (OMA.S_mo_68893.coordVector c (A.symm z) m)) *
              pderiv j ψ z := hmd
      rw [hGz]
      by_cases hzB : z ∈ B
      · simp only [𝓂             , X_z, 𝒵                    hzB]
        refine 𝒬                rfl fun i _ => 𝒬                rfl fun j _ => ?_
        rw [ha_eq i j z hzB]
        change ((Pᵀ * OMA.S_mo_68893.gram g c (matrixToCLE P hP z) * P)⁻¹ i j *
            (∑ m : Fin n, P m i * g.inner (c.symm (matrixToCLE P hP z))
              (X (c.symm (matrixToCLE P hP z)))
              (OMA.S_mo_68893.coordVector c (matrixToCLE P hP z) m)) * pderiv j ψ z) *
            𝒜         (Pᵀ * OMA.S_mo_68893.gram g c (matrixToCLE P hP z) * P).det =
          (𝒜         (Pᵀ * OMA.S_mo_68893.gram g c (matrixToCLE P hP z) * P).det *
            (Pᵀ * OMA.S_mo_68893.gram g c (matrixToCLE P hP z) * P)⁻¹ i j) *
            (∑ m : Fin n, P m i * g.inner (c.symm (matrixToCLE P hP z))
              (X (c.symm (matrixToCLE P hP z)))
              (OMA.S_mo_68893.coordVector c (matrixToCLE P hP z) m)) * pderiv j ψ z
        ring
      · have hp0 : ∀ j, pderiv j ψ z = 0 := by
          intro j
          have hnot : z ∉ tsupport ψ := fun h => hzB (hψ_sub h)
          have hev : ψ =ᶠ[𝓝 z] 0 :=
            𝓠                        ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot)
              fun w hw => by by_contra h; exact hw (subset_tsupport ψ h)
          have hfd0 : fderiv ℝ ψ z = 0 := hev.fderiv_eq.trans (by simp)
          simp [pderiv, hfd0]
        simp [hp0]
    rw [hcongr]
    exact 𝒸                                                             fun z hz => by
      have hzB : z ∉ B := fun h => hz (hB_sub h)
      simp [X_z, 𝒷                       hzB]
  rw [← hLHS, ← hRHS]
  exact hpde

/-! #### Chunk 5D: Local manifold sharp L^q estimate -/

lemma aestronglyMeasurable_comp_CLE {t : Set (E n)} (ht : IsOpen t) (A : E n ≃L[ℝ] E n)
    {f : E n → ℝ} (hf : AEStronglyMeasurable f (volume.restrict t)) :
    AEStronglyMeasurable (fun z => f (A.symm z)) (volume.restrict (A '' t)) := by
  set f₀ : E n → ℝ := hf.mk f
  have hf₀_m : Measurable f₀ := hf.stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ y ∂(volume.restrict t), f y = f₀ y := hf.ae_eq_mk
  rw [ae_iff] at hae
  obtain ⟨N, hN_sub, hN_m, hN0⟩ := exists_measurable_superset_of_null hae
  have hNt0 : volume (N ∩ t) = 0 := by
    simpa [Measure.restrict_apply hN_m] using hN0
  have hAt_open : IsOpen (A '' t) := A.toHomeomorph.isOpenMap t ht
  have hAN0 : volume (A '' (N ∩ t)) = 0 := by
    have h1 : A '' (N ∩ t) = (A.toLinearMap : E n →ₗ[ℝ] E n) '' (N ∩ t) := rfl
    rw [h1, Measure.addHaar_image_linearMap volume (A.toLinearMap : E n →ₗ[ℝ] E n) (N ∩ t), hNt0, mul_zero]
  have hAN_m : MeasurableSet (A '' (N ∩ t)) := by
    have heq : A '' (N ∩ t) = A.symm ⁻¹' (N ∩ t) := by
      ext z; simp only [𝔒            , 𝓹               ]
      exact ⟨fun ⟨y, hy, h⟩ => by rwa [← h, A.symm_apply_apply],
        fun hz => ⟨A.symm z, hz, A.apply_symm_apply z⟩⟩
    rw [heq]
    exact (hN_m.inter ht.measurableSet).preimage A.symm.continuous.measurable
  have hcomp_m : Measurable (fun z => f₀ (A.symm z)) := hf₀_m.comp A.symm.continuous.measurable
  refine hcomp_m.aestronglyMeasurable.congr ?_
  have hnot : ∀ᵐ z ∂(volume.restrict (A '' t)), z ∉ A '' (N ∩ t) := by
    rw [ae_iff]
    have hset : {z | ¬z ∉ A '' (N ∩ t)} = A '' (N ∩ t) := by ext z; exact not_not
    rw [hset, Measure.restrict_apply hAN_m]
    exact measure_mono_null 𝕃                     hAN0
  filter_upwards [ae_restrict_mem hAt_open.measurableSet, hnot] with z hzt hzN
  have hyt : A.symm z ∈ t := by rcases hzt with ⟨y, hy, h⟩; rw [← h, A.symm_apply_apply]; exact hy
  have hyN : A.symm z ∉ N := fun h => hzN ⟨A.symm z, ⟨h, hyt⟩, A.apply_symm_apply z⟩
  by_contra hne
  exact hyN (hN_sub (Ne.symm hne))

def LocalEucProp (n : ℕ) : Prop :=
  ∀ {B : Set (E n)} {a b : Fin n → Fin n → E n → ℝ} {w χ χ₁ : E n → ℝ} {η σ δ : ℝ},
    0 ≤ η → (n : ℝ) * η < 1 / 2 → 0 < σ → 0 < δ →
    (∀ i j, ContDiff ℝ ∞ (a i j)) → (∀ i j, HasCompactSupport (a i j)) →
    (∀ i j, ContDiff ℝ ∞ (b i j)) → (∀ i j, HasCompactSupport (b i j)) →
    (∀ i j y, |b i j y| ≤ η) →
    (∀ i j y, y ∈ tsupport χ₁ → a i j y = (if i = j then (1 : ℝ) else 0) + b i j y) →
    ContDiff ℝ ∞ w → HasCompactSupport w →
    ContDiff ℝ ∞ χ → HasCompactSupport χ →
    ContDiff ℝ ∞ χ₁ → HasCompactSupport χ₁ → tsupport χ₁ ⊆ B →
    (∀ y ∈ tsupport χ, χ₁ y = 1) →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u d : E n → ℝ) (X Y : Fin n → E n → ℝ),
        MemLp u 2 volume → MemLp d 2 volume →
        (∀ i, MemLp (X i) 2 volume) → (∀ i, MemLp (Y i) 2 volume) →
        (∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
          ∫ y : E n, X i y * φ y = -(∫ y : E n, u y * pderiv i φ y)) →
        (∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
          ∫ y : E n, Y i y * φ y = -(∫ y : E n, d y * pderiv i φ y)) →
        (∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
          ∫ y : E n, w y * d y * ψ y =
            ∫ y : E n, ∑ i : Fin n, ∑ j : Fin n, a i j y * X i y * pderiv j ψ y) →
        MemLp (fun x => χ x * u x) (𝒥              (OMA.S_mo_68893.critical n)) volume ∧
        OMA.S_mo_68893.normSq volume (OMA.S_mo_68893.critical n) (fun x => χ x * u x) ≤
          (OMA.S_mo_68893.euclideanBest n + σ) *
            ((1 + δ) / (1 - (n : ℝ) * η) ^ 2) *
            (∑ k : Fin n, ∫ x : E n, (w x * χ x * Y k x) ^ 2) +
          C * ((∫ x : E n, (d x) ^ 2) + (∑ m : Fin n, ∫ x : E n, (X m x) ^ 2) +
            ∫ x : E n, (u x) ^ 2)

set_option maxHeartbeats 400000 in
lemma local_manifold_sharp_Lq_estimate [MeasurableSpace M] [BorelSpace M]
    (hn : 6 < n) (hEuc : LocalEucProp n)
    {g : OMA.S_mo_68893.MetricData n M} {μ : Measure M} (hvol : OMA.S_mo_68893.IsVolume g μ)
    (a : M) {η_small σ δ : ℝ}
    (hη_pos : 0 < η_small) (hη_half : η_small < 1 / 2) (hnη : (n : ℝ) * η_small < 1 / 2)
    (hσ : 0 < σ) (hδ : 0 < δ) :
    ∃ (U : Set M) (ψ : M → ℝ),
      IsOpen U ∧ a ∈ U ∧ ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ x, 0 ≤ ψ x) ∧ ψ a = 1 ∧ (∀ x, ψ x ≠ 0 → x ∈ U) ∧
      ∀ (η_M : M → ℝ), ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ η_M →
        (∀ x, η_M x ≠ 0 → x ∈ U) →
        ∃ B_a : ℝ, 0 ≤ B_a ∧
          ∀ (u d : M → ℝ) (X Y : OMA.S_mo_68893.FieldOn n M),
            OMA.S_mo_68893.HasH3Data g μ u d X Y →
            MemLp (fun x => η_M x * u x) (𝒥              (OMA.S_mo_68893.critical n)) μ ∧
            OMA.S_mo_68893.normSq μ (OMA.S_mo_68893.critical n) (fun x => η_M x * u x) ≤
              ((1 + η_small) * (OMA.S_mo_68893.euclideanBest n + σ) *
                ((1 + δ) / (1 - (n : ℝ) * η_small) ^ 2) *
                ((1 + η_small) / (1 - (n : ℝ) * η_small))) *
                (∫ x, (η_M x) ^ 2 * g.inner x (Y x) (Y x) ∂μ) +
              B_a * (∫ x, (d x ^ 2 + g.inner x (X x) (X x) + u x ^ 2) ∂μ) := by
  set c := chartAt (E n) a
  have ha_src : a ∈ c.source := mem_chart_source (E n) a
  have hy₀ : c a ∈ c.target := c.map_source ha_src
  obtain ⟨P, hP, hPeq⟩ := exists_gram_normalizer (gram_posDef g hy₀)
  set A : E n ≃L[ℝ] E n := (matrixToCLE P hP).symm
  set z₀ : E n := A (c a)
  have hAt_open : IsOpen (A '' c.target) := A.toHomeomorph.isOpenMap c.target c.open_target
  have hz₀_mem : z₀ ∈ A '' c.target := ⟨c a, hy₀, rfl⟩
  let g_z : E n → Matrix (Fin n) (Fin n) ℝ := fun z => Pᵀ * OMA.S_mo_68893.gram g c (A.symm z) * P
  let w_raw : E n → ℝ := fun z => 𝒜         (g_z z).det
  let a_raw : Fin n → Fin n → E n → ℝ := fun i j z => w_raw z * (g_z z)⁻¹ i j
  let b_raw : Fin n → Fin n → E n → ℝ := fun i j z => a_raw i j z - (if i = j then (1 : ℝ) else 0)
  have hgz₀ : g_z z₀ = 1 := by
    dsimp only [g_z, z₀]; rw [A.symm_apply_apply]; exact hPeq
  have hw₀ : w_raw z₀ = 1 := by simp [w_raw, hgz₀]
  have hginv₀ : ∀ i j, (g_z z₀)⁻¹ i j = if i = j then (1 : ℝ) else 0 := by
    intro i j; rw [hgz₀, inv_one, 𝕿               ]
  have hb₀ : ∀ i j, b_raw i j z₀ = 0 := by
    intro i j; simp [b_raw, a_raw, hw₀, hginv₀]
  -- Smoothness of w_raw, (g_z)⁻¹, a_raw, b_raw on A '' c.target
  have hw_cdOn : ContDiffOn ℝ ∞ w_raw (A '' c.target) := by
    have h1 : ContDiffOn ℝ ∞ (fun z => |P.det| * 𝒜         (OMA.S_mo_68893.gram g c (A.symm z)).det)
        (A '' c.target) :=
      contDiffOn_const.mul ((gram_sqrt_det_contDiffOn g a).comp A.symm.contDiff.contDiffOn
        (fun z hz => by rcases hz with ⟨y, hy, rfl⟩; simpa using hy))
    exact h1.congr fun z _ => w_raw_eq g (a := a) P (A.symm z)
  have hginv_cdOn : ∀ i j, ContDiffOn ℝ ∞ (fun z => (g_z z)⁻¹ i j) (A '' c.target) := by
    intro i j
    have heq : ∀ z ∈ A '' c.target, (g_z z)⁻¹ i j =
        ∑ k : Fin n, (∑ l : Fin n, P⁻¹ i l * (OMA.S_mo_68893.gram g c (A.symm z))⁻¹ l k) * (Pᵀ)⁻¹ k j := by
      intro z hz
      have h1 : (g_z z)⁻¹ = P⁻¹ * (OMA.S_mo_68893.gram g c (A.symm z))⁻¹ * (Pᵀ)⁻¹ := by
        dsimp only [g_z]
        have hy : A.symm z ∈ c.target := by
          rcases hz with ⟨y, hy, h⟩; rw [← h, A.symm_apply_apply]; exact hy
        have hGu : IsUnit (OMA.S_mo_68893.gram g c (A.symm z)).det :=
          isUnit_iff_ne_zero.mpr (gram_posDef g hy).det_pos.ne'
        have hPTu : IsUnit (Pᵀ).det := by simpa [𝔂                   ] using hP
        refine 𝔷                      ?_
        calc (P⁻¹ * (OMA.S_mo_68893.gram g c (A.symm z))⁻¹ * (Pᵀ)⁻¹) *
              (Pᵀ * OMA.S_mo_68893.gram g c (A.symm z) * P)
            = P⁻¹ * (OMA.S_mo_68893.gram g c (A.symm z))⁻¹ * ((Pᵀ)⁻¹ * Pᵀ) *
              OMA.S_mo_68893.gram g c (A.symm z) * P := by simp only [𝓰               ]
          _ = P⁻¹ * ((OMA.S_mo_68893.gram g c (A.symm z))⁻¹ * OMA.S_mo_68893.gram g c (A.symm z)) * P := by
              rw [𝓑                      _ hPTu, 𝓾             ]; simp only [𝓰               ]
          _ = P⁻¹ * P := by rw [𝓑                      _ hGu, 𝓾             ]
          _ = 1 := 𝓑                      _ hP
      rw [h1]; simp [𝔏               ]
    have hpoly : ContDiffOn ℝ ∞ (fun z =>
        ∑ k : Fin n, (∑ l : Fin n, P⁻¹ i l * (OMA.S_mo_68893.gram g c (A.symm z))⁻¹ l k) * (Pᵀ)⁻¹ k j)
        (A '' c.target) :=
      ContDiffOn.sum fun k _ => (ContDiffOn.sum fun l _ =>
        contDiffOn_const.mul ((gram_inv_contDiffOn g a l k).comp A.symm.contDiff.contDiffOn
          (fun z hz => by rcases hz with ⟨y, hy, rfl⟩; simpa using hy))).mul contDiffOn_const
    exact hpoly.congr fun z hz => heq z hz
  have ha_cdOn : ∀ i j, ContDiffOn ℝ ∞ (a_raw i j) (A '' c.target) :=
    fun i j => hw_cdOn.mul (hginv_cdOn i j)
  have hb_cdOn : ∀ i j, ContDiffOn ℝ ∞ (b_raw i j) (A '' c.target) :=
    fun i j => (ha_cdOn i j).sub contDiffOn_const
  -- Choose r > 0 so closedBall z₀ (5 * r) ⊆ A '' c.target and all three C⁰ bounds hold
  have hnhds : ∀ᶠ z in 𝓝 z₀,
      z ∈ A '' c.target ∧ |w_raw z - 1| ≤ η_small ∧
      (∀ i j, |b_raw i j z| ≤ η_small) ∧
      (∀ i j, |(g_z z)⁻¹ i j - (if i = j then (1 : ℝ) else 0)| ≤ η_small) := by
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ A '' c.target := hAt_open.mem_nhds hz₀_mem
    have h2 : ∀ᶠ z in 𝓝 z₀, |w_raw z - 1| ≤ η_small := by
      have hc := (hw_cdOn.continuousOn.continuousAt (hAt_open.mem_nhds hz₀_mem))
      have hlt : ∀ᶠ z in 𝓝 z₀, |w_raw z - w_raw z₀| < η_small :=
        Metric.tendsto_nhds.mp hc.tendsto η_small hη_pos
      filter_upwards [hlt] with z hz; rw [hw₀] at hz; exact hz.le
    have h3 : ∀ᶠ z in 𝓝 z₀, ∀ i j, |b_raw i j z| ≤ η_small := by
      rw [𝔁                    ]
      intro i; rw [𝔁                    ]; intro j
      have hc := ((hb_cdOn i j).continuousOn.continuousAt (hAt_open.mem_nhds hz₀_mem))
      have hlt : ∀ᶠ z in 𝓝 z₀, |b_raw i j z - b_raw i j z₀| < η_small :=
        Metric.tendsto_nhds.mp hc.tendsto η_small hη_pos
      filter_upwards [hlt] with z hz; rw [hb₀, sub_zero] at hz; exact hz.le
    have h4 : ∀ᶠ z in 𝓝 z₀, ∀ i j, |(g_z z)⁻¹ i j - (if i = j then (1 : ℝ) else 0)| ≤ η_small := by
      rw [𝔁                    ]
      intro i; rw [𝔁                    ]; intro j
      have hc := ((hginv_cdOn i j).continuousOn.continuousAt (hAt_open.mem_nhds hz₀_mem))
      have hlt : ∀ᶠ z in 𝓝 z₀, |(g_z z)⁻¹ i j - (g_z z₀)⁻¹ i j| < η_small :=
        Metric.tendsto_nhds.mp hc.tendsto η_small hη_pos
      filter_upwards [hlt] with z hz; rw [hginv₀] at hz; exact hz.le
    filter_upwards [h1, h2, h3, h4] with z h1z h2z h3z h4z
    exact ⟨h1z, h2z, h3z, h4z⟩
  obtain ⟨R, hR_pos, hR_prop⟩ := Metric.eventually_nhds_iff.mp hnhds
  set r : ℝ := R / 6
  have hr_pos : 0 < r := by positivity
  have h5r_lt : 5 * r < R := by dsimp only [r]; linarith
  have hball5 : ∀ z ∈ Metric.closedBall z₀ (5 * r),
      z ∈ A '' c.target ∧ |w_raw z - 1| ≤ η_small ∧
      (∀ i j, |b_raw i j z| ≤ η_small) ∧
      (∀ i j, |(g_z z)⁻¹ i j - (if i = j then (1 : ℝ) else 0)| ≤ η_small) :=
    fun z hz => hR_prop (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) h5r_lt)
  -- Build smooth bumps centered at z₀
  let bump_κ : ContDiffBump z₀ := ⟨4 * r, 5 * r, by linarith, by linarith⟩
  let bump_χ₁ : ContDiffBump z₀ := ⟨2.5 * r, 3.5 * r, by linarith, by linarith⟩
  let bump_ψ : ContDiffBump z₀ := ⟨r, 2 * r, by linarith, by linarith⟩
  set B : Set (E n) := Metric.ball z₀ (4 * r)
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_sub5 : B ⊆ Metric.closedBall z₀ (5 * r) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hB_sub : B ⊆ A '' c.target := fun z hz => (hball5 z (hB_sub5 hz)).1
  have hκ_tsupp : tsupport (bump_κ : E n → ℝ) ⊆ Metric.closedBall z₀ (5 * r) := by
    rw [tsupport, bump_κ.support_eq]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hκ_sub : tsupport (bump_κ : E n → ℝ) ⊆ A '' c.target :=
    fun z hz => (hball5 z (hκ_tsupp hz)).1
  -- Cut-off global smooth compactly supported coefficients w, a_c, b_c
  let w : E n → ℝ := fun z => bump_κ z * w_raw z
  let a_c : Fin n → Fin n → E n → ℝ := fun i j z => bump_κ z * a_raw i j z
  let b_c : Fin n → Fin n → E n → ℝ := fun i j z => bump_κ z * b_raw i j z
  have hw_cd_cs := contDiff_mul_cutoff_of_contDiffOn hAt_open hw_cdOn
    bump_κ.contDiff bump_κ.hasCompactSupport hκ_sub
  have ha_cd_cs : ∀ i j, ContDiff ℝ ∞ (a_c i j) ∧ HasCompactSupport (a_c i j) :=
    fun i j => contDiff_mul_cutoff_of_contDiffOn hAt_open (ha_cdOn i j)
      bump_κ.contDiff bump_κ.hasCompactSupport hκ_sub
  have hb_cd_cs : ∀ i j, ContDiff ℝ ∞ (b_c i j) ∧ HasCompactSupport (b_c i j) :=
    fun i j => contDiff_mul_cutoff_of_contDiffOn hAt_open (hb_cdOn i j)
      bump_κ.contDiff bump_κ.hasCompactSupport hκ_sub
  have hb_bd : ∀ i j z, |b_c i j z| ≤ η_small := by
    intro i j z
    by_cases hz : z ∈ Metric.closedBall z₀ (5 * r)
    · dsimp only [b_c]
      rw [abs_mul, abs_of_nonneg bump_κ.nonneg]
      calc (bump_κ z) * |b_raw i j z| ≤ 1 * η_small :=
            mul_le_mul bump_κ.le_one ((hball5 z hz).2.2.1 i j) (abs_nonneg _) zero_le_one
        _ = η_small := one_mul _
    · have hκ0 : (bump_κ : E n → ℝ) z = 0 := by
        by_contra hne; exact hz (hκ_tsupp (subset_tsupport _ hne))
      simp [b_c, hκ0, hη_pos.le]
  have hχ₁_tsupp : tsupport (bump_χ₁ : E n → ℝ) ⊆ B := by
    have hcl : tsupport (bump_χ₁ : E n → ℝ) ⊆ Metric.closedBall z₀ (3.5 * r) := by
      rw [tsupport, bump_χ₁.support_eq]
      exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    exact hcl.trans (Metric.closedBall_subset_ball (by linarith))
  have hab : ∀ i j z, z ∈ tsupport (bump_χ₁ : E n → ℝ) →
      a_c i j z = (if i = j then (1 : ℝ) else 0) + b_c i j z := by
    intro i j z hz
    have hκ1 : (bump_κ : E n → ℝ) z = 1 :=
      bump_κ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hχ₁_tsupp hz))
    simp [a_c, b_c, b_raw, hκ1]
  -- Define U and ψ on M
  let U : Set M := c.symm '' (A.symm '' Metric.ball z₀ (2 * r))
  have hball2_sub : Metric.closedBall z₀ (2 * r) ⊆ A '' c.target :=
    fun z hz => (hball5 z (Metric.closedBall_subset_closedBall (by linarith) hz)).1
  have hU_open : IsOpen U := by
    have hAs_ball_open : IsOpen (A.symm '' Metric.ball z₀ (2 * r)) :=
      A.symm.toHomeomorph.isOpenMap _ Metric.isOpen_ball
    have hAs_ball_sub : A.symm '' Metric.ball z₀ (2 * r) ⊆ c.target := by
      rintro y ⟨z, hz, rfl⟩
      rcases hball2_sub (Metric.ball_subset_closedBall hz) with ⟨y', hy', hzy'⟩
      rw [← hzy', A.symm_apply_apply]; exact hy'
    have hU_eq : U = c.source ∩ c ⁻¹' (A.symm '' Metric.ball z₀ (2 * r)) := by
      ext x
      simp only [U, 𝔒            , 𝔩                , 𝓹               ]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨c.map_target (hAs_ball_sub hy), by rwa [c.right_inv (hAs_ball_sub hy)]⟩
      · rintro ⟨hxs, hcx⟩
        exact ⟨c x, hcx, c.left_inv hxs⟩
    rw [hU_eq]
    exact c.continuousOn.isOpen_inter_preimage c.open_source hAs_ball_open
  have ha_mem_U : a ∈ U := by
    refine ⟨c a, ⟨z₀, Metric.mem_ball_self (by linarith), A.symm_apply_apply (c a)⟩, c.left_inv ha_src⟩
  let ψ : M → ℝ := extendChart c A bump_ψ
  have hψ_tsupp_ball : tsupport (bump_ψ : E n → ℝ) ⊆ Metric.closedBall z₀ (2 * r) := by
    rw [tsupport, bump_ψ.support_eq]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hψ_cmd : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ ψ :=
    extendChart_contMDiff A bump_ψ.contDiff bump_ψ.hasCompactSupport (hψ_tsupp_ball.trans hball2_sub)
  have hψ_nn : ∀ x, 0 ≤ ψ x := by
    intro x
    by_cases hx : x ∈ c.source
    · simp only [ψ, extendChart, if_pos hx]; exact bump_ψ.nonneg
    · dsimp only [ψ]; rw [extendChart_eq_zero_of_not_mem c A bump_ψ hx]
  have hψ_a : ψ a = 1 := by
    simp only [ψ, extendChart, if_pos ha_src]
    exact bump_ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (by linarith))
  have hψ_supp : ∀ x, ψ x ≠ 0 → x ∈ U := by
    intro x hx
    by_cases hxs : x ∈ c.source
    · simp only [ψ, extendChart, if_pos hxs] at hx
      have hmem : A (c x) ∈ Metric.ball z₀ (2 * r) := by
        rw [← bump_ψ.support_eq]; exact hx
      exact ⟨c x, ⟨A (c x), hmem, A.symm_apply_apply (c x)⟩, c.left_inv hxs⟩
    · exfalso; exact hx (extendChart_eq_zero_of_not_mem c A bump_ψ hxs)
  refine ⟨U, ψ, hU_open, ha_mem_U, hψ_cmd, hψ_nn, hψ_a, hψ_supp, ?_⟩
  -- Now prove the estimate for any smooth η_M supported in U
  intro η_M hη_cmd hη_supp
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_tsupp, hη_eq, hχ_val⟩ :=
    chart_pullback_smooth A hr_pos hball2_sub hη_cmd hη_supp
  have hχ_one : ∀ z ∈ tsupport χ, (bump_χ₁ : E n → ℝ) z = 1 := fun z hz =>
    bump_χ₁.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (by dsimp only [bump_χ₁]; linarith) (hχ_tsupp hz))
  obtain ⟨C_euc, hCeuc_nn, hC_est⟩ := hEuc hη_pos.le hnη hσ hδ
    (fun i j => (ha_cd_cs i j).1) (fun i j => (ha_cd_cs i j).2)
    (fun i j => (hb_cd_cs i j).1) (fun i j => (hb_cd_cs i j).2)
    hb_bd hab hw_cd_cs.1 hw_cd_cs.2 hχ_cd hχ_cs
    bump_χ₁.contDiff bump_χ₁.hasCompactSupport hχ₁_tsupp hχ_one
  refine ⟨(1 + η_small) * C_euc * 4, by positivity, ?_⟩
  intro u d X Y hH3
  let u_z : E n → ℝ := B.indicator (fun z => u (c.symm (A.symm z)))
  let d_z : E n → ℝ := B.indicator (fun z => d (c.symm (A.symm z)))
  let X_z : Fin n → E n → ℝ := fun k =>
    B.indicator (fun z => ∑ m : Fin n, P m k *
      g.inner (c.symm (A.symm z)) (X (c.symm (A.symm z))) (OMA.S_mo_68893.coordVector c (A.symm z) m))
  let Y_z : Fin n → E n → ℝ := fun k =>
    B.indicator (fun z => ∑ m : Fin n, P m k *
      g.inner (c.symm (A.symm z)) (Y (c.symm (A.symm z))) (OMA.S_mo_68893.coordVector c (A.symm z) m))
  -- Bounds on w_raw and 1 - n * η_small on B
  have hw_low : ∀ z ∈ B, (1 : ℝ) / 2 ≤ w_raw z := by
    intro z hz
    have h1 := (abs_le.mp (hball5 z (hB_sub5 hz)).2.1).1
    linarith
  have hw_hi : ∀ z ∈ B, w_raw z ≤ 1 + η_small := by
    intro z hz
    have h1 := (abs_le.mp (hball5 z (hB_sub5 hz)).2.1).2
    linarith
  have h1mn_pos : 0 < 1 - (n : ℝ) * η_small := by linarith
  have h1mn_half : (1 : ℝ) / 2 ≤ 1 - (n : ℝ) * η_small := by linarith
  -- Verify MemLp 2 and L² comparison for u_z, d_z
  have hmem_sq_transfer : ∀ {f : M → ℝ}, MemLp f 2 μ →
      MemLp (B.indicator (fun z => f (c.symm (A.symm z)))) 2 volume ∧
      ∫ z : E n, (B.indicator (fun z => f (c.symm (A.symm z))) z) ^ 2 ≤ 2 * ∫ x, (f x) ^ 2 ∂μ := by
    intro f hf
    have hf_sq_int : Integrable (fun x => (f x) ^ 2) μ := by
      simpa [𝒩               , sq_abs] using hf.integrable_sq
    have hfz_asm : AEStronglyMeasurable (B.indicator (fun z => f (c.symm (A.symm z)))) volume := by
      have h1 := aestronglyMeasurable_comp_CLE c.open_target A
        (aestronglyMeasurable_chart_comp (a := a) hvol hf.aestronglyMeasurable).2
      have h2 : AEStronglyMeasurable (fun z => f (c.symm (A.symm z))) (volume.restrict B) :=
        h1.mono_measure (Measure.restrict_mono hB_sub le_rfl)
      have hmk : Measurable (B.indicator (h2.mk _)) :=
        h2.stronglyMeasurable_mk.measurable.indicator hB_open.measurableSet
      refine hmk.aestronglyMeasurable.congr ?_
      have hae : ∀ᵐ z ∂(volume.restrict B), h2.mk _ z = f (c.symm (A.symm z)) := h2.ae_eq_mk.symm
      rw [ae_restrict_iff' hB_open.measurableSet] at hae
      filter_upwards [hae] with z hz
      by_cases hzB : z ∈ B
      · simp [𝒵                    hzB, hz hzB]
      · simp [𝒷                       hzB]
    have htr := integral_restrict_source_eq_normalized (a := a) hvol hP hf_sq_int.aestronglyMeasurable
    have hint_At : IntegrableOn (fun z => (f (c.symm (A.symm z))) ^ 2 * w_raw z) (A '' c.target) volume :=
      htr.2.mp hf_sq_int.integrableOn
    have hint_B : IntegrableOn (fun z => (f (c.symm (A.symm z))) ^ 2 * w_raw z) B volume :=
      hint_At.mono_set hB_sub
    have hdom_int : Integrable (B.indicator (fun z => 2 * ((f (c.symm (A.symm z))) ^ 2 * w_raw z))) volume :=
      (𝓊                                      hB_open.measurableSet).mpr (hint_B.const_mul 2)
    have hsq_int : Integrable (fun z => ‖B.indicator (fun z => f (c.symm (A.symm z))) z‖ ^ (2 : ℝ)) volume := by
      refine hdom_int.mono' (hfz_asm.norm.aemeasurable.pow_const (2 : ℝ)).aestronglyMeasurable
        (𝒞                           fun z => ?_)
      rw [𝔣                   (𝒾                (norm_nonneg _) _)]
      by_cases hzB : z ∈ B
      · simp only [𝒵                    hzB, 𝒩               , 𝔃            , sq_abs]
        have hwz := hw_low z hzB
        nlinarith [sq_nonneg (f (c.symm (A.symm z)))]
      · simp [𝒷                       hzB]
    have hmem2 : MemLp (B.indicator (fun z => f (c.symm (A.symm z)))) 2 volume := by
      rw [← integrable_norm_rpow_iff hfz_asm (by norm_num) (by norm_num)]
      simpa using hsq_int
    have hle : ∫ z : E n, (B.indicator (fun z => f (c.symm (A.symm z))) z) ^ 2 ≤ 2 * ∫ x, (f x) ^ 2 ∂μ := by
      have h1 : ∫ z : E n, (B.indicator (fun z => f (c.symm (A.symm z))) z) ^ 2 ≤
          ∫ z : E n, B.indicator (fun z => 2 * ((f (c.symm (A.symm z))) ^ 2 * w_raw z)) z := by
        refine 𝒽                           (by simpa [𝒩               , sq_abs] using hmem2.integrable_sq)
          hdom_int fun z => ?_
        by_cases hzB : z ∈ B
        · simp only [𝒵                    hzB]
          have hwz := hw_low z hzB
          nlinarith [sq_nonneg (f (c.symm (A.symm z)))]
        · simp [𝒷                       hzB]
      calc ∫ z : E n, (B.indicator (fun z => f (c.symm (A.symm z))) z) ^ 2
          ≤ ∫ z : E n, B.indicator (fun z => 2 * ((f (c.symm (A.symm z))) ^ 2 * w_raw z)) z := h1
        _ = 2 * ∫ z in B, (f (c.symm (A.symm z))) ^ 2 * w_raw z := by
            rw [𝓻                                hB_open.measurableSet, 𝒰                               ]
        _ ≤ 2 * ∫ z in A '' c.target, (f (c.symm (A.symm z))) ^ 2 * w_raw z := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact 𝔘                                  hint_At
              (𝒞                           fun z => mul_nonneg (sq_nonneg _) (𝒳                _))
              hB_sub.eventuallyLE
        _ = 2 * ∫ x in c.source, (f x) ^ 2 ∂μ := by rw [← htr.1]
        _ ≤ 2 * ∫ x, (f x) ^ 2 ∂μ := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact 𝓜                                     hf_sq_int
              (𝒞                           fun _ => sq_nonneg _)
    exact ⟨hmem2, hle⟩
  have hu_tr := hmem_sq_transfer hH3.1.1
  have hd_tr := hmem_sq_transfer hH3.2.1.1
  -- Verify MemLp 2 and L² comparison for vector fields X_z, Y_z
  have hvec_transfer : ∀ {F : OMA.S_mo_68893.FieldOn n M} {f : M → ℝ},
      OMA.S_mo_68893.HasH1Gradient g μ f F →
      let F_z : Fin n → E n → ℝ := fun k =>
        B.indicator (fun z => ∑ m : Fin n, P m k *
          g.inner (c.symm (A.symm z)) (F (c.symm (A.symm z))) (OMA.S_mo_68893.coordVector c (A.symm z) m))
      (∀ k, MemLp (F_z k) 2 volume) ∧
      (∑ k : Fin n, ∫ z : E n, (F_z k z) ^ 2) ≤ 4 * ∫ x, g.inner x (F x) (F x) ∂μ := by
    intro F f hH1 F_z
    have hF_int : Integrable (fun x => g.inner x (F x) (F x)) μ := hH1.2.1
    have hF_nn : ∀ x, 0 ≤ g.inner x (F x) (F x) := by
      intro x
      by_cases h0 : F x = 0
      · simp [h0]
      · exact (g.pos x (F x) h0).le
    have htr := integral_restrict_source_eq_normalized (a := a) hvol hP hF_int.aestronglyMeasurable
    have hint_At : IntegrableOn (fun z => g.inner (c.symm (A.symm z)) (F (c.symm (A.symm z)))
        (F (c.symm (A.symm z))) * w_raw z) (A '' c.target) volume :=
      htr.2.mp hF_int.integrableOn
    have hint_B : IntegrableOn (fun z => g.inner (c.symm (A.symm z)) (F (c.symm (A.symm z)))
        (F (c.symm (A.symm z))) * w_raw z) B volume :=
      hint_At.mono_set hB_sub
    have hdom_int : Integrable (B.indicator (fun z => 4 * (g.inner (c.symm (A.symm z))
        (F (c.symm (A.symm z))) (F (c.symm (A.symm z))) * w_raw z))) volume :=
      (𝓊                                      hB_open.measurableSet).mpr (hint_B.const_mul 4)
    have hpt_sum : ∀ z ∈ B,
        (∑ k : Fin n, (F_z k z) ^ 2) ≤
          4 * (g.inner (c.symm (A.symm z)) (F (c.symm (A.symm z))) (F (c.symm (A.symm z))) * w_raw z) := by
      intro z hzB
      have hyt : A.symm z ∈ c.target := by
        rcases hB_sub hzB with ⟨y, hy, hz⟩; rw [← hz, A.symm_apply_apply]; exact hy
      have hquad := inner_eq_inv_normGram g hP hyt (F (c.symm (A.symm z)))
      have hlow := quad_form_lower_bound (hball5 z (hB_sub5 hzB)).2.2.2
        (fun k => ∑ m : Fin n, P m k * g.inner (c.symm (A.symm z)) (F (c.symm (A.symm z)))
          (OMA.S_mo_68893.coordVector c (A.symm z) m))
      have hle_in : (1 - (n : ℝ) * η_small) * ∑ k : Fin n, (F_z k z) ^ 2 ≤
          g.inner (c.symm (A.symm z)) (F (c.symm (A.symm z))) (F (c.symm (A.symm z))) := by
        have hrew : (∑ k : Fin n, (F_z k z) ^ 2) =
            ∑ k : Fin n, (∑ m : Fin n, P m k * g.inner (c.symm (A.symm z)) (F (c.symm (A.symm z)))
              (OMA.S_mo_68893.coordVector c (A.symm z) m)) ^ 2 :=
          𝒬                rfl fun k _ => by simp [F_z, 𝒵                    hzB]
        rw [hrew, hquad]; exact hlow
      have hwz := hw_low z hzB
      have hsnn : 0 ≤ ∑ k : Fin n, (F_z k z) ^ 2 := 𝒲                 fun _ _ => sq_nonneg _
      have h1 : (1 : ℝ) / 2 * ∑ k : Fin n, (F_z k z) ^ 2 ≤
          g.inner (c.symm (A.symm z)) (F (c.symm (A.symm z))) (F (c.symm (A.symm z))) :=
        (mul_le_mul_of_nonneg_right h1mn_half hsnn).trans hle_in
      nlinarith [hF_nn (c.symm (A.symm z))]
    have hFz_asm : ∀ k, AEStronglyMeasurable (F_z k) volume := by
      intro k
      have h1 : AEStronglyMeasurable (fun z => ∑ m : Fin n, P m k *
          g.inner (c.symm (A.symm z)) (F (c.symm (A.symm z)))
            (OMA.S_mo_68893.coordVector c (A.symm z) m)) (volume.restrict (A '' c.target)) :=
        𝓥                                   𝒯           fun m _ =>
          (aestronglyMeasurable_comp_CLE c.open_target A (hH1.2.2 a m).2.1.aestronglyMeasurable).const_mul (P m k)
      have h2 := h1.mono_measure (Measure.restrict_mono hB_sub le_rfl)
      have hmk : Measurable (B.indicator (h2.mk _)) :=
        h2.stronglyMeasurable_mk.measurable.indicator hB_open.measurableSet
      refine hmk.aestronglyMeasurable.congr ?_
      have hae : ∀ᵐ z ∂(volume.restrict B), h2.mk _ z =
          ∑ m : Fin n, P m k * g.inner (c.symm (A.symm z)) (F (c.symm (A.symm z)))
            (OMA.S_mo_68893.coordVector c (A.symm z) m) := h2.ae_eq_mk.symm
      rw [ae_restrict_iff' hB_open.measurableSet] at hae
      filter_upwards [hae] with z hz
      by_cases hzB : z ∈ B
      · simp [F_z, 𝒵                    hzB, hz hzB]
      · simp [F_z, 𝒷                       hzB]
    have hFz_mem : ∀ k, MemLp (F_z k) 2 volume := by
      intro k
      rw [← integrable_norm_rpow_iff (hFz_asm k) (by norm_num) (by norm_num)]
      refine hdom_int.mono' ((hFz_asm k).norm.aemeasurable.pow_const (2 : ℝ)).aestronglyMeasurable
        (𝒞                           fun z => ?_)
      simp only [𝔚                   , 𝔣                   (𝒾                (norm_nonneg _) _),
        𝒩               , 𝔃            , sq_abs]
      by_cases hzB : z ∈ B
      · rw [𝒵                    hzB, abs_of_nonneg (sq_nonneg _)]
        exact (𝓌                    (f := fun j => (F_z j z) ^ 2) (fun _ _ => sq_nonneg _)
          (𝓚               k)).trans (hpt_sum z hzB)
      · simp [F_z, 𝒷                       hzB]
    have hsum_le : (∑ k : Fin n, ∫ z : E n, (F_z k z) ^ 2) ≤ 4 * ∫ x, g.inner x (F x) (F x) ∂μ := by
      rw [← 𝓔                                𝒯           fun k _ => by
        simpa [𝒩               , sq_abs] using (hFz_mem k).integrable_sq]
      have h1 : (∫ z : E n, ∑ k : Fin n, (F_z k z) ^ 2) ≤
          ∫ z : E n, B.indicator (fun z => 4 * (g.inner (c.symm (A.symm z))
            (F (c.symm (A.symm z))) (F (c.symm (A.symm z))) * w_raw z)) z := by
        refine 𝒽                          
          (𝔙                                  𝒯           fun k _ => by
            simpa [𝒩               , sq_abs] using (hFz_mem k).integrable_sq)
          hdom_int fun z => ?_
        by_cases hzB : z ∈ B
        · rw [𝒵                    hzB]; exact hpt_sum z hzB
        · simp [F_z, 𝒷                       hzB]
      calc (∫ z : E n, ∑ k : Fin n, (F_z k z) ^ 2)
          ≤ ∫ z : E n, B.indicator (fun z => 4 * (g.inner (c.symm (A.symm z))
              (F (c.symm (A.symm z))) (F (c.symm (A.symm z))) * w_raw z)) z := h1
        _ = 4 * ∫ z in B, g.inner (c.symm (A.symm z)) (F (c.symm (A.symm z)))
              (F (c.symm (A.symm z))) * w_raw z := by
            rw [𝓻                                hB_open.measurableSet, 𝒰                               ]
        _ ≤ 4 * ∫ z in A '' c.target, g.inner (c.symm (A.symm z)) (F (c.symm (A.symm z)))
              (F (c.symm (A.symm z))) * w_raw z := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact 𝔘                                  hint_At
              (𝒞                           fun z => mul_nonneg (hF_nn _) (𝒳                _))
              hB_sub.eventuallyLE
        _ = 4 * ∫ x in c.source, g.inner x (F x) (F x) ∂μ := by rw [← htr.1]
        _ ≤ 4 * ∫ x, g.inner x (F x) (F x) ∂μ := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact 𝓜                                     hF_int
              (𝒞                           fun x => hF_nn x)
    exact ⟨hFz_mem, hsum_le⟩
  have hX_tr := hvec_transfer hH3.1
  have hY_tr := hvec_transfer hH3.2.1
  -- Apply Euclidean local estimate
  have hw_eq_B : ∀ z ∈ B, w z = w_raw z := fun z hz => by
    simp [w, bump_κ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
  have ha_eq_B : ∀ i j, ∀ z ∈ B, a_c i j z = a_raw i j z := fun i j z hz => by
    simp [a_c, bump_κ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
  obtain ⟨hmem_z, hnorm_z⟩ := hC_est u_z d_z X_z Y_z hu_tr.1 hd_tr.1 hX_tr.1 hY_tr.1
    (fun i φ hcd hcs hsub => weakPartial_normalized hH3.1 hP hB_open hB_sub i hcd hcs hsub)
    (fun i φ hcd hcs hsub => weakPartial_normalized hH3.2.1 hP hB_open hB_sub i hcd hcs hsub)
    (fun φ hcd hcs hsub => weakPDE_normalized hvol hH3 hP hB_sub hw_eq_B ha_eq_B hcd hcs hsub)
  -- Compare leading term ∑ k, ∫ (w * χ * Y_z k)^2 with ∫ (η_M)^2 * g.inner Y Y ∂μ
  have hY_lead : (∑ k : Fin n, ∫ z : E n, (w z * χ z * Y_z k z) ^ 2) ≤
      ((1 + η_small) / (1 - (n : ℝ) * η_small)) * ∫ x, (η_M x) ^ 2 * g.inner x (Y x) (Y x) ∂μ := by
    have hY_nn : ∀ x, 0 ≤ g.inner x (Y x) (Y x) := fun x => by
      classical exact if h0 : Y x = 0 then by simp [h0] else (g.pos x (Y x) h0).le
    have hηY_int : Integrable (fun x => (η_M x) ^ 2 * g.inner x (Y x) (Y x)) μ := by
      have hη_cs : ∃ Cη : ℝ, ∀ x, |(η_M x) ^ 2| ≤ Cη := by
        obtain ⟨Cχ, hCχ⟩ := hχ_cd.continuous.bounded_above_of_compact_support hχ_cs
        refine ⟨Cχ ^ 2, fun x => ?_⟩
        rw [abs_of_nonneg (sq_nonneg _), hη_eq x]
        by_cases hx : x ∈ c.source
        · have hx_eq : extendChart c A χ x = χ (A (c x)) := by simp [extendChart, hx]
          rw [hx_eq, ← sq_abs]
          have hbd : |χ (A (c x))| ≤ Cχ := by simpa [𝒩               ] using hCχ (A (c x))
          exact sq_le_sq' (by linarith [abs_nonneg (χ (A (c x)))]) hbd
        · rw [extendChart_eq_zero_of_not_mem c A χ hx]; simp [sq_nonneg]
      obtain ⟨Cη, hCη⟩ := hη_cs
      exact hH3.2.1.2.1.bdd_mul (hη_cmd.continuous.pow 2).aestronglyMeasurable
        (𝒞                           fun x => by simpa [𝒩               ] using hCη x)
    have htrY := integral_restrict_source_eq_normalized (a := a) hvol hP hηY_int.aestronglyMeasurable
    have hχ_supp_B : ∀ z ∉ B, χ z = 0 := fun z hz => by
      by_contra hne
      have h1 : z ∈ Metric.closedBall z₀ (2 * r) := hχ_tsupp (subset_tsupport χ hne)
      exact hz (Metric.closedBall_subset_ball (by linarith) h1)
    have hpt_Y : ∀ z : E n, (∑ k : Fin n, (w z * χ z * Y_z k z) ^ 2) ≤
        ((1 + η_small) / (1 - (n : ℝ) * η_small)) *
          (A '' c.target).indicator (fun z => (η_M (c.symm (A.symm z))) ^ 2 *
            g.inner (c.symm (A.symm z)) (Y (c.symm (A.symm z))) (Y (c.symm (A.symm z))) * w_raw z) z := by
      intro z
      by_cases hzB : z ∈ B
      · have hzAt : z ∈ A '' c.target := hB_sub hzB
        rw [𝒵                    hzAt, ← hχ_val z hzAt]
        have hyt : A.symm z ∈ c.target := by
          rcases hzAt with ⟨y, hy, hz⟩; rw [← hz, A.symm_apply_apply]; exact hy
        have hquad := inner_eq_inv_normGram g hP hyt (Y (c.symm (A.symm z)))
        have hlow := quad_form_lower_bound (hball5 z (hB_sub5 hzB)).2.2.2
          (fun k => ∑ m : Fin n, P m k * g.inner (c.symm (A.symm z)) (Y (c.symm (A.symm z)))
            (OMA.S_mo_68893.coordVector c (A.symm z) m))
        set Q_Y : ℝ := g.inner (c.symm (A.symm z)) (Y (c.symm (A.symm z))) (Y (c.symm (A.symm z)))
        set S_Y : ℝ := ∑ k : Fin n, (∑ m : Fin n, P m k * g.inner (c.symm (A.symm z))
            (Y (c.symm (A.symm z))) (OMA.S_mo_68893.coordVector c (A.symm z) m)) ^ 2
        have hsum_eq : (∑ k : Fin n, (w z * χ z * Y_z k z) ^ 2) = (w_raw z) ^ 2 * (χ z) ^ 2 * S_Y := by
          rw [hw_eq_B z hzB, 𝓆             ]
          refine 𝒬                rfl fun k _ => ?_
          simp only [Y_z, 𝒵                    hzB]; ring
        have hsum_le : S_Y ≤ Q_Y / (1 - (n : ℝ) * η_small) := by
          rw [le_div_iff₀ h1mn_pos]
          have h1 : (1 - (n : ℝ) * η_small) * S_Y ≤ Q_Y := by
            dsimp only [Q_Y]; rw [hquad]; exact hlow
          linarith
        have hw_nn : 0 ≤ w_raw z := 𝒳                _
        have hw_le : w_raw z ≤ 1 + η_small := hw_hi z hzB
        have hQ_nn : 0 ≤ Q_Y := hY_nn _
        rw [hsum_eq]
        calc (w_raw z) ^ 2 * (χ z) ^ 2 * S_Y
            ≤ (w_raw z) ^ 2 * (χ z) ^ 2 * (Q_Y / (1 - (n : ℝ) * η_small)) :=
              mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = w_raw z * ((χ z) ^ 2 * Q_Y * w_raw z / (1 - (n : ℝ) * η_small)) := by ring
          _ ≤ (1 + η_small) * ((χ z) ^ 2 * Q_Y * w_raw z / (1 - (n : ℝ) * η_small)) :=
              mul_le_mul_of_nonneg_right hw_le
                (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hQ_nn) hw_nn) h1mn_pos.le)
          _ = ((1 + η_small) / (1 - (n : ℝ) * η_small)) * ((χ z) ^ 2 * Q_Y * w_raw z) := by ring
      · have hχ0 : χ z = 0 := hχ_supp_B z hzB
        simp only [hχ0, mul_zero, zero_mul, sq, 𝖍                    ]
        refine mul_nonneg (div_nonneg (by linarith) h1mn_pos.le) ?_
        by_cases hzAt : z ∈ A '' c.target
        · rw [𝒵                    hzAt]
          exact mul_nonneg (mul_nonneg (mul_self_nonneg _) (hY_nn _)) (𝒳                _)
        · rw [𝒷                       hzAt]
    have hL_int : ∀ k : Fin n, Integrable (fun z => (w z * χ z * Y_z k z) ^ 2) volume := by
      intro k
      obtain ⟨C1, hC1⟩ := (hw_cd_cs.1.continuous.mul hχ_cd.continuous).bounded_above_of_compact_support
        hw_cd_cs.2.mul_right
      have hYsq : Integrable (fun z => (Y_z k z) ^ 2) volume := by
        simpa [𝒩               , sq_abs] using (hY_tr.1 k).integrable_sq
      have hcont_sq : Continuous (fun z => (w z * χ z) ^ 2) :=
        (hw_cd_cs.1.continuous.mul hχ_cd.continuous).pow 2
      have hmul := hYsq.bdd_mul (c := C1 ^ 2) hcont_sq.aestronglyMeasurable
        (𝒞                           fun z => by
          rw [𝒩               , abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hb : |w z * χ z| ≤ C1 := by simpa [𝒩               , w] using hC1 z
          exact sq_le_sq' (by linarith [abs_nonneg (w z * χ z)]) hb)
      exact hmul.congr (𝒞                           fun z => by dsimp only; ring)
    have hR_int : Integrable ((A '' c.target).indicator (fun z => (η_M (c.symm (A.symm z))) ^ 2 *
        g.inner (c.symm (A.symm z)) (Y (c.symm (A.symm z))) (Y (c.symm (A.symm z))) * w_raw z)) volume :=
      (𝓊                                      hAt_open.measurableSet).mpr (htrY.2.mp hηY_int.integrableOn)
    rw [← 𝓔                                𝒯           fun k _ => hL_int k]
    calc (∫ z : E n, ∑ k : Fin n, (w z * χ z * Y_z k z) ^ 2)
        ≤ ∫ z : E n, ((1 + η_small) / (1 - (n : ℝ) * η_small)) *
            (A '' c.target).indicator (fun z => (η_M (c.symm (A.symm z))) ^ 2 *
              g.inner (c.symm (A.symm z)) (Y (c.symm (A.symm z))) (Y (c.symm (A.symm z))) * w_raw z) z :=
          𝒽                           (𝔙                                  𝒯           fun k _ => hL_int k)
            (hR_int.const_mul _) hpt_Y
      _ = ((1 + η_small) / (1 - (n : ℝ) * η_small)) *
            ∫ z in A '' c.target, (η_M (c.symm (A.symm z))) ^ 2 *
              g.inner (c.symm (A.symm z)) (Y (c.symm (A.symm z))) (Y (c.symm (A.symm z))) * w_raw z := by
          rw [𝒰                               , 𝓻                                hAt_open.measurableSet]
      _ = ((1 + η_small) / (1 - (n : ℝ) * η_small)) * ∫ x in c.source, (η_M x) ^ 2 * g.inner x (Y x) (Y x) ∂μ := by
          rw [← htrY.1]
      _ = ((1 + η_small) / (1 - (n : ℝ) * η_small)) * ∫ x, (η_M x) ^ 2 * g.inner x (Y x) (Y x) ∂μ := by
          congr 1
          exact 𝒸                                                             fun x hx => by
            rw [hη_eq x, extendChart_eq_zero_of_not_mem c A χ hx]; simp
  -- Transfer MemLp q and normSq from volume to μ
  set q : ℝ := OMA.S_mo_68893.critical n
  have hq_gt2 : 2 < q := by
    have hn6 : (6 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp only [q, OMA.S_mo_68893.critical]
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hq_pos : 0 < q := by linarith
  have hχu_q_int : Integrable (fun z : E n => |χ z * u_z z| ^ q) volume := by
    have h1 := hmem_z.integrable_norm_rpow (by simp [hq_pos]) (by simp)
    simpa [𝒩               , 𝓒                     hq_pos.le] using h1
  have hηu_asm : AEStronglyMeasurable (fun x => η_M x * u x) μ :=
    hη_cmd.continuous.aestronglyMeasurable.mul hH3.1.1.aestronglyMeasurable
  have hηu_q_asm : AEStronglyMeasurable (fun x => |η_M x * u x| ^ q) μ := by
    simpa [𝒩               ] using (hηu_asm.norm.aemeasurable.pow_const q).aestronglyMeasurable
  have htr_q := integral_restrict_source_eq_normalized (a := a) hvol hP hηu_q_asm
  have hχ_supp_B : ∀ z ∉ B, χ z = 0 := fun z hz => by
    by_contra hne; exact hz (Metric.closedBall_subset_ball (by linarith) (hχ_tsupp (subset_tsupport χ hne)))
  have hq_pt : ∀ z ∈ A '' c.target,
      |η_M (c.symm (A.symm z)) * u (c.symm (A.symm z))| ^ q * w_raw z ≤
        (1 + η_small) * |χ z * u_z z| ^ q := by
    intro z hzAt
    rw [← hχ_val z hzAt]
    by_cases hzB : z ∈ B
    · simp only [u_z, 𝒵                    hzB]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hw_hi z hzB) (𝒾                (abs_nonneg _) _)
    · have hχ0 : χ z = 0 := hχ_supp_B z hzB
      simp [hχ0, 𝓙              hq_pos.ne']
  have hq_At_int : IntegrableOn (fun z => |η_M (c.symm (A.symm z)) * u (c.symm (A.symm z))| ^ q * w_raw z)
      (A '' c.target) volume := by
    have h1 : IntegrableOn (fun z => (1 + η_small) * |χ z * u_z z| ^ q) (A '' c.target) volume :=
      (hχu_q_int.const_mul (1 + η_small)).integrableOn
    have hasm : AEStronglyMeasurable (fun z => |η_M (c.symm (A.symm z)) * u (c.symm (A.symm z))| ^ q * w_raw z)
        (volume.restrict (A '' c.target)) :=
      (aestronglyMeasurable_comp_CLE c.open_target A
        (aestronglyMeasurable_chart_comp (a := a) hvol hηu_q_asm).2).mul
        (hw_cdOn.continuousOn.aestronglyMeasurable hAt_open.measurableSet)
    refine h1.mono' hasm ?_
    filter_upwards [ae_restrict_mem hAt_open.measurableSet] with z hzAt
    rw [𝔣                   (mul_nonneg (𝒾                (abs_nonneg _) _) (𝒳                _))]
    exact hq_pt z hzAt
  have hηu_q_int : Integrable (fun x => |η_M x * u x| ^ q) μ := by
    have hsrc : IntegrableOn (fun x => |η_M x * u x| ^ q) c.source μ := htr_q.2.mpr hq_At_int
    have hind : Integrable (c.source.indicator (fun x => |η_M x * u x| ^ q)) μ :=
      (𝓊                                      c.open_source.measurableSet).mpr hsrc
    refine hind.congr (𝒞                           fun x => ?_)
    by_cases hx : x ∈ c.source
    · simp [𝒵                    hx]
    · dsimp only
      rw [𝒷                       hx, hη_eq x, extendChart_eq_zero_of_not_mem c A χ hx,
        zero_mul, abs_zero, 𝓙              hq_pos.ne']
  have hmem_M : MemLp (fun x => η_M x * u x) (𝒥              q) μ := by
    rw [← integrable_norm_rpow_iff hηu_asm (by simp [hq_pos]) (by simp)]
    simpa [𝒩               , 𝓒                     hq_pos.le] using hηu_q_int
  have hnorm_M : OMA.S_mo_68893.normSq μ q (fun x => η_M x * u x) ≤
      (1 + η_small) * OMA.S_mo_68893.normSq volume q (fun z => χ z * u_z z) := by
    have hint_le : (∫ x, |η_M x * u x| ^ q ∂μ) ≤ (1 + η_small) * ∫ z : E n, |χ z * u_z z| ^ q := by
      calc (∫ x, |η_M x * u x| ^ q ∂μ)
          = ∫ x in c.source, |η_M x * u x| ^ q ∂μ :=
            (𝒸                                                             fun x hx => by
              rw [hη_eq x, extendChart_eq_zero_of_not_mem c A χ hx, zero_mul, abs_zero,
                𝓙              hq_pos.ne']).symm
        _ = ∫ z in A '' c.target, |η_M (c.symm (A.symm z)) * u (c.symm (A.symm z))| ^ q * w_raw z := htr_q.1
        _ ≤ ∫ z in A '' c.target, (1 + η_small) * |χ z * u_z z| ^ q :=
            𝕠                                 hq_At_int (hχu_q_int.const_mul _).integrableOn
              hAt_open.measurableSet hq_pt
        _ = (1 + η_small) * ∫ z in A '' c.target, |χ z * u_z z| ^ q :=
            𝒰                                _ _
        _ ≤ (1 + η_small) * ∫ z : E n, |χ z * u_z z| ^ q :=
            mul_le_mul_of_nonneg_left
              (𝓜                                     hχu_q_int
                (𝒞                           fun _ => 𝒾                (abs_nonneg _) _))
              (by linarith)
    have h2q_pos : 0 < 2 / q := div_pos zero_lt_two hq_pos
    have h2q_le1 : 2 / q ≤ 1 := by rw [div_le_one hq_pos]; linarith
    have hpow_le : (1 + η_small) ^ (2 / q) ≤ 1 + η_small := by
      calc (1 + η_small) ^ (2 / q) ≤ (1 + η_small) ^ (1 : ℝ) :=
            𝖕                                (by linarith) h2q_le1
        _ = 1 + η_small := 𝔳             _
    dsimp only [OMA.S_mo_68893.normSq]
    calc (∫ x, |η_M x * u x| ^ q ∂μ) ^ (2 / q)
        ≤ ((1 + η_small) * ∫ z : E n, |χ z * u_z z| ^ q) ^ (2 / q) :=
          𝓪                 (𝒢                             fun _ => 𝒾                (abs_nonneg _) _)
            hint_le h2q_pos.le
      _ = (1 + η_small) ^ (2 / q) * (∫ z : E n, |χ z * u_z z| ^ q) ^ (2 / q) :=
          𝖗             (by linarith) (𝒢                             fun _ => 𝒾                (abs_nonneg _) _)
      _ ≤ (1 + η_small) * (∫ z : E n, |χ z * u_z z| ^ q) ^ (2 / q) :=
          mul_le_mul_of_nonneg_right hpow_le (𝒾               
            (𝒢                             fun _ => 𝒾                (abs_nonneg _) _) _)
  -- Combine lower-order terms into 4 * ∫ (d^2 + g.inner X X + u^2) ∂μ
  have hlow_sum : (∫ z : E n, (d_z z) ^ 2) + (∑ m : Fin n, ∫ z : E n, (X_z m z) ^ 2) +
      (∫ z : E n, (u_z z) ^ 2) ≤ 4 * ∫ x, (d x ^ 2 + g.inner x (X x) (X x) + u x ^ 2) ∂μ := by
    have hd_sq : Integrable (fun x => (d x) ^ 2) μ := by
      simpa [𝒩               , sq_abs] using hH3.2.1.1.integrable_sq
    have hu_sq : Integrable (fun x => (u x) ^ 2) μ := by
      simpa [𝒩               , sq_abs] using hH3.1.1.integrable_sq
    have hX_sq : Integrable (fun x => g.inner x (X x) (X x)) μ := hH3.1.2.1
    have hsplit : (∫ x, (d x ^ 2 + g.inner x (X x) (X x) + u x ^ 2) ∂μ) =
        (∫ x, (d x) ^ 2 ∂μ) + (∫ x, g.inner x (X x) (X x) ∂μ) + ∫ x, (u x) ^ 2 ∂μ := by
      have hdX : Integrable (fun x => d x ^ 2 + g.inner x (X x) (X x)) μ := hd_sq.add hX_sq
      rw [𝓃                          hdX hu_sq, 𝓃                          hd_sq hX_sq]
    rw [hsplit]
    have hd_nn : 0 ≤ ∫ x, (d x) ^ 2 ∂μ := 𝒢                             fun _ => sq_nonneg _
    have hu_nn : 0 ≤ ∫ x, (u x) ^ 2 ∂μ := 𝒢                             fun _ => sq_nonneg _
    linarith [hd_tr.2, hX_tr.2, hu_tr.2]
  have hbest_nn : 0 ≤ OMA.S_mo_68893.euclideanBest n :=
    𝕓                fun K hK => hK.1
  refine ⟨hmem_M, ?_⟩
  calc OMA.S_mo_68893.normSq μ q (fun x => η_M x * u x)
      ≤ (1 + η_small) * OMA.S_mo_68893.normSq volume q (fun z => χ z * u_z z) := hnorm_M
    _ ≤ (1 + η_small) *
        ((OMA.S_mo_68893.euclideanBest n + σ) * ((1 + δ) / (1 - (n : ℝ) * η_small) ^ 2) *
          (∑ k : Fin n, ∫ z : E n, (w z * χ z * Y_z k z) ^ 2) +
        C_euc * ((∫ z : E n, (d_z z) ^ 2) + (∑ m : Fin n, ∫ z : E n, (X_z m z) ^ 2) +
          ∫ z : E n, (u_z z) ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm_z (by linarith)
    _ ≤ (1 + η_small) *
        ((OMA.S_mo_68893.euclideanBest n + σ) * ((1 + δ) / (1 - (n : ℝ) * η_small) ^ 2) *
          (((1 + η_small) / (1 - (n : ℝ) * η_small)) * ∫ x, (η_M x) ^ 2 * g.inner x (Y x) (Y x) ∂μ) +
        C_euc * (4 * ∫ x, (d x ^ 2 + g.inner x (X x) (X x) + u x ^ 2) ∂μ)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by linarith)
        · exact mul_le_mul_of_nonneg_left hY_lead (by positivity)
        · exact mul_le_mul_of_nonneg_left hlow_sum hCeuc_nn
    _ = ((1 + η_small) * (OMA.S_mo_68893.euclideanBest n + σ) *
          ((1 + δ) / (1 - (n : ℝ) * η_small) ^ 2) *
          ((1 + η_small) / (1 - (n : ℝ) * η_small))) *
          (∫ x, (η_M x) ^ 2 * g.inner x (Y x) (Y x) ∂μ) +
        ((1 + η_small) * C_euc * 4) * (∫ x, (d x ^ 2 + g.inner x (X x) (X x) + u x ^ 2) ∂μ) := by ring

end ManifoldTransfer

/-! ### Section 6: Quadratic Partition of Unity, L^(q/2) Minkowski, and Global Theorem -/

lemma normSq_sum_sq_partition {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {q : ℝ} (hq : 2 < q) {ι : Type*} (s : Finset ι) {η : ι → A → ℝ} {u : A → ℝ}
    (hpart : ∀ x, ∑ a ∈ s, (η a x) ^ 2 = 1)
    (hu_asm : AEStronglyMeasurable u μ)
    (hmem : ∀ a ∈ s, MemLp (fun x => η a x * u x) (𝒥              q) μ) :
    MemLp u (𝒥              q) μ ∧
    OMA.S_mo_68893.normSq μ q u ≤
      ∑ a ∈ s, OMA.S_mo_68893.normSq μ q (fun x => η a x * u x) := by
  set p : ℝ := q / 2
  have hq_pos : 0 < q := by linarith
  have hp_gt1 : 1 < p := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hp_ne0 : 𝒥              p ≠ 0 := by simp [hp_pos]
  have hp_neTop : 𝒥              p ≠ ⊤ := 𝔖                    
  have hq_ne0 : 𝒥              q ≠ 0 := by simp [hq_pos]
  have hq_neTop : 𝒥              q ≠ ⊤ := 𝔖                    
  have hp_ge1 : (1 : ENNReal) ≤ 𝒥              p := 𝕶.mpr                     hp_gt1.le
  have h2q : 1 / p = 2 / q := by dsimp only [p]; field_simp
  have hen_sq : ∀ t : ℝ, (‖t ^ 2‖ₑ : ENNReal) ^ p = 𝒥              (|t| ^ q) := by
    intro t
    have h1 : (‖t ^ 2‖ₑ : ENNReal) = 𝒥              (|t| ^ 2) := by
      rw [𝓭                       , abs_pow]
    rw [h1, 𝒻                             (sq_nonneg _) hp_pos.le]
    congr 1
    rw [← 𝓣                 |t| 2, ← 𝓦             (abs_nonneg t)]
    congr 1; dsimp only [p]; ring
  have heLp_eq_of_mem : ∀ {v : A → ℝ}, MemLp v (𝒥              q) μ →
      eLpNorm (fun x => (v x) ^ 2) (𝒥              p) μ =
        𝒥              (OMA.S_mo_68893.normSq μ q v) := by
    intro v hv
    have hint_v : Integrable (fun x => |v x| ^ q) μ := by
      simpa [𝒩               , 𝓒                     hq_pos.le] using
        hv.integrable_norm_rpow hq_ne0 hq_neTop
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_neTop, 𝓒                     hp_pos.le, h2q]
    have hlint : (∫⁻ x, (‖(v x) ^ 2‖ₑ : ENNReal) ^ p ∂μ) = 𝒥              (∫ x, |v x| ^ q ∂μ) := by
      have hcongr : (∫⁻ x, (‖(v x) ^ 2‖ₑ : ENNReal) ^ p ∂μ) =
          ∫⁻ x, 𝒥              (|v x| ^ q) ∂μ :=
        lintegral_congr fun x => hen_sq (v x)
      rw [hcongr]
      exact (𝒶                                                 hint_v
        (𝒞                           fun _ => 𝒾                (abs_nonneg _) _)).symm
    rw [hlint, 𝒻                            
      (𝒢                             fun _ => 𝒾                (abs_nonneg _) _) (by positivity)]
    rfl
  let g : ι → A → ℝ := fun a x => (η a x * u x) ^ 2
  have hu2_eq : (fun x => (u x) ^ 2) = ∑ a ∈ s, g a := by
    ext x
    rw [𝓱               ]
    calc (u x) ^ 2 = (∑ a ∈ s, (η a x) ^ 2) * (u x) ^ 2 := by rw [hpart x, one_mul]
      _ = ∑ a ∈ s, (η a x * u x) ^ 2 := by
          rw [𝓂             ]
          refine 𝒬                rfl fun a _ => by ring
  have hg_asm : ∀ a ∈ s, AEStronglyMeasurable (g a) μ := fun a ha =>
    (hmem a ha).aestronglyMeasurable.pow 2
  have hmink : eLpNorm (fun x => (u x) ^ 2) (𝒥              p) μ ≤
      𝒥              (∑ a ∈ s, OMA.S_mo_68893.normSq μ q (fun x => η a x * u x)) := by
    calc eLpNorm (fun x => (u x) ^ 2) (𝒥              p) μ
        = eLpNorm (∑ a ∈ s, g a) (𝒥              p) μ := by rw [hu2_eq]
      _ ≤ ∑ a ∈ s, eLpNorm (g a) (𝒥              p) μ := eLpNorm_sum_le hg_asm hp_ge1
      _ = ∑ a ∈ s, 𝒥              (OMA.S_mo_68893.normSq μ q (fun x => η a x * u x)) :=
          𝒬                rfl fun a ha => heLp_eq_of_mem (hmem a ha)
      _ = 𝒥              (∑ a ∈ s, OMA.S_mo_68893.normSq μ q (fun x => η a x * u x)) :=
          (𝔪                            fun a _ =>
            show 0 ≤ OMA.S_mo_68893.normSq μ q (fun x => η a x * u x) from
              𝒾                (𝒢                             fun _ =>
                𝒾                (abs_nonneg _) _) _).symm
  have hlt_top : eLpNorm (fun x => (u x) ^ 2) (𝒥              p) μ < ⊤ :=
    lt_of_le_of_lt hmink 𝔗                    
  have hmem_u : MemLp u (𝒥              q) μ := by
    refine ⟨hu_asm, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 hq_neTop, 𝓒                     hq_pos.le]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_neTop, 𝓒                     hp_pos.le, h2q] at hlt_top
    have hlint_eq : (∫⁻ x, (‖u x‖ₑ : ENNReal) ^ q ∂μ) = ∫⁻ x, (‖(u x) ^ 2‖ₑ : ENNReal) ^ p ∂μ := by
      refine lintegral_congr fun x => ?_
      rw [hen_sq (u x), 𝓭                       , 𝒻                             (abs_nonneg _) hq_pos.le]
    have hI_lt : (∫⁻ x, (‖u x‖ₑ : ENNReal) ^ q ∂μ) < ⊤ := by
      by_contra htop
      have hI_eq : (∫⁻ x, (‖u x‖ₑ : ENNReal) ^ q ∂μ) = ⊤ := eq_top_iff.mpr (not_lt.mp htop)
      rw [← hlint_eq, hI_eq, 𝕵                       (div_pos zero_lt_two hq_pos)] at hlt_top
      exact lt_irrefl ⊤ hlt_top
    exact 𝔨                             (div_nonneg zero_le_one hq_pos.le) hI_lt.ne
  refine ⟨hmem_u, ?_⟩
  rw [heLp_eq_of_mem hmem_u] at hmink
  exact (𝓢                            (𝒲                 fun a _ =>
    𝒾                (𝒢                             fun _ =>
      𝒾                (abs_nonneg _) _) _)).mp hmink

theorem main_proof_from_local (hEuc : ∀ n : ℕ, 6 < n → LocalEucProp n) :
    ∀ (n : ℕ), 6 < n →
    ∀ (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
      [MeasurableSpace M] [BorelSpace M] (g : OMA.S_mo_68893.MetricData n M) (μ : Measure M),
    OMA.S_mo_68893.IsVolume g μ →
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ (u d : M → ℝ) (X Y : OMA.S_mo_68893.FieldOn n M),
      OMA.S_mo_68893.HasH3Data g μ u d X Y →
      MemLp u (𝒥              (OMA.S_mo_68893.critical n)) μ ∧
      OMA.S_mo_68893.normSq μ (OMA.S_mo_68893.critical n) u ≤
        (OMA.S_mo_68893.euclideanBest n + ε) * (∫ x, g.inner x (Y x) (Y x) ∂μ) +
        B * (∫ x, (d x ^ 2 + g.inner x (X x) (X x) + u x ^ 2) ∂μ) := by
  intro n hn M _ _ _ _ _ _ _ _ g μ hvol ε hε
  by_cases hne : Nonempty M
  · -- Nonempty compact manifold: choose small t > 0 so leading multiplier ≤ euclideanBest n + ε
    set K : ℝ := OMA.S_mo_68893.euclideanBest n
    let coeff : ℝ → ℝ := fun t =>
      (1 + t) * (K + t) * ((1 + t) / (1 - (n : ℝ) * t) ^ 2) * ((1 + t) / (1 - (n : ℝ) * t))
    have hcoeff_cont : ContinuousAt coeff 0 := by
      have hden1 : (1 - (n : ℝ) * (0 : ℝ)) ^ 2 ≠ 0 := by norm_num
      have hden2 : (1 - (n : ℝ) * (0 : ℝ)) ≠ 0 := by norm_num
      have h1 : ContinuousAt (fun t : ℝ => 1 + t) 0 := continuousAt_const.add continuousAt_id
      have h2 : ContinuousAt (fun t : ℝ => K + t) 0 := continuousAt_const.add continuousAt_id
      have h3 : ContinuousAt (fun t : ℝ => 1 - (n : ℝ) * t) 0 :=
        continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
      exact ((h1.mul h2).mul (h1.div (h3.pow 2) hden1)).mul (h1.div h3 hden2)
    have hcoeff0 : coeff 0 = K := by dsimp only [coeff]; ring
    have hlt_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), coeff t < K + ε := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), |coeff t - coeff 0| < ε :=
        Metric.tendsto_nhds.mp hcoeff_cont.tendsto ε hε
      filter_upwards [h1] with t ht
      rw [hcoeff0] at ht
      linarith [(abs_lt.mp ht).2]
    obtain ⟨ρ, hρ_pos, hρ_prop⟩ := Metric.eventually_nhds_iff.mp hlt_nhds
    set t : ℝ := min (ρ / 2) (1 / (4 * (n : ℝ)))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_lt_ρ : |t - 0| < ρ := by
      rw [sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hcoeff_le : coeff t ≤ K + ε := (hρ_prop ht_lt_ρ).le
    have hnt_half : (n : ℝ) * t < 1 / 2 := by
      have h1 : t ≤ 1 / (4 * (n : ℝ)) := min_le_right _ _
      calc (n : ℝ) * t ≤ (n : ℝ) * (1 / (4 * (n : ℝ))) := mul_le_mul_of_nonneg_left h1 hn_pos.le
        _ = 1 / 4 := by field_simp [hn_pos.ne']
        _ < 1 / 2 := by norm_num
    have ht_half : t < 1 / 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    -- Build local chart neighborhoods and smooth bumps around every point a : M
    choose U ψ hU_open ha_U hψ_cmd hψ_nn hψ_a hψ_supp hloc using fun a : M =>
      local_manifold_sharp_Lq_estimate hn (hEuc n hn) hvol a ht_pos ht_half hnt_half ht_pos ht_pos
    -- Compactness finite subcover by {x | 0 < ψ a x}
    have hopen_pos : ∀ a : M, IsOpen {x : M | 0 < ψ a x} := fun a =>
      isOpen_lt continuous_const (hψ_cmd a).continuous
    have hcov : (𝕚        : Set M) ⊆ ⋃ a : M, {x : M | 0 < ψ a x} := by
      intro x _
      exact 𝕛.mpr              ⟨x, by simp [hψ_a x]⟩
    obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun a : M => {x : M | 0 < ψ a x})
      hopen_pos hcov
    -- Quadratic smooth partition of unity η a x = ψ a x / √(∑ b ∈ s, (ψ b x)^2)
    let S : M → ℝ := fun x => ∑ b ∈ s, (ψ b x) ^ 2
    have hS_pos : ∀ x : M, 0 < S x := by
      intro x
      have hx_mem : x ∈ ⋃ b ∈ s, {y : M | 0 < ψ b y} := hs_cov (𝕁            x)
      simp only [𝕛             , 𝔮               ] at hx_mem
      obtain ⟨b₀, hb₀, hpos⟩ := hx_mem
      have hle : (ψ b₀ x) ^ 2 ≤ S x :=
        𝓌                    (f := fun b => (ψ b x) ^ 2) (fun _ _ => sq_nonneg _) hb₀
      linarith [sq_pos_of_pos hpos]
    have hS_cmd : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ S :=
      ContMDiff.sum fun b _ => (hψ_cmd b).pow 2
    have hsqrtS_cmd : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (fun x => 𝒜         (S x)) := by
      intro x
      have hsq : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ 𝒜         (S x) :=
        (contMDiffAt_iff_contDiffAt).mpr (contDiffAt_id.sqrt (hS_pos x).ne')
      exact hsq.comp x (hS_cmd x)
    let η : M → M → ℝ := fun a x => ψ a x * (𝒜         (S x))⁻¹
    have hη_cmd : ∀ a : M, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (η a) := by
      intro a x
      have hinv : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Inv.inv (𝒜         (S x)) :=
        (contMDiffAt_iff_contDiffAt).mpr (contDiffAt_id.inv (𝔎.mpr             (hS_pos x)).ne')
      exact (hψ_cmd a x).mul (hinv.comp x (hsqrtS_cmd x))
    have hη_supp : ∀ a : M, ∀ x : M, η a x ≠ 0 → x ∈ U a := by
      intro a x hx
      refine hψ_supp a x fun h0 => hx ?_
      simp [η, h0]
    have hpart : ∀ x : M, ∑ a ∈ s, (η a x) ^ 2 = 1 := by
      intro x
      have hS_ne : S x ≠ 0 := (hS_pos x).ne'
      calc ∑ a ∈ s, (η a x) ^ 2
          = ∑ a ∈ s, (ψ a x) ^ 2 * (S x)⁻¹ := by
              refine 𝒬                rfl fun a _ => ?_
              dsimp only [η]
              rw [mul_pow, inv_pow, 𝓐            (hS_pos x).le]
        _ = (∑ a ∈ s, (ψ a x) ^ 2) * (S x)⁻¹ := (𝓂              s _ _).symm
        _ = S x * (S x)⁻¹ := rfl
        _ = 1 := mul_inv_cancel₀ hS_ne
    -- Collect local B_a constants
    choose B_a hB_nn hB_est using fun a : M => hloc a (η a) (hη_cmd a) (hη_supp a)
    refine ⟨∑ a ∈ s, B_a a, ?_⟩
    intro u d X Y hH3
    have hq_gt2 : 2 < OMA.S_mo_68893.critical n := by
      have hn6 : (6 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      dsimp only [OMA.S_mo_68893.critical]
      rw [lt_div_iff₀ (by linarith)]; linarith
    obtain ⟨hmem_u, hmink_u⟩ := normSq_sum_sq_partition hq_gt2 s hpart
      hH3.1.1.aestronglyMeasurable (fun a _ => (hB_est a u d X Y hH3).1)
    refine ⟨hmem_u, ?_⟩
    have hY_nn : ∀ x, 0 ≤ g.inner x (Y x) (Y x) := fun x => by
      classical exact if h0 : Y x = 0 then by simp [h0] else (g.pos x (Y x) h0).le
    have hηY_int : ∀ a ∈ s, Integrable (fun x => (η a x) ^ 2 * g.inner x (Y x) (Y x)) μ := by
      intro a ha
      refine hH3.2.1.2.1.bdd_mul (c := (1 : ℝ)) ((hη_cmd a).continuous.pow 2).aestronglyMeasurable
        (𝒞                           fun x => ?_)
      rw [𝒩               , abs_of_nonneg (sq_nonneg _)]
      calc (η a x) ^ 2 ≤ ∑ b ∈ s, (η b x) ^ 2 :=
            𝓌                    (f := fun b => (η b x) ^ 2) (fun _ _ => sq_nonneg _) ha
        _ = 1 := hpart x
    have hsum_Y : (∑ a ∈ s, ∫ x, (η a x) ^ 2 * g.inner x (Y x) (Y x) ∂μ) =
        ∫ x, g.inner x (Y x) (Y x) ∂μ := by
      rw [← 𝓔                                s hηY_int]
      refine 𝒪                               (𝒞                           fun x => ?_)
      dsimp only
      rw [← 𝓂             , hpart x, one_mul]
    have hsum_est : (∑ a ∈ s, OMA.S_mo_68893.normSq μ (OMA.S_mo_68893.critical n) (fun x => η a x * u x)) ≤
        coeff t * (∫ x, g.inner x (Y x) (Y x) ∂μ) +
        (∑ a ∈ s, B_a a) * (∫ x, (d x ^ 2 + g.inner x (X x) (X x) + u x ^ 2) ∂μ) := by
      calc ∑ a ∈ s, OMA.S_mo_68893.normSq μ (OMA.S_mo_68893.critical n) (fun x => η a x * u x)
          ≤ ∑ a ∈ s, (coeff t * (∫ x, (η a x) ^ 2 * g.inner x (Y x) (Y x) ∂μ) +
              B_a a * (∫ x, (d x ^ 2 + g.inner x (X x) (X x) + u x ^ 2) ∂μ)) :=
            𝒴                 fun a _ => (hB_est a u d X Y hH3).2
        _ = coeff t * (∑ a ∈ s, ∫ x, (η a x) ^ 2 * g.inner x (Y x) (Y x) ∂μ) +
            (∑ a ∈ s, B_a a) * (∫ x, (d x ^ 2 + g.inner x (X x) (X x) + u x ^ 2) ∂μ) := by
            rw [𝓗                     , ← 𝓆             , ← 𝓂             ]
        _ = _ := by rw [hsum_Y]
    calc OMA.S_mo_68893.normSq μ (OMA.S_mo_68893.critical n) u
        ≤ ∑ a ∈ s, OMA.S_mo_68893.normSq μ (OMA.S_mo_68893.critical n) (fun x => η a x * u x) := hmink_u
      _ ≤ coeff t * (∫ x, g.inner x (Y x) (Y x) ∂μ) +
          (∑ a ∈ s, B_a a) * (∫ x, (d x ^ 2 + g.inner x (X x) (X x) + u x ^ 2) ∂μ) := hsum_est
      _ ≤ (K + ε) * (∫ x, g.inner x (Y x) (Y x) ∂μ) +
          (∑ a ∈ s, B_a a) * (∫ x, (d x ^ 2 + g.inner x (X x) (X x) + u x ^ 2) ∂μ) :=
          add_le_add (mul_le_mul_of_nonneg_right hcoeff_le
            (𝒢                             hY_nn)) le_rfl
  · -- Empty manifold case
    haveI : IsEmpty M := not_nonempty_iff.mp hne
    have hμ0 : μ = 0 := Measure.eq_zero_of_isEmpty μ
    refine ⟨0, fun u d X Y _ => ?_⟩
    have hq_pos : 0 < OMA.S_mo_68893.critical n := by
      have hn6 : (6 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      dsimp only [OMA.S_mo_68893.critical]; positivity
    rw [hμ0]
    refine ⟨⟨aestronglyMeasurable_zero_measure u, by simp⟩, ?_⟩
    simp [OMA.S_mo_68893.normSq, 𝓙              (div_pos zero_lt_two hq_pos).ne']


end OMA.Mo68893Proof

theorem OMA.solution : type_of% @OMA.S_mo_68893.main := by
  exact OMA.Mo68893Proof.main_proof_from_local fun n hn =>
    fun hη_nn hη hσ hδ ha_cd ha_cs hb_cd hb_cs hb_bd hab hw_cd hw_cs hχ_cd hχ_cs hχ₁_cd hχ₁_cs hχ₁_sub hχ_one =>
      OMA.Mo68893Proof.local_sharp_Lq_estimate hn hη_nn hη hσ hδ ha_cd ha_cs hb_cd hb_cs hb_bd hab
        hw_cd hw_cs hχ_cd hχ_cs hχ₁_cd hχ₁_cs hχ₁_sub hχ_one
