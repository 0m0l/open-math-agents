import OMAStatements.S_mo_286784
open Complex renaming continuous_ofReal → 𝓈,exp → 𝓖,norm_exp_ofReal_mul_I → 𝓙,ofReal_re → 𝓧,star_def → 𝓭,normSq_eq_norm_sq → 𝓯,add_re → 𝓷,ofReal_im → 𝓹,mul_conj → 𝓺,abs_re_le_norm → 𝓽,exp_add → 𝓾,ext → 𝔃,mul_re → 𝔅,normSq_apply → 𝔇,norm_real → 𝔊,exp_int_mul_two_pi_mul_I → 𝔍,norm_mul_exp_arg_mul_I → 𝔏,arg → 𝔐,sq_norm → 𝔖,mul_im → 𝔙,I_re → 𝔟,I_im → 𝔡,continuous_exp → 𝔤,im → 𝔩,ofReal_sin → 𝔭,ofReal_one → 𝔮,ofReal_cos → 𝔯,ofReal_add → 𝔰,exp_mul_I → 𝔳,conj_re → 𝔷,add_im → 𝕀,re → 𝕒,ofReal_sub → 𝕞,norm_mul_sin_arg → 𝕟,norm_mul_cos_arg → 𝕠,norm_def → 𝕡,norm_conj → 𝕢,normSq_mk → 𝕣,mem_slitPlane_iff → 𝕤,exp_sub → 𝕥,exp_eq_one_iff → 𝕦,continuousAt_arg → 𝕧,conj_ofReal → 𝕨,conj_im → 𝕩
open ENNReal renaming ofReal → 𝒞,ofReal_mul → 𝒱,ofReal_le_ofReal → 𝒴,ofReal_lt_top → 𝒹,toReal_ofReal → 𝓇,measurable_ofReal → 𝓋,ofReal_ne_top → 𝓐,ofReal_add → 𝓜,toReal_le_toReal → 𝓰,ofReal_sum_of_nonneg → 𝓵,ofReal_one → 𝔈,ofReal_tsum_of_nonneg → 𝔔,ofReal_le_ofReal_iff → 𝔗,continuous_ofReal → 𝔚,tendsto_toReal → 𝔣,tsum_le_tsum → 𝔦,zero_ne_top → 𝔧,toReal_zero → 𝔨,mul_lt_top → 𝔬,toReal_nonneg → 𝕘,tendsto_atTop_zero_of_tsum_ne_top → 𝕙,ofReal_zero → 𝕚,ofReal_eq_coe_nnreal → 𝕛,ofReal_coe_nnreal → 𝕜,le_of_forall_pos_le_add → 𝕝
open Finset renaming sum_nonneg → 𝒰,measurable_sum → 𝓀,sum_congr → 𝓂,univ → 𝓉,mul_sum → 𝓍,single_le_sum → 𝓎,mem_univ → 𝓒,sum_le_sum → 𝓡,sum_sub_distrib → 𝓢,sum_add_distrib → 𝓫,sum_comm → 𝔀,aemeasurable_sum → 𝔢,sum_apply → 𝔶,univ_nonempty → 𝕱,sum_mul_sq_le_sq_mul_sq → 𝕲,sum_mul → 𝕳,sum_ite_eq → 𝕴,sum_const_zero → 𝕵,sum_const → 𝕶,mem_union → 𝕷,mem_insert → 𝕸,mem_image → 𝕹,mem_biUnion → 𝕺,lt_min'_iff → 𝕻,lt_inf'_iff → 𝕼,insert_nonempty → 𝕽,inf'_le → 𝕾,card_fin → 𝕿,abs_sum_le_sum_abs → 𝖀
open Function renaming update → 𝒦,update_eq_self → 𝓑,comp_def → 𝓓,update_apply → 𝓚,update_of_ne → 𝓿,update_self → 𝕕,support → 𝕖,notMem_support → 𝕗
open Matrix renaming cons_val_zero → 𝒲,cons_val_one → 𝒳,mul_apply → 𝓆,cons_val → 𝓌,transpose_apply → 𝓏,one_apply → 𝓠,mulVec → 𝓣,mul_assoc → 𝓮,of_apply → 𝓶,mul_one → 𝓸,sub_mulVec → 𝔎,mulVec_single_one → 𝔜,of → 𝔞,mulVec_smul → 𝔲,col_apply → 𝔵,transpose_transpose → 𝕪,transpose_mul → 𝕫,one_mulVec → 𝕬,one_mul → 𝕭,det_fin_two → 𝕮,det_fin_three → 𝕯
open Nat renaming le_succ_of_le → 𝓴,cast_nonneg → 𝔛,succ_pos → 𝕓
open Real renaming sin → 𝒜,cos → 𝒢,sqrt → 𝒥,norm_of_nonneg → 𝒩,norm_eq_abs → 𝒪,continuous_sin → 𝒬,abs_cos_le_one → 𝒯,abs_sin_le_one → 𝒵,cos_sq_add_sin_sq → 𝒷,continuous_sqrt → 𝒸,dist_eq → 𝒻,sin_pos_of_pos_of_lt_pi → 𝒽,sqrt_pos → 𝒾,sq_sqrt → 𝒿,continuous_cos → 𝓃,tan → 𝓅,sin_sq_le_one → 𝓊,sqrt_nonneg → 𝓗,sin_sq_add_cos_sq → 𝓘,sqrt_le_sqrt → 𝓛,sqrt_sq → 𝓥,hasDerivAt_sin → 𝓦,contDiffAt_sqrt → 𝓨,hasDerivAt_cos → 𝓩,tan_eq_sin_div_cos → 𝓪,arccos → 𝓬,volume_Ioo → 𝓱,pi_pos → 𝓲,sqrt_one → 𝓻,sin_add → 𝔁,cos_add → 𝔂,volume_Icc → 𝔄,sqrt_sq_eq_abs → 𝔉,cos_two_mul' → 𝔑,contDiff_sin → 𝔒,contDiff_cos → 𝔓,sin_two_mul → 𝔘,cos_pos_of_mem_Ioo → 𝔥,strictMonoOn_tan → 𝔪,continuousAt_tan → 𝔫,tan_pi_div_four → 𝔱,mul_self_sqrt → 𝔴,rpow_natCast → 𝔾,sqrt_le_one → 𝕁,volume_Ioc → 𝕂,sin_two_pi → 𝕃,cos_two_pi → 𝕄,sqrt_mul → 𝕌,sin_zero → 𝕍,rpow_two → 𝕎,rpow_mul → 𝕏,cos_zero → 𝕐,tan_nonneg_of_nonneg_of_le_pi_div_two → 𝖃,sqrt_lt_sqrt → 𝖄,sqrt_div → 𝖅,sin_pi_div_four → 𝖆,sin_neg → 𝖇,sin_le_one → 𝖈,sin_arccos → 𝖉,sin_add_two_pi → 𝖊,sin_add_nat_mul_two_pi → 𝖋,pi_gt_three → 𝖌,nnnorm_of_nonneg → 𝖍,hasDerivAt_sqrt → 𝖎,deriv_sin → 𝖏,deriv_cos' → 𝖐,cos_pi_div_two → 𝖑,cos_pi_div_four → 𝖒,cos_nonneg_of_mem_Icc → 𝖓,cos_neg → 𝖔,cos_arccos → 𝖕,cos_add_two_pi → 𝖖,cos_add_nat_mul_two_pi → 𝖗,continuous_arccos → 𝖘,arccos_pos → 𝖙,arccos_lt_pi → 𝖚,arccos_cos → 𝖛
open Set renaming indicator_of_mem → 𝒶,indicator_of_notMem → 𝓔,univ → 𝓳,mem_pi → 𝔹,inter_comm → 𝕊


/-!
# Disproof of MO-286784

We construct an explicit `1`-homogeneous `W^{2,2}` isometric immersion
`F : D^3 → ℝ^5` (with respect to the constant Euclidean metric `g ≡ I_5`)
over an `S^1`-equivariant smooth isometric immersion `Ψ : S^2(1) → S^4(1) ⊂ ℝ^5`
whose normal bundle has Euler number `4`, and prove that its weak Jacobian
admits no a.e. positive isometric `W^{1,2}` normal completion `Q : D^3 → M_5(ℝ)`.
-/

namespace Mo286784Disproof

open MeasureTheory Filter Topology Set OMA.S_mo_286784
open scoped BigOperators ContDiff Matrix

private lemma inf_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

/-! ### Section 1: Explicit isometric cone `D³ → ℝ⁵` and `C²` homogeneity bounds -/

noncomputable section

def uP (t : ℝ) : ℝ := 1 - t ^ 3 / 4
def vP (t : ℝ) : ℝ := 1 - t + 3 * t ^ 4 / 16
def qP (t : ℝ) : ℝ := (3 / 64 : ℝ) * (16 - 12 * t ^ 2 - 16 * t ^ 3 + 15 * t ^ 4)
def gP (t : ℝ) : ℝ := 𝒥         (qP t / vP t)
def tfP (t : ℝ) : ℝ :=
  (1 - t ^ 3) ^ 2 / uP t + t ^ 3 + t * (1 - 3 * t ^ 3 / 4) ^ 2 / vP t

lemma uP_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 3 / 4 ≤ uP t ∧ uP t ≤ 1 := by
  have ht3 : 0 ≤ t ^ 3 ∧ t ^ 3 ≤ 1 := ⟨by positivity, pow_le_one₀ h0 h1⟩
  unfold uP; constructor <;> linarith

lemma vP_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 3 / 16 ≤ vP t ∧ vP t ≤ 1 := by
  unfold vP
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have h1' : 16 * (1 - t + 3 * t ^ 4 / 16 - 3 / 16) =
      (1 - t) * (13 - 3 * t - 3 * t ^ 2 - 3 * t ^ 3) := by ring
  have h1p : 0 ≤ (1 - t) * (13 - 3 * t - 3 * t ^ 2 - 3 * t ^ 3) :=
    mul_nonneg (by linarith) (by linarith)
  have h2' : 3 * t ^ 4 ≤ 16 * t := by nlinarith [mul_le_mul_of_nonneg_left ht3 h0]
  constructor <;> linarith

lemma qP_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 9 / 64 ≤ qP t ∧ qP t ≤ 1 := by
  unfold qP
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have h1' : 16 - 12 * t ^ 2 - 16 * t ^ 3 + 15 * t ^ 4 - 3 =
      (1 - t) * (13 * (1 + t) + t ^ 2 - 15 * t ^ 3) := by ring
  have h2' : 0 ≤ (1 - t) * (13 * (1 + t) + t ^ 2 - 15 * t ^ 3) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h3' : 15 * t ^ 4 ≤ 16 * t ^ 3 := by nlinarith [mul_nonneg ht3 (sub_nonneg.mpr h1)]
  have h4' : 0 ≤ t ^ 2 := sq_nonneg t
  constructor <;> linarith

lemma uP_pos_near {t : ℝ} (_ : -1 / 2 < t) (h1 : t < 5 / 4) : 0 < uP t := by
  unfold uP
  by_cases h0 : 0 ≤ t
  · have : t ^ 3 < (5 / 4 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 h0 (by omega)
    linarith
  · have : t ^ 3 ≤ 0 := Odd.pow_nonpos ⟨1, by ring⟩ (by linarith)
    linarith

lemma vP_pos_near {t : ℝ} (_ : -1 / 2 < t) (_ : t < 5 / 4) : 0 < vP t := by
  by_cases ht : t ≤ 1
  · by_cases hnn : 0 ≤ t
    · linarith [(vP_bounds hnn ht).1]
    · unfold vP; have : 0 ≤ t ^ 4 := by positivity
      linarith
  · unfold vP
    have hgt : 1 < t := not_le.mp ht
    have h4 : 1 + 4 * (t - 1) ≤ t ^ 4 := by
      have : t ^ 4 - (1 + 4 * (t - 1)) =
          (t - 1) ^ 2 * (6 + 4 * (t - 1) + (t - 1) ^ 2) := by ring
      nlinarith [sq_nonneg (t - 1)]
    linarith

lemma qP_pos_near {t : ℝ} (h0 : -1 / 2 < t) (_ : t < 5 / 4) : 0 < qP t := by
  by_cases ht : t ≤ 1
  · by_cases hnn : 0 ≤ t
    · linarith [(qP_bounds hnn ht).1]
    · unfold qP; apply mul_pos (by norm_num)
      have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
      have ht3 : t ^ 3 ≤ 0 := Odd.pow_nonpos ⟨1, by ring⟩ (by linarith)
      have ht4 : 0 ≤ t ^ 4 := by positivity
      linarith
  · unfold qP; apply mul_pos (by norm_num)
    have hd0 : 0 < t - 1 := by linarith
    have hsub : 16 - 12 * t ^ 2 - 16 * t ^ 3 + 15 * t ^ 4 =
        3 * (1 - 2 * (t - 1)) ^ 2 + 18 * (t - 1) ^ 2 +
        44 * (t - 1) ^ 3 + 15 * (t - 1) ^ 4 := by ring
    have h3 : 0 ≤ (t - 1) ^ 3 := pow_nonneg hd0.le 3
    have h4 : 0 ≤ (t - 1) ^ 4 := pow_nonneg hd0.le 4
    nlinarith [sq_nonneg (1 - 2 * (t - 1)), sq_nonneg (t - 1)]

lemma contDiff_uP : ContDiff ℝ ∞ uP :=
  contDiff_const.sub ((contDiff_id.pow 3).div_const 4)

lemma contDiff_vP : ContDiff ℝ ∞ vP :=
  (contDiff_const.sub contDiff_id).add ((contDiff_const.mul (contDiff_id.pow 4)).div_const 16)

lemma contDiff_qP : ContDiff ℝ ∞ qP :=
  contDiff_const.mul (((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).sub
    (contDiff_const.mul (contDiff_id.pow 3))).add (contDiff_const.mul (contDiff_id.pow 4)))

lemma contDiffOn_gP : ContDiffOn ℝ ∞ gP (Ioo (-1 / 2) (5 / 4)) := by
  intro t ht
  have hq : ContDiffAt ℝ ∞ qP t := contDiff_qP.contDiffAt
  have hv : ContDiffAt ℝ ∞ vP t := contDiff_vP.contDiffAt
  have hv0 : vP t ≠ 0 := (vP_pos_near ht.1 ht.2).ne'
  have hqv : 0 < qP t / vP t := div_pos (qP_pos_near ht.1 ht.2) (vP_pos_near ht.1 ht.2)
  exact ((𝓨                    hqv.ne').comp t (hq.div hv hv0)).contDiffWithinAt

lemma gP_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < gP t :=
  𝒾.mpr             (div_pos (by linarith [(qP_bounds h0 h1).1]) (by linarith [(vP_bounds h0 h1).1]))

lemma tfP_identity {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    1 - (1 - t) * tfP t = t ^ 3 * qP t / (uP t * vP t) := by
  have hu : uP t ≠ 0 := by linarith [(uP_bounds h0 h1).1]
  have hv : vP t ≠ 0 := by linarith [(vP_bounds h0 h1).1]
  rw [eq_div_iff (mul_ne_zero hu hv)]
  unfold tfP
  have hmul : (1 - (1 - t) * ((1 - t ^ 3) ^ 2 / uP t + t ^ 3 +
      t * (1 - 3 * t ^ 3 / 4) ^ 2 / vP t)) * (uP t * vP t) =
      uP t * vP t - (1 - t) * ((1 - t ^ 3) ^ 2 * vP t + t ^ 3 * uP t * vP t +
        t * (1 - 3 * t ^ 3 / 4) ^ 2 * uP t) := by field_simp [hu, hv]
  rw [hmul]; unfold uP vP qP; ring

lemma tfP_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 / 2 ≤ tfP t := by
  unfold tfP
  have hu := uP_bounds h0 h1
  have hv := vP_bounds h0 h1
  have ht3 : 0 ≤ t ^ 3 ∧ t ^ 3 ≤ 1 := ⟨by positivity, pow_le_one₀ h0 h1⟩
  have hterm3 : 0 ≤ t * (1 - 3 * t ^ 3 / 4) ^ 2 / vP t :=
    div_nonneg (mul_nonneg h0 (sq_nonneg _)) (by linarith)
  by_cases h : t ^ 3 ≤ 1 / 4
  · have hnum : (9 / 16 : ℝ) ≤ (1 - t ^ 3) ^ 2 := by nlinarith
    have : (9 / 16 : ℝ) ≤ (1 - t ^ 3) ^ 2 / uP t := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  · have hterm1 : 0 ≤ (1 - t ^ 3) ^ 2 / uP t := div_nonneg (sq_nonneg _) (by linarith)
    by_cases h2 : 1 / 2 ≤ t ^ 3
    · linarith
    · have hnum : (1 / 4 : ℝ) ≤ (1 - t ^ 3) ^ 2 := by nlinarith
      have : (1 / 4 : ℝ) ≤ (1 - t ^ 3) ^ 2 / uP t := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith

noncomputable def alpD (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - z ^ 2) ^ 2 * gP (1 - z ^ 2) / uP (1 - z ^ 2)

noncomputable def betD (z : ℝ) : ℝ :=
  -(4 : ℝ) * gP (1 - z ^ 2) / (1 - z ^ 2)

noncomputable def alphaF (z : ℝ) : ℝ := ∫ s in (0 : ℝ)..z, alpD s
noncomputable def betaF (z : ℝ) : ℝ := ∫ s in (0 : ℝ)..z, betD s

lemma contDiff_alpD_at {z : ℝ} (hz : z ^ 2 < 5 / 4) : ContDiffAt ℝ ∞ alpD z := by
  have ht : 1 - z ^ 2 ∈ Ioo (-1 / 2 : ℝ) (5 / 4) := ⟨by nlinarith [sq_nonneg z], by nlinarith [sq_nonneg z]⟩
  have hp : ContDiffAt ℝ ∞ (fun s : ℝ => 1 - s ^ 2) z := (contDiff_const.sub (contDiff_id.pow 2)).contDiffAt
  have hg : ContDiffAt ℝ ∞ (fun s => gP (1 - s ^ 2)) z :=
    (contDiffOn_gP.contDiffAt (isOpen_Ioo.mem_nhds ht)).comp (g := gP) z hp
  have hu : ContDiffAt ℝ ∞ (fun s => uP (1 - s ^ 2)) z := ((contDiff_uP.comp (contDiff_const.sub (contDiff_id.pow 2))).contDiffAt)
  have hu0 : uP (1 - z ^ 2) ≠ 0 := (uP_pos_near ht.1 ht.2).ne'
  have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => (1 / 2 : ℝ) * (1 - s ^ 2) ^ 2) z := (contDiffAt_const.mul (hp.pow 2))
  exact (h1.mul hg).div hu hu0

lemma continuousOn_alpD : ContinuousOn alpD (Icc (-1) 1) := fun z hz =>
  (contDiff_alpD_at (by nlinarith [hz.1, hz.2])).continuousAt.continuousWithinAt

lemma hasDerivAt_alphaF {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt alphaF (alpD z) z := by
  have hsub : uIcc (0 : ℝ) z ⊆ Icc (-1) 1 :=
    uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨hz.1.le, hz.2.le⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuousOn_alpD.mono hsub).intervalIntegrable)
    ⟨Ioo (-1) 1, isOpen_Ioo.mem_nhds hz, (continuousOn_alpD.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    (contDiff_alpD_at (by nlinarith [hz.1, hz.2])).continuousAt

lemma continuousOn_alphaF : ContinuousOn alphaF (Icc (-1) 1) := by
  have hcont : ContinuousOn alpD (Ioo (-11 / 10) (11 / 10)) := fun z hz =>
    (contDiff_alpD_at (by nlinarith [hz.1, hz.2])).continuousAt.continuousWithinAt
  intro z hz
  have hz' : z ∈ Ioo (-11 / 10 : ℝ) (11 / 10) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hd : HasDerivAt alphaF (alpD z) z := by
    have hsub : uIcc (0 : ℝ) z ⊆ Icc (-105 / 100) (105 / 100) :=
      uIcc_subset_Icc ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hc2 : ContinuousOn alpD (Icc (-105 / 100) (105 / 100)) :=
      hcont.mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact intervalIntegral.integral_hasDerivAt_right (hc2.mono hsub).intervalIntegrable
      ⟨Ioo (-11 / 10) (11 / 10), isOpen_Ioo.mem_nhds hz', hcont.aestronglyMeasurable measurableSet_Ioo⟩
      (hcont.continuousAt (isOpen_Ioo.mem_nhds hz'))
  exact hd.continuousAt.continuousWithinAt

lemma contDiffAt_betD {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) : ContDiffAt ℝ ∞ betD z := by
  have ht : 1 - z ^ 2 ∈ Ioo (-1 / 2 : ℝ) (5 / 4) :=
    ⟨by nlinarith [hz.1, hz.2], by nlinarith [sq_nonneg z]⟩
  have hp : ContDiffAt ℝ ∞ (fun s : ℝ => 1 - s ^ 2) z := (contDiff_const.sub (contDiff_id.pow 2)).contDiffAt
  have hg : ContDiffAt ℝ ∞ (fun s => gP (1 - s ^ 2)) z :=
    (contDiffOn_gP.contDiffAt (isOpen_Ioo.mem_nhds ht)).comp (g := gP) z hp
  have h1 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
  exact ((contDiffAt_const (c := (-4 : ℝ))).mul hg).div hp h1

lemma hasDerivAt_betaF {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt betaF (betD z) z := by
  have hc : ContinuousOn betD (Ioo (-1) 1) := fun s hs =>
    (contDiffAt_betD hs).continuousAt.continuousWithinAt
  have hsub : uIcc (0 : ℝ) z ⊆ Ioo (-1) 1 := fun s hs => by
    rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono hsub).intervalIntegrable)
    ⟨Ioo (-1) 1, isOpen_Ioo.mem_nhds hz, hc.aestronglyMeasurable measurableSet_Ioo⟩
    (contDiffAt_betD hz).continuousAt

lemma exists_bound_gP_deriv :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, |gP t| ≤ M ∧ |deriv gP t| ≤ M := by
  have hc0 : ContinuousOn gP (Icc 0 1) :=
    contDiffOn_gP.continuousOn.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : ContDiffOn ℝ ∞ (deriv gP) (Ioo (-1 / 2) (5 / 4)) :=
    contDiffOn_gP.deriv_of_isOpen isOpen_Ioo (by simp)
  have hc1 : ContinuousOn (deriv gP) (Icc 0 1) :=
    hd.continuousOn.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hc0
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  refine ⟨max 0 (max M0 M1), le_max_left _ _, fun t ht => ⟨?_, ?_⟩⟩
  · simpa using (hM0 t ht).trans ((le_max_left M0 M1).trans (le_max_right 0 _))
  · simpa using (hM1 t ht).trans ((le_max_right M0 M1).trans (le_max_right 0 _))

def radSq (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
noncomputable def rad (x : Fin 3 → ℝ) : ℝ := 𝒥         (radSq x)
def rhoSq (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2
noncomputable def tC (x : Fin 3 → ℝ) : ℝ := rhoSq x / radSq x
noncomputable def zC (x : Fin 3 → ℝ) : ℝ := x 2 / rad x
def offAxis : Set (Fin 3 → ℝ) := {x | rhoSq x ≠ 0}

lemma radSq_eq_sum (x : Fin 3 → ℝ) : radSq x = ∑ i : Fin 3, (x i) ^ 2 := by
  simp [radSq, Fin.sum_univ_three]

lemma contDiff_radSq : ContDiff ℝ ∞ radSq :=
  (((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2)).add ((contDiff_apply ℝ ℝ 2).pow 2)

lemma contDiff_rhoSq : ContDiff ℝ ∞ rhoSq :=
  ((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2)

lemma isOpen_offAxis : IsOpen offAxis :=
  isOpen_ne.preimage contDiff_rhoSq.continuous

lemma radSq_pos_of_offAxis {x : Fin 3 → ℝ} (hx : x ∈ offAxis) : 0 < radSq x := by
  have h : 0 < rhoSq x := lt_of_le_of_ne (by unfold rhoSq; positivity) (Ne.symm hx)
  unfold radSq rhoSq at *; linarith [sq_nonneg (x 2)]

lemma rad_pos_of_offAxis {x : Fin 3 → ℝ} (hx : x ∈ offAxis) : 0 < rad x :=
  𝒾.mpr             (radSq_pos_of_offAxis hx)

lemma rad_sq (x : Fin 3 → ℝ) : rad x ^ 2 = radSq x :=
  𝒿            (by unfold radSq; positivity)

lemma coord_abs_le_rad (x : Fin 3 → ℝ) (i : Fin 3) : |x i| ≤ rad x := by
  rw [← 𝔉                  ]
  apply 𝓛                
  fin_cases i <;> (dsimp; unfold radSq; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])

lemma tC_mem_Ioc {x : Fin 3 → ℝ} (hx : x ∈ offAxis) : tC x ∈ Ioc (0 : ℝ) 1 := by
  have hr := radSq_pos_of_offAxis hx
  have hrho : 0 < rhoSq x := lt_of_le_of_ne (by unfold rhoSq; positivity) (Ne.symm hx)
  refine ⟨div_pos hrho hr, (div_le_one hr).mpr ?_⟩
  unfold rhoSq radSq; linarith [sq_nonneg (x 2)]

lemma tC_eq_one_sub_zC_sq {x : Fin 3 → ℝ} (hx : x ∈ offAxis) : tC x = 1 - zC x ^ 2 := by
  have hr : radSq x ≠ 0 := (radSq_pos_of_offAxis hx).ne'
  unfold tC zC rhoSq
  rw [div_pow, rad_sq]
  unfold radSq at hr ⊢
  field_simp [hr]; ring

lemma zC_mem_Ioo {x : Fin 3 → ℝ} (hx : x ∈ offAxis) : zC x ∈ Ioo (-1 : ℝ) 1 := by
  have ht := (tC_mem_Ioc hx).1
  rw [tC_eq_one_sub_zC_sq hx] at ht
  exact ⟨by nlinarith, by nlinarith⟩

noncomputable def pderiv (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

lemma hasDerivAt_update_of_diffAt {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    HasDerivAt (fun s => f (𝒦               x i s)) (pderiv i f x) (x i) := by
  have hupd : HasDerivAt (𝒦               x i) (Pi.single i (1 : ℝ)) (x i) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hij : j = i
    · subst hij; simpa using hasDerivAt_id' (x j)
    · simpa [𝓿                     hij, Pi.single_eq_of_ne hij] using hasDerivAt_const (x i) (x j)
  have hfd : HasFDerivAt f (fderiv ℝ f x) (𝒦               x i (x i)) := by
    simpa [𝕕                   ] using hf.hasFDerivAt
  simpa [pderiv, 𝓓                ] using hfd.comp_hasDerivAt (x i) hupd

/-- Smooth 0-homogeneous-type `C²` bound on `offAxis`. -/
def Homog0 (f : (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ x ∈ offAxis, ContDiffAt ℝ 2 f x) ∧
  ∃ C ≥ (0 : ℝ), ∀ x ∈ offAxis,
    |f x| ≤ C ∧
    (∀ i, |pderiv i f x| ≤ C / rad x) ∧
    (∀ i j, |pderiv j (pderiv i f) x| ≤ C / radSq x)

lemma pderiv_add_at {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  change (fderiv ℝ (f + g) x) (Pi.single i 1) = _
  simp [pderiv, fderiv_add hf hg]

lemma pderiv_mul_at {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  rw [pderiv, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, pderiv]
  ring

lemma contDiffAt_pderiv {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) : ContDiffAt ℝ 1 (pderiv i f) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.contDiffAt.comp x h1

lemma homog0_const (c : ℝ) : Homog0 (fun _ => c) := by
  refine ⟨fun _ _ => contDiffAt_const, |c|, abs_nonneg c, fun x hx => ⟨le_rfl, fun i => ?_, fun i j => ?_⟩⟩
  · have : pderiv i (fun _ : Fin 3 → ℝ => c) x = 0 := by simp [pderiv]
    rw [this, abs_zero]; exact div_nonneg (abs_nonneg c) (rad_pos_of_offAxis hx).le
  · have : pderiv i (fun _ : Fin 3 → ℝ => c) = fun _ => 0 := by ext y; simp [pderiv]
    rw [this]; simp [pderiv]; exact div_nonneg (abs_nonneg c) (radSq_pos_of_offAxis hx).le

lemma homog0_add {f g : (Fin 3 → ℝ) → ℝ} (hf : Homog0 f) (hg : Homog0 g) :
    Homog0 (fun x => f x + g x) := by
  rcases hf with ⟨hfc, Cf, hCf, hfb⟩
  rcases hg with ⟨hgc, Cg, hCg, hgb⟩
  refine ⟨fun x hx => (hfc x hx).add (hgc x hx), Cf + Cg, by linarith, fun x hx => ?_⟩
  have ⟨hf0, hf1, hf2⟩ := hfb x hx
  have ⟨hg0, hg1, hg2⟩ := hgb x hx
  refine ⟨(abs_add_le _ _).trans (by linarith), fun i => ?_, fun i j => ?_⟩
  · rw [pderiv_add_at ((hfc x hx).differentiableAt (by norm_num))
      ((hgc x hx).differentiableAt (by norm_num)) i, add_div]
    exact (abs_add_le _ _).trans (add_le_add (hf1 i) (hg1 i))
  · have hev : pderiv i (fun y => f y + g y) =ᶠ[𝓝 x] fun y => pderiv i f y + pderiv i g y := by
      filter_upwards [isOpen_offAxis.mem_nhds hx] with y hy
      exact pderiv_add_at ((hfc y hy).differentiableAt (by norm_num))
        ((hgc y hy).differentiableAt (by norm_num)) i
    have hfg : pderiv j (pderiv i (fun y => f y + g y)) x =
        pderiv j (fun y => pderiv i f y + pderiv i g y) x := by simp [pderiv, hev.fderiv_eq]
    rw [hfg, pderiv_add_at ((contDiffAt_pderiv (hfc x hx) i).differentiableAt one_ne_zero)
      ((contDiffAt_pderiv (hgc x hx) i).differentiableAt one_ne_zero) j, add_div]
    exact (abs_add_le _ _).trans (add_le_add (hf2 i j) (hg2 i j))

lemma homog0_neg {f : (Fin 3 → ℝ) → ℝ} (hf : Homog0 f) : Homog0 (fun x => -f x) := by
  rcases hf with ⟨hfc, Cf, hCf, hfb⟩
  refine ⟨fun x hx => (hfc x hx).neg, Cf, hCf, fun x hx => ?_⟩
  have ⟨hf0, hf1, hf2⟩ := hfb x hx
  refine ⟨by simpa using hf0, fun i => ?_, fun i j => ?_⟩
  · change |pderiv i (-f) x| ≤ _
    have : pderiv i (-f) x = -pderiv i f x := by simp [pderiv, fderiv_neg]
    rw [this, abs_neg]; exact hf1 i
  · have : pderiv i (-f) = -pderiv i f := by ext y; simp [pderiv, fderiv_neg]
    change |pderiv j (pderiv i (-f)) x| ≤ _
    rw [this]; simp [pderiv, fderiv_neg]; exact hf2 i j

lemma homog0_sub {f g : (Fin 3 → ℝ) → ℝ} (hf : Homog0 f) (hg : Homog0 g) :
    Homog0 (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using homog0_add hf (homog0_neg hg)

lemma homog0_mul {f g : (Fin 3 → ℝ) → ℝ} (hf : Homog0 f) (hg : Homog0 g) :
    Homog0 (fun x => f x * g x) := by
  rcases hf with ⟨hfc, Cf, hCf, hfb⟩
  rcases hg with ⟨hgc, Cg, hCg, hgb⟩
  refine ⟨fun x hx => (hfc x hx).mul (hgc x hx), 4 * Cf * Cg, by positivity, fun x hx => ?_⟩
  have ⟨hf0, hf1, hf2⟩ := hfb x hx
  have ⟨hg0, hg1, hg2⟩ := hgb x hx
  have hr := rad_pos_of_offAxis hx
  have hr2 := radSq_pos_of_offAxis hx
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · rw [abs_mul]; nlinarith [mul_le_mul hf0 hg0 (abs_nonneg _) hCf]
  · rw [pderiv_mul_at ((hfc x hx).differentiableAt (by norm_num))
      ((hgc x hx).differentiableAt (by norm_num)) i]
    have h1 : |pderiv i f x * g x| ≤ Cf * Cg / rad x := by
      rw [abs_mul, mul_div_right_comm]
      exact mul_le_mul (hf1 i) hg0 (abs_nonneg _) (div_nonneg hCf hr.le)
    have h2 : |f x * pderiv i g x| ≤ Cf * Cg / rad x := by
      rw [abs_mul, mul_div_assoc]
      exact mul_le_mul hf0 (hg1 i) (abs_nonneg _) hCf
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith) hr.le
  · have hev : pderiv i (f * g) =ᶠ[𝓝 x] pderiv i f * g + f * pderiv i g := by
      filter_upwards [isOpen_offAxis.mem_nhds hx] with y hy
      exact pderiv_mul_at ((hfc y hy).differentiableAt (by norm_num))
        ((hgc y hy).differentiableAt (by norm_num)) i
    change |pderiv j (pderiv i (f * g)) x| ≤ _
    have hfg : pderiv j (pderiv i (f * g)) x =
        pderiv j (pderiv i f * g + f * pderiv i g) x := by simp [pderiv, hev.fderiv_eq]
    have hdf := (hfc x hx).differentiableAt (by norm_num)
    have hdg := (hgc x hx).differentiableAt (by norm_num)
    have hdpf := (contDiffAt_pderiv (hfc x hx) i).differentiableAt one_ne_zero
    have hdpg := (contDiffAt_pderiv (hgc x hx) i).differentiableAt one_ne_zero
    rw [hfg]; change |pderiv j (fun y => pderiv i f y * g y + f y * pderiv i g y) x| ≤ _
    rw [pderiv_add_at (f := fun y => pderiv i f y * g y) (g := fun y => f y * pderiv i g y) (hdpf.mul hdg) (hdf.mul hdpg) j,
      pderiv_mul_at hdpf hdg j, pderiv_mul_at hdf hdpg j]
    have t1 : |pderiv j (pderiv i f) x * g x| ≤ Cf * Cg / radSq x := by
      rw [abs_mul, mul_div_right_comm]; exact mul_le_mul (hf2 i j) hg0 (abs_nonneg _) (div_nonneg hCf hr2.le)
    have t2 : |pderiv i f x * pderiv j g x| ≤ Cf * Cg / radSq x := by
      rw [abs_mul, ← rad_sq, sq, ← div_mul_div_comm]
      exact mul_le_mul (hf1 i) (hg1 j) (abs_nonneg _) (div_nonneg hCf hr.le)
    have t3 : |pderiv j f x * pderiv i g x| ≤ Cf * Cg / radSq x := by
      rw [abs_mul, ← rad_sq, sq, ← div_mul_div_comm]
      exact mul_le_mul (hf1 j) (hg1 i) (abs_nonneg _) (div_nonneg hCf hr.le)
    have t4 : |f x * pderiv j (pderiv i g) x| ≤ Cf * Cg / radSq x := by
      rw [abs_mul, mul_div_assoc]; exact mul_le_mul hf0 (hg2 i j) (abs_nonneg _) hCf
    calc |pderiv j (pderiv i f) x * g x + pderiv i f x * pderiv j g x +
          (pderiv j f x * pderiv i g x + f x * pderiv j (pderiv i g) x)|
        ≤ |pderiv j (pderiv i f) x * g x| + |pderiv i f x * pderiv j g x| +
          (|pderiv j f x * pderiv i g x| + |f x * pderiv j (pderiv i g) x|) :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ 4 * Cf * Cg / radSq x := by
          have := add_le_add (add_le_add t1 t2) (add_le_add t3 t4)
          refine this.trans (le_of_eq (by ring))

lemma pderiv_comp_at {φ : ℝ → ℝ} {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : DifferentiableAt ℝ φ (f x)) (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    pderiv i (φ ∘ f) x = deriv φ (f x) * pderiv i f x := by
  have h := (hφ.hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  simp [pderiv, h]

lemma homog0_comp {φ : ℝ → ℝ} {f : (Fin 3 → ℝ) → ℝ} (hf : Homog0 f)
    {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ x ∈ offAxis, ContDiffAt ℝ 2 φ (f x))
    (hb : ∀ x ∈ offAxis, |φ (f x)| ≤ M ∧ |deriv φ (f x)| ≤ M ∧ |deriv (deriv φ) (f x)| ≤ M) :
    Homog0 (fun x => φ (f x)) := by
  rcases hf with ⟨hfc, Cf, hCf, hfb⟩
  refine ⟨fun x hx => (hφ x hx).comp x (hfc x hx),
    M * (1 + Cf + Cf ^ 2), by positivity, fun x hx => ?_⟩
  have ⟨hf0, hf1, hf2⟩ := hfb x hx
  have ⟨h0, h1, h2⟩ := hb x hx
  have hr := rad_pos_of_offAxis hx
  have hr2 := radSq_pos_of_offAxis hx
  refine ⟨h0.trans (by nlinarith [sq_nonneg Cf]), fun i => ?_, fun i j => ?_⟩
  · change |pderiv i (φ ∘ f) x| ≤ _
    rw [pderiv_comp_at ((hφ x hx).differentiableAt (by norm_num))
      ((hfc x hx).differentiableAt (by norm_num)) i, abs_mul]
    calc |deriv φ (f x)| * |pderiv i f x|
        ≤ M * (Cf / rad x) := mul_le_mul h1 (hf1 i) (abs_nonneg _) hM
      _ ≤ M * (1 + Cf + Cf ^ 2) / rad x := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg Cf]) hr.le
  · have hev : pderiv i (φ ∘ f) =ᶠ[𝓝 x] ((deriv φ) ∘ f) * pderiv i f := by
      filter_upwards [isOpen_offAxis.mem_nhds hx] with y hy
      exact pderiv_comp_at ((hφ y hy).differentiableAt (by norm_num))
        ((hfc y hy).differentiableAt (by norm_num)) i
    change |pderiv j (pderiv i (φ ∘ f)) x| ≤ _
    have hfg : pderiv j (pderiv i (φ ∘ f)) x =
        pderiv j (((deriv φ) ∘ f) * pderiv i f) x := by simp [pderiv, hev.fderiv_eq]
    have hdφ1 : DifferentiableAt ℝ (deriv φ) (f x) := by
      have hfd : ContDiffAt ℝ 1 (fderiv ℝ φ) (f x) :=
        (hφ x hx).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      have h1 : ContDiffAt ℝ 1 (fun s => fderiv ℝ φ s 1) (f x) :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (f x) hfd
      exact h1.differentiableAt one_ne_zero
    have hdf := (hfc x hx).differentiableAt (by norm_num)
    have hdpf := (contDiffAt_pderiv (hfc x hx) i).differentiableAt one_ne_zero
    rw [hfg]; change |pderiv j (fun y => deriv φ (f y) * pderiv i f y) x| ≤ _
    rw [pderiv_mul_at (f := fun y => deriv φ (f y)) (g := pderiv i f) (hdφ1.comp x hdf) hdpf j]
    change |pderiv j ((deriv φ) ∘ f) x * pderiv i f x + deriv φ (f x) * pderiv j (pderiv i f) x| ≤ _
    rw [pderiv_comp_at hdφ1 hdf j]
    have t1 : |deriv (deriv φ) (f x) * pderiv j f x * pderiv i f x| ≤ M * Cf ^ 2 / radSq x := by
      rw [abs_mul, abs_mul, mul_assoc]
      have hprod : |pderiv j f x| * |pderiv i f x| ≤ Cf ^ 2 / radSq x := by
        rw [← rad_sq, sq, sq, ← div_mul_div_comm]
        exact mul_le_mul (hf1 j) (hf1 i) (abs_nonneg _) (div_nonneg hCf hr.le)
      rw [mul_div_assoc]; exact mul_le_mul h2 hprod (by positivity) hM
    have t2 : |deriv φ (f x) * pderiv j (pderiv i f) x| ≤ M * Cf / radSq x := by
      rw [abs_mul, mul_div_assoc]; exact mul_le_mul h1 (hf2 i j) (abs_nonneg _) hM
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
    rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith) hr2.le

lemma pderiv_radSq (x : Fin 3 → ℝ) (i : Fin 3) : pderiv i radSq x = 2 * x i := by
  have hd : DifferentiableAt ℝ radSq x := contDiff_radSq.differentiable inf_ne_zero x
  refine (hasDerivAt_update_of_diffAt hd i).unique ?_
  fin_cases i
  · have h := ((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)).add_const (x 2 ^ 2)
    simpa [radSq] using h
  · have h := ((hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2)).add_const (x 2 ^ 2)
    have heq : (fun s => x 0 ^ 2 + s ^ 2 + x 2 ^ 2) = fun s => radSq (𝒦               x 1 s) := by
      ext s; simp [radSq]
    simpa [heq] using h
  · have h := (hasDerivAt_pow 2 (x 2)).const_add (x 0 ^ 2 + x 1 ^ 2)
    simpa [radSq] using h

lemma pderiv_rad' {x : Fin 3 → ℝ} (hx : radSq x ≠ 0) (i : Fin 3) :
    pderiv i rad x = x i / rad x := by
  have hd : DifferentiableAt ℝ radSq x := contDiff_radSq.differentiable inf_ne_zero x
  have h := ((𝖎                    hx).comp_hasFDerivAt x hd.hasFDerivAt).fderiv
  change (fderiv ℝ (𝒥         ∘ radSq) x) (Pi.single i 1) = _
  rw [h, smul_apply, smul_eq_mul]
  change (1 / (2 * rad x)) * pderiv i radSq x = x i / rad x
  rw [pderiv_radSq]; ring

lemma pderiv_coord (x : Fin 3 → ℝ) (k i : Fin 3) :
    pderiv i (fun y : Fin 3 → ℝ => y k) x = if i = k then 1 else 0 := by
  have h : fderiv ℝ (fun y : Fin 3 → ℝ => y k) x = ContinuousLinearMap.proj k :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).fderiv
  simp [pderiv, h, Pi.single_apply, eq_comm]

lemma contDiffAt_rad {x : Fin 3 → ℝ} (hx : radSq x ≠ 0) : ContDiffAt ℝ ∞ rad x :=
  (𝓨                    hx).comp x contDiff_radSq.contDiffAt

lemma homog0_unit (k : Fin 3) : Homog0 (fun x => x k / rad x) := by
  have hcd : ∀ x ∈ offAxis, ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ => y k / rad y) x := fun x hx =>
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff.contDiffAt.div
      (contDiffAt_rad (radSq_pos_of_offAxis hx).ne') (rad_pos_of_offAxis hx).ne')).of_le (WithTop.coe_le_coe.mpr le_top)
  have hpd1 : ∀ x ∈ offAxis, ∀ i,
      pderiv i (fun y : Fin 3 → ℝ => y k / rad y) x =
        ((if i = k then 1 else 0) * rad x - x k * (x i / rad x)) / radSq x := by
    intro x hx i
    have hr := (rad_pos_of_offAxis hx).ne'
    have hr2 := (radSq_pos_of_offAxis hx).ne'
    have h1 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y k) x := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).differentiableAt
    have h2 : DifferentiableAt ℝ rad x := (contDiffAt_rad hr2).differentiableAt inf_ne_zero
    have hu1 : HasDerivAt (fun s => 𝒦               x i s k) (pderiv i (fun y => y k) x) (x i) :=
      hasDerivAt_update_of_diffAt h1 i
    have hu2 : HasDerivAt (fun s => rad (𝒦               x i s)) (pderiv i rad x) (x i) :=
      hasDerivAt_update_of_diffAt h2 i
    have hru : rad (𝒦               x i (x i)) = rad x := congr_arg rad (𝓑                       i x)
    have hxu : 𝒦               x i (x i) k = x k := congr_fun (𝓑                       i x) k
    have hd := hu1.div hu2 (hru.symm ▸ hr)
    rw [hru, hxu] at hd
    have h12 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y k / rad y) x := (hcd x hx).differentiableAt (by norm_num)
    rw [(hasDerivAt_update_of_diffAt h12 i).unique hd, rad_sq]
    rw [pderiv_coord, pderiv_rad' hr2]
  have hpd1' : ∀ x ∈ offAxis, ∀ i,
      pderiv i (fun y : Fin 3 → ℝ => y k / rad y) x =
        (if i = k then 1 else 0) / rad x - x k * x i / rad x ^ 3 := by
    intro x hx i
    have hr := (rad_pos_of_offAxis hx).ne'
    rw [hpd1 x hx i, ← rad_sq]
    field_simp [hr]
  refine ⟨hcd, 6, by norm_num, fun x hx => ?_⟩
  have hr := rad_pos_of_offAxis hx
  have hr2 := radSq_pos_of_offAxis hx
  have hck := coord_abs_le_rad x k
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith
  · rw [hpd1' x hx i]
    have hci := coord_abs_le_rad x i
    have hb1 : |(if i = k then (1 : ℝ) else 0) / rad x| ≤ 1 / rad x := by
      by_cases hik : i = k <;> simp [hik, abs_of_pos hr, hr.le]
    have hb2 : |x k * x i / rad x ^ 3| ≤ 1 / rad x := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos hr, div_le_div_iff₀ (pow_pos hr 3) hr]
      have hm : |x k| * |x i| ≤ rad x ^ 2 := by nlinarith [mul_le_mul hck hci (abs_nonneg _) hr.le]
      calc |x k| * |x i| * rad x ≤ rad x ^ 2 * rad x := mul_le_mul_of_nonneg_right hm hr.le
        _ = 1 * rad x ^ 3 := by ring
    exact (abs_sub _ _).trans ((add_le_add hb1 hb2).trans (by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hr.le))
  · have hev : pderiv i (fun y : Fin 3 → ℝ => y k / rad y) =ᶠ[𝓝 x]
        fun y => (if i = k then (1 : ℝ) else 0) * (rad y)⁻¹ - (y k * y i) * (rad y ^ 3)⁻¹ := by
      filter_upwards [isOpen_offAxis.mem_nhds hx] with y hy
      rw [hpd1' y hy i]; simp [div_eq_mul_inv]
    have hfg : pderiv j (pderiv i (fun y : Fin 3 → ℝ => y k / rad y)) x =
        pderiv j (fun y => (if i = k then (1 : ℝ) else 0) * (rad y)⁻¹ -
          (y k * y i) * (rad y ^ 3)⁻¹) x := by simp [pderiv, hev.fderiv_eq]
    have hdr : DifferentiableAt ℝ rad x := (contDiffAt_rad hr2.ne').differentiableAt inf_ne_zero
    have hck_d : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y k) x := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).differentiableAt
    have hci_d : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y i) x := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt
    have hd1 : HasDerivAt (fun s => (if i = k then (1 : ℝ) else 0) * (rad (𝒦               x j s))⁻¹ -
        (𝒦               x j s k * 𝒦               x j s i) * (rad (𝒦               x j s) ^ 3)⁻¹)
        ((if i = k then (1 : ℝ) else 0) * (-(x j / rad x) / rad x ^ 2) -
          (((if j = k then 1 else 0) * x i + x k * (if j = i then 1 else 0)) * (rad x ^ 3)⁻¹ +
            (x k * x i) * (-(3 * rad x ^ 2 * (x j / rad x)) / (rad x ^ 3) ^ 2))) (x j) := by
      have hur := hasDerivAt_update_of_diffAt hdr j
      rw [pderiv_rad' hr2.ne'] at hur
      have huk := hasDerivAt_update_of_diffAt hck_d j
      rw [pderiv_coord] at huk
      have hui := hasDerivAt_update_of_diffAt hci_d j
      rw [pderiv_coord] at hui
      have hr_upd : rad (𝒦               x j (x j)) = rad x := congr_arg rad (𝓑                       j x)
      have hk_upd : 𝒦               x j (x j) k = x k := congr_fun (𝓑                       j x) k
      have hi_upd : 𝒦               x j (x j) i = x i := congr_fun (𝓑                       j x) i
      have hi1 : HasDerivAt (fun s => (rad (𝒦               x j s))⁻¹) (-(x j / rad x) / rad x ^ 2) (x j) := by
        have := hur.inv (hr_upd.symm ▸ hr.ne'); rwa [hr_upd] at this
      have hi3 : HasDerivAt (fun s => (rad (𝒦               x j s) ^ 3)⁻¹)
          (-(3 * rad x ^ 2 * (x j / rad x)) / (rad x ^ 3) ^ 2) (x j) := by
        have hp3 : HasDerivAt (fun s => rad (𝒦               x j s) ^ 3)
            (3 * rad x ^ 2 * (x j / rad x)) (x j) :=
          (hur.pow 3).congr_deriv (by rw [hr_upd]; ring)
        have := hp3.inv (by rw [hr_upd]; exact pow_ne_zero 3 hr.ne')
        rwa [hr_upd] at this
      have hki := huk.mul hui
      rw [hk_upd, hi_upd] at hki
      have hprod : HasDerivAt (fun s => (𝒦               x j s k * 𝒦               x j s i) *
          (rad (𝒦               x j s) ^ 3)⁻¹)
          (((if j = k then 1 else 0) * x i + x k * (if j = i then 1 else 0)) * (rad x ^ 3)⁻¹ +
            (x k * x i) * (-(3 * rad x ^ 2 * (x j / rad x)) / (rad x ^ 3) ^ 2)) (x j) := by
        refine (hki.mul hi3).congr_deriv ?_
        dsimp only [Pi.mul_apply]; rw [hk_upd, hi_upd, hr_upd]
      exact (hi1.const_mul _).sub hprod
    have hdiff_rhs : DifferentiableAt ℝ
        (fun y => (if i = k then (1 : ℝ) else 0) * (rad y)⁻¹ - (y k * y i) * (rad y ^ 3)⁻¹) x :=
      ((hdr.inv hr.ne').const_mul _).sub ((hck_d.mul hci_d).mul ((hdr.pow 3).inv (pow_ne_zero 3 hr.ne')))
    rw [hfg, (hasDerivAt_update_of_diffAt hdiff_rhs j).unique hd1, ← rad_sq]
    have hci := coord_abs_le_rad x i
    have hcj := coord_abs_le_rad x j
    have s1 : |(if i = k then (1 : ℝ) else 0) * (-(x j / rad x) / rad x ^ 2)| ≤ 1 / rad x ^ 2 := by
      have : |x j| / rad x ≤ 1 := (div_le_one hr).mpr hcj
      split_ifs
      · simp only [one_mul, abs_div, abs_neg, abs_pow, abs_of_pos hr]
        exact div_le_div_of_nonneg_right this (sq_nonneg _)
      · simp [hr.le]
    have s2 : |((if j = k then (1 : ℝ) else 0) * x i + x k * (if j = i then 1 else 0)) *
        (rad x ^ 3)⁻¹| ≤ 2 / rad x ^ 2 := by
      rw [abs_mul, abs_inv, abs_pow, abs_of_pos hr, ← div_eq_mul_inv,
        div_le_div_iff₀ (pow_pos hr 3) (sq_pos_of_pos hr)]
      have a1 : |(if j = k then (1 : ℝ) else 0) * x i| ≤ rad x := by split_ifs <;> simp [hci, hr.le]
      have a2 : |x k * (if j = i then (1 : ℝ) else 0)| ≤ rad x := by split_ifs <;> simp [hck, hr.le]
      have := (abs_add_le ((if j = k then (1 : ℝ) else 0) * x i)
        (x k * (if j = i then 1 else 0))).trans (add_le_add a1 a2)
      nlinarith [sq_nonneg (rad x)]
    have s3 : |(x k * x i) * (-(3 * rad x ^ 2 * (x j / rad x)) / (rad x ^ 3) ^ 2)| ≤
        3 / rad x ^ 2 := by
      have heq : (x k * x i) * (-(3 * rad x ^ 2 * (x j / rad x)) / (rad x ^ 3) ^ 2) =
          -(3 * (x k * x i * x j)) / rad x ^ 5 := by field_simp [hr.ne']
      rw [heq, abs_div, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_pow, abs_of_pos hr, div_le_div_iff₀ (pow_pos hr 5) (sq_pos_of_pos hr)]
      have h12 : |x k| * |x i| ≤ rad x ^ 2 := by nlinarith [mul_le_mul hck hci (abs_nonneg _) hr.le]
      have h123 : |x k| * |x i| * |x j| ≤ rad x ^ 3 := by
        calc |x k| * |x i| * |x j| ≤ rad x ^ 2 * rad x :=
            mul_le_mul h12 hcj (abs_nonneg _) (sq_nonneg _)
          _ = rad x ^ 3 := by ring
      nlinarith [sq_nonneg (rad x)]
    calc |(if i = k then (1 : ℝ) else 0) * (-(x j / rad x) / rad x ^ 2) -
          (((if j = k then 1 else 0) * x i + x k * (if j = i then 1 else 0)) * (rad x ^ 3)⁻¹ +
            x k * x i * (-(3 * rad x ^ 2 * (x j / rad x)) / (rad x ^ 3) ^ 2))|
        ≤ 1 / rad x ^ 2 + (2 / rad x ^ 2 + 3 / rad x ^ 2) :=
          (abs_sub _ _).trans (add_le_add s1 ((abs_add_le _ _).trans (add_le_add s2 s3)))
      _ = 6 / rad x ^ 2 := by ring

lemma homog0_zC : Homog0 zC := homog0_unit 2

lemma homog0_tC : Homog0 tC := by
  have heq : tC = fun x => (x 0 / rad x) * (x 0 / rad x) + (x 1 / rad x) * (x 1 / rad x) := by
    ext x; unfold tC rhoSq
    by_cases h : radSq x = 0
    · have hr : rad x = 0 := by simp [rad, h]
      simp [h, hr]
    · rw [← rad_sq]; field_simp [h]
  rw [heq]
  exact homog0_add (homog0_mul (homog0_unit 0) (homog0_unit 0))
    (homog0_mul (homog0_unit 1) (homog0_unit 1))

lemma homog0_of_smooth_on_Icc {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Ioo (-1 / 2) (5 / 4))) :
    Homog0 (fun x => φ (tC x)) := by
  have hd1 : ContDiffOn ℝ ∞ (deriv φ) (Ioo (-1 / 2) (5 / 4)) :=
    hφ.deriv_of_isOpen isOpen_Ioo (by simp)
  have hd2 : ContDiffOn ℝ ∞ (deriv (deriv φ)) (Ioo (-1 / 2) (5 / 4)) :=
    hd1.deriv_of_isOpen isOpen_Ioo (by simp)
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 / 2) (5 / 4) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.continuousOn.mono hsub)
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd1.continuousOn.mono hsub)
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd2.continuousOn.mono hsub)
  refine homog0_comp homog0_tC (M := max 0 (max M0 (max M1 M2))) (le_max_left _ _)
    (fun x hx => (hφ.contDiffAt (isOpen_Ioo.mem_nhds (hsub (Ioc_subset_Icc_self (tC_mem_Ioc hx))))).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun x hx => ?_)
  have ht := Ioc_subset_Icc_self (tC_mem_Ioc hx)
  refine ⟨?_, ?_, ?_⟩
  · exact (𝒪                _ ▸ hM0 _ ht).trans ((le_max_left _ _).trans (le_max_right 0 _))
  · exact (𝒪                _ ▸ hM1 _ ht).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 0 _)))
  · exact (𝒪                _ ▸ hM2 _ ht).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 0 _)))

lemma homog0_sqrt_uP : Homog0 (fun x => 𝒥         (uP (tC x))) :=
  homog0_of_smooth_on_Icc fun t ht =>
    ((𝓨                    (uP_pos_near ht.1 ht.2).ne').comp t contDiff_uP.contDiffAt).contDiffWithinAt

lemma homog0_sqrt_vP : Homog0 (fun x => 𝒥         (vP (tC x))) :=
  homog0_of_smooth_on_Icc fun t ht =>
    ((𝓨                    (vP_pos_near ht.1 ht.2).ne').comp t contDiff_vP.contDiffAt).contDiffWithinAt

lemma homog0_gP : Homog0 (fun x => gP (tC x)) := homog0_of_smooth_on_Icc contDiffOn_gP

lemma homog0_alphaF : Homog0 (fun x => alphaF (zC x)) := by
  have hd1_eq : ∀ z ∈ Ioo (-1 : ℝ) 1, deriv alphaF z = alpD z := fun z hz =>
    (hasDerivAt_alphaF hz).deriv
  have hcd_alp : ContDiffOn ℝ ∞ alpD (Ioo (-11 / 10) (11 / 10)) := fun z hz =>
    (contDiff_alpD_at (by nlinarith [hz.1, hz.2])).contDiffWithinAt
  have hd2_alp : ContDiffOn ℝ ∞ (deriv alpD) (Ioo (-11 / 10) (11 / 10)) :=
    hcd_alp.deriv_of_isOpen isOpen_Ioo (by simp)
  have hsub : Icc (-1 : ℝ) 1 ⊆ Ioo (-11 / 10) (11 / 10) := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn continuousOn_alphaF
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcd_alp.continuousOn.mono hsub)
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd2_alp.continuousOn.mono hsub)
  refine homog0_comp homog0_zC (M := max 0 (max M0 (max M1 M2))) (le_max_left _ _)
    (fun x hx => ?_) (fun x hx => ?_)
  · have hz := zC_mem_Ioo hx
    change ContDiffAt ℝ ((1 : ℕ) + 1) alphaF (zC x)
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun y => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (alpD y),
      ⟨Ioo (-1) 1, isOpen_Ioo.mem_nhds hz, fun y hy => (hasDerivAt_alphaF hy).hasFDerivAt⟩, ?_⟩
    have hc : ContDiffAt ℝ 1 alpD (zC x) :=
      (contDiff_alpD_at (by nlinarith [hz.1, hz.2])).of_le (WithTop.coe_le_coe.mpr le_top)
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.contDiffAt.comp (zC x) hc
  · have hz := zC_mem_Ioo hx
    have hzc := Ioo_subset_Icc_self hz
    have hev : deriv alphaF =ᶠ[𝓝 (zC x)] alpD := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy using hd1_eq y hy
    refine ⟨?_, ?_, ?_⟩
    · exact (𝒪                _ ▸ hM0 _ hzc).trans ((le_max_left _ _).trans (le_max_right 0 _))
    · rw [hd1_eq _ hz]
      exact (𝒪                _ ▸ hM1 _ hzc).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 0 _)))
    · rw [hev.deriv_eq]
      exact (𝒪                _ ▸ hM2 _ hzc).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 0 _)))

lemma homog0_cos_alpha : Homog0 (fun x => 𝒢        (alphaF (zC x))) :=
  homog0_comp homog0_alphaF (M := 1) (by norm_num)
    (fun _ _ => 𝔓.contDiffAt                )
    (fun x _ => ⟨𝒯                   _, by simp [𝒵                  ],
      by rw [𝖐              ]; simp [𝒯                  ]⟩)

lemma homog0_sin_alpha : Homog0 (fun x => 𝒜        (alphaF (zC x))) :=
  homog0_comp homog0_alphaF (M := 1) (by norm_num)
    (fun _ _ => 𝔒.contDiffAt                )
    (fun x _ => ⟨𝒵                   _, by simp [𝒯                  ],
      by rw [𝖏             ]; simp [𝒵                  ]⟩)

lemma contDiffAt_betaF {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) : ContDiffAt ℝ 2 betaF z := by
  change ContDiffAt ℝ ((1 : ℕ) + 1) betaF z
  rw [contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun y => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (betD y),
    ⟨Ioo (-1) 1, isOpen_Ioo.mem_nhds hz, fun y hy => (hasDerivAt_betaF hy).hasFDerivAt⟩, ?_⟩
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.contDiffAt.comp z
    ((contDiffAt_betD hz).of_le (WithTop.coe_le_coe.mpr le_top))

/-- Key cancellation: `tC * p * cos(betaF ∘ zC)` and `tC * p * sin(betaF ∘ zC)` are `Homog0`
whenever `p` is `Homog0` with `|p x| ≤ tC x` on `offAxis`. -/
lemma homog0_tC_mul_trig_beta {p : (Fin 3 → ℝ) → ℝ} (hp : Homog0 p)
    (hpt : ∀ x ∈ offAxis, |p x| ≤ tC x) :
    Homog0 (fun x => tC x * p x * 𝒢        (betaF (zC x))) ∧
    Homog0 (fun x => tC x * p x * 𝒜        (betaF (zC x))) := by
  have h1 : ∀ (trig dtrig : ℝ → ℝ) (sgn : ℝ),
      ContDiff ℝ ∞ trig → ContDiff ℝ ∞ dtrig →
      (∀ s, HasDerivAt trig (sgn * dtrig s) s) →
      (∀ s, |trig s| ≤ 1 ∧ |dtrig s| ≤ 1) →
      ∀ (q : (Fin 3 → ℝ) → ℝ), Homog0 q →
      (∃ K ≥ (0 : ℝ), ∀ x ∈ offAxis, |q x| ≤ K * tC x) →
      (∀ x ∈ offAxis, ContDiffAt ℝ 1 (fun y => q y * trig (betaF (zC y))) x) ∧
      ∃ C ≥ (0 : ℝ), ∀ x ∈ offAxis, ∀ i,
        |pderiv i (fun y => q y * trig (betaF (zC y))) x| ≤ C / rad x := by
    intro trig dtrig sgn htr _ hdtr hbtr q hq ⟨K, hK, hqt⟩
    rcases hq with ⟨hqc, Cq, hCq, hqb⟩
    rcases homog0_zC with ⟨hzc, Cz, hCz, hzb⟩
    obtain ⟨Mg, hMg, hgb⟩ := exists_bound_gP_deriv
    refine ⟨fun x hx => ((hqc x hx).of_le (by norm_num)).mul
      ((htr.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).comp x
        (((contDiffAt_betaF (zC_mem_Ioo hx)).of_le (by norm_num)).comp x
          ((hzc x hx).of_le (by norm_num)))),
      Cq + 4 * |sgn| * K * Mg * Cz, by positivity, fun x hx i => ?_⟩
    have hz := zC_mem_Ioo hx
    have ht := tC_mem_Ioc hx
    have hr := rad_pos_of_offAxis hx
    have hdb : HasDerivAt (fun s => trig (betaF s)) (sgn * dtrig (betaF (zC x)) * betD (zC x)) (zC x) :=
      (hdtr (betaF (zC x))).comp (zC x) (hasDerivAt_betaF hz)
    have hdz := (hzc x hx).differentiableAt (by norm_num)
    have hdq := (hqc x hx).differentiableAt (by norm_num)
    rw [pderiv_mul_at (g := fun y => trig (betaF (zC y))) hdq (hdb.differentiableAt.comp x hdz) i]
    have hpc : pderiv i (fun y => trig (betaF (zC y))) x =
        (sgn * dtrig (betaF (zC x)) * betD (zC x)) * pderiv i zC x := by
      let Φ : ℝ → ℝ := fun s => trig (betaF s)
      have hΦ : HasDerivAt Φ (sgn * dtrig (betaF (zC x)) * betD (zC x)) (zC x) := hdb
      simpa [Φ, 𝓓                ] using (pderiv_comp_at hΦ.differentiableAt hdz i).trans (by rw [hΦ.deriv])
    rw [hpc]
    have hbet : |q x * betD (zC x)| ≤ 4 * K * Mg := by
      unfold betD
      rw [← tC_eq_one_sub_zC_sq hx, abs_mul, abs_div, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos ht.1]
      calc |q x| * (4 * |gP (tC x)| / tC x)
          ≤ (K * tC x) * (4 * Mg / tC x) :=
            mul_le_mul (hqt x hx)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hgb _ ⟨ht.1.le, ht.2⟩).1 (by norm_num)) ht.1.le)
              (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) ht.1.le) (mul_nonneg hK ht.1.le)
        _ = 4 * K * Mg := by field_simp [ht.1.ne']
    have a1 : |pderiv i q x * trig (betaF (zC x))| ≤ Cq / rad x := by
      rw [abs_mul]
      calc |pderiv i q x| * |trig (betaF (zC x))|
          ≤ (Cq / rad x) * 1 := mul_le_mul ((hqb x hx).2.1 i) (hbtr _).1 (abs_nonneg _) (div_nonneg hCq hr.le)
        _ = Cq / rad x := mul_one _
    have a2 : |q x * (sgn * dtrig (betaF (zC x)) * betD (zC x) * pderiv i zC x)| ≤
        4 * |sgn| * K * Mg * Cz / rad x := by
      have heq : q x * (sgn * dtrig (betaF (zC x)) * betD (zC x) * pderiv i zC x) =
          sgn * dtrig (betaF (zC x)) * (q x * betD (zC x)) * pderiv i zC x := by ring
      rw [heq, abs_mul, abs_mul, abs_mul]
      have h12 : |sgn| * |dtrig (betaF (zC x))| ≤ |sgn| :=
        (mul_le_mul_of_nonneg_left (hbtr _).2 (abs_nonneg _)).trans (by simp)
      have h123 : |sgn| * |dtrig (betaF (zC x))| * |q x * betD (zC x)| ≤ 4 * |sgn| * K * Mg :=
        (mul_le_mul h12 hbet (abs_nonneg _) (abs_nonneg _)).trans (by ring_nf; rfl)
      rw [mul_div_assoc]
      exact mul_le_mul h123 ((hzb x hx).2.1 i) (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans ((add_le_add a1 a2).trans (by rw [← add_div]))
  have hmain : ∀ (trig dtrig : ℝ → ℝ) (sgn : ℝ),
      ContDiff ℝ ∞ trig → ContDiff ℝ ∞ dtrig →
      (∀ s, HasDerivAt trig (sgn * dtrig s) s) →
      (∀ s, HasDerivAt dtrig (-sgn * trig s) s) →
      (∀ s, |trig s| ≤ 1 ∧ |dtrig s| ≤ 1) →
      Homog0 (fun x => tC x * p x * trig (betaF (zC x))) := by
    intro trig dtrig sgn htr hdtr hd1 hd2 hb
    have hcd : ∀ x ∈ offAxis, ContDiffAt ℝ 2 (fun y => tC y * p y * trig (betaF (zC y))) x :=
      fun x hx => ((homog0_tC.1 x hx).mul (hp.1 x hx)).mul
        ((htr.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).comp x
          ((contDiffAt_betaF (zC_mem_Ioo hx)).comp x (homog0_zC.1 x hx)))
    have hform : ∀ i, ∀ x ∈ offAxis,
        pderiv i (fun y => tC y * p y * trig (betaF (zC y))) x =
          (pderiv i tC x * p x + tC x * pderiv i p x) * trig (betaF (zC x)) +
          (-4 * sgn) * gP (tC x) * pderiv i zC x * (p x * dtrig (betaF (zC x))) := by
      intro i x hx
      have hz := zC_mem_Ioo hx
      have ht := tC_mem_Ioc hx
      have hdt := (homog0_tC.1 x hx).differentiableAt (by norm_num)
      have hdp := (hp.1 x hx).differentiableAt (by norm_num)
      have hdz := (homog0_zC.1 x hx).differentiableAt (by norm_num)
      have hdb : HasDerivAt (fun s => trig (betaF s)) (sgn * dtrig (betaF (zC x)) * betD (zC x)) (zC x) :=
        (hd1 (betaF (zC x))).comp (zC x) (hasDerivAt_betaF hz)
      rw [pderiv_mul_at (f := fun y => tC y * p y) (g := fun y => trig (betaF (zC y))) (hdt.mul hdp) (hdb.differentiableAt.comp x hdz) i,
        pderiv_mul_at hdt hdp i]
      have hpc : pderiv i (fun y => trig (betaF (zC y))) x =
          (sgn * dtrig (betaF (zC x)) * betD (zC x)) * pderiv i zC x := by
        let Φ : ℝ → ℝ := fun s => trig (betaF s)
        have hΦ : HasDerivAt Φ (sgn * dtrig (betaF (zC x)) * betD (zC x)) (zC x) := hdb
        simpa [Φ, 𝓓                ] using (pderiv_comp_at hΦ.differentiableAt hdz i).trans (by rw [hΦ.deriv])
      rw [hpc]
      unfold betD
      rw [← tC_eq_one_sub_zC_sq hx]
      field_simp [ht.1.ne']
    obtain ⟨_, C1, hC1, hb1⟩ := h1 trig dtrig sgn htr hdtr hd1 hb _ (homog0_mul homog0_tC hp)
      ⟨1, by norm_num, fun x hx => by
        have ht := tC_mem_Ioc hx
        rw [abs_mul, abs_of_pos ht.1, one_mul]
        exact (mul_le_mul_of_nonneg_left (hpt x hx) ht.1.le).trans
          (mul_le_of_le_one_right ht.1.le ht.2)⟩
    obtain ⟨hcd_p, Cp1, hCp1, hbp1⟩ := h1 dtrig trig (-sgn) hdtr htr hd2
      (fun s => ⟨(hb s).2, (hb s).1⟩) p hp ⟨1, by norm_num, fun x hx => by simpa using hpt x hx⟩
    obtain ⟨hcd_t, Ct1, hCt1, hbt1⟩ := h1 trig dtrig sgn htr hdtr hd1 hb tC homog0_tC
      ⟨1, by norm_num, fun x hx => by simp [abs_of_pos (tC_mem_Ioc hx).1]⟩
    obtain ⟨hcd_pt, Cpt1, hCpt1, hbpt1⟩ := h1 trig dtrig sgn htr hdtr hd1 hb p hp
      ⟨1, by norm_num, fun y hy => by simpa using hpt y hy⟩
    rcases hp with ⟨hpc, Cp, hCp, hpb⟩
    rcases homog0_tC with ⟨htc, Ct, hCt, htb⟩
    rcases homog0_gP with ⟨hgc, Cg, hCg, hgb⟩
    rcases homog0_zC with ⟨hzc, Cz, hCz, hzb⟩
    let Cbig := 1 + C1 + Ct * (Cp + Cpt1) + Cp * (Ct + Ct1) +
      4 * |sgn| * Cg * Cz * (2 * Cp + Cp1)
    refine ⟨hcd, Cbig, by positivity, fun x hx => ?_⟩
    have hr := rad_pos_of_offAxis hx
    have hr2 := radSq_pos_of_offAxis hx
    have ht := tC_mem_Ioc hx
    refine ⟨?_, fun i => (hb1 x hx i).trans (div_le_div_of_nonneg_right (by dsimp only [Cbig]; linarith [show (0 : ℝ) ≤ Ct * (Cp + Cpt1) + Cp * (Ct + Ct1) + 4 * |sgn| * Cg * Cz * (2 * Cp + Cp1) by positivity]) hr.le),
      fun i j => ?_⟩
    · rw [abs_mul, abs_mul, abs_of_pos ht.1]
      have : tC x * |p x| * |trig (betaF (zC x))| ≤ 1 * 1 * 1 :=
        mul_le_mul (mul_le_mul ht.2 ((hpt x hx).trans ht.2) (abs_nonneg _) zero_le_one)
          (hb _).1 (abs_nonneg _) (by norm_num)
      have : (1 : ℝ) ≤ Cbig := by dsimp only [Cbig]; linarith [show (0 : ℝ) ≤ C1 + Ct * (Cp + Cpt1) + Cp * (Ct + Ct1) + 4 * |sgn| * Cg * Cz * (2 * Cp + Cp1) by positivity]
      linarith
    · have hev : pderiv i (fun y => tC y * p y * trig (betaF (zC y))) =ᶠ[𝓝 x]
          fun y => pderiv i tC y * (p y * trig (betaF (zC y))) +
            pderiv i p y * (tC y * trig (betaF (zC y))) +
            ((-4 * sgn) * (gP (tC y) * pderiv i zC y)) * (p y * dtrig (betaF (zC y))) := by
        filter_upwards [isOpen_offAxis.mem_nhds hx] with y hy
        rw [hform i y hy]; ring
      have hfg : pderiv j (pderiv i (fun y => tC y * p y * trig (betaF (zC y)))) x =
          pderiv j (fun y => pderiv i tC y * (p y * trig (betaF (zC y))) +
            pderiv i p y * (tC y * trig (betaF (zC y))) +
            ((-4 * sgn) * (gP (tC y) * pderiv i zC y)) * (p y * dtrig (betaF (zC y)))) x := by
        simp [pderiv, hev.fderiv_eq]
      have h1d := (contDiffAt_pderiv (htc x hx) i).differentiableAt one_ne_zero
      have h2d := (hcd_pt x hx).differentiableAt one_ne_zero
      have h3d := (contDiffAt_pderiv (hpc x hx) i).differentiableAt one_ne_zero
      have h4d := (hcd_t x hx).differentiableAt one_ne_zero
      have hgd : DifferentiableAt ℝ (fun y => gP (tC y)) x :=
        (hgc x hx).differentiableAt (by norm_num)
      have h6d := (contDiffAt_pderiv (hzc x hx) i).differentiableAt one_ne_zero
      have h7d := (hcd_p x hx).differentiableAt one_ne_zero

      have hp_tr : |p x * trig (betaF (zC x))| ≤ Cp := by
        rw [abs_mul]; exact (mul_le_mul (hpb x hx).1 (hb _).1 (abs_nonneg _) hCp).trans (by simp)
      have hp_dtr : |p x * dtrig (betaF (zC x))| ≤ Cp := by
        rw [abs_mul]; exact (mul_le_mul (hpb x hx).1 (hb _).2 (abs_nonneg _) hCp).trans (by simp)
      have ht_tr : |tC x * trig (betaF (zC x))| ≤ Ct := by
        rw [abs_mul]; exact (mul_le_mul (htb x hx).1 (hb _).1 (abs_nonneg _) hCt).trans (by simp)
      have b1 : |pderiv j (fun y => pderiv i tC y * (p y * trig (betaF (zC y)))) x| ≤
          Ct * (Cp + Cpt1) / radSq x := by
        rw [pderiv_mul_at (g := fun y => p y * trig (betaF (zC y))) h1d h2d j]
        have u1 : |pderiv j (pderiv i tC) x * (p x * trig (betaF (zC x)))| ≤ Ct * Cp / radSq x := by
          rw [abs_mul, mul_div_right_comm]
          exact mul_le_mul ((htb x hx).2.2 i j) hp_tr (abs_nonneg _) (div_nonneg hCt hr2.le)
        have u2 : |pderiv i tC x * pderiv j (fun y => p y * trig (betaF (zC y))) x| ≤ Ct * Cpt1 / radSq x := by
          rw [abs_mul, ← rad_sq, sq, ← div_mul_div_comm]
          exact mul_le_mul ((htb x hx).2.1 i) (hbpt1 x hx j) (abs_nonneg _) (div_nonneg hCt hr.le)
        exact (abs_add_le _ _).trans ((add_le_add u1 u2).trans (le_of_eq (by ring)))
      have b2 : |pderiv j (fun y => pderiv i p y * (tC y * trig (betaF (zC y)))) x| ≤
          Cp * (Ct + Ct1) / radSq x := by
        rw [pderiv_mul_at (g := fun y => tC y * trig (betaF (zC y))) h3d h4d j]
        have u1 : |pderiv j (pderiv i p) x * (tC x * trig (betaF (zC x)))| ≤ Cp * Ct / radSq x := by
          rw [abs_mul, mul_div_right_comm]
          exact mul_le_mul ((hpb x hx).2.2 i j) ht_tr (abs_nonneg _) (div_nonneg hCp hr2.le)
        have u2 : |pderiv i p x * pderiv j (fun y => tC y * trig (betaF (zC y))) x| ≤ Cp * Ct1 / radSq x := by
          rw [abs_mul, ← rad_sq, sq, ← div_mul_div_comm]
          exact mul_le_mul ((hpb x hx).2.1 i) (hbt1 x hx j) (abs_nonneg _) (div_nonneg hCp hr.le)
        exact (abs_add_le _ _).trans ((add_le_add u1 u2).trans (le_of_eq (by ring)))
      have bgz : |pderiv j (fun y => gP (tC y) * pderiv i zC y) x| ≤ 2 * Cg * Cz / radSq x := by
        rw [pderiv_mul_at (f := fun y => gP (tC y)) hgd h6d j]
        have u1 : |pderiv j (fun y => gP (tC y)) x * pderiv i zC x| ≤ Cg * Cz / radSq x := by
          rw [abs_mul, ← rad_sq, sq, ← div_mul_div_comm]
          exact mul_le_mul ((hgb x hx).2.1 j) ((hzb x hx).2.1 i) (abs_nonneg _) (div_nonneg hCg hr.le)
        have u2 : |gP (tC x) * pderiv j (pderiv i zC) x| ≤ Cg * Cz / radSq x := by
          rw [abs_mul, mul_div_assoc]
          exact mul_le_mul (hgb x hx).1 ((hzb x hx).2.2 i j) (abs_nonneg _) hCg
        exact (abs_add_le _ _).trans ((add_le_add u1 u2).trans (le_of_eq (by ring)))
      have b3 : |pderiv j (fun y => ((-4 * sgn) * (gP (tC y) * pderiv i zC y)) *
          (p y * dtrig (betaF (zC y)))) x| ≤ 4 * |sgn| * Cg * Cz * (2 * Cp + Cp1) / radSq x := by
        rw [pderiv_mul_at (f := fun y => (-4 * sgn) * (gP (tC y) * pderiv i zC y)) (g := fun y => p y * dtrig (betaF (zC y))) ((hgd.mul h6d).const_mul _) h7d j]
        have hc_pd : pderiv j (fun y => (-4 * sgn) * (gP (tC y) * pderiv i zC y)) x =
            (-4 * sgn) * pderiv j (fun y => gP (tC y) * pderiv i zC y) x := by
          have hm := pderiv_mul_at (f := fun _ => -4 * sgn) (g := fun y => gP (tC y) * pderiv i zC y)
            (differentiableAt_const _) (hgd.mul h6d) j
          have h0 : pderiv j (fun _ : Fin 3 → ℝ => -4 * sgn) x = 0 := by simp [pderiv]
          rw [hm, h0, zero_mul, zero_add]
        rw [hc_pd]
        have v1 : |-4 * sgn * pderiv j (fun y => gP (tC y) * pderiv i zC y) x *
            (p x * dtrig (betaF (zC x)))| ≤ 4 * |sgn| * (2 * Cg * Cz * Cp / radSq x) := by
          have : |pderiv j (fun y => gP (tC y) * pderiv i zC y) x| *
              |p x * dtrig (betaF (zC x))| ≤ 2 * Cg * Cz * Cp / radSq x := by
            rw [mul_div_right_comm]
            exact mul_le_mul bgz hp_dtr (abs_nonneg _) (by positivity)
          have heq : |-4 * sgn * pderiv j (fun y => gP (tC y) * pderiv i zC y) x *
              (p x * dtrig (betaF (zC x)))| = (4 * |sgn|) *
              (|pderiv j (fun y => gP (tC y) * pderiv i zC y) x| * |p x * dtrig (betaF (zC x))|) := by
            simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
          rw [heq]; exact mul_le_mul_of_nonneg_left this (by positivity)
        have v2 : |-4 * sgn * (gP (tC x) * pderiv i zC x) *
            pderiv j (fun y => p y * dtrig (betaF (zC y))) x| ≤ 4 * |sgn| * (Cg * Cz * Cp1 / radSq x) := by
          have m0 : |pderiv i zC x| * |pderiv j (fun y => p y * dtrig (betaF (zC y))) x| ≤
              Cz * Cp1 / radSq x := by
            rw [← rad_sq, sq, ← div_mul_div_comm]
            exact mul_le_mul ((hzb x hx).2.1 i) (hbp1 x hx j) (abs_nonneg _) (div_nonneg hCz hr.le)
          have m1 : |gP (tC x)| * (|pderiv i zC x| * |pderiv j (fun y => p y * dtrig (betaF (zC y))) x|) ≤
              Cg * (Cz * Cp1 / radSq x) := mul_le_mul (hgb x hx).1 m0 (by positivity) hCg
          have heq : |-4 * sgn * (gP (tC x) * pderiv i zC x) *
              pderiv j (fun y => p y * dtrig (betaF (zC y))) x| = (4 * |sgn|) *
              (|gP (tC x)| * (|pderiv i zC x| * |pderiv j (fun y => p y * dtrig (betaF (zC y))) x|)) := by
            simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
          rw [heq]; exact (mul_le_mul_of_nonneg_left m1 (by positivity)).trans (le_of_eq (by ring))
        exact (abs_add_le _ _).trans ((add_le_add v1 v2).trans (le_of_eq (by ring)))
      rw [hfg, pderiv_add_at (f := fun y => pderiv i tC y * (p y * trig (betaF (zC y))) + pderiv i p y * (tC y * trig (betaF (zC y)))) (g := fun y => (-4 * sgn) * (gP (tC y) * pderiv i zC y) * (p y * dtrig (betaF (zC y)))) ((h1d.mul h2d).add (h3d.mul h4d)) (((hgd.mul h6d).const_mul _).mul h7d) j, pderiv_add_at (f := fun y => pderiv i tC y * (p y * trig (betaF (zC y)))) (g := fun y => pderiv i p y * (tC y * trig (betaF (zC y)))) (h1d.mul h2d) (h3d.mul h4d) j]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3).trans ?_)
      calc Ct * (Cp + Cpt1) / radSq x + Cp * (Ct + Ct1) / radSq x +
              4 * |sgn| * Cg * Cz * (2 * Cp + Cp1) / radSq x
        _ ≤ Cbig / radSq x := by
            rw [← add_div, ← add_div]
            exact div_le_div_of_nonneg_right (by dsimp [Cbig]; linarith) hr2.le
  refine ⟨hmain 𝒢        𝒜        (-1) 𝔓                 𝔒                
      (fun s => by simpa using 𝓩                   s)
      (fun s => by simpa using 𝓦                   s)
      (fun s => ⟨𝒯                   s, 𝒵                   s⟩),
    hmain 𝒜        𝒢        1 𝔒                 𝔓                
      (fun s => by simpa using 𝓦                   s)
      (fun s => by simpa using 𝓩                   s)
      (fun s => ⟨𝒵                   s, 𝒯                   s⟩)⟩

/-- Multiplying a `Homog0` function by `rad` yields bounded first partials and `O(1/rad)` second partials. -/
lemma rad_mul_homog0_bounds {h : (Fin 3 → ℝ) → ℝ} (hh : Homog0 h) :
    (∀ x ∈ offAxis, ContDiffAt ℝ 2 (fun y => rad y * h y) x) ∧
    ∃ C ≥ (0 : ℝ), ∀ x ∈ offAxis,
      |rad x * h x| ≤ C * rad x ∧
      (∀ i, |pderiv i (fun y => rad y * h y) x| ≤ C) ∧
      (∀ i j, |pderiv j (pderiv i (fun y => rad y * h y)) x| ≤ C / rad x) := by
  rcases hh with ⟨hhc, Ch, hCh, hhb⟩
  rcases homog0_unit 0 with ⟨_, Cu0, hCu0, hub0⟩
  rcases homog0_unit 1 with ⟨_, Cu1, hCu1, hub1⟩
  rcases homog0_unit 2 with ⟨_, Cu2, hCu2, hub2⟩
  let Cu := max Cu0 (max Cu1 Cu2)
  have hCu : 0 ≤ Cu := le_trans hCu0 (le_max_left _ _)
  have hub : ∀ x ∈ offAxis, ∀ i j, |pderiv j (fun y => y i / rad y) x| ≤ Cu / rad x := by
    intro x hx i j
    fin_cases i
    · exact ((hub0 x hx).2.1 j).trans (div_le_div_of_nonneg_right (le_max_left _ _) (rad_pos_of_offAxis hx).le)
    · exact ((hub1 x hx).2.1 j).trans (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (rad_pos_of_offAxis hx).le)
    · exact ((hub2 x hx).2.1 j).trans (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (rad_pos_of_offAxis hx).le)
  have hcd : ∀ x ∈ offAxis, ContDiffAt ℝ 2 (fun y => rad y * h y) x := fun x hx =>
    ((contDiffAt_rad (radSq_pos_of_offAxis hx).ne').of_le (WithTop.coe_le_coe.mpr le_top)).mul (hhc x hx)
  have hpd : ∀ i, ∀ x ∈ offAxis,
      pderiv i (fun y => rad y * h y) x = (x i / rad x) * h x + rad x * pderiv i h x := by
    intro i x hx
    have hr2 := (radSq_pos_of_offAxis hx).ne'
    rw [pderiv_mul_at ((contDiffAt_rad hr2).differentiableAt inf_ne_zero)
      ((hhc x hx).differentiableAt (by norm_num)) i, pderiv_rad' hr2]
  refine ⟨hcd, (Cu + 3) * Ch, by positivity, fun x hx => ?_⟩
  have hr := rad_pos_of_offAxis hx
  have hr2 := radSq_pos_of_offAxis hx
  have ⟨h0, h1, h2⟩ := hhb x hx
  have hui : ∀ i, |x i / rad x| ≤ 1 := fun i => by
    rw [abs_div, abs_of_pos hr]; exact (div_le_one hr).mpr (coord_abs_le_rad x i)
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · rw [abs_mul, abs_of_pos hr, mul_comm (rad x)]
    exact mul_le_mul_of_nonneg_right (h0.trans (by nlinarith)) hr.le
  · rw [hpd i x hx]
    have a1 : |(x i / rad x) * h x| ≤ Ch := by
      rw [abs_mul]; exact (mul_le_mul (hui i) h0 (abs_nonneg _) zero_le_one).trans (by simp)
    have a2 : |rad x * pderiv i h x| ≤ Ch := by
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left (h1 i) hr.le).trans (by field_simp [hr.ne']; rfl)
    exact (abs_add_le _ _).trans ((add_le_add a1 a2).trans (by nlinarith))
  · have hev : pderiv i (fun y => rad y * h y) =ᶠ[𝓝 x]
        fun y => (y i / rad y) * h y + rad y * pderiv i h y := by
      filter_upwards [isOpen_offAxis.mem_nhds hx] with y hy using hpd i y hy
    have hfg : pderiv j (pderiv i (fun y => rad y * h y)) x =
        pderiv j (fun y => (y i / rad y) * h y + rad y * pderiv i h y) x := by
      simp [pderiv, hev.fderiv_eq]
    have hud := ((homog0_unit i).1 x hx).differentiableAt (by norm_num)
    have hhd := (hhc x hx).differentiableAt (by norm_num)
    have hrd := (contDiffAt_rad hr2.ne').differentiableAt inf_ne_zero
    have hdhd := (contDiffAt_pderiv (hhc x hx) i).differentiableAt one_ne_zero
    rw [hfg, pderiv_add_at (f := fun y => y i / rad y * h y) (g := fun y => rad y * pderiv i h y) (hud.mul hhd) (hrd.mul hdhd) j,
      pderiv_mul_at hud hhd j, pderiv_mul_at hrd hdhd j, pderiv_rad' hr2.ne']
    have t1 : |pderiv j (fun y => y i / rad y) x * h x| ≤ Cu * Ch / rad x := by
      rw [abs_mul, mul_div_right_comm]; exact mul_le_mul (hub x hx i j) h0 (abs_nonneg _) (div_nonneg hCu hr.le)
    have t2 : |(x i / rad x) * pderiv j h x| ≤ Ch / rad x := by
      rw [abs_mul]; exact (mul_le_mul (hui i) (h1 j) (abs_nonneg _) zero_le_one).trans (by simp)
    have t3 : |(x j / rad x) * pderiv i h x| ≤ Ch / rad x := by
      rw [abs_mul]; exact (mul_le_mul (hui j) (h1 i) (abs_nonneg _) zero_le_one).trans (by simp)
    have t4 : |rad x * pderiv j (pderiv i h) x| ≤ Ch / rad x := by
      rw [abs_mul, abs_of_pos hr]
      calc rad x * |pderiv j (pderiv i h) x|
          ≤ rad x * (Ch / radSq x) := mul_le_mul_of_nonneg_left (h2 i j) hr.le
        _ = Ch / rad x := by rw [← rad_sq]; field_simp [hr.ne']
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ Cu * Ch / rad x + Ch / rad x + (Ch / rad x + Ch / rad x) :=
          add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2))
            ((abs_add_le _ _).trans (add_le_add t3 t4))
      _ = (Cu + 3) * Ch / rad x := by ring

/-- The unit-sphere profile `Ψ(x / ‖x‖) : ℝ³ → ℝ⁵`. -/
noncomputable def psiF (x : Fin 3 → ℝ) : Fin 5 → ℝ :=
  let t := tC x
  let z := zC x
  let w0 := x 0 / rad x
  let w1 := x 1 / rad x
  let su := 𝒥         (uP t)
  let ca := 𝒢        (alphaF z)
  let sa := 𝒜        (alphaF z)
  let cb := 𝒢        (betaF z)
  let sb := 𝒜        (betaF z)
  let p0 := w0 ^ 2 - w1 ^ 2
  let p1 := 2 * w0 * w1
  ![su * (w0 * ca - w1 * sa),
    su * (w0 * sa + w1 * ca),
    (1 / 4 : ℝ) * (t * p0 * cb - t * p1 * sb),
    (1 / 4 : ℝ) * (t * p0 * sb + t * p1 * cb),
    𝒥         (vP t)]

/-- The 1-homogeneous isometric cone `F : ℝ³ → ℝ⁵`. -/
noncomputable def coneF (x : Fin 3 → ℝ) : Fin 5 → ℝ := fun a => rad x * psiF x a

lemma homog0_psiF (a : Fin 5) : Homog0 (fun x => psiF x a) := by
  have hw0 := homog0_unit 0
  have hw1 := homog0_unit 1
  have hp0 : Homog0 (fun x => (x 0 / rad x) ^ 2 - (x 1 / rad x) ^ 2) := by
    simpa [sq] using homog0_sub (homog0_mul hw0 hw0) (homog0_mul hw1 hw1)
  have hp1 : Homog0 (fun x => 2 * (x 0 / rad x) * (x 1 / rad x)) :=
    homog0_mul (homog0_mul (homog0_const 2) hw0) hw1
  have hp0_le : ∀ x ∈ offAxis, |(x 0 / rad x) ^ 2 - (x 1 / rad x) ^ 2| ≤ tC x := by
    intro x hx
    have heq : tC x = (x 0 / rad x) ^ 2 + (x 1 / rad x) ^ 2 := by
      unfold tC rhoSq; rw [div_pow, div_pow, rad_sq]; ring
    rw [heq, abs_le]; constructor <;> nlinarith [sq_nonneg (x 0 / rad x), sq_nonneg (x 1 / rad x)]
  have hp1_le : ∀ x ∈ offAxis, |2 * (x 0 / rad x) * (x 1 / rad x)| ≤ tC x := by
    intro x hx
    have heq : tC x = (x 0 / rad x) ^ 2 + (x 1 / rad x) ^ 2 := by
      unfold tC rhoSq; rw [div_pow, div_pow, rad_sq]; ring
    rw [heq, abs_le]
    constructor <;> nlinarith [sq_nonneg (x 0 / rad x - x 1 / rad x), sq_nonneg (x 0 / rad x + x 1 / rad x)]
  fin_cases a
  · exact homog0_mul homog0_sqrt_uP
      (homog0_sub (homog0_mul hw0 homog0_cos_alpha) (homog0_mul hw1 homog0_sin_alpha))
  · exact homog0_mul homog0_sqrt_uP
      (homog0_add (homog0_mul hw0 homog0_sin_alpha) (homog0_mul hw1 homog0_cos_alpha))
  · exact homog0_mul (homog0_const (1 / 4))
      (homog0_sub (homog0_tC_mul_trig_beta hp0 hp0_le).1 (homog0_tC_mul_trig_beta hp1 hp1_le).2)
  · exact homog0_mul (homog0_const (1 / 4))
      (homog0_add (homog0_tC_mul_trig_beta hp0 hp0_le).2 (homog0_tC_mul_trig_beta hp1 hp1_le).1)
  · exact homog0_sqrt_vP

/-- Pole value of the Jacobian along the `z`-axis (`x 0 = x 1 = 0, x 2 ≠ 0`). -/
noncomputable def poleJ (s : ℝ) : Matrix (Fin 5) (Fin 3) ℝ :=
  𝔞         ![
    ![𝒢        (alphaF s), -𝒜        (alphaF s), 0],
    ![𝒜        (alphaF s),  𝒢        (alphaF s), 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, s]]

open Classical in
/-- Explicit Jacobian `J : ℝ³ → ℝ^{5×3}` of `coneF`, continuous on `ℝ³ \ {0}`. -/
def coneJ (x : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 3) ℝ :=
  if x ∈ offAxis then fun a i => pderiv i (fun y => coneF y a) x
  else if 0 < x 2 then poleJ 1
  else if x 2 < 0 then poleJ (-1)
  else 0

/-- Ambient `SO(2) × SO(2) × {1}` rotation on `ℝ⁵`. -/
noncomputable def rot5 (ψ1 ψ2 : ℝ) (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![v 0 * 𝒢        ψ1 - v 1 * 𝒜        ψ1,
    v 0 * 𝒜        ψ1 + v 1 * 𝒢        ψ1,
    v 2 * 𝒢        ψ2 - v 3 * 𝒜        ψ2,
    v 2 * 𝒜        ψ2 + v 3 * 𝒢        ψ2,
    v 4]

lemma dot5_rot5 (ψ1 ψ2 : ℝ) (v w : Fin 5 → ℝ) :
    (∑ a : Fin 5, rot5 ψ1 ψ2 v a * rot5 ψ1 ψ2 w a) = ∑ a : Fin 5, v a * w a := by
  simp only [Fin.sum_univ_five, rot5, 𝒲                   , 𝒳                  ,
    𝓌              ]
  have h1 := 𝒷                      ψ1
  have h2 := 𝒷                      ψ2
  linear_combination (v 0 * w 0 + v 1 * w 1) * h1 + (v 2 * w 2 + v 3 * w 3) * h2

/-- Spherical coordinates map `(r, θ, φ) ↦ r (sin θ cos φ, sin θ sin φ, cos θ)`. -/
noncomputable def sphPt (r θ φ : ℝ) : Fin 3 → ℝ :=
  ![r * 𝒜        θ * 𝒢        φ, r * 𝒜        θ * 𝒜        φ, r * 𝒢        θ]

lemma sphPt_mem_offAxis {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    sphPt r θ φ ∈ offAxis := by
  have hs : 0 < 𝒜        θ := 𝒽                            hθ.1 hθ.2
  unfold offAxis rhoSq sphPt
  simp only [mem_ofPred_eq, 𝒲                   , 𝒳                  ]
  have : (r * 𝒜        θ * 𝒢        φ) ^ 2 + (r * 𝒜        θ * 𝒜        φ) ^ 2 =
      (r * 𝒜        θ) ^ 2 := by
    linear_combination (r * 𝒜        θ) ^ 2 * 𝒷                      φ
  rw [this]; positivity

lemma rad_sphPt {r θ : ℝ} (hr : 0 < r) (φ : ℝ) : rad (sphPt r θ φ) = r := by
  unfold rad radSq sphPt
  have : (r * 𝒜        θ * 𝒢        φ) ^ 2 + (r * 𝒜        θ * 𝒜        φ) ^ 2 +
      (r * 𝒢        θ) ^ 2 = r ^ 2 := by
    have h1 := 𝒷                      φ
    have h2 := 𝓘                      θ
    linear_combination (r * 𝒜        θ) ^ 2 * h1 + r ^ 2 * h2
  simp only [𝒲                   , 𝒳                  , 𝓌              ]
  rw [this, 𝓥            hr.le]

lemma tC_sphPt {r θ : ℝ} (hr : 0 < r) (φ : ℝ) : tC (sphPt r θ φ) = 𝒜        θ ^ 2 := by
  unfold tC rhoSq
  rw [← rad_sq, rad_sphPt hr]
  simp only [sphPt, 𝒲                   , 𝒳                  ]
  have h1 := 𝒷                      φ
  field_simp [hr.ne']
  linear_combination 𝒜        θ ^ 2 * h1

lemma zC_sphPt {r θ : ℝ} (hr : 0 < r) (φ : ℝ) : zC (sphPt r θ φ) = 𝒢        θ := by
  unfold zC; rw [rad_sphPt hr]; simp [sphPt]; field_simp [hr.ne']

/-- Unrotated tangent basis `e0, e1, e2` along the meridian `φ = 0` for `θ ∈ (0, π)`. -/
noncomputable def merE0 (θ : ℝ) : Fin 5 → ℝ :=
  let s := 𝒜        θ
  let t := s ^ 2
  ![s * 𝒥         (uP t), 0, t ^ 2 / 4, 0, 𝒥         (vP t)]

noncomputable def merPhat (θ : ℝ) : Fin 5 → ℝ :=
  let s := 𝒜        θ
  let t := s ^ 2
  let nf := 𝒥         (tfP t)
  ![(1 - t ^ 3) / (𝒥         (uP t) * nf), 0, s ^ 3 / nf, 0,
    -(s * (1 - 3 * t ^ 3 / 4)) / (𝒥         (vP t) * nf)]

noncomputable def merE1 (θ : ℝ) : Fin 5 → ℝ :=
  let s := 𝒜        θ
  let z := 𝒢        θ
  let t := s ^ 2
  ![z * (1 - t ^ 3) / 𝒥         (uP t),
    -(1 / 2 : ℝ) * s ^ 6 * gP t / 𝒥         (uP t),
    z * s ^ 3,
    s ^ 3 * gP t,
    -(z * s * (1 - 3 * t ^ 3 / 4)) / 𝒥         (vP t)]

noncomputable def merE2 (θ : ℝ) : Fin 5 → ℝ :=
  let s := 𝒜        θ
  let t := s ^ 2
  ![0, 𝒥         (uP t), 0, s ^ 3 / 2, 0]

lemma coneF_sphPt {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    coneF (sphPt r θ φ) = fun a =>
      r * rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ)) (merE0 θ) a := by
  have hs : 0 < 𝒜        θ := 𝒽                            hθ.1 hθ.2
  ext a
  simp only [coneF, psiF, rad_sphPt hr, tC_sphPt hr, zC_sphPt hr, rot5, merE0]
  have hw0 : sphPt r θ φ 0 / r = 𝒜        θ * 𝒢        φ := by simp [sphPt]; field_simp [hr.ne']
  have hw1 : sphPt r θ φ 1 / r = 𝒜        θ * 𝒜        φ := by simp [sphPt]; field_simp [hr.ne']
  rw [hw0, hw1]
  fin_cases a <;>
    simp only [Fin.isValue, 𝒲                   , 𝒳                  , 𝓌              ,
      𝔂           , 𝔁           , 𝔑                , 𝔘               ] <;> ring

lemma merE_orthonormal {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    let E : Fin 3 → Fin 5 → ℝ := ![merE0 θ, merE1 θ, merE2 θ]
    ∀ i j : Fin 3, (∑ a : Fin 5, E i a * E j a) = if i = j then 1 else 0 := by
  have hs : 0 < 𝒜        θ := 𝒽                            hθ.1 hθ.2
  have ht0 : 0 ≤ 𝒜        θ ^ 2 := sq_nonneg _
  have ht1 : 𝒜        θ ^ 2 ≤ 1 := 𝓊                  θ
  have hu : 0 < uP (𝒜        θ ^ 2) := by linarith [(uP_bounds ht0 ht1).1]
  have hv : 0 < vP (𝒜        θ ^ 2) := by linarith [(vP_bounds ht0 ht1).1]
  have hq : 0 ≤ qP (𝒜        θ ^ 2) := by linarith [(qP_bounds ht0 ht1).1]
  have hsu : 𝒥         (uP (𝒜        θ ^ 2)) ^ 2 = uP (𝒜        θ ^ 2) := 𝒿            hu.le
  have hsv : 𝒥         (vP (𝒜        θ ^ 2)) ^ 2 = vP (𝒜        θ ^ 2) := 𝒿            hv.le
  have hsg : gP (𝒜        θ ^ 2) ^ 2 = qP (𝒜        θ ^ 2) / vP (𝒜        θ ^ 2) :=
    𝒿            (div_nonneg hq hv.le)
  have hcs : 𝒢        θ ^ 2 = 1 - 𝒜        θ ^ 2 := by linarith [𝓘                      θ]
  have hsu0 : 𝒥         (uP (𝒜        θ ^ 2)) ≠ 0 := (𝒾.mpr             hu).ne'
  have hsv0 : 𝒥         (vP (𝒜        θ ^ 2)) ≠ 0 := (𝒾.mpr             hv).ne'
  intro E i j
  have h1 : (𝒜        θ * 𝒥         (uP (𝒜        θ ^ 2))) ^ 2 +
      ((𝒜        θ ^ 2) ^ 2 / 4) ^ 2 + 𝒥         (vP (𝒜        θ ^ 2)) ^ 2 = 1 := by
    rw [mul_pow, hsu, hsv]; unfold uP vP; ring
  have h2 : (𝒢        θ * (1 - (𝒜        θ ^ 2) ^ 3) / 𝒥         (uP (𝒜        θ ^ 2))) ^ 2 +
      (-(1 / 2 : ℝ) * 𝒜        θ ^ 6 * gP (𝒜        θ ^ 2) / 𝒥         (uP (𝒜        θ ^ 2))) ^ 2 +
      (𝒢        θ * 𝒜        θ ^ 3) ^ 2 + (𝒜        θ ^ 3 * gP (𝒜        θ ^ 2)) ^ 2 +
      (-(𝒢        θ * 𝒜        θ * (1 - 3 * (𝒜        θ ^ 2) ^ 3 / 4)) /
        𝒥         (vP (𝒜        θ ^ 2))) ^ 2 = 1 := by
    have hu0 := hu.ne'; have hv0 := hv.ne'
    simp only [div_pow, mul_pow, hsu, hsv, hsg, hcs]
    have hqeq : (𝒢        θ ^ 2 * (1 - (𝒜        θ ^ 2) ^ 3) ^ 2 / uP (𝒜        θ ^ 2) +
        (1 / 4 : ℝ) * 𝒜        θ ^ 12 * (qP (𝒜        θ ^ 2) / vP (𝒜        θ ^ 2)) / uP (𝒜        θ ^ 2) +
        𝒢        θ ^ 2 * 𝒜        θ ^ 6 + 𝒜        θ ^ 6 * (qP (𝒜        θ ^ 2) / vP (𝒜        θ ^ 2)) +
        𝒢        θ ^ 2 * 𝒜        θ ^ 2 * (1 - 3 * (𝒜        θ ^ 2) ^ 3 / 4) ^ 2 / vP (𝒜        θ ^ 2)) = 1 := by
      rw [hcs, ← sub_eq_zero]
      have : (1 - 𝒜        θ ^ 2) * (1 - (𝒜        θ ^ 2) ^ 3) ^ 2 / uP (𝒜        θ ^ 2) +
          (1 / 4 : ℝ) * 𝒜        θ ^ 12 * (qP (𝒜        θ ^ 2) / vP (𝒜        θ ^ 2)) / uP (𝒜        θ ^ 2) +
          (1 - 𝒜        θ ^ 2) * 𝒜        θ ^ 6 + 𝒜        θ ^ 6 * (qP (𝒜        θ ^ 2) / vP (𝒜        θ ^ 2)) +
          (1 - 𝒜        θ ^ 2) * 𝒜        θ ^ 2 * (1 - 3 * (𝒜        θ ^ 2) ^ 3 / 4) ^ 2 / vP (𝒜        θ ^ 2) - 1 =
          ((1 - 𝒜        θ ^ 2) * (1 - (𝒜        θ ^ 2) ^ 3) ^ 2 * vP (𝒜        θ ^ 2) +
           (1 / 4 : ℝ) * 𝒜        θ ^ 12 * qP (𝒜        θ ^ 2) +
           (1 - 𝒜        θ ^ 2) * 𝒜        θ ^ 6 * uP (𝒜        θ ^ 2) * vP (𝒜        θ ^ 2) +
           𝒜        θ ^ 6 * qP (𝒜        θ ^ 2) * uP (𝒜        θ ^ 2) +
           (1 - 𝒜        θ ^ 2) * 𝒜        θ ^ 2 * (1 - 3 * (𝒜        θ ^ 2) ^ 3 / 4) ^ 2 * uP (𝒜        θ ^ 2) -
           uP (𝒜        θ ^ 2) * vP (𝒜        θ ^ 2)) / (uP (𝒜        θ ^ 2) * vP (𝒜        θ ^ 2)) := by
        field_simp [hu0, hv0]
      rw [this, div_eq_zero_iff]; left; unfold uP vP qP; ring
    rw [← hcs]; convert hqeq using 1; ring
  have h3 : 𝒥         (uP (𝒜        θ ^ 2)) ^ 2 + (𝒜        θ ^ 3 / 2) ^ 2 = 1 := by
    rw [hsu]; unfold uP; ring
  have h01 : 𝒜        θ * 𝒥         (uP (𝒜        θ ^ 2)) *
      (𝒢        θ * (1 - (𝒜        θ ^ 2) ^ 3) / 𝒥         (uP (𝒜        θ ^ 2))) +
      (𝒜        θ ^ 2) ^ 2 / 4 * (𝒢        θ * 𝒜        θ ^ 3) +
      𝒥         (vP (𝒜        θ ^ 2)) *
      (-(𝒢        θ * 𝒜        θ * (1 - 3 * (𝒜        θ ^ 2) ^ 3 / 4)) /
        𝒥         (vP (𝒜        θ ^ 2))) = 0 := by
    field_simp [hsu0, hsv0]; ring
  have h12 : -(1 / 2 : ℝ) * 𝒜        θ ^ 6 * gP (𝒜        θ ^ 2) /
      𝒥         (uP (𝒜        θ ^ 2)) * 𝒥         (uP (𝒜        θ ^ 2)) +
      𝒜        θ ^ 3 * gP (𝒜        θ ^ 2) * (𝒜        θ ^ 3 / 2) = 0 := by
    rw [div_mul_cancel₀ _ hsu0]; ring
  fin_cases i <;> fin_cases j <;>
    (dsimp [E, merE0, merE1, merE2]; simp only [Fin.sum_univ_five, Fin.isValue,
      𝒲                   , 𝒳                  , 𝓌              ])
  · linarith [h1]
  · linarith [h01]
  · ring
  · linarith [h01]
  · linarith [h2]
  · linarith [h12]
  · ring
  · linarith [h12]
  · linarith [h3]

private lemma coneJ_mulVec_of_curve {x : Fin 3 → ℝ} (hx : x ∈ offAxis)
    (γ : ℝ → Fin 3 → ℝ) (v : Fin 3 → ℝ) (t0 : ℝ) (w : Fin 5 → ℝ)
    (hγ0 : γ t0 = x) (hdγ : HasDerivAt γ v t0)
    (hdw : ∀ a, HasDerivAt (fun s => coneF (γ s) a) (w a) t0) :
    (coneJ x).mulVec v = w := by
  ext a
  have hdiff : DifferentiableAt ℝ (fun y => coneF y a) x :=
    ((rad_mul_homog0_bounds (homog0_psiF a)).1 x hx).differentiableAt (by norm_num)
  have hcomp : HasDerivAt (fun s => coneF (γ s) a) (fderiv ℝ (fun y => coneF y a) x v) t0 := by
    have hf0 := hdiff.hasFDerivAt; rw [← hγ0] at hf0
    simpa only [𝓓                , hγ0] using hf0.comp_hasDerivAt t0 hdγ
  have heq := hcomp.unique (hdw a)
  have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
    ext i; simp only [𝔶               , Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, 𝕴                , 𝓒              , ↓reduceIte]
  have hfv : fderiv ℝ (fun y => coneF y a) x v =
      ∑ i : Fin 3, v i * pderiv i (fun y => coneF y a) x := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, pderiv]
  rw [← heq, hfv]
  simp only [coneJ, hx, ↓reduceIte, 𝓣            , dotProduct, mul_comm]

private lemma hasDerivAt_rot5 (f1 f2 : ℝ → ℝ) (d1 d2 : ℝ) (V : ℝ → Fin 5 → ℝ)
    (dV : Fin 5 → ℝ) (t0 : ℝ)
    (hf1 : HasDerivAt f1 d1 t0) (hf2 : HasDerivAt f2 d2 t0)
    (hV : ∀ a, HasDerivAt (fun s => V s a) (dV a) t0) (a : Fin 5) :
    HasDerivAt (fun s => rot5 (f1 s) (f2 s) (V s) a)
      (rot5 (f1 t0) (f2 t0)
        ![dV 0 - d1 * V t0 1, dV 1 + d1 * V t0 0,
          dV 2 - d2 * V t0 3, dV 3 + d2 * V t0 2, dV 4] a) t0 := by
  have hc1 := hf1.cos; have hs1 := hf1.sin
  have hc2 := hf2.cos; have hs2 := hf2.sin
  fin_cases a
  · dsimp [rot5]; exact (((hV 0).mul hc1).sub ((hV 1).mul hs1)).congr_deriv (by ring)
  · dsimp [rot5]; exact (((hV 0).mul hs1).add ((hV 1).mul hc1)).congr_deriv (by ring)
  · dsimp [rot5]; exact (((hV 2).mul hc2).sub ((hV 3).mul hs2)).congr_deriv (by ring)
  · dsimp [rot5]; exact (((hV 2).mul hs2).add ((hV 3).mul hc2)).congr_deriv (by ring)
  · exact hV 4

private lemma hasDerivAt_merE0 (θ : ℝ) (a : Fin 5) :
    HasDerivAt (fun s => merE0 s a)
      (![𝒢        θ * (1 - (𝒜        θ ^ 2) ^ 3) / 𝒥         (uP (𝒜        θ ^ 2)), 0,
         𝒢        θ * 𝒜        θ ^ 3, 0,
         -(𝒢        θ * 𝒜        θ * (1 - 3 * (𝒜        θ ^ 2) ^ 3 / 4)) /
           𝒥         (vP (𝒜        θ ^ 2))] a) θ := by
  have ht0 : 0 ≤ 𝒜        θ ^ 2 := sq_nonneg _
  have ht1 : 𝒜        θ ^ 2 ≤ 1 := 𝓊                  θ
  have hu : 0 < uP (𝒜        θ ^ 2) := by linarith only [(uP_bounds ht0 ht1).1]
  have hv : 0 < vP (𝒜        θ ^ 2) := by linarith only [(vP_bounds ht0 ht1).1]
  have hdt : HasDerivAt (fun s => 𝒜        s ^ 2) (2 * 𝒜        θ * 𝒢        θ) θ :=
    ((𝓦                   θ).pow 2).congr_deriv (by ring)
  have hdu : HasDerivAt (fun s => uP (𝒜        s ^ 2))
      (-(3 / 2) * (𝒜        θ ^ 2) ^ 2 * 𝒜        θ * 𝒢        θ) θ := by
    unfold uP
    exact ((hasDerivAt_const θ (1 : ℝ)).sub ((hdt.pow 3).div_const 4)).congr_deriv (by ring)
  have hdv : HasDerivAt (fun s => vP (𝒜        s ^ 2))
      (-2 * 𝒜        θ * 𝒢        θ * (1 - 3 * (𝒜        θ ^ 2) ^ 3 / 4)) θ := by
    unfold vP
    exact (((hasDerivAt_const θ (1 : ℝ)).sub hdt).add
      (((hdt.pow 4).const_mul 3).div_const 16)).congr_deriv (by ring)
  fin_cases a
  · dsimp [merE0]; refine ((𝓦                   θ).mul (hdu.sqrt hu.ne')).congr_deriv ?_
    have hsu0 : 𝒥         (uP (𝒜        θ ^ 2)) ≠ 0 := (𝒾.mpr             hu).ne'
    field_simp [hsu0]; rw [𝒿            hu.le]; unfold uP; ring
  · exact hasDerivAt_const θ (0 : ℝ)
  · dsimp [merE0]; exact ((hdt.pow 2).div_const 4).congr_deriv (by ring)
  · exact hasDerivAt_const θ (0 : ℝ)
  · dsimp [merE0]; refine (hdv.sqrt hv.ne').congr_deriv ?_
    have hsv0 : 𝒥         (vP (𝒜        θ ^ 2)) ≠ 0 := (𝒾.mpr             hv).ne'
    field_simp [hsv0]

lemma coneJ_mulVec_sph {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    let x := sphPt r θ φ
    let ψ1 := φ + alphaF (𝒢        θ)
    let ψ2 := 2 * φ + betaF (𝒢        θ)
    let er : Fin 3 → ℝ := ![𝒜        θ * 𝒢        φ, 𝒜        θ * 𝒜        φ, 𝒢        θ]
    let eθ : Fin 3 → ℝ := ![𝒢        θ * 𝒢        φ, 𝒢        θ * 𝒜        φ, -𝒜        θ]
    let eφ : Fin 3 → ℝ := ![-𝒜        φ, 𝒢        φ, 0]
    (coneJ x).mulVec er = rot5 ψ1 ψ2 (merE0 θ) ∧
    (coneJ x).mulVec eθ = rot5 ψ1 ψ2 (merE1 θ) ∧
    (coneJ x).mulVec eφ = rot5 ψ1 ψ2 (merE2 θ) := by
  intro x ψ1 ψ2 er eθ eφ
  have hx : x ∈ offAxis := sphPt_mem_offAxis hr hθ φ
  have hs : 0 < 𝒜        θ := 𝒽                            hθ.1 hθ.2
  have hz : 𝒢        θ ∈ Ioo (-1 : ℝ) 1 := by
    have : 𝒢        θ ^ 2 < 1 := by nlinarith [𝓘                      θ, sq_pos_of_pos hs]
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨?_, ?_, ?_⟩
  · refine coneJ_mulVec_of_curve hx (fun s => sphPt s θ φ) er r (rot5 ψ1 ψ2 (merE0 θ)) rfl ?_ fun a => ?_
    · rw [hasDerivAt_pi]; intro i; fin_cases i
      · dsimp [sphPt, er]
        exact (((hasDerivAt_id' r).mul_const (𝒜        θ)).mul_const (𝒢        φ)).congr_deriv (by ring)
      · dsimp [sphPt, er]
        exact (((hasDerivAt_id' r).mul_const (𝒜        θ)).mul_const (𝒜        φ)).congr_deriv (by ring)
      · dsimp [sphPt, er]
        exact ((hasDerivAt_id' r).mul_const (𝒢        θ)).congr_deriv (by ring)
    · have hev : (fun s => coneF (sphPt s θ φ) a) =ᶠ[𝓝 r]
          fun s => s * rot5 ψ1 ψ2 (merE0 θ) a := by
        filter_upwards [lt_mem_nhds hr] with s hs' using congr_fun (coneF_sphPt hs' hθ φ) a
      exact ((by exact ((hasDerivAt_id' r).mul_const (rot5 ψ1 ψ2 (merE0 θ) a)).congr_deriv (by ring) :
        HasDerivAt (fun s => s * rot5 ψ1 ψ2 (merE0 θ) a) _ r)).congr_of_eventuallyEq hev
  · have hdγ : HasDerivAt (fun s => sphPt r s φ) (r • eθ) θ := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · dsimp [sphPt, eθ]
        exact (((𝓦                   θ).const_mul r).mul_const (𝒢        φ)).congr_deriv (by ring)
      · dsimp [sphPt, eθ]
        exact (((𝓦                   θ).const_mul r).mul_const (𝒜        φ)).congr_deriv (by ring)
      · dsimp [sphPt, eθ]
        simpa [mul_comm] using (𝓩                   θ).const_mul r
    have ht0 : 0 ≤ 𝒜        θ ^ 2 := sq_nonneg _
    have ht1 : 𝒜        θ ^ 2 ≤ 1 := 𝓊                  θ
    have hu : 0 < uP (𝒜        θ ^ 2) := by linarith [(uP_bounds ht0 ht1).1]
    have hv : 0 < vP (𝒜        θ ^ 2) := by linarith [(vP_bounds ht0 ht1).1]
    have hd1 : HasDerivAt (fun s => φ + alphaF (𝒢        s)) (-𝒜        θ * alpD (𝒢        θ)) θ := by
      exact ((HasDerivAt.comp θ (hasDerivAt_alphaF hz) (𝓩                   θ)).const_add φ).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s => 2 * φ + betaF (𝒢        s)) (-𝒜        θ * betD (𝒢        θ)) θ := by
      exact ((HasDerivAt.comp θ (hasDerivAt_betaF hz) (𝓩                   θ)).const_add (2 * φ)).congr_deriv (by ring)
    have hsin_sq : 1 - 𝒢        θ ^ 2 = 𝒜        θ ^ 2 := by linarith [𝓘                      θ]
    have hdV := hasDerivAt_merE0 θ
    have hres := coneJ_mulVec_of_curve hx (fun s => sphPt r s φ) (r • eθ) θ (r • rot5 ψ1 ψ2 (merE1 θ)) rfl hdγ fun a => by
      have hev : (fun s => coneF (sphPt r s φ) a) =ᶠ[𝓝 θ]
          fun s => r * rot5 (φ + alphaF (𝒢        s)) (2 * φ + betaF (𝒢        s)) (merE0 s) a := by
        filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs' using congr_fun (coneF_sphPt hr hs' φ) a
      have hvec : (![𝒢        θ * (1 - (𝒜        θ ^ 2) ^ 3) / 𝒥         (uP (𝒜        θ ^ 2)) -
            (-𝒜        θ * alpD (𝒢        θ)) * merE0 θ 1,
          0 + (-𝒜        θ * alpD (𝒢        θ)) * merE0 θ 0,
          𝒢        θ * 𝒜        θ ^ 3 - (-𝒜        θ * betD (𝒢        θ)) * merE0 θ 3,
          0 + (-𝒜        θ * betD (𝒢        θ)) * merE0 θ 2,
          -(𝒢        θ * 𝒜        θ * (1 - 3 * (𝒜        θ ^ 2) ^ 3 / 4)) /
            𝒥         (vP (𝒜        θ ^ 2))] : Fin 5 → ℝ) = merE1 θ := by
        have hsu0 : 𝒥         (uP (𝒜        θ ^ 2)) ≠ 0 := (𝒾.mpr             hu).ne'
        have hsu2 : 𝒥         (uP (𝒜        θ ^ 2)) ^ 2 = uP (𝒜        θ ^ 2) := 𝒿            hu.le
        ext b; fin_cases b <;> dsimp [merE0, merE1, alpD, betD] <;>
          try rw [hsin_sq]
        · ring
        · rw [eq_div_iff hsu0]
          have hsq' : 𝒥         (uP (𝒜        θ ^ 2)) * 𝒥         (uP (𝒜        θ ^ 2)) = uP (𝒜        θ ^ 2) :=
            𝔴                  hu.le
          calc (0 + -𝒜        θ * (1 / 2 * (𝒜        θ ^ 2) ^ 2 * gP (𝒜        θ ^ 2) / uP (𝒜        θ ^ 2)) *
                (𝒜        θ * 𝒥         (uP (𝒜        θ ^ 2)))) * 𝒥         (uP (𝒜        θ ^ 2))
              = -(1 / 2) * 𝒜        θ ^ 6 * gP (𝒜        θ ^ 2) *
                ((𝒥         (uP (𝒜        θ ^ 2)) * 𝒥         (uP (𝒜        θ ^ 2))) / uP (𝒜        θ ^ 2)) := by ring
            _ = -(1 / 2) * 𝒜        θ ^ 6 * gP (𝒜        θ ^ 2) := by rw [hsq', div_self hu.ne', mul_one]
        · ring
        · have hs2 : 𝒜        θ ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
          have : 0 + -𝒜        θ * (-4 * gP (𝒜        θ ^ 2) / 𝒜        θ ^ 2) *
              ((𝒜        θ ^ 2) ^ 2 / 4) = 𝒜        θ ^ 3 * gP (𝒜        θ ^ 2) := by
            field_simp [hs2]; ring
          exact this
      refine ((hasDerivAt_rot5 _ _ _ _ merE0 _ θ hd1 hd2 hdV a).const_mul r).congr_deriv ?_ |>.congr_of_eventuallyEq hev
      dsimp only [Pi.smul_apply, smul_eq_mul]; congr 2
    rw [𝔲                 ] at hres
    exact smul_right_injective _ hr.ne' hres
  · have hdγ : HasDerivAt (fun s => sphPt r θ s) ((r * 𝒜        θ) • eφ) φ := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · dsimp [sphPt, eφ]
        exact ((𝓩                   φ).const_mul (r * 𝒜        θ)).congr_deriv (by ring)
      · dsimp [sphPt, eφ]
        exact ((𝓦                   φ).const_mul (r * 𝒜        θ)).congr_deriv (by ring)
      · dsimp [sphPt, eφ]
        simpa using hasDerivAt_const φ (r * 𝒢        θ)
    have hres := coneJ_mulVec_of_curve hx (fun s => sphPt r θ s) ((r * 𝒜        θ) • eφ) φ
        ((r * 𝒜        θ) • rot5 ψ1 ψ2 (merE2 θ)) rfl hdγ fun a => by
      have heq : (fun s => coneF (sphPt r θ s) a) =
          fun s => r * rot5 (s + alphaF (𝒢        θ)) (2 * s + betaF (𝒢        θ)) (merE0 θ) a := by
        ext s; exact congr_fun (coneF_sphPt hr hθ s) a
      rw [heq]
      have hd1 : HasDerivAt (fun s => s + alphaF (𝒢        θ)) 1 φ :=
        (hasDerivAt_id' φ).add_const _
      have hd2 : HasDerivAt (fun s => 2 * s + betaF (𝒢        θ)) 2 φ := by
        exact (((hasDerivAt_id' φ).const_mul (2 : ℝ)).add_const (betaF (𝒢        θ))).congr_deriv (by ring)
      have hd0 := (hasDerivAt_rot5 _ _ 1 2 (fun _ => merE0 θ) 0 φ hd1 hd2
        (fun b => hasDerivAt_const φ (merE0 θ b)) a).const_mul r
      refine hd0.congr_deriv ?_
      have hvec : (![(0 : ℝ) - 1 * merE0 θ 1, 0 + 1 * merE0 θ 0,
          0 - 2 * merE0 θ 3, 0 + 2 * merE0 θ 2, 0] : Fin 5 → ℝ) =
          fun b => 𝒜        θ * merE2 θ b := by
        ext b; fin_cases b <;> (dsimp [merE0, merE2]; ring)
      have hrot_eq : ∀ b, rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ))
          ![(0 : ℝ) - 1 * merE0 θ 1, 0 + 1 * merE0 θ 0, 0 - 2 * merE0 θ 3, 0 + 2 * merE0 θ 2, 0] b =
          𝒜        θ * rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ)) (merE2 θ) b := by
        intro b; rw [hvec]; fin_cases b <;> dsimp [rot5] <;> ring
      dsimp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, ψ1, ψ2]
      rw [hrot_eq a]; ring
    rw [𝔲                 ] at hres
    exact smul_right_injective _ (mul_pos hr hs).ne' hres

/-- Every point of `offAxis` has spherical coordinates `(r, θ, φ)` with `r > 0, θ ∈ (0, π)`. -/
lemma exists_sphPt_of_offAxis {x : Fin 3 → ℝ} (hx : x ∈ offAxis) :
    ∃ r > 0, ∃ θ ∈ Ioo 0 Real.pi, ∃ φ : ℝ, sphPt r θ φ = x := by
  refine ⟨rad x, rad_pos_of_offAxis hx, 𝓬           (zC x), ?_,
    𝔐           (⟨x 0, x 1⟩ : ℂ), ?_⟩
  · have hz := zC_mem_Ioo hx
    exact ⟨𝖙.mpr               hz.2, 𝖚.mpr                 hz.1⟩
  · have hr := rad_pos_of_offAxis hx
    have hz := zC_mem_Ioo hx
    have hc : 𝒢        (𝓬           (zC x)) = zC x := 𝖕               hz.1.le hz.2.le
    have hs : 𝒜        (𝓬           (zC x)) = 𝒥         (rhoSq x) / rad x := by
      rw [𝖉              , ← tC_eq_one_sub_zC_sq hx]
      unfold tC; rw [𝖅             (by unfold rhoSq; positivity), ← rad_sq, 𝓥            hr.le]
    have hrho : 0 < 𝒥         (rhoSq x) :=
      𝒾.mpr             (lt_of_le_of_ne (by unfold rhoSq; positivity) (Ne.symm hx))
    have hnorm : ‖(⟨x 0, x 1⟩ : ℂ)‖ = 𝒥         (rhoSq x) := by
      rw [𝕡               , 𝕣                ]; unfold rhoSq; ring_nf
    have hcos := 𝕠                        (⟨x 0, x 1⟩ : ℂ)
    have hsin := 𝕟                        (⟨x 0, x 1⟩ : ℂ)
    rw [hnorm] at hcos hsin
    ext i; fin_cases i <;> dsimp [sphPt]
    · rw [hs, mul_div_cancel₀ _ hr.ne']; exact hcos
    · rw [hs, mul_div_cancel₀ _ hr.ne']; exact hsin
    · rw [hc]; unfold zC; exact mul_div_cancel₀ _ hr.ne'

def sphBasis (θ φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  𝔞         ![
    ![𝒜        θ * 𝒢        φ, 𝒢        θ * 𝒢        φ, -𝒜        φ],
    ![𝒜        θ * 𝒜        φ, 𝒢        θ * 𝒜        φ,  𝒢        φ],
    ![𝒢        θ,             -𝒜        θ,               0]]

lemma sphBasis_mul_transpose (θ φ : ℝ) : sphBasis θ φ * (sphBasis θ φ)ᵀ = 1 := by
  have hcφ := 𝒷                      φ
  have hcθ := 𝓘                      θ
  ext i j
  simp only [𝓆               , 𝓏                     , 𝓠               , Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    (simp only [sphBasis, 𝓶              , Fin.isValue, 𝒲                   , 𝒳                  ,
       𝓌              , ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq])
  · linear_combination 𝒢        φ ^ 2 * hcθ + hcφ
  · linear_combination 𝒜        φ * 𝒢        φ * hcθ
  · ring
  · linear_combination 𝒜        φ * 𝒢        φ * hcθ
  · linear_combination 𝒜        φ ^ 2 * hcθ + hcφ
  · ring
  · ring
  · ring
  · linear_combination hcθ

/-- Exact isometric property `(coneJ x)ᵀ * coneJ x = 1` everywhere on `offAxis`. -/
lemma coneJ_isometric {x : Fin 3 → ℝ} (hx : x ∈ offAxis) :
    (coneJ x)ᵀ * coneJ x = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨r, hr, θ, hθ, φ, rfl⟩ := exists_sphPt_of_offAxis hx
  obtain ⟨h0, h1, h2⟩ := coneJ_mulVec_sph hr hθ φ
  let S := sphBasis θ φ
  have hS : S * Sᵀ = 1 := sphBasis_mul_transpose θ φ
  have hJS : (coneJ (sphPt r θ φ) * S)ᵀ * (coneJ (sphPt r θ φ) * S) = 1 := by
    have hcol : ∀ j : Fin 3, (fun a => (coneJ (sphPt r θ φ) * S) a j) =
        rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ))
          ((![merE0 θ, merE1 θ, merE2 θ] : Fin 3 → Fin 5 → ℝ) j) := by
      intro j; ext a; fin_cases j
      · simpa [S, sphBasis, 𝓆               , 𝓣            , dotProduct, Fin.sum_univ_three] using congr_fun h0 a
      · simpa [S, sphBasis, 𝓆               , 𝓣            , dotProduct, Fin.sum_univ_three] using congr_fun h1 a
      · simpa [S, sphBasis, 𝓆               , 𝓣            , dotProduct, Fin.sum_univ_three] using congr_fun h2 a
    have horth := merE_orthonormal hθ
    ext i j
    change (∑ a : Fin 5, (coneJ (sphPt r θ φ) * S) a i * (coneJ (sphPt r θ φ) * S) a j) = if i = j then 1 else 0
    have hi := congr_fun (hcol i)
    have hj := congr_fun (hcol j)
    rw [show (∑ a : Fin 5, (coneJ (sphPt r θ φ) * S) a i * (coneJ (sphPt r θ φ) * S) a j) =
      ∑ a : Fin 5, rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ))
        ((![merE0 θ, merE1 θ, merE2 θ] : Fin 3 → Fin 5 → ℝ) i) a *
        rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ))
        ((![merE0 θ, merE1 θ, merE2 θ] : Fin 3 → Fin 5 → ℝ) j) a from
        𝓂                rfl fun a _ => by rw [hi a, hj a], dot5_rot5]
    exact horth i j
  have hStS : Sᵀ * S = 1 := mul_eq_one_comm.mp hS
  calc (coneJ (sphPt r θ φ))ᵀ * coneJ (sphPt r θ φ)
      = (Sᵀ)ᵀ * (Sᵀ * (coneJ (sphPt r θ φ))ᵀ * (coneJ (sphPt r θ φ) * S)) * Sᵀ := by
          simp only [𝕪                         , 𝓮               ]
          rw [← 𝓮                S Sᵀ, hS, 𝕭             , 𝓸             ]
    _ = S * ((coneJ (sphPt r θ φ) * S)ᵀ * (coneJ (sphPt r θ φ) * S)) * Sᵀ := by
          simp [𝕫                   , 𝓮               ]
    _ = 1 := by rw [hJS, 𝓸             , hS]

lemma coneJ_entry_abs_le_one {x : Fin 3 → ℝ} (hx : x ∈ offAxis) (a : Fin 5) (i : Fin 3) :
    |coneJ x a i| ≤ 1 := by
  have h := congr_fun (congr_fun (coneJ_isometric hx) i) i
  simp only [𝓆               , 𝓏                     , 𝓠               , ↓reduceIte] at h
  have hsq : coneJ x a i ^ 2 ≤ 1 := by
    rw [← h]
    exact 𝓎                    (f := fun b : Fin 5 => coneJ x b i ^ 2)
      (fun b _ => sq_nonneg _) (𝓒               a) |> fun h' => by simpa [sq] using h'
  exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)

lemma coneJ_smul {c : ℝ} (hc : 0 < c) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    coneJ (c • x) = coneJ x := by
  by_cases hax : x ∈ offAxis
  · have hcax : c • x ∈ offAxis := by
      unfold offAxis rhoSq at hax ⊢
      simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
      have : (c * x 0) ^ 2 + (c * x 1) ^ 2 = c ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
      rw [this]; exact mul_ne_zero (pow_ne_zero 2 hc.ne') hax
    obtain ⟨r, hr, θ, hθ, φ, rfl⟩ := exists_sphPt_of_offAxis hax
    have hsp : c • sphPt r θ φ = sphPt (c * r) θ φ := by
      ext i; fin_cases i <;> simp [sphPt, mul_assoc]
    rw [hsp]
    obtain ⟨a0, a1, a2⟩ := coneJ_mulVec_sph hr hθ φ
    obtain ⟨b0, b1, b2⟩ := coneJ_mulVec_sph (mul_pos hc hr) hθ φ
    let S := sphBasis θ φ
    have hS : S * Sᵀ = 1 := sphBasis_mul_transpose θ φ
    have heqS : coneJ (sphPt (c * r) θ φ) * S = coneJ (sphPt r θ φ) * S := by
      ext a j; fin_cases j
      · simpa [S, sphBasis, 𝓆               , 𝓣            , dotProduct, Fin.sum_univ_three] using congr_fun (b0.trans a0.symm) a
      · simpa [S, sphBasis, 𝓆               , 𝓣            , dotProduct, Fin.sum_univ_three] using congr_fun (b1.trans a1.symm) a
      · simpa [S, sphBasis, 𝓆               , 𝓣            , dotProduct, Fin.sum_univ_three] using congr_fun (b2.trans a2.symm) a
    calc coneJ (sphPt (c * r) θ φ) = coneJ (sphPt (c * r) θ φ) * S * Sᵀ := by
            rw [𝓮               , hS, 𝓸             ]
      _ = coneJ (sphPt r θ φ) := by rw [heqS, 𝓮               , hS, 𝓸             ]
  · have hcax : c • x ∉ offAxis := by
      unfold offAxis rhoSq at hax ⊢
      simp only [mem_ofPred_eq, not_not, Pi.smul_apply, smul_eq_mul] at hax ⊢
      linear_combination c ^ 2 * hax
    have hcx2_pos : 0 < (c • x) 2 ↔ 0 < x 2 := mul_pos_iff_of_pos_left hc
    have hcx2_neg : (c • x) 2 < 0 ↔ x 2 < 0 := ⟨fun h => neg_of_mul_neg_right h hc.le, mul_neg_of_pos_of_neg hc⟩
    simp only [coneJ, hax, hcax, ↓reduceIte, hcx2_pos, hcx2_neg]

lemma coneJ_sph_eθ_dist_lt {r θ φ s Mg ε : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (hs_sq : s ^ 2 = 1) (hMg : 0 ≤ Mg) (hε : 0 < ε)
    (hgp_le : |gP (𝒜        θ ^ 2)| ≤ Mg)
    (hseps : 𝒜        θ < ε / (40 * (Mg + 2)))
    (hsu_diff : |𝒥         (uP (𝒜        θ ^ 2)) - 1| ≤ 𝒜        θ)
    (hrot_shift : ∀ (c1 c2 c3 : ℝ), |c1| ≤ 1 → |c2| ≤ 1 → ∀ a : Fin 5,
      |rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ)) ![c1, c2, 0, 0, c3] a -
       rot5 (φ + alphaF s) (2 * φ + betaF (𝒢        θ)) ![c1, c2, 0, 0, c3] a| ≤ ε / 10)
    (a : Fin 5) :
    let eθ : Fin 3 → ℝ := ![𝒢        θ * 𝒢        φ, 𝒢        θ * 𝒜        φ, -𝒜        θ]
    |((coneJ (sphPt r θ φ)).mulVec eθ) a - ((poleJ s).mulVec eθ) a| < ε / 3 := by
  intro eθ
  obtain ⟨_, m1, _⟩ := coneJ_mulVec_sph hr hθ φ
  have hsn : 0 < 𝒜        θ := 𝒽                            hθ.1 hθ.2
  have hs_abs : |s| = 1 := (sq_eq_one_iff.mp hs_sq).elim (fun h => by simp [h]) (fun h => by simp [h])
  have hsin1 : 𝒜        θ ≤ 1 := 𝖈               θ
  have hsin3 : 𝒜        θ ^ 3 ≤ 𝒜        θ := by nlinarith [sq_nonneg (𝒜        θ)]
  have ht3_le : (𝒜        θ ^ 2) ^ 3 ≤ 𝒜        θ := by
    have : 𝒜        θ ^ 5 ≤ 1 := pow_le_one₀ hsn.le hsin1; nlinarith
  have hpole : (poleJ s).mulVec eθ =
      rot5 (φ + alphaF s) (2 * φ + betaF (𝒢        θ)) ![𝒢        θ, 0, 0, 0, s * (-𝒜        θ)] := by
    ext b; fin_cases b <;>
      (dsimp [poleJ, rot5, eθ, 𝓣            , dotProduct];
       simp only [Fin.sum_univ_three, Fin.isValue, 𝔂           , 𝔁           ]; dsimp; ring)
  have hrot_bd : ∀ ψ1 ψ2 (v w : Fin 5 → ℝ),
      |rot5 ψ1 ψ2 v a - rot5 ψ1 ψ2 w a| ≤ ∑ b : Fin 5, |v b - w b| := by
    intro ψ1 ψ2 v w
    have hsub : rot5 ψ1 ψ2 v a - rot5 ψ1 ψ2 w a = rot5 ψ1 ψ2 (v - w) a := by
      fin_cases a <;> dsimp [rot5] <;> ring
    rw [hsub, Fin.sum_univ_five]
    have hnn : ∀ b : Fin 5, 0 ≤ |v b - w b| := fun _ => abs_nonneg _
    have htr : ∀ (x y ψ : ℝ), |x * 𝒢        ψ - y * 𝒜        ψ| ≤ |x| + |y| ∧
        |x * 𝒜        ψ + y * 𝒢        ψ| ≤ |x| + |y| := fun x y ψ =>
      ⟨(abs_sub _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (𝒯                   _))
         (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (𝒵                   _))),
       (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (𝒵                   _))
         (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (𝒯                   _)))⟩
    fin_cases a <;> dsimp [rot5]
    · linarith [(htr (v 0 - w 0) (v 1 - w 1) ψ1).1, hnn 2, hnn 3, hnn 4]
    · linarith [(htr (v 0 - w 0) (v 1 - w 1) ψ1).2, hnn 2, hnn 3, hnn 4]
    · linarith [(htr (v 2 - w 2) (v 3 - w 3) ψ2).1, hnn 0, hnn 1, hnn 4]
    · linarith [(htr (v 2 - w 2) (v 3 - w 3) ψ2).2, hnn 0, hnn 1, hnn 4]
    · linarith [hnn 0, hnn 1, hnn 2, hnn 3]
  rw [m1, hpole]
  let mid : Fin 5 → ℝ := ![𝒢        θ, 0, 0, 0, s * (-𝒜        θ)]
  refine (abs_sub_le _ (rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ)) mid a) _).trans_lt ?_
  refine (add_le_add (hrot_bd _ _ _ _) (hrot_shift _ _ _ (𝒯                   θ) (by norm_num) a)).trans_lt ?_
  rw [Fin.sum_univ_five]; dsimp [merE1, mid]; simp only [sub_zero]
  have hu := uP_bounds (sq_nonneg (𝒜        θ)) (𝓊                  θ)
  have hv := vP_bounds (sq_nonneg (𝒜        θ)) (𝓊                  θ)
  have hsu_ge : (1 / 2 : ℝ) ≤ 𝒥         (uP (𝒜        θ ^ 2)) := by
    rw [← 𝓥            (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact 𝓛                 (by linarith)
  have hsv_ge : (1 / 3 : ℝ) ≤ 𝒥         (vP (𝒜        θ ^ 2)) := by
    rw [← 𝓥            (by norm_num : (0 : ℝ) ≤ 1 / 3)]; exact 𝓛                 (by linarith)
  have hsu_pos : 0 < 𝒥         (uP (𝒜        θ ^ 2)) := by linarith
  have hsv_pos : 0 < 𝒥         (vP (𝒜        θ ^ 2)) := by linarith
  have d0 : |𝒢        θ * (1 - (𝒜        θ ^ 2) ^ 3) / 𝒥         (uP (𝒜        θ ^ 2)) -
      𝒢        θ| ≤ 4 * 𝒜        θ := by
    have hsu0 := hsu_pos.ne'
    rw [show 𝒢        θ * (1 - (𝒜        θ ^ 2) ^ 3) / 𝒥         (uP (𝒜        θ ^ 2)) - 𝒢        θ =
      𝒢        θ * ((1 - 𝒥         (uP (𝒜        θ ^ 2))) - (𝒜        θ ^ 2) ^ 3) /
        𝒥         (uP (𝒜        θ ^ 2)) by field_simp [hsu0]; ring,
      abs_div, abs_mul, abs_of_pos hsu_pos, div_le_iff₀ hsu_pos]
    have hnum : |(1 - 𝒥         (uP (𝒜        θ ^ 2))) - (𝒜        θ ^ 2) ^ 3| ≤ 2 * 𝒜        θ := by
      refine (abs_sub _ _).trans ?_
      have h3p : (0 : ℝ) ≤ (𝒜        θ ^ 2) ^ 3 := by positivity
      rw [abs_sub_comm, abs_of_nonneg h3p]; linarith
    linarith [mul_le_of_le_one_left (abs_nonneg ((1 - 𝒥         (uP (𝒜        θ ^ 2))) - (𝒜        θ ^ 2) ^ 3))
      (𝒯                   θ), mul_le_mul_of_nonneg_left hsu_ge (by positivity : 0 ≤ 4 * 𝒜        θ)]
  have d1 : |-(1 / 2 : ℝ) * 𝒜        θ ^ 6 * gP (𝒜        θ ^ 2) /
      𝒥         (uP (𝒜        θ ^ 2))| ≤ 𝒜        θ * Mg := by
    rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos hsu_pos, div_le_iff₀ hsu_pos, abs_of_pos (pow_pos hsn 6)]
    have h6 : 𝒜        θ ^ 6 ≤ 𝒜        θ := by
      have : (𝒜        θ ^ 2) ^ 3 = 𝒜        θ ^ 6 := by ring
      linarith
    linarith [mul_le_mul h6 hgp_le (abs_nonneg _) hsn.le,
      mul_le_mul_of_nonneg_left hsu_ge (mul_nonneg hsn.le hMg)]
  have d2 : |𝒢        θ * 𝒜        θ ^ 3| ≤ 𝒜        θ := by
    rw [abs_mul, abs_of_pos (pow_pos hsn 3)]
    exact (mul_le_of_le_one_left (by positivity) (𝒯                   θ)).trans hsin3
  have d3 : |𝒜        θ ^ 3 * gP (𝒜        θ ^ 2)| ≤ 𝒜        θ * Mg := by
    rw [abs_mul, abs_of_pos (pow_pos hsn 3)]; exact mul_le_mul hsin3 hgp_le (abs_nonneg _) hsn.le
  have d4 : |-(𝒢        θ * 𝒜        θ * (1 - 3 * (𝒜        θ ^ 2) ^ 3 / 4)) /
      𝒥         (vP (𝒜        θ ^ 2)) - s * -𝒜        θ| ≤ 4 * 𝒜        θ := by
    have h1m : |1 - 3 * (𝒜        θ ^ 2) ^ 3 / 4| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (𝒜        θ ^ 2) ^ 3 by positivity, ht3_le]
    have e1 : |-(𝒢        θ * 𝒜        θ * (1 - 3 * (𝒜        θ ^ 2) ^ 3 / 4)) /
        𝒥         (vP (𝒜        θ ^ 2))| ≤ 3 * 𝒜        θ := by
      rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hsn, abs_of_pos hsv_pos, div_le_iff₀ hsv_pos]
      have m1 : |𝒢        θ| * 𝒜        θ * |1 - 3 * (𝒜        θ ^ 2) ^ 3 / 4| ≤ 𝒜        θ :=
        (mul_le_of_le_one_right (by positivity) h1m).trans
          (mul_le_of_le_one_left hsn.le (𝒯                   θ))
      linarith [mul_le_mul_of_nonneg_left hsv_ge (by positivity : 0 ≤ 3 * 𝒜        θ)]
    have e2 : |s * -𝒜        θ| = 𝒜        θ := by rw [abs_mul, hs_abs, one_mul, abs_neg, abs_of_pos hsn]
    exact (abs_sub _ _).trans (by linarith)
  have htot : 𝒜        θ * (9 + 2 * Mg) < 9 * (ε / 40) := by
    have h1 : 𝒜        θ * (40 * (Mg + 2)) < ε :=
      (lt_div_iff₀ (show (0 : ℝ) < 40 * (Mg + 2) by positivity)).mp hseps
    have h2 : 𝒜        θ * (40 * (9 + 2 * Mg)) ≤ 𝒜        θ * (9 * (40 * (Mg + 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) hsn.le
    linarith
  linarith

lemma coneJ_sph_dist_poleJ_lt {r θ φ s Mg ε : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (hs_sq : s ^ 2 = 1) (hMg : 0 ≤ Mg) (hε : 0 < ε)
    (hgp_le : |gP (𝒜        θ ^ 2)| ≤ Mg)
    (h1 : 𝒜        θ < min (1 / 2) (ε / (40 * (Mg + 2))))
    (h2 : |𝒢        θ - s| < ε / 40)
    (h3 : |𝒢        (alphaF (𝒢        θ)) - 𝒢        (alphaF s)| < ε / 40)
    (h4 : |𝒜        (alphaF (𝒢        θ)) - 𝒜        (alphaF s)| < ε / 40)
    (a : Fin 5) (i : Fin 3) :
    |coneJ (sphPt r θ φ) a i - poleJ s a i| < ε := by
  obtain ⟨m0, m1, m2⟩ := coneJ_mulVec_sph hr hθ φ
  have hsn : 0 < 𝒜        θ := 𝒽                            hθ.1 hθ.2
  have hshalf : 𝒜        θ < 1 / 2 := h1.trans_le (min_le_left _ _)
  have hseps : 𝒜        θ < ε / (40 * (Mg + 2)) := h1.trans_le (min_le_right _ _)
  have hseps1 : 𝒜        θ < ε / 40 :=
    hseps.trans_le (div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith))
  have hs_abs : |s| = 1 := (sq_eq_one_iff.mp hs_sq).elim (fun h => by simp [h]) (fun h => by simp [h])
  let er : Fin 3 → ℝ := ![𝒜        θ * 𝒢        φ, 𝒜        θ * 𝒜        φ, 𝒢        θ]
  let eθ : Fin 3 → ℝ := ![𝒢        θ * 𝒢        φ, 𝒢        θ * 𝒜        φ, -𝒜        θ]
  let eφ : Fin 3 → ℝ := ![-𝒜        φ, 𝒢        φ, 0]
  let D : Matrix (Fin 5) (Fin 3) ℝ := coneJ (sphPt r θ φ) - poleJ s
  have hD_id : D a i = (D.mulVec er) a * er i + (D.mulVec eθ) a * eθ i + (D.mulVec eφ) a * eφ i := by
    have hDS : D = D * sphBasis θ φ * (sphBasis θ φ)ᵀ := by
      rw [𝓮               , sphBasis_mul_transpose, 𝓸             ]
    have h0 := congr_fun (congr_fun hDS a) i
    simp only [𝓆               , 𝓏                     , 𝓣            , dotProduct,
      Fin.sum_univ_three, Fin.isValue] at h0 ⊢
    rw [h0]
    have hsb : ∀ k l : Fin 3, sphBasis θ φ k l = (![er, eθ, eφ] : Fin 3 → Fin 3 → ℝ) l k := by
      intro k l; fin_cases k <;> fin_cases l <;> rfl
    simp only [hsb, Fin.isValue, 𝒲                   , 𝒳                  , 𝓌              ]
  have hsu_diff : |𝒥         (uP (𝒜        θ ^ 2)) - 1| ≤ 𝒜        θ := by
    have hu := uP_bounds (sq_nonneg (𝒜        θ)) (𝓊                  θ)
    have hle1 : 𝒥         (uP (𝒜        θ ^ 2)) ≤ 1 := 𝕁.mpr                hu.2
    have hge : uP (𝒜        θ ^ 2) ≤ 𝒥         (uP (𝒜        θ ^ 2)) := by
      nlinarith [𝒿            (by linarith : 0 ≤ uP (𝒜        θ ^ 2)),
        𝓗                (uP (𝒜        θ ^ 2)), hu.2]
    rw [abs_of_nonpos (by linarith), neg_sub]
    have ht3 : (𝒜        θ ^ 2) ^ 3 ≤ 𝒜        θ := by
      have : 𝒜        θ ^ 5 ≤ 1 := pow_le_one₀ hsn.le (by linarith)
      nlinarith
    have hu_eq : 1 - uP (𝒜        θ ^ 2) = (𝒜        θ ^ 2) ^ 3 / 4 := by unfold uP; ring
    have ht3nn : (0 : ℝ) ≤ (𝒜        θ ^ 2) ^ 3 := by positivity
    linarith
  have hsv_diff : |𝒥         (vP (𝒜        θ ^ 2)) - 1| ≤ 2 * 𝒜        θ := by
    have hv := vP_bounds (sq_nonneg (𝒜        θ)) (𝓊                  θ)
    have hle1 : 𝒥         (vP (𝒜        θ ^ 2)) ≤ 1 := 𝕁.mpr                hv.2
    have hge : vP (𝒜        θ ^ 2) ≤ 𝒥         (vP (𝒜        θ ^ 2)) := by
      nlinarith [𝒿            (by linarith : 0 ≤ vP (𝒜        θ ^ 2)),
        𝓗                (vP (𝒜        θ ^ 2)), hv.2]
    rw [abs_of_nonpos (by linarith), neg_sub]
    have hv_eq : 1 - vP (𝒜        θ ^ 2) = 𝒜        θ ^ 2 - 3 * (𝒜        θ ^ 2) ^ 4 / 16 := by unfold vP; ring
    have ht4nn : (0 : ℝ) ≤ (𝒜        θ ^ 2) ^ 4 := by positivity
    have hs2_le : 𝒜        θ ^ 2 ≤ 𝒜        θ := by nlinarith
    linarith
  have hrot_norm : ∀ ψ1 ψ2 (w : Fin 5 → ℝ), |rot5 ψ1 ψ2 w a| ≤ ∑ b : Fin 5, |w b| := by
    intro ψ1 ψ2 w
    have hnn : ∀ b : Fin 5, 0 ≤ |w b| := fun b => abs_nonneg _
    have htr : ∀ (u v ψ : ℝ), |u * 𝒢        ψ - v * 𝒜        ψ| ≤ |u| + |v| ∧
        |u * 𝒜        ψ + v * 𝒢        ψ| ≤ |u| + |v| := fun u v ψ =>
      ⟨(abs_sub _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (𝒯                   _))
         (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (𝒵                   _))),
       (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (𝒵                   _))
         (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (𝒯                   _)))⟩
    rw [Fin.sum_univ_five]
    fin_cases a <;> dsimp [rot5]
    · linarith [(htr (w 0) (w 1) ψ1).1, hnn 2, hnn 3, hnn 4]
    · linarith [(htr (w 0) (w 1) ψ1).2, hnn 2, hnn 3, hnn 4]
    · linarith [(htr (w 2) (w 3) ψ2).1, hnn 0, hnn 1, hnn 4]
    · linarith [(htr (w 2) (w 3) ψ2).2, hnn 0, hnn 1, hnn 4]
    · linarith [hnn 0, hnn 1, hnn 2, hnn 3]
  have hpole_rot : ∀ (c1 c2 c3 : ℝ),
      (poleJ s).mulVec ![c1 * 𝒢        φ - c2 * 𝒜        φ,
        c1 * 𝒜        φ + c2 * 𝒢        φ, c3] =
      rot5 (φ + alphaF s) (2 * φ + betaF (𝒢        θ)) ![c1, c2, 0, 0, s * c3] := by
    intro c1 c2 c3; ext b; fin_cases b <;>
      (dsimp [poleJ, rot5, 𝓣            , dotProduct];
       simp only [Fin.sum_univ_three, Fin.isValue, 𝔂           , 𝔁           ]; dsimp; ring)
  have hrot_shift : ∀ (c1 c2 c3 : ℝ), |c1| ≤ 1 → |c2| ≤ 1 → ∀ b : Fin 5,
      |rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ)) ![c1, c2, 0, 0, c3] b -
       rot5 (φ + alphaF s) (2 * φ + betaF (𝒢        θ)) ![c1, c2, 0, 0, c3] b| ≤ ε / 10 := by
    intro c1 c2 c3 hc1 hc2 b
    let dc := 𝒢        (alphaF (𝒢        θ)) - 𝒢        (alphaF s)
    let ds := 𝒜        (alphaF (𝒢        θ)) - 𝒜        (alphaF s)
    have hcd : |𝒢        (φ + alphaF (𝒢        θ)) - 𝒢        (φ + alphaF s)| ≤ ε / 20 := by
      have hid : 𝒢        (φ + alphaF (𝒢        θ)) - 𝒢        (φ + alphaF s) =
          𝒢        φ * dc - 𝒜        φ * ds := by dsimp [dc, ds]; rw [𝔂           , 𝔂           ]; ring
      rw [hid]; refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      linarith [mul_le_of_le_one_left (abs_nonneg dc) (𝒯                   φ),
                mul_le_of_le_one_left (abs_nonneg ds) (𝒵                   φ),
                show |dc| < ε / 40 from h3, show |ds| < ε / 40 from h4]
    have hsd : |𝒜        (φ + alphaF (𝒢        θ)) - 𝒜        (φ + alphaF s)| ≤ ε / 20 := by
      have hid : 𝒜        (φ + alphaF (𝒢        θ)) - 𝒜        (φ + alphaF s) =
          𝒜        φ * dc + 𝒢        φ * ds := by dsimp [dc, ds]; rw [𝔁           , 𝔁           ]; ring
      rw [hid]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      linarith [mul_le_of_le_one_left (abs_nonneg dc) (𝒵                   φ),
                mul_le_of_le_one_left (abs_nonneg ds) (𝒯                   φ),
                show |dc| < ε / 40 from h3, show |ds| < ε / 40 from h4]
    let dC := 𝒢        (φ + alphaF (𝒢        θ)) - 𝒢        (φ + alphaF s)
    let dS := 𝒜        (φ + alphaF (𝒢        θ)) - 𝒜        (φ + alphaF s)
    fin_cases b <;> dsimp [rot5]
    · rw [show c1 * 𝒢        (φ + alphaF (𝒢        θ)) - c2 * 𝒜        (φ + alphaF (𝒢        θ)) -
        (c1 * 𝒢        (φ + alphaF s) - c2 * 𝒜        (φ + alphaF s)) = c1 * dC - c2 * dS by dsimp [dC, dS]; ring]
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      linarith [mul_le_of_le_one_left (abs_nonneg dC) hc1, mul_le_of_le_one_left (abs_nonneg dS) hc2]
    · rw [show c1 * 𝒜        (φ + alphaF (𝒢        θ)) + c2 * 𝒢        (φ + alphaF (𝒢        θ)) -
        (c1 * 𝒜        (φ + alphaF s) + c2 * 𝒢        (φ + alphaF s)) = c1 * dS + c2 * dC by dsimp [dC, dS]; ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      linarith [mul_le_of_le_one_left (abs_nonneg dC) hc2, mul_le_of_le_one_left (abs_nonneg dS) hc1]
    · rw [sub_self, abs_zero]; positivity
    · rw [sub_self, abs_zero]; positivity
    · rw [sub_self, abs_zero]; positivity
  have hrot_sub : ∀ ψ1 ψ2 (v w : Fin 5 → ℝ),
      rot5 ψ1 ψ2 v a - rot5 ψ1 ψ2 w a = rot5 ψ1 ψ2 (v - w) a := by
    intro ψ1 ψ2 v w; fin_cases a <;> dsimp [rot5] <;> ring
  have hsc_diff : |s * 𝒢        θ - 1| < ε / 40 := by
    rw [show s * 𝒢        θ - 1 = s * (𝒢        θ - s) by linear_combination hs_sq,
        abs_mul, hs_abs, one_mul]; exact h2
  have hsin3 : 𝒜        θ ^ 3 ≤ 𝒜        θ := by nlinarith [sq_nonneg (𝒜        θ)]
  have hsin4 : (𝒜        θ ^ 2) ^ 2 ≤ 𝒜        θ := by
    have : 𝒜        θ ^ 3 ≤ 1 := pow_le_one₀ hsn.le (by linarith)
    nlinarith
  have ht3_le : (𝒜        θ ^ 2) ^ 3 ≤ 𝒜        θ := by
    have : 𝒜        θ ^ 5 ≤ 1 := pow_le_one₀ hsn.le (by linarith)
    nlinarith
  have hb_er : |(D.mulVec er) a| < ε / 3 := by
    have her : er = ![𝒜        θ * 𝒢        φ - 0 * 𝒜        φ,
        𝒜        θ * 𝒜        φ + 0 * 𝒢        φ, 𝒢        θ] := by ext k; fin_cases k <;> simp [er]
    simp only [D, 𝔎                , Pi.sub_apply]
    rw [m0, her, hpole_rot]
    let mid : Fin 5 → ℝ := ![𝒜        θ, 0, 0, 0, s * 𝒢        θ]
    refine (abs_sub_le _ (rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ)) mid a) _).trans_lt ?_
    rw [hrot_sub]
    refine (add_le_add (hrot_norm _ _ _) (hrot_shift _ _ _ (𝒵                   θ) (by norm_num) a)).trans_lt ?_
    rw [Fin.sum_univ_five]; dsimp [merE0, mid]
    have d0 : |𝒜        θ * 𝒥         (uP (𝒜        θ ^ 2)) - 𝒜        θ| ≤ 𝒜        θ := by
      rw [show 𝒜        θ * 𝒥         (uP (𝒜        θ ^ 2)) - 𝒜        θ =
        𝒜        θ * (𝒥         (uP (𝒜        θ ^ 2)) - 1) by ring, abs_mul, abs_of_pos hsn]
      exact (mul_le_mul_of_nonneg_left hsu_diff hsn.le).trans (by nlinarith)
    have d2 : |(𝒜        θ ^ 2) ^ 2 / 4 - 0| ≤ 𝒜        θ := by
      rw [sub_zero, abs_of_nonneg (by positivity)]; linarith
    have d4 : |𝒥         (vP (𝒜        θ ^ 2)) - s * 𝒢        θ| ≤ 2 * 𝒜        θ + ε / 40 :=
      (abs_sub_le _ 1 _).trans (add_le_add hsv_diff (by rw [abs_sub_comm]; exact hsc_diff.le))
    have h00 : |(0 : ℝ) - 0| = 0 := by norm_num
    rw [h00]; linarith
  have hb_eθ : |(D.mulVec eθ) a| < ε / 3 := by
    simp only [D, 𝔎                , Pi.sub_apply]
    exact coneJ_sph_eθ_dist_lt hr hθ hs_sq hMg hε hgp_le hseps hsu_diff
      (fun c1 c2 c3 hc1 hc2 b => hrot_shift c1 c2 c3 hc1 hc2 b) a
  have hb_eφ : |(D.mulVec eφ) a| < ε / 3 := by
    have heφ : eφ = ![0 * 𝒢        φ - 1 * 𝒜        φ,
        0 * 𝒜        φ + 1 * 𝒢        φ, 0] := by ext k; fin_cases k <;> simp [eφ]
    simp only [D, 𝔎                , Pi.sub_apply]
    rw [m2, heφ, hpole_rot]
    let mid : Fin 5 → ℝ := ![0, 1, 0, 0, s * 0]
    refine (abs_sub_le _ (rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ)) mid a) _).trans_lt ?_
    rw [hrot_sub]
    refine (add_le_add (hrot_norm _ _ _) (hrot_shift _ _ _ (by norm_num) (by norm_num) a)).trans_lt ?_
    rw [Fin.sum_univ_five]; dsimp [merE2, mid]; simp only [sub_zero, mul_zero, abs_zero]
    have d3 : |𝒜        θ ^ 3 / 2| ≤ 𝒜        θ := by rw [abs_of_pos (by positivity)]; linarith
    linarith
  have her_le : |er i| ≤ 1 := by
    fin_cases i <;> dsimp [er]
    · rw [abs_mul]; exact mul_le_one₀ (𝒵                   θ) (abs_nonneg _) (𝒯                   φ)
    · rw [abs_mul]; exact mul_le_one₀ (𝒵                   θ) (abs_nonneg _) (𝒵                   φ)
    · exact 𝒯                   θ
  have heθ_le : |eθ i| ≤ 1 := by
    fin_cases i <;> dsimp [eθ]
    · rw [abs_mul]; exact mul_le_one₀ (𝒯                   θ) (abs_nonneg _) (𝒯                   φ)
    · rw [abs_mul]; exact mul_le_one₀ (𝒯                   θ) (abs_nonneg _) (𝒵                   φ)
    · rw [abs_neg]; exact 𝒵                   θ
  have heφ_le : |eφ i| ≤ 1 := by
    fin_cases i <;> dsimp [eφ]
    · rw [abs_neg]; exact 𝒵                   φ
    · exact 𝒯                   φ
    · norm_num
  change |D a i| < ε
  rw [hD_id]
  have t1 : |(D.mulVec er) a * er i| ≤ |(D.mulVec er) a| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) her_le
  have t2 : |(D.mulVec eθ) a * eθ i| ≤ |(D.mulVec eθ) a| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) heθ_le
  have t3 : |(D.mulVec eφ) a * eφ i| ≤ |(D.mulVec eφ) a| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) heφ_le
  linarith [(abs_add_le ((D.mulVec er) a * er i + (D.mulVec eθ) a * eθ i) ((D.mulVec eφ) a * eφ i)).trans
    (add_le_add (abs_add_le _ _) le_rfl)]

/-- `coneJ` is continuous on `ℝ³ \ {0}` (including across both poles of the `z`-axis). -/
lemma continuousOn_coneJ : ContinuousOn coneJ {x : Fin 3 → ℝ | x ≠ 0} := by
  intro x0 hx0
  apply ContinuousAt.continuousWithinAt
  by_cases hax : x0 ∈ offAxis
  · change ContinuousAt (fun x a i => coneJ x a i) x0; rw [continuousAt_pi]; intro a; rw [continuousAt_pi]; intro i
    have hev : (fun x => coneJ x a i) =ᶠ[𝓝 x0] pderiv i (fun y => coneF y a) := by
      filter_upwards [isOpen_offAxis.mem_nhds hax] with x hx using by simp [coneJ, hx]
    exact ((contDiffAt_pderiv ((rad_mul_homog0_bounds (homog0_psiF a)).1 x0 hax) i).continuousAt).congr
      hev.symm
  · have hx01 : x0 0 = 0 ∧ x0 1 = 0 := by
      simp only [offAxis, rhoSq, mem_ofPred_eq, not_not] at hax
      exact ⟨by nlinarith [sq_nonneg (x0 0), sq_nonneg (x0 1)],
             by nlinarith [sq_nonneg (x0 0), sq_nonneg (x0 1)]⟩
    have hx02 : x0 2 ≠ 0 := fun h2 => hx0 (by ext i; fin_cases i <;> simp [hx01, h2])
    let s : ℝ := if 0 < x0 2 then 1 else -1
    have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hs_val : coneJ x0 = poleJ s := by
      rcases lt_or_gt_of_ne hx02 with hn | hp
      · have hnp : ¬(0 < x0 2) := not_lt.mpr hn.le
        simp [coneJ, hax, hnp, hn, s]
      · simp [coneJ, hax, hp, s]
    have hs_sign : ∀ᶠ x in 𝓝 x0, (0 < x0 2 → 0 < x 2) ∧ (x0 2 < 0 → x 2 < 0) := by
      have hc2 : ContinuousAt (fun x : Fin 3 → ℝ => x 2) x0 := continuousAt_apply 2 _
      rcases lt_or_gt_of_ne hx02 with hn | hp
      · filter_upwards [hc2.eventually (gt_mem_nhds hn)] with x hx
        exact ⟨fun h => absurd h (not_lt.mpr hn.le), fun _ => hx⟩
      · filter_upwards [hc2.eventually (lt_mem_nhds hp)] with x hx
        exact ⟨fun _ => hx, fun h => absurd h (not_lt.mpr hp.le)⟩
    have hz_tend : Tendsto zC (𝓝 x0) (𝓝 s) := by
      have hr0 : rad x0 = |x0 2| := by
        unfold rad radSq; simp [hx01.1, hx01.2, 𝔉                  ]
      have hc : ContinuousAt zC x0 :=
        (continuousAt_apply 2 _).div
          ((𝒸.continuousAt.comp                    contDiff_radSq.continuous.continuousAt))
          (by rw [hr0]; exact abs_ne_zero.mpr hx02)
      convert hc.tendsto using 2
      unfold zC; rw [hr0]; dsimp [s]
      rcases lt_or_gt_of_ne hx02 with hn | hp
      · rw [if_neg (not_lt.mpr hn.le), abs_of_neg hn]; field_simp [hn.ne]
      · rw [if_pos hp, abs_of_pos hp, div_self hp.ne']
    have hθ_tend : Tendsto (fun x => 𝓬           (zC x)) (𝓝 x0)
        (𝓝 (if 0 < x0 2 then 0 else Real.pi)) := by
      have h0 : 𝓬           s = if 0 < x0 2 then 0 else Real.pi := by
        by_cases h : 0 < x0 2 <;> simp [s, h]
      simpa [𝓓                , h0] using (𝖘.continuousAt.tendsto                     ).comp hz_tend
    have hsin_tend : Tendsto (fun x => 𝒜        (𝓬           (zC x))) (𝓝 x0) (𝓝 0) := by
      have h0 : 𝒜        (if 0 < x0 2 then 0 else Real.pi) = 0 := by by_cases h : 0 < x0 2 <;> simp [h]
      simpa [𝓓                , h0] using (𝒬.continuousAt.tendsto                  ).comp hθ_tend
    have hcos_tend : Tendsto (fun x => 𝒢        (𝓬           (zC x))) (𝓝 x0) (𝓝 s) := by
      have h0 : 𝒢        (if 0 < x0 2 then 0 else Real.pi) = s := by by_cases h : 0 < x0 2 <;> simp [s, h]
      simpa [𝓓                , h0] using (𝓃.continuousAt.tendsto                  ).comp hθ_tend
    have hal_tend : Tendsto (fun x => alphaF (zC x)) (𝓝 x0) (𝓝 (alphaF s)) := by
      have hs_mem : s ∈ Icc (-1 : ℝ) 1 := by dsimp [s]; split_ifs <;> constructor <;> norm_num
      refine (continuousOn_alphaF s hs_mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz_tend, ?_⟩)
      filter_upwards [hs_sign] with x hx
      have hx2 : x 2 ≠ 0 := by rcases lt_or_gt_of_ne hx02 with hn | hp; exacts [(hx.2 hn).ne, (hx.1 hp).ne']
      have hr : 0 < rad x := 𝒾.mpr             (by unfold radSq; nlinarith [sq_pos_of_ne_zero hx2, sq_nonneg (x 0), sq_nonneg (x 1)])
      have := coord_abs_le_rad x 2
      exact abs_le.mp (by unfold zC; rw [abs_div, abs_of_pos hr]; exact (div_le_one hr).mpr this)
    obtain ⟨Mg, hMg, hgb⟩ := exists_bound_gP_deriv
    change ContinuousAt (fun x a i => coneJ x a i) x0; rw [continuousAt_pi]; intro a; rw [continuousAt_pi]; intro i
    change Tendsto (fun x => coneJ x a i) (𝓝 x0) (𝓝 (coneJ x0 a i)); rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall : ∀ᶠ x in 𝓝 x0,
        |𝒜        (𝓬           (zC x))| < min (1 / 2) (ε / (40 * (Mg + 2))) ∧
        |𝒢        (𝓬           (zC x)) - s| < ε / 40 ∧
        |𝒢        (alphaF (zC x)) - 𝒢        (alphaF s)| < ε / 40 ∧
        |𝒜        (alphaF (zC x)) - 𝒜        (alphaF s)| < ε / 40 := by
      have hδ1 : (0 : ℝ) < min (1 / 2) (ε / (40 * (Mg + 2))) := by positivity
      have hδ2 : (0 : ℝ) < ε / 40 := by positivity
      have hca := ((𝓃.continuousAt.tendsto                  ).comp hal_tend)
      have hsa := ((𝒬.continuousAt.tendsto                  ).comp hal_tend)
      filter_upwards [Metric.tendsto_nhds.mp hsin_tend _ hδ1,
        Metric.tendsto_nhds.mp hcos_tend _ hδ2,
        Metric.tendsto_nhds.mp hca _ hδ2,
        Metric.tendsto_nhds.mp hsa _ hδ2] with x h1 h2 h3 h4
      exact ⟨by simpa [𝒻           ] using h1, by simpa [𝒻           ] using h2,
             by simpa [𝒻           ] using h3, by simpa [𝒻           ] using h4⟩
    filter_upwards [hs_sign, hsmall] with x hsg ⟨h1, h2, h3, h4⟩
    rw [hs_val, 𝒻           ]
    by_cases hx : x ∈ offAxis
    · obtain ⟨r, hr, θ, hθ, φ, hsp⟩ := exists_sphPt_of_offAxis hx
      have hθ_eq : θ = 𝓬           (zC x) := by
        rw [← hsp, zC_sphPt hr, 𝖛               hθ.1.le hθ.2.le]
      rw [← hθ_eq] at h1 h2
      have hzc : zC x = 𝒢        θ := by rw [← hsp, zC_sphPt hr]
      rw [hzc] at h3 h4
      rw [← hsp]
      have hsn : 0 < 𝒜        θ := 𝒽                            hθ.1 hθ.2
      rw [abs_of_pos hsn] at h1
      exact coneJ_sph_dist_poleJ_lt hr hθ hs_sq hMg hε
        (hgb _ ⟨sq_nonneg _, 𝓊                  θ⟩).1 h1 h2 h3 h4 a i
    · have hceq : coneJ x = poleJ s := by
        rcases lt_or_gt_of_ne hx02 with hn | hp
        · have hx2 := hsg.2 hn
          simp [coneJ, hx, not_lt.mpr hx2.le, hx2, s, not_lt.mpr hn.le]
        · have hx2 := hsg.1 hp
          simp [coneJ, hx, hx2, s, hp]
      rw [hceq, sub_self, abs_zero]; exact hε

/-! ### Section 2: `HasW22Jacobian coneF coneJ` -/

lemma interior_closedDisk3 : interior (closedDisk 3) = {x : Fin 3 → ℝ | radSq x < 1} := by
  have hopen : IsOpen {x : Fin 3 → ℝ | radSq x < 1} :=
    isOpen_lt contDiff_radSq.continuous continuous_const
  apply Subset.antisymm
  · intro x hx
    have hle : radSq x ≤ 1 := by
      have := interior_subset hx; simpa [closedDisk, radSq_eq_sum] using this
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hpos : 0 < δ / 2 := by positivity
    let y : Fin 3 → ℝ := (1 + δ / 2) • x
    have hy : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro i
      have hci : |x i| ≤ 1 := by
        have := coord_abs_le_rad x i; rwa [rad, heq, 𝓻            ] at this
      simp only [y, 𝒻           , Pi.smul_apply, smul_eq_mul]
      have : (1 + δ / 2) * x i - x i = (δ / 2) * x i := by ring
      rw [this, abs_mul, abs_of_pos hpos]; nlinarith
    have hyle : radSq y ≤ 1 := by simpa [closedDisk, radSq_eq_sum] using hball hy
    have hyeq : radSq y = (1 + δ / 2) ^ 2 * radSq x := by unfold radSq; simp [y]; ring
    rw [hyeq, heq] at hyle; nlinarith
  · exact interior_maximal (fun x (hx : radSq x < 1) => by
      simp [closedDisk, ← radSq_eq_sum, hx.le]) hopen

lemma volume_cyl_le {δ : ℝ} (hδ : 0 < δ) :
    volume {x ∈ interior (closedDisk 3) | rhoSq x ≤ δ ^ 2} ≤ 𝒞              (8 * δ ^ 2) := by
  let box : Set (Fin 3 → ℝ) := 𝓳.pi        ![Icc (-δ) δ, Icc (-δ) δ, Icc (-1 : ℝ) 1]
  have hsub : {x ∈ interior (closedDisk 3) | rhoSq x ≤ δ ^ 2} ⊆ box := by
    rintro x ⟨hx, hrho⟩ i _
    rw [interior_closedDisk3] at hx
    have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 := hx
    have hrho' : x 0 ^ 2 + x 1 ^ 2 ≤ δ ^ 2 := hrho
    fin_cases i <;> dsimp <;> constructor <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), hδ]
  calc volume {x ∈ interior (closedDisk 3) | rhoSq x ≤ δ ^ 2}
      ≤ volume box := measure_mono hsub
    _ = ∏ i : Fin 3, volume ((![Icc (-δ) δ, Icc (-δ) δ, Icc (-1 : ℝ) 1] : Fin 3 → Set ℝ) i) :=
        volume_pi_pi _
    _ = 𝒞              (8 * δ ^ 2) := by
        simp only [Fin.prod_univ_three, 𝒲                   , 𝒳                  ,
          𝓌              , 𝔄              ]
        have h2d : 0 ≤ δ - -δ := by linarith
        have h4d : 0 ≤ (δ - -δ) * (δ - -δ) := mul_nonneg h2d h2d
        rw [← 𝒱                  h2d, ← 𝒱                  h4d]
        congr 1; ring

lemma offAxis_ae_disk : ∀ᵐ x ∂(diskMeasure 3), x ∈ offAxis := by
  rw [ae_iff]
  refine le_antisymm (𝕝                               fun ε hε _ => ?_) bot_le
  simp only [zero_add, diskMeasure, Measure.restrict_apply' isOpen_interior.measurableSet]
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  let δ : ℝ := 𝒥         ((ε : ℝ) / 16)
  have hδ : 0 < δ := 𝒾.mpr             (by linarith)
  calc volume ({x | x ∉ offAxis} ∩ interior (closedDisk 3))
      ≤ volume {x ∈ interior (closedDisk 3) | rhoSq x ≤ δ ^ 2} :=
        measure_mono fun x ⟨hn, hi⟩ => ⟨hi, by
          have h0 : rhoSq x = 0 := by simpa [offAxis] using hn
          rw [h0]; positivity⟩
    _ ≤ 𝒞              (8 * δ ^ 2) := volume_cyl_le hδ
    _ ≤ 𝒞              (ε : ℝ) := 𝒴                        (by
        dsimp [δ]; rw [𝒿            (by linarith)]; linarith)
    _ = (ε : ENNReal) := 𝕜                        

lemma isFiniteMeasure_disk : IsFiniteMeasure (diskMeasure 3) := by
  refine ⟨?_⟩
  simp only [diskMeasure, Measure.restrict_apply_univ]
  calc volume (interior (closedDisk 3))
      ≤ volume {x ∈ interior (closedDisk 3) | rhoSq x ≤ 1 ^ 2} :=
        measure_mono fun x hx => ⟨hx, by
          rw [interior_closedDisk3] at hx; change radSq x < 1 at hx; unfold rhoSq radSq at *; linarith [sq_nonneg (x 2)]⟩
    _ ≤ 𝒞              (8 * 1 ^ 2) := volume_cyl_le zero_lt_one
    _ < ⊤ := 𝒹                    

lemma memLp_inv_rad : MemLp (fun x => 1 / rad x) 2 (diskMeasure 3) := by
  have hrc : Continuous rad := 𝒸.comp                    contDiff_radSq.continuous
  have hm : AEStronglyMeasurable (fun x => 1 / rad x) (diskMeasure 3) :=
    (measurable_const.div hrc.measurable).aestronglyMeasurable
  refine memLp_two_iff_integrable_sq hm |>.mpr ⟨hm.pow 2, ?_⟩
  rw [hasFiniteIntegral_def]
  let shell : ℕ → Set (Fin 3 → ℝ) := fun n => {x | (2 : ℝ)⁻¹ ^ (n + 1) < rad x ∧ rad x ≤ (2 : ℝ)⁻¹ ^ n}
  have hcov : interior (closedDisk 3) \ {0} ⊆ ⋃ n : ℕ, shell n := by
    rintro x ⟨hx, hne⟩
    rw [interior_closedDisk3] at hx
    have hr0 : 0 < rad x := 𝒾.mpr             (by
      by_contra h
      have h0 : radSq x = 0 := le_antisymm (not_lt.mp h) (by unfold radSq; positivity)
      apply hne; ext i; fin_cases i <;>
        (dsimp; unfold radSq at h0; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]))
    have hr1 : rad x ≤ 1 := by rw [← 𝓻            ]; exact 𝓛                 hx.le
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr0 (by norm_num : (2 : ℝ)⁻¹ < 1)
    classical
    let m := Nat.find (⟨N, hN⟩ : ∃ k, (2 : ℝ)⁻¹ ^ k < rad x)
    have hm_lt : (2 : ℝ)⁻¹ ^ m < rad x := Nat.find_spec (⟨N, hN⟩ : ∃ k, (2 : ℝ)⁻¹ ^ k < rad x)
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm_lt; linarith
    have hm_ge : rad x ≤ (2 : ℝ)⁻¹ ^ (m - 1) := not_lt.mp (Nat.find_min _ (Nat.sub_lt hm_pos zero_lt_one))
    exact mem_iUnion.mpr ⟨m - 1, by rwa [Nat.sub_add_cancel hm_pos], hm_ge⟩
  have hshell : ∀ n : ℕ, ∫⁻ x in shell n, ‖(1 / rad x) ^ 2‖₊ ∂volume ≤
      𝒞              (32 * (2 : ℝ)⁻¹ ^ n) := by
    intro n
    let r := (2 : ℝ)⁻¹ ^ n
    have hr : 0 < r := by positivity
    have hvol : volume (shell n) ≤ 𝒞              (8 * r ^ 3) := by
      let box : Set (Fin 3 → ℝ) := 𝓳.pi        (fun _ => Icc (-r) r)
      have hsub : shell n ⊆ box := fun x hx i _ =>
        abs_le.mp ((coord_abs_le_rad x i).trans hx.2)
      calc volume (shell n) ≤ volume box := measure_mono hsub
        _ = 𝒞              (8 * r ^ 3) := by
            rw [volume_pi_pi]; simp only [Fin.prod_univ_three, 𝔄              ]
            have h2r : 0 ≤ r - -r := by linarith
            rw [← 𝒱                  h2r, ← 𝒱                  (mul_nonneg h2r h2r)]
            congr 1; ring
    calc ∫⁻ x in shell n, (‖(1 / rad x) ^ 2‖₊ : ENNReal) ∂volume
        ≤ ∫⁻ _ in shell n, 𝒞              (4 / r ^ 2) ∂volume := by
          refine setLIntegral_mono' ((measurableSet_lt measurable_const hrc.measurable).inter
            (measurableSet_le hrc.measurable measurable_const)) fun x hx => ?_
          rw [𝖍                     (sq_nonneg _), ← 𝕛                            (sq_nonneg _)]
          apply 𝒴                       
          have hlo : r / 2 < rad x := by simpa [r, pow_succ, div_eq_mul_inv] using hx.1
          rw [div_pow, one_pow, div_le_div_iff₀ (sq_pos_of_pos (lt_trans (by positivity) hlo)) (sq_pos_of_pos hr)]
          nlinarith
      _ = 𝒞              (4 / r ^ 2) * volume (shell n) := by simp
      _ ≤ 𝒞              (4 / r ^ 2) * 𝒞              (8 * r ^ 3) := mul_le_mul' le_rfl hvol
      _ = 𝒞              (32 * r) := by
          rw [← 𝒱                  (by positivity)]; congr 1; field_simp [hr.ne']; ring
  have h0null : volume ({(0 : Fin 3 → ℝ)} : Set (Fin 3 → ℝ)) = 0 := by simp
  calc ∫⁻ x, (‖(1 / rad x) ^ 2‖₊ : ENNReal) ∂(diskMeasure 3)
      = ∫⁻ x in interior (closedDisk 3) \ {0}, (‖(1 / rad x) ^ 2‖₊ : ENNReal) ∂volume := by
          unfold diskMeasure
          have hae_s : (interior (closedDisk 3) \ {0} : Set (Fin 3 → ℝ)) =ᵐ[volume] interior (closedDisk 3) :=
            sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right h0null)
          rw [Measure.restrict_congr_set hae_s]
    _ ≤ ∫⁻ x in ⋃ n, shell n, (‖(1 / rad x) ^ 2‖₊ : ENNReal) ∂volume := lintegral_mono_set hcov
    _ ≤ ∑' n, ∫⁻ x in shell n, (‖(1 / rad x) ^ 2‖₊ : ENNReal) ∂volume := lintegral_iUnion_le _ _
    _ ≤ ∑' n, 𝒞              (32 * (2 : ℝ)⁻¹ ^ n) := 𝔦                    hshell
    _ = 𝒞              (∑' n : ℕ, 32 * (2 : ℝ)⁻¹ ^ n) :=
        (𝔔                             (fun n => by positivity)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 32)).symm
    _ < ⊤ := 𝒹                    

/-- Smooth radial cutoff on `ℝ` vanishing on `[0, 1]` and equal to `1` on `[2, ∞)`. -/
lemma exists_radial_cutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧
      (∀ s, 0 ≤ s → s ≤ 1 → χ s = 0) ∧ (∀ s ≥ 2, χ s = 1) ∧
      ∃ L ≥ (0 : ℝ), ∀ s, |deriv χ s| ≤ L := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χ : ℝ → ℝ := fun s => 1 - b s
  have hcd : ContDiff ℝ ∞ χ := contDiff_const.sub b.contDiff
  have hcd_d : Continuous (deriv χ) :=
    ((hcd.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn hcd_d.continuousOn
  refine ⟨χ, hcd, fun s => ⟨sub_nonneg.mpr b.le_one, sub_le_self _ b.nonneg⟩,
    fun s h0 h1 => sub_eq_zero.mpr (b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, 𝒻           , sub_zero, abs_of_nonneg h0]; exact h1)).symm,
    fun s hs => sub_eq_self.mpr (b.zero_of_le_dist (by
      rw [𝒻           , sub_zero]; exact hs.trans (le_abs_self s))),
    max 0 L, le_max_left _ _, fun s => ?_⟩
  by_cases hs : |s| ≤ 3
  · have hLs : ‖deriv χ s‖ ≤ L := hL s (abs_le.mp hs)
    rw [𝒪               ] at hLs; exact hLs.trans (le_max_right 0 L)
  · have hev : χ =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.mp hs)] with y (hy : 3 < |y|)
      have hbd : (2 : ℝ) ≤ dist y 0 := by rw [𝒻           , sub_zero]; linarith
      simp [χ, b.zero_of_le_dist hbd]
    rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_left 0 L

/-- Integration by parts on `diskMeasure 3` for functions `C¹` off the `z`-axis and bounded. -/
lemma isWeakPartial_of_offAxis (i : Fin 3) {f df : (Fin 3 → ℝ) → ℝ}
    (hdiff : ∀ x ∈ offAxis, DifferentiableAt ℝ f x ∧ pderiv i f x = df x)
    (hcf : ContinuousOn f offAxis)
    (hcdf : ContinuousOn df offAxis)
    (hfb : ∃ M ≥ (0 : ℝ), ∀ x ∈ offAxis, x ∈ interior (closedDisk 3) → |f x| ≤ M)
    (hdfi : Integrable df (diskMeasure 3)) :
    IsWeakPartial i f df := by
  have := isFiniteMeasure_disk
  obtain ⟨M, hM, hfM⟩ := hfb
  obtain ⟨χ, hχ_cd, hχ_01, hχ_0, hχ_1, L, hL, hχ_d⟩ := exists_radial_cutoff
  intro φ ⟨hφ_cd, hφ_cs, hφ_supp⟩
  obtain ⟨Mφ, hMφ⟩ := hφ_cs.exists_bound_of_continuous hφ_cd.continuous
  obtain ⟨Mdφ, hMdφ⟩ := (hφ_cs.fderiv ℝ).exists_bound_of_continuous
    ((hφ_cd.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuous)
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg (φ 0)).trans (hMφ 0)
  have hMdφ0 : 0 ≤ Mdφ := (norm_nonneg (fderiv ℝ φ 0)).trans (hMdφ 0)
  have hf_meas : AEStronglyMeasurable f (diskMeasure 3) :=
    ((aestronglyMeasurable_indicator_iff (μ := diskMeasure 3) isOpen_offAxis.measurableSet).mpr
      (hcf.aestronglyMeasurable isOpen_offAxis.measurableSet)).congr
      (by filter_upwards [offAxis_ae_disk] with x hx; simp [𝒶                    hx])
  have hf_int : Integrable f (diskMeasure 3) :=
    Integrable.mono' (integrable_const M) hf_meas
      (by filter_upwards [offAxis_ae_disk, ae_restrict_mem isOpen_interior.measurableSet] with x hx hxi; rw [𝒪               ]; exact hfM x hx hxi)
  -- Smooth cutoff sequence `η n x = χ (rhoSq x / δ_n ^ 2)` (note `rhoSq` is smooth!)
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n => by positivity
  let η : ℕ → (Fin 3 → ℝ) → ℝ := fun n x => χ (𝒥         (rhoSq x) / δ n)
  have hη_off : ∀ n x, δ n < 𝒥         (rhoSq x) → ContDiffAt ℝ ∞ (η n) x := by
    intro n x hx
    have hrho : rhoSq x ≠ 0 := by
      intro h0; simp [h0] at hx; linarith [hδ_pos n]
    exact hχ_cd.contDiffAt.comp x
      (((𝓨                    hrho).comp x contDiff_rhoSq.contDiffAt).div_const (δ n))
  have hη_cd : ∀ n, ContDiff ℝ ∞ (η n) := fun n => by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases h : 𝒥         (rhoSq x) < δ n
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      have hc : Continuous (fun y => 𝒥         (rhoSq y)) :=
        𝒸.comp                    contDiff_rhoSq.continuous
      filter_upwards [isOpen_lt hc continuous_const |>.mem_nhds h] with y (hy : 𝒥         (rhoSq y) < δ n)
      exact hχ_0 _ (div_nonneg (𝓗                _) (hδ_pos n).le) ((div_le_one (hδ_pos n)).mpr hy.le)
    · by_cases h2 : δ n / 2 < 𝒥         (rhoSq x)
      · have hrho : rhoSq x ≠ 0 := fun h0 => by simp [h0] at h2; linarith [hδ_pos n]
        exact hχ_cd.contDiffAt.comp x
          (((𝓨                    hrho).comp x contDiff_rhoSq.contDiffAt).div_const (δ n))
      · linarith [hδ_pos n]
  have hη_tsupp : ∀ n, tsupport (fun x => η n x * φ x) ⊆
      offAxis ∩ interior (closedDisk 3) := by
    intro n x hx
    have hxφ : x ∈ tsupport φ :=
      tsupport_mul_subset_right hx
    have hxη : x ∈ tsupport (η n) :=
      tsupport_mul_subset_left hx
    refine ⟨?_, hφ_supp hxφ⟩
    by_contra h0
    simp only [offAxis, mem_ofPred_eq, not_not] at h0
    have hlt : 𝒥         (rhoSq x) < δ n := by simp [h0, hδ_pos n]
    have hc : Continuous (fun y => 𝒥         (rhoSq y)) :=
      𝒸.comp                    contDiff_rhoSq.continuous
    have hnot : x ∉ tsupport (η n) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [isOpen_lt hc continuous_const |>.mem_nhds hlt] with y (hy : 𝒥         (rhoSq y) < δ n)
      exact hχ_0 _ (div_nonneg (𝓗                _) (hδ_pos n).le) ((div_le_one (hδ_pos n)).mpr hy.le)
    exact hnot hxη
  have hη_d_le : ∀ n x, |pderiv i (η n) x| ≤ L / δ n := by
    intro n x
    by_cases hx : x ∈ offAxis
    · have hrho : 0 < rhoSq x := lt_of_le_of_ne (by unfold rhoSq; positivity) (Ne.symm hx)
      have hsrho : 0 < 𝒥         (rhoSq x) := 𝒾.mpr             hrho
      have hsr : DifferentiableAt ℝ (fun y => 𝒥         (rhoSq y)) x :=
        DifferentiableAt.sqrt (contDiff_rhoSq.differentiable inf_ne_zero x) hrho.ne'
      have hdr : DifferentiableAt ℝ (fun y => 𝒥         (rhoSq y) / δ n) x := by
        simpa only [div_eq_mul_inv] using hsr.mul_const (δ n)⁻¹
      change |pderiv i (χ ∘ fun y => 𝒥         (rhoSq y) / δ n) x| ≤ _
      rw [pderiv_comp_at (hχ_cd.differentiable inf_ne_zero _) hdr i, abs_mul]
      have hpr : |pderiv i (fun y => 𝒥         (rhoSq y) / δ n) x| ≤ 1 / δ n := by
        have hd : HasDerivAt (fun s => 𝒥         (rhoSq (𝒦               x i s)) / δ n)
            ((if i = 0 then x 0 else if i = 1 then x 1 else 0) / (𝒥         (rhoSq x) * δ n)) (x i) := by
          have hd0 : HasDerivAt (fun s => rhoSq (𝒦               x i s))
              (2 * (if i = 0 then x 0 else if i = 1 then x 1 else 0)) (x i) := by
            fin_cases i
            · exact (((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)).congr_of_eventuallyEq
                (Eventually.of_forall fun s => by simp [rhoSq])).congr_deriv (by simp)
            · exact (((hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2)).congr_of_eventuallyEq
                (Eventually.of_forall fun s => by simp [rhoSq])).congr_deriv (by simp)
            · exact ((hasDerivAt_const (x 2) (x 0 ^ 2 + x 1 ^ 2)).congr_of_eventuallyEq
                (Eventually.of_forall fun s => by simp [rhoSq])).congr_deriv (by simp)
          have hrx : rhoSq (𝒦               x i (x i)) = rhoSq x := by rw [𝓑                      ]
          have h1 := hsrho.ne'; have h2 := (hδ_pos n).ne'
          exact ((hd0.sqrt (hrx ▸ hrho.ne')).div_const (δ n)).congr_deriv
            (by rw [hrx]; field_simp [h1, h2])
        rw [(hasDerivAt_update_of_diffAt hdr i).unique hd, abs_div, abs_mul,
          abs_of_pos hsrho, abs_of_pos (hδ_pos n),
          div_le_div_iff₀ (mul_pos hsrho (hδ_pos n)) (hδ_pos n)]
        have : |if i = 0 then x 0 else if i = 1 then x 1 else 0| ≤ 𝒥         (rhoSq x) := by
          rw [← 𝔉                  ]; apply 𝓛                
          fin_cases i <;> (dsimp; unfold rhoSq; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
        nlinarith [hδ_pos n]
      exact (mul_le_mul (hχ_d _) hpr (abs_nonneg _) hL).trans (by rw [mul_one_div])
    · have h0 : rhoSq x = 0 := by simpa [offAxis] using hx
      have hev : η n =ᶠ[𝓝 x] fun _ => 0 := by
        have hc : Continuous (fun y => 𝒥         (rhoSq y)) :=
          𝒸.comp                    contDiff_rhoSq.continuous
        filter_upwards [isOpen_lt hc continuous_const |>.mem_nhds
          (by simp [h0, hδ_pos n] : 𝒥         (rhoSq x) < δ n)] with y (hy : 𝒥         (rhoSq y) < δ n)
        exact hχ_0 _ (div_nonneg (𝓗                _) (hδ_pos n).le) ((div_le_one (hδ_pos n)).mpr hy.le)
      simp [pderiv, hev.fderiv_eq]; exact div_nonneg hL (hδ_pos n).le
  have hη_d_supp : ∀ n x, 2 * δ n < 𝒥         (rhoSq x) → pderiv i (η n) x = 0 := by
    intro n x hx
    have hc : Continuous (fun y => 𝒥         (rhoSq y)) :=
      𝒸.comp                    contDiff_rhoSq.continuous
    have hev : η n =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isOpen_lt continuous_const hc |>.mem_nhds hx] with y (hy : 2 * δ n < 𝒥         (rhoSq y))
      exact hχ_1 _ ((le_div_iff₀ (hδ_pos n)).mpr hy.le)
    simp [pderiv, hev.fderiv_eq]
  -- Fubini 1D IBP for each `ψ_n = η n * φ`
  have hibp : ∀ n, ∫ x, df x * (η n x * φ x) ∂(diskMeasure 3) =
      -(∫ x, f x * pderiv i (fun y => η n y * φ y) x ∂(diskMeasure 3)) := by
    intro n
    let ψ : (Fin 3 → ℝ) → ℝ := fun x => η n x * φ x
    have hψ_cd : ContDiff ℝ ∞ ψ := (hη_cd n).mul hφ_cd
    have hψ_cs : HasCompactSupport ψ := hφ_cs.mul_left
    have hts : tsupport ψ ⊆ offAxis ∩ interior (closedDisk 3) := hη_tsupp n
    have h1_eq : ∫ x, df x * ψ x ∂(diskMeasure 3) = ∫ x, df x * ψ x ∂volume := by
      unfold diskMeasure
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hts h).2, mul_zero]
    have h2_eq : ∫ x, f x * pderiv i ψ x ∂(diskMeasure 3) = ∫ x, f x * pderiv i ψ x ∂volume := by
      unfold diskMeasure
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have h0 : x ∉ tsupport ψ := fun h => hx (hts h).2
        have hev := notMem_tsupport_iff_eventuallyEq.mp h0
        have hp0 : pderiv i ψ x = 0 := by simp [pderiv, hev.fderiv_eq]
        rw [hp0, mul_zero]
    have hi1 : Integrable (fun x => df x * ψ x) volume := by
      have hcs : HasCompactSupport (fun x => df x * ψ x) := hψ_cs.mul_left
      refine (Continuous.integrable_of_hasCompactSupport ?_ hcs)
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : x ∈ tsupport ψ
      · exact (hcdf.continuousAt (isOpen_offAxis.mem_nhds (hts hx).1)).mul hψ_cd.continuous.continuousAt
      · exact (continuousAt_const (y := (0 : ℝ))).congr (by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y (hy : ψ y = 0); simp [hy])
    have hi2 : Integrable (fun x => f x * pderiv i ψ x) volume := by
      have hdψ_cont : Continuous (pderiv i ψ) :=
        ((hψ_cd.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const
      have hdψ_cs : HasCompactSupport (pderiv i ψ) :=
        HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun x hx =>
          by
            by_contra h0
            have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp h0
            exact hx (by simp [pderiv, hev.fderiv_eq])
      refine Continuous.integrable_of_hasCompactSupport ?_ (hdψ_cs.mul_left)
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : x ∈ tsupport ψ
      · exact (hcf.continuousAt (isOpen_offAxis.mem_nhds (hts hx).1)).mul hdψ_cont.continuousAt
      · exact (continuousAt_const (y := (0 : ℝ))).congr (by
          filter_upwards [IsOpen.mem_nhds (isClosed_tsupport (f := ψ)).isOpen_compl hx] with y hy
          have hev : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
          have hp0 : pderiv i ψ y = 0 := by simp [pderiv, hev.fderiv_eq]
          simp [hp0])
    have hi0 : Integrable (fun x => f x * ψ x) volume := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (hψ_cs.mul_left)
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : x ∈ tsupport ψ
      · exact (hcf.continuousAt (isOpen_offAxis.mem_nhds (hts hx).1)).mul hψ_cd.continuous.continuousAt
      · exact (continuousAt_const (y := (0 : ℝ))).congr (by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y (hy : ψ y = 0); simp [hy])
    rw [h1_eq, h2_eq]
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
    have hmp : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
    have hi1c : Integrable (fun p : ℝ × (Fin 2 → ℝ) => df (e p) * ψ (e p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hi1
    have hi2c : Integrable (fun p : ℝ × (Fin 2 → ℝ) => f (e p) * pderiv i ψ (e p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hi2
    have hi0c : Integrable (fun p : ℝ × (Fin 2 → ℝ) => f (e p) * ψ (e p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hi0
    rw [← hmp.integral_comp' (g := fun x => df x * ψ x),
        ← hmp.integral_comp' (g := fun x => f x * pderiv i ψ x)]
    change ∫ p : ℝ × (Fin 2 → ℝ), df (e p) * ψ (e p) ∂(volume.prod volume) =
      -(∫ p : ℝ × (Fin 2 → ℝ), f (e p) * pderiv i ψ (e p) ∂(volume.prod volume))
    rw [integral_prod_symm _ hi1c, integral_prod_symm _ hi2c, ← integral_neg]
    have hline : ∀ᵐ y : Fin 2 → ℝ ∂volume,
        ∫ s : ℝ, df (e (s, y)) * ψ (e (s, y)) = -(∫ s : ℝ, f (e (s, y)) * pderiv i ψ (e (s, y))) := by
      filter_upwards [hi1c.prod_left_ae, hi2c.prod_left_ae, hi0c.prod_left_ae] with y hy1 hy2 hy0
      have he_upd : ∀ s t : ℝ, 𝒦               (e (s, y)) i t = e (t, y) := by
        intro s t; ext k
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        by_cases hk : k = i
        · subst hk; simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          simp [Fin.succAbove_ne]
      have hu : ∀ s ∈ tsupport (fun t => ψ (e (t, y))),
          HasDerivAt (fun t => f (e (t, y))) (df (e (s, y))) s := by
        intro s hs
        have hmem : e (s, y) ∈ tsupport ψ := by
          by_contra h0
          have hev := notMem_tsupport_iff_eventuallyEq.mp h0
          have hc : Continuous (fun t : ℝ => e (t, y)) := by
            rw [continuous_pi_iff]; intro k
            by_cases hk : k = i
            · subst hk; simpa [e] using continuous_id'
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
              simpa [e] using continuous_const
          exact (notMem_tsupport_iff_eventuallyEq.mpr (hc.continuousAt.eventually hev)) hs
        have ⟨hdf, heq⟩ := hdiff _ (hts hmem).1
        have h := hasDerivAt_update_of_diffAt hdf i
        have hsi : e (s, y) i = s := by simp [e]
        simp_rw [he_upd s] at h; rwa [hsi, heq] at h
      have hv : ∀ s, HasDerivAt (fun t => ψ (e (t, y))) (pderiv i ψ (e (s, y))) s := by
        intro s
        have h := hasDerivAt_update_of_diffAt (hψ_cd.differentiable inf_ne_zero (e (s, y))) i
        have hsi : e (s, y) i = s := by simp [e]
        simp_rw [he_upd s] at h; rwa [hsi] at h
      have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable hu (fun s _ => hv s) hy2 hy1 hy0
      linarith
    exact integral_congr_ae hline
  -- Pass `n → ∞`
  have hη_lim : ∀ x ∈ offAxis, Tendsto (fun n => η n x) atTop (𝓝 1) := by
    intro x hx
    have hs : 0 < 𝒥         (rhoSq x) :=
      𝒾.mpr             (lt_of_le_of_ne (by unfold rhoSq; positivity) (Ne.symm hx))
    refine tendsto_const_nhds.congr' ?_
    have hdiv : Tendsto (fun n : ℕ => 𝒥         (rhoSq x) * ((n : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop hs (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    filter_upwards [hdiv.eventually_ge_atTop 2] with n (hn : 2 ≤ _)
    symm; exact hχ_1 _ (by simpa [δ, div_eq_mul_inv] using hn)
  have hlhs : Tendsto (fun n => ∫ x, df x * (η n x * φ x) ∂(diskMeasure 3)) atTop
      (𝓝 (∫ x, df x * φ x ∂(diskMeasure 3))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => Mφ * ‖df x‖)
      (fun n => hdfi.1.mul (((hη_cd n).mul hφ_cd).continuous.aestronglyMeasurable))
      (hdfi.norm.const_mul Mφ) (fun n => ?_) ?_
    · filter_upwards with x
      rw [norm_mul, norm_mul, 𝒩                   (hχ_01 _).1]
      calc ‖df x‖ * (η n x * ‖φ x‖) ≤ ‖df x‖ * (1 * Mφ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hχ_01 _).2 (hMφ x) (norm_nonneg _) zero_le_one) (norm_nonneg _)
        _ = Mφ * ‖df x‖ := by ring
    · filter_upwards [offAxis_ae_disk] with x hx
      simpa using ((hη_lim x hx).mul_const (φ x)).const_mul (df x)
  have hrhs1 : Tendsto (fun n => ∫ x, f x * (η n x * pderiv i φ x) ∂(diskMeasure 3)) atTop
      (𝓝 (∫ x, f x * pderiv i φ x ∂(diskMeasure 3))) := by
    have hdφ_c : Continuous (pderiv i φ) :=
      ((hφ_cd.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const
    have hdφ_b : ∀ x, ‖pderiv i φ x‖ ≤ Mdφ := fun x => by
      calc ‖fderiv ℝ φ x (Pi.single i 1)‖
          ≤ ‖fderiv ℝ φ x‖ * ‖(Pi.single i (1 : ℝ) : Fin 3 → ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mdφ * 1 := mul_le_mul (hMdφ x) (by rw [Pi.norm_single]; simp) (norm_nonneg _) hMdφ0
        _ = Mdφ := mul_one _
    refine tendsto_integral_of_dominated_convergence (fun _ => M * Mdφ)
      (fun n => hf_meas.mul (((hη_cd n).continuous.mul hdφ_c).aestronglyMeasurable))
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [offAxis_ae_disk, ae_restrict_mem isOpen_interior.measurableSet] with x hx hxi
      rw [norm_mul, norm_mul, 𝒪                (f x), 𝒩                   (hχ_01 _).1]
      exact mul_le_mul (hfM x hx hxi)
        ((mul_le_mul (hχ_01 _).2 (hdφ_b x) (norm_nonneg _) zero_le_one).trans (one_mul _).le)
        (mul_nonneg (hχ_01 _).1 (norm_nonneg _)) hM
    · filter_upwards [offAxis_ae_disk] with x hx
      simpa using ((hη_lim x hx).mul_const (pderiv i φ x)).const_mul (f x)
  have hrhs2 : Tendsto (fun n => ∫ x, f x * (pderiv i (η n) x * φ x) ∂(diskMeasure 3)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hd_lim : Tendsto (fun n : ℕ => 32 * M * L * Mφ * δ n) atTop (𝓝 0) := by
      simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (32 * M * L * Mφ)
    filter_upwards [Metric.tendsto_nhds.mp hd_lim ε hε] with n hn
    rw [𝒻           , sub_zero] at hn ⊢
    rw [abs_of_nonneg (by positivity)] at hn
    let S : Set (Fin 3 → ℝ) := {x ∈ interior (closedDisk 3) | rhoSq x ≤ (2 * δ n) ^ 2}
    have hSm : MeasurableSet S := isOpen_interior.measurableSet.inter
      (measurableSet_le contDiff_rhoSq.continuous.measurable measurable_const)
    have hvol : (volume S).toReal ≤ 32 * δ n ^ 2 := by
      have hv := volume_cyl_le (mul_pos (by norm_num : (0 : ℝ) < 2) (hδ_pos n))
      calc (volume S).toReal ≤ (𝒞              (8 * (2 * δ n) ^ 2)).toReal :=
            𝓰                        (lt_of_le_of_lt hv 𝒹                    ).ne 𝓐                     |>.mpr hv
        _ = 32 * δ n ^ 2 := by rw [𝓇                     (by positivity)]; ring
    have heq : ∫ x, f x * (pderiv i (η n) x * φ x) ∂(diskMeasure 3) =
        ∫ x in S, f x * (pderiv i (η n) x * φ x) ∂volume := by
      unfold diskMeasure
      rw [← Measure.restrict_restrict_of_subset (fun x hx => hx.1 : S ⊆ interior (closedDisk 3))]
      symm; apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      by_cases hi : x ∈ interior (closedDisk 3)
      · have hgt : (2 * δ n) ^ 2 < rhoSq x := not_le.mp fun h => hx ⟨hi, h⟩
        have : 2 * δ n < 𝒥         (rhoSq x) := by
          rw [← 𝓥            (by positivity : 0 ≤ 2 * δ n)]; exact 𝖄                 (by positivity) hgt
        simp [hη_d_supp n x this]
      · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hi (hφ_supp h)
        simp [this]
    rw [heq, ← 𝒪               ]
    calc ‖∫ x in S, f x * (pderiv i (η n) x * φ x) ∂volume‖
        ≤ (M * (L / δ n) * Mφ) * volume.real S := by
          refine norm_setIntegral_le_of_norm_le_const_ae (lt_of_le_of_lt
            (volume_cyl_le (mul_pos two_pos (hδ_pos n))) 𝒹                    ) ?_
          have hae : ∀ᵐ x ∂volume.restrict S, x ∈ offAxis :=
            ae_mono (Measure.restrict_mono (fun x (hx : x ∈ S) => hx.1) le_rfl) offAxis_ae_disk
          have hxs_ae : ∀ᵐ x ∂volume.restrict S, x ∈ S := ae_restrict_mem hSm
          filter_upwards [hae, hxs_ae] with x hx hxs
          rw [norm_mul, norm_mul, 𝒪                (f x), 𝒪                (pderiv i (η n) x), mul_assoc M]
          exact mul_le_mul (hfM x hx hxs.1) (mul_le_mul (hη_d_le n x) (hMφ x) (norm_nonneg _)
            (div_nonneg hL (hδ_pos n).le)) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hM
      _ ≤ (M * (L / δ n) * Mφ) * (32 * δ n ^ 2) :=
          mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = 32 * M * L * Mφ * δ n := by have hdn := (hδ_pos n).ne'; field_simp [hdn]
      _ < ε := hn
  have hrhs : Tendsto (fun n => -(∫ x, f x * pderiv i (fun y => η n y * φ y) x ∂(diskMeasure 3))) atTop
      (𝓝 (-(∫ x, f x * pderiv i φ x ∂(diskMeasure 3)))) := by
    have hsplit : ∀ n, ∫ x, f x * pderiv i (fun y => η n y * φ y) x ∂(diskMeasure 3) =
        (∫ x, f x * (pderiv i (η n) x * φ x) ∂(diskMeasure 3)) +
        (∫ x, f x * (η n x * pderiv i φ x) ∂(diskMeasure 3)) := by
      intro n
      have hd1 : Continuous (pderiv i (η n)) :=
        (((hη_cd n).fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const
      have hd2 : Continuous (pderiv i φ) :=
        ((hφ_cd.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const
      have hint1 : Integrable (fun x => f x * (pderiv i (η n) x * φ x)) (diskMeasure 3) :=
        Integrable.mono' (integrable_const (M * (L / δ n) * Mφ))
          (hf_meas.mul ((hd1.mul hφ_cd.continuous).aestronglyMeasurable))
          (by filter_upwards [offAxis_ae_disk, ae_restrict_mem isOpen_interior.measurableSet] with x hx hxi
              rw [norm_mul, norm_mul, 𝒪                (f x), 𝒪                (pderiv i (η n) x), mul_assoc M]
              exact mul_le_mul (hfM x hx hxi) (mul_le_mul (hη_d_le n x) (hMφ x) (norm_nonneg _)
                (div_nonneg hL (hδ_pos n).le)) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hM)
      have hint2 : Integrable (fun x => f x * (η n x * pderiv i φ x)) (diskMeasure 3) :=
        Integrable.mono' (integrable_const (M * Mdφ))
          (hf_meas.mul (((hη_cd n).continuous.mul hd2).aestronglyMeasurable))
          (by filter_upwards [offAxis_ae_disk, ae_restrict_mem isOpen_interior.measurableSet] with x hx hxi
              rw [norm_mul, norm_mul, 𝒪               , 𝒩                   (hχ_01 _).1]
              have hdφ_b : ‖pderiv i φ x‖ ≤ Mdφ := by
                have h1 : ‖(Pi.single i (1 : ℝ) : Fin 3 → ℝ)‖ ≤ 1 := by rw [Pi.norm_single]; simp
                exact (ContinuousLinearMap.le_opNorm (fderiv ℝ φ x) (Pi.single i 1)).trans
                  ((mul_le_mul (hMdφ x) h1 (norm_nonneg _) hMdφ0).trans (mul_one _).le)
              exact mul_le_mul (hfM x hx hxi)
                ((mul_le_mul (hχ_01 _).2 hdφ_b (norm_nonneg _) zero_le_one).trans (one_mul _).le)
                (mul_nonneg (hχ_01 _).1 (norm_nonneg _)) hM)
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hpm := pderiv_mul_at (f := η n) (g := φ) ((hη_cd n).differentiable inf_ne_zero x) (hφ_cd.differentiable inf_ne_zero x) i
      dsimp only [pderiv] at hpm ⊢; rw [hpm]; ring
    simp_rw [hsplit]
    simpa using (hrhs2.add hrhs1).neg
  simp_rw [hibp] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

theorem coneF_hasW22Jacobian : HasW22Jacobian coneF coneJ := by
  have := isFiniteMeasure_disk
  have hae := offAxis_ae_disk
  have hF_reg := fun a => rad_mul_homog0_bounds (homog0_psiF a)
  have hJ_meas : ∀ a i, AEStronglyMeasurable (fun x => coneJ x a i) (diskMeasure 3) := fun a i => by
    have hc : ContinuousOn (fun x => coneJ x a i) offAxis := fun x hx =>
      ((contDiffAt_pderiv ((hF_reg a).1 x hx) i).continuousAt.congr
        (by filter_upwards [isOpen_offAxis.mem_nhds hx] with y hy; simp [coneJ, hy] : pderiv i (fun y => coneF y a) =ᶠ[𝓝 x] fun y => coneJ y a i)).continuousWithinAt
    exact ((aestronglyMeasurable_indicator_iff (μ := diskMeasure 3) isOpen_offAxis.measurableSet).mpr
      (hc.aestronglyMeasurable isOpen_offAxis.measurableSet)).congr
      (by filter_upwards [hae] with x hx; simp [𝒶                    hx])
  have hJ_lp : ∀ a i, MemLp (fun x => coneJ x a i) 2 (diskMeasure 3) := fun a i =>
    MemLp.of_bound (hJ_meas a i) 1 (by
      filter_upwards [hae] with x hx; rw [𝒪               ]; exact coneJ_entry_abs_le_one hx a i)
  refine ⟨fun a => ?_, fun a i => ⟨⟨hJ_lp a i, fun j => ?_⟩, ?_⟩⟩
  · obtain ⟨C, hC, hb⟩ := (hF_reg a).2
    have hc : ContinuousOn (fun x => coneF x a) offAxis := fun x hx =>
      ((hF_reg a).1 x hx).continuousAt.continuousWithinAt
    have hm : AEStronglyMeasurable (fun x => coneF x a) (diskMeasure 3) :=
      ((aestronglyMeasurable_indicator_iff (μ := diskMeasure 3) isOpen_offAxis.measurableSet).mpr
        (hc.aestronglyMeasurable isOpen_offAxis.measurableSet)).congr
        (by filter_upwards [hae] with x hx; simp [𝒶                    hx])
    refine MemLp.of_bound hm C ?_
    have hsub : ∀ᵐ x ∂(diskMeasure 3), x ∈ interior (closedDisk 3) :=
      ae_restrict_mem isOpen_interior.measurableSet
    filter_upwards [hae, hsub] with x hx hxi
    rw [interior_closedDisk3] at hxi
    have hr1 : rad x ≤ 1 := by rw [← 𝓻            ]; exact 𝓛                 hxi.le
    rw [𝒪               ]; exact (hb x hx).1.trans (mul_le_of_le_one_right hC hr1)
  · obtain ⟨C, hC, hb⟩ := (hF_reg a).2
    let dJ : (Fin 3 → ℝ) → ℝ := fun x => pderiv j (fun y => coneJ y a i) x
    have hdJ_eq : ∀ x ∈ offAxis, dJ x = pderiv j (pderiv i (fun y => coneF y a)) x := by
      intro x hx
      have hev : (fun y => coneJ y a i) =ᶠ[𝓝 x] pderiv i (fun y => coneF y a) := by
        filter_upwards [isOpen_offAxis.mem_nhds hx] with y hy; simp [coneJ, hy]
      simp [dJ, pderiv, hev.fderiv_eq]
    have hdJ_cont : ContinuousOn dJ offAxis := fun x hx => by
      have hcd2 : ContDiffAt ℝ 2 (fun y => coneF y a) x := (hF_reg a).1 x hx
      have hfd0 : ContinuousAt (fderiv ℝ (pderiv i (fun y => coneF y a))) x :=
        ((contDiffAt_pderiv hcd2 i).fderiv_right (m := 0) (by norm_num)).continuousAt
      have hcd0 : ContinuousAt (pderiv j (pderiv i (fun y => coneF y a))) x :=
        hfd0.clm_apply continuousAt_const
      exact (hcd0.congr (by
        filter_upwards [isOpen_offAxis.mem_nhds hx] with y hy using (hdJ_eq y hy).symm)).continuousWithinAt
    have hdJ_meas : AEStronglyMeasurable dJ (diskMeasure 3) :=
      ((aestronglyMeasurable_indicator_iff (μ := diskMeasure 3) isOpen_offAxis.measurableSet).mpr
        (hdJ_cont.aestronglyMeasurable isOpen_offAxis.measurableSet)).congr
        (by filter_upwards [hae] with x hx; simp [𝒶                    hx])
    have hdJ_lp : MemLp dJ 2 (diskMeasure 3) :=
      MemLp.mono' (memLp_inv_rad.const_mul C) hdJ_meas (by
        filter_upwards [hae] with x hx
        rw [𝒪               , hdJ_eq x hx, mul_one_div]; exact (hb x hx).2.2 i j)
    refine ⟨dJ, hdJ_lp, isWeakPartial_of_offAxis j (fun x hx => ?_) ?_ hdJ_cont
      ⟨1, zero_le_one, fun x hx _ => coneJ_entry_abs_le_one hx a i⟩
      (hdJ_lp.integrable one_le_two)⟩
    · have hev : (fun y => coneJ y a i) =ᶠ[𝓝 x] pderiv i (fun y => coneF y a) := by
        filter_upwards [isOpen_offAxis.mem_nhds hx] with y hy; simp [coneJ, hy]
      exact ⟨((contDiffAt_pderiv ((hF_reg a).1 x hx) i).differentiableAt one_ne_zero).congr_of_eventuallyEq hev, rfl⟩
    · intro x hx
      have hc0 : ContinuousAt coneJ x :=
        (continuousOn_coneJ x fun h0 => hx (by simp [h0, rhoSq])).continuousAt
          (isOpen_ne.mem_nhds fun h0 => hx (by simp [h0, rhoSq]))
      have hca : ContinuousAt (fun y => coneJ y a i) x :=
        (continuous_apply i).continuousAt.comp ((continuous_apply a).continuousAt.comp hc0)
      exact hca.continuousWithinAt
  · obtain ⟨C, hC, hb⟩ := (hF_reg a).2
    refine isWeakPartial_of_offAxis i
      (fun x hx => ⟨((hF_reg a).1 x hx).differentiableAt (by norm_num), by simp [coneJ, hx]⟩)
      (fun x hx => ((hF_reg a).1 x hx).continuousAt.continuousWithinAt)
      (fun x hx => ((contDiffAt_pderiv ((hF_reg a).1 x hx) i).continuousAt.congr
        (by filter_upwards [isOpen_offAxis.mem_nhds hx] with y hy; simp [coneJ, hy] : pderiv i (fun y => coneF y a) =ᶠ[𝓝 x] fun y => coneJ y a i)).continuousWithinAt)
      ⟨C, hC, fun x hx hxi => by
        rw [interior_closedDisk3] at hxi
        exact (hb x hx).1.trans (mul_le_of_le_one_right hC
          (by rw [← 𝓻            ]; exact 𝓛                 hxi.le))⟩
      ((hJ_lp a i).integrable one_le_two)

end

/-! ### Section 3: 3D mollification, stereographic slicing, and 2D Poincaré lift -/

noncomputable section

lemma extract_unit_normal_w12
    {Q : (Fin 3 → ℝ) → Matrix (Fin 5) (Fin 5) ℝ}
    (hQ : IsW12NormalSection (show (3 : ℕ) ≤ 5 by omega) Q)
    (hiso : ∀ᵐ x ∂(diskMeasure 3),
      IsPositiveIsometricSum (show (3 : ℕ) ≤ 5 by omega)
        (1 : Matrix (Fin 5) (Fin 5) ℝ) (coneJ x) (Q x)) :
    ∃ (q : (Fin 3 → ℝ) → Fin 5 → ℝ) (dq : Fin 5 → Fin 3 → (Fin 3 → ℝ) → ℝ),
      (∀ a, MemLp (fun x => q x a) 2 volume) ∧
      (∀ a i, MemLp (dq a i) 2 volume) ∧
      (∀ a i (φ : (Fin 3 → ℝ) → ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior (closedDisk 3) →
        (∫ x, dq a i x * φ x) = -(∫ x, q x a * pderiv i φ x)) ∧
      (∀ᵐ x ∂(diskMeasure 3),
        (∑ a : Fin 5, q x a ^ 2 = 1) ∧
        (∀ i : Fin 3, ∑ a : Fin 5, coneJ x a i * q x a = 0)) := by
  let S := interior (closedDisk 3)
  have hSm : MeasurableSet S := isOpen_interior.measurableSet
  let hk : (3 : ℕ) ≤ 5 := by omega
  let q : (Fin 3 → ℝ) → Fin 5 → ℝ := fun x a => S.indicator (fun y => Q y a 3) x
  have hdq_ex : ∀ a : Fin 5, ∀ i : Fin 3,
      ∃ df, MemLp df 2 (diskMeasure 3) ∧ IsWeakPartial i (fun x => Q x a 3) df :=
    fun a i => (hQ.1 a 3).2 i
  choose dq0 hdq0_lp hdq0_wk using hdq_ex
  let dq : Fin 5 → Fin 3 → (Fin 3 → ℝ) → ℝ := fun a i => S.indicator (dq0 a i)
  refine ⟨q, dq, fun a => ?_, fun a i => ?_, fun a i φ hφ1 hφ2 hφ3 => ?_, ?_⟩
  · exact ⟨(aestronglyMeasurable_indicator_iff hSm).mpr (hQ.1 a 3).1.1, by rw [eLpNorm_indicator_eq_eLpNorm_restrict hSm]; exact (hQ.1 a 3).1.2⟩
  · exact ⟨(aestronglyMeasurable_indicator_iff hSm).mpr (hdq0_lp a i).1, by rw [eLpNorm_indicator_eq_eLpNorm_restrict hSm]; exact (hdq0_lp a i).2⟩
  · have h1 : ∫ x, dq a i x * φ x = ∫ x, dq0 a i x * φ x ∂(diskMeasure 3) := by
      have hind : (fun x => dq a i x * φ x) = S.indicator (fun x => dq0 a i x * φ x) := by
        ext x; by_cases hx : x ∈ S <;> simp [dq, hx]
      rw [hind, integral_indicator hSm]; rfl
    have h2 : ∫ x, q x a * pderiv i φ x = ∫ x, Q x a 3 * fderiv ℝ φ x (Pi.single i 1) ∂(diskMeasure 3) := by
      have hind : (fun x => q x a * pderiv i φ x) =
          S.indicator (fun x => Q x a 3 * fderiv ℝ φ x (Pi.single i 1)) := by
        ext x; by_cases hx : x ∈ S <;> simp [q, pderiv, hx]
      rw [hind, integral_indicator hSm]; rfl
    rw [h1, h2]; exact hdq0_wk a i φ ⟨hφ1, hφ2, hφ3⟩
  · filter_upwards [hiso, self_mem_ae_restrict hSm] with x ⟨A, hAt, hAn, hAA, _⟩ hxS
    have hq_eq : ∀ a, q x a = A a 3 := by
      intro a
      have hn : IsNormal hk (1 : Matrix (Fin 5) (Fin 5) ℝ) (Pi.single 3 1) := by
        intro i; rw [𝕬                ]; fin_cases i <;> simp
      have hmv := congr_fun (hAn _ hn) a
      simp only [𝔜                       , 𝔵               ] at hmv
      change S.indicator (fun y => Q y a 3) x = A a 3
      rw [𝒶                    hxS, ← hmv]
    have hJ_eq : ∀ (i : Fin 3) a, coneJ x a i = A a (Fin.castLE hk i) := by
      intro i a
      have hmv := congr_fun (hAt i) a
      simp only [tangentVector, 𝔜                       , 𝔵               ] at hmv
      exact hmv.symm
    refine ⟨?_, fun i => ?_⟩
    · have h33 := congr_fun (congr_fun hAA 3) 3
      simp only [𝓆               , 𝓏                     , 𝓠               , ↓reduceIte] at h33
      simpa only [hq_eq, sq] using h33
    · have hi3 := congr_fun (congr_fun hAA (Fin.castLE hk i)) 3
      have hne : Fin.castLE hk i ≠ (3 : Fin 5) := by intro h; have := congr_arg Fin.val h; dsimp at this; omega
      simp only [𝓆               , 𝓏                     , 𝓠               , hne, ↓reduceIte] at hi3
      simpa only [hq_eq, hJ_eq] using hi3

def mollBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : Fin 3 → ℝ) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

def mollKer (ε : ℝ) (hε : 0 < ε) : (Fin 3 → ℝ) → ℝ :=
  (mollBump ε hε).normed volume

def moll3 (ε : ℝ) (hε : 0 < ε) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∫ y, mollKer ε hε (x - y) * f y

lemma mollKer_props {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (mollKer ε hε) ∧
    HasCompactSupport (mollKer ε hε) ∧
    (∀ z, 0 ≤ mollKer ε hε z) ∧
    (∀ z, ε ≤ ‖z‖ → mollKer ε hε z = 0) ∧
    (∫ z, mollKer ε hε z = 1) ∧
    Integrable (mollKer ε hε) volume := by
  let b := mollBump ε hε
  have hcd : ContDiff ℝ ∞ (mollKer ε hε) := b.contDiff_normed
  have hcs : HasCompactSupport (mollKer ε hε) := b.hasCompactSupport_normed
  refine ⟨hcd, hcs, fun z => b.nonneg_normed z,
    fun z hz => by
      have : z ∉ 𝕖                (mollKer ε hε) := by
        rw [mollKer, b.support_normed_eq, Metric.mem_ball, dist_zero_right]; exact not_lt.mpr hz
      exact 𝕗.mp                       this,
    b.integral_normed, hcd.continuous.integrable_of_hasCompactSupport hcs⟩

lemma moll3_eq_sub {ε : ℝ} (hε : 0 < ε) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    moll3 ε hε f x = ∫ z, mollKer ε hε z * f (x - z) := by
  unfold moll3
  simpa [sub_sub_cancel] using (integral_sub_left_eq_self (fun y => mollKer ε hε (x - y) * f y) volume x).symm

lemma mp_sub_left (x : Fin 3 → ℝ) :
    MeasurePreserving (fun z : Fin 3 → ℝ => x - z) volume volume :=
  ⟨(continuous_const.sub continuous_id').measurable, Measure.map_sub_left_eq_self volume x⟩

lemma moll3_sq_integral_le {ε : ℝ} (hε : 0 < ε) {h : (Fin 3 → ℝ) → ℝ} (hh : MemLp h 2 volume) :
    Integrable (fun x => moll3 ε hε h x ^ 2) volume ∧ ∫ x, moll3 ε hε h x ^ 2 ≤ ∫ x, h x ^ 2 := by
  obtain ⟨hk_cd, hk_cs, hk_nn, _, hk_int1, hk_int⟩ := mollKer_props hε
  obtain ⟨Mk, hMk⟩ := hk_cs.exists_bound_of_continuous hk_cd.continuous
  have hsq_int : Integrable (fun x => h x ^ 2) volume := hh.integrable_sq
  -- Cleaner: Tonelli via `lintegral`.
  have hpt : ∀ x, moll3 ε hε h x ^ 2 ≤ ∫ z, mollKer ε hε z * h (x - z) ^ 2 := by
    intro x
    rw [moll3_eq_sub hε]
    have hhz : MemLp (fun z => h (x - z)) 2 volume := by
      have hmp := mp_sub_left x
      exact hh.comp_measurePreserving hmp
    have hsk : MemLp (fun z => 𝒥         (mollKer ε hε z)) 2 volume :=
      (memLp_two_iff_integrable_sq (𝒸.comp_aestronglyMeasurable                    hk_int.1)).mpr
        (hk_int.congr (Eventually.of_forall fun z => (𝒿            (hk_nn z)).symm))
    have hsh : MemLp (fun z => 𝒥         (mollKer ε hε z) * |h (x - z)|) 2 volume := by
      refine (memLp_two_iff_integrable_sq
        ((𝒸.comp_aestronglyMeasurable                    hk_int.1).mul hhz.1.norm)).mpr ?_
      have hint : Integrable (fun z => mollKer ε hε z * h (x - z) ^ 2) volume :=
        Integrable.mono' (hhz.integrable_sq.const_mul Mk)
          (hk_int.1.mul (hhz.integrable_sq.1))
          (Eventually.of_forall fun z => by
            rw [norm_mul, 𝒩                   (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_right (hMk z) (sq_nonneg _))
      exact hint.congr (Eventually.of_forall fun z => by
        dsimp; rw [mul_pow, 𝒿            (hk_nn z), sq_abs])
    calc (∫ z, mollKer ε hε z * h (x - z)) ^ 2
        ≤ (∫ z, |mollKer ε hε z * h (x - z)|) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (integral_nonneg fun z => abs_nonneg _)]
            exact abs_integral_le_integral_abs)
      _ = (∫ z, 𝒥         (mollKer ε hε z) * (𝒥         (mollKer ε hε z) * |h (x - z)|)) ^ 2 := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only; rw [abs_mul, abs_of_nonneg (hk_nn z), ← mul_assoc, 𝔴                  (hk_nn z)]
      _ ≤ (∫ z, 𝒥         (mollKer ε hε z) ^ 2) *
          (∫ z, (𝒥         (mollKer ε hε z) * |h (x - z)|) ^ 2) := by
          have hsk2 : MemLp (fun z => 𝒥         (mollKer ε hε z)) (𝒞              2) volume := by simpa using hsk
          have hsh2 : MemLp (fun z => 𝒥         (mollKer ε hε z) * |h (x - z)|) (𝒞              2) volume := by simpa using hsh
          have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hsk2 hsh2
          have h1 : 0 ≤ ∫ z, 𝒥         (mollKer ε hε z) * (𝒥         (mollKer ε hε z) * |h (x - z)|) :=
            integral_nonneg fun z => by positivity
          have hle : ∫ z, 𝒥         (mollKer ε hε z) * (𝒥         (mollKer ε hε z) * |h (x - z)|) ≤
              (∫ z, 𝒥         (mollKer ε hε z) ^ 2) ^ (1 / 2 : ℝ) *
              (∫ z, (𝒥         (mollKer ε hε z) * |h (x - z)|) ^ 2) ^ (1 / 2 : ℝ) := by
            refine (le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
              (hsk.integrable_mul hsh).norm (Eventually.of_forall fun z => by
                dsimp only; rw [𝒪               ]; exact le_abs_self _)) ?_)
            have hcs' : ∫ z, ‖𝒥         (mollKer ε hε z)‖ * ‖𝒥         (mollKer ε hε z) * |h (x - z)|‖ ≤
                (∫ z, ‖𝒥         (mollKer ε hε z)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
                (∫ z, ‖𝒥         (mollKer ε hε z) * |h (x - z)|‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hcs
            refine (le_of_eq (integral_congr_ae (Eventually.of_forall fun z => norm_mul _ _))).trans (hcs'.trans_eq ?_)
            congr 1 <;> (congr 1; refine integral_congr_ae (Eventually.of_forall fun z => ?_); dsimp only; rw [𝒪               , 𝕎            , sq_abs])
          calc _ ≤ ((∫ z, 𝒥         (mollKer ε hε z) ^ 2) ^ (1 / 2 : ℝ) *
                    (∫ z, (𝒥         (mollKer ε hε z) * |h (x - z)|) ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ h1 hle 2
            _ = _ := by
                rw [mul_pow, ← 𝔾                , ← 𝔾                ,
                  ← 𝕏             (integral_nonneg fun _ => sq_nonneg _),
                  ← 𝕏             (integral_nonneg fun _ => sq_nonneg _)]
                norm_num
      _ = ∫ z, mollKer ε hε z * h (x - z) ^ 2 := by
          have he1 : (fun z => 𝒥         (mollKer ε hε z) ^ 2) = mollKer ε hε := by
            ext z; exact 𝒿            (hk_nn z)
          have he2 : (fun z => (𝒥         (mollKer ε hε z) * |h (x - z)|) ^ 2) =
              fun z => mollKer ε hε z * h (x - z) ^ 2 := by
            ext z; rw [mul_pow, 𝒿            (hk_nn z), sq_abs]
          rw [he1, hk_int1, one_mul, he2]
  -- Integrate `hpt` in `x` via `lintegral` (Tonelli needs zero product-integrability proof!)
  obtain ⟨h0, hh0_m, hh0_ae⟩ := hh.1
  have hlin : ∫⁻ x, 𝒞              (moll3 ε hε h x ^ 2) ≤ ∫⁻ x, 𝒞              (h x ^ 2) := by
    calc ∫⁻ x, 𝒞              (moll3 ε hε h x ^ 2)
        ≤ ∫⁻ x, 𝒞              (∫ z, mollKer ε hε z * h (x - z) ^ 2) :=
          lintegral_mono fun x => 𝒴                        (hpt x)
      _ = ∫⁻ x, ∫⁻ z, 𝒞              (mollKer ε hε z * h0 (x - z) ^ 2) := by
          refine lintegral_congr fun x => ?_
          have hmp := mp_sub_left x
          have hae_z : ∀ᵐ z ∂volume, h (x - z) = h0 (x - z) := hmp.quasiMeasurePreserving.ae hh0_ae
          have hint : Integrable (fun z => mollKer ε hε z * h (x - z) ^ 2) volume :=
            Integrable.mono' (((hh.comp_measurePreserving hmp).integrable_sq).const_mul Mk)
              (hk_int.1.mul (hh.comp_measurePreserving hmp).integrable_sq.1)
              (Eventually.of_forall fun z => by
                rw [norm_mul, 𝒩                   (sq_nonneg _)]
                exact mul_le_mul_of_nonneg_right (hMk z) (sq_nonneg _))
          rw [ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun z => mul_nonneg (hk_nn z) (sq_nonneg _))]
          exact lintegral_congr_ae (by filter_upwards [hae_z] with z hz; rw [hz])
      _ = ∫⁻ z, ∫⁻ x, 𝒞              (mollKer ε hε z * h0 (x - z) ^ 2) := by
          refine lintegral_lintegral_swap ?_
          exact (𝓋.comp                        
            ((hk_cd.continuous.measurable.comp measurable_snd).mul
              ((hh0_m.measurable.comp (measurable_fst.sub measurable_snd)).pow_const 2))).aemeasurable
      _ = ∫⁻ z, 𝒞              (mollKer ε hε z) * ∫⁻ x, 𝒞              (h x ^ 2) := by
          refine lintegral_congr fun z => ?_
          simp_rw [𝒱                  (hk_nn z)]
          rw [lintegral_const_mul' _ _ 𝓐                    ]
          congr 1
          rw [lintegral_sub_right_eq_self (fun x => 𝒞              (h0 x ^ 2)) z]
          exact lintegral_congr_ae (by filter_upwards [hh0_ae] with x hx; rw [hx])
      _ = (∫⁻ z, 𝒞              (mollKer ε hε z)) * ∫⁻ x, 𝒞              (h x ^ 2) :=
          lintegral_mul_const _ (𝓋.comp                         hk_cd.continuous.measurable)
      _ = ∫⁻ x, 𝒞              (h x ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hk_int (Eventually.of_forall hk_nn),
            hk_int1, 𝔈                 , one_mul]
  have hrhs_eq := ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ => sq_nonneg _)
  have hfin : ∫⁻ x, 𝒞              (moll3 ε hε h x ^ 2) < ⊤ :=
    lt_of_le_of_lt hlin (hrhs_eq ▸ 𝒹                    )
  have hmoll_cont : Continuous (moll3 ε hε h) := by
    -- Actually even simpler: measurability from `h0`.
    have heq : moll3 ε hε h = fun x => ∫ y, mollKer ε hε (x - y) * h0 y := by
      ext x; exact integral_congr_ae (by filter_upwards [hh0_ae] with y hy; rw [hy])
    rw [heq]; rw [continuous_iff_continuousAt]; intro x0
    obtain ⟨L, hL⟩ := hk_cs.exists_bound_of_continuous hk_cd.continuous
    have hmp0 := (mp_sub_left x0)
    refine continuousAt_of_dominated (bound := fun y => (|L| + 1) * (Metric.closedBall x0 (ε + 1)).indicator (fun y => |h0 y|) y)
      (Eventually.of_forall fun x => (hk_cd.continuous.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul hh0_m.aestronglyMeasurable)
      ?_ ?_ (Eventually.of_forall fun y =>
        ((hk_cd.continuous.comp (continuous_id'.sub continuous_const)).continuousAt.mul continuousAt_const))
    · filter_upwards [Metric.ball_mem_nhds x0 zero_lt_one] with x hx
      filter_upwards with y
      rw [norm_mul, 𝒩                   (hk_nn _), 𝒪               ]
      by_cases hy : y ∈ Metric.closedBall x0 (ε + 1)
      · rw [𝒶                    hy]
        have : mollKer ε hε (x - y) ≤ |L| + 1 :=
          (le_abs_self _).trans ((𝒪                _ ▸ hL (x - y)).trans (by linarith [le_abs_self L]))
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      · have hge : ε ≤ ‖x - y‖ := by
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
          rw [Metric.mem_ball, dist_eq_norm] at hx
          have := norm_sub_le (x0 - y) (x0 - x)
          rw [show (x0 - y) - (x0 - x) = x - y by ext k; simp only [Pi.sub_apply]; ring] at this
          have := norm_sub_rev x0 x
          have h2 := norm_sub_le (x - y) (x - x0)
          rw [show (x - y) - (x - x0) = x0 - y by ext k; simp only [Pi.sub_apply]; ring, norm_sub_rev x0 y] at h2
          have h3 := norm_add_le (x0 - x) (x - y)
          rw [sub_add_sub_cancel] at h3
          linarith [not_le.mp hy]
        rw [(mollKer_props hε).2.2.2.1 _ hge, zero_mul, 𝓔                       hy, mul_zero]
    · have hh0_lp : MemLp h0 2 volume := hh.ae_eq hh0_ae
      have hcb_fin : volume (Metric.closedBall x0 (ε + 1)) < ⊤ := ProperSpace.isCompact_closedBall _ _ |>.measure_lt_top
      have hint_cb : IntegrableOn (fun y => |h0 y|) (Metric.closedBall x0 (ε + 1)) volume := by
        have : IsFiniteMeasure (volume.restrict (Metric.closedBall x0 (ε + 1))) :=
          ⟨by rwa [Measure.restrict_apply_univ]⟩
        exact ((hh0_lp.restrict (Metric.closedBall x0 (ε + 1))).integrable one_le_two).norm.congr
          (Eventually.of_forall fun y => 𝒪                (h0 y))
      exact ((integrable_indicator_iff measurableSet_closedBall).mpr hint_cb).const_mul (|L| + 1)
  have hmoll_int : Integrable (fun x => moll3 ε hε h x ^ 2) volume :=
    ⟨(hmoll_cont.pow 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_def]
      refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hfin
      rw [← ofReal_norm, 𝒩                   (sq_nonneg _)]⟩
  refine ⟨hmoll_int, ?_⟩
  rw [← 𝓇                     (integral_nonneg fun x => sq_nonneg (moll3 ε hε h x)),
      ← 𝓇                     (integral_nonneg fun x => sq_nonneg (h x)),
      ofReal_integral_eq_lintegral_ofReal hmoll_int (Eventually.of_forall fun _ => sq_nonneg _),
      hrhs_eq]
  exact 𝓰                        hfin.ne (hrhs_eq ▸ 𝓐                    ) |>.mpr hlin

lemma moll3_sub_sq_tendsto {f : (Fin 3 → ℝ) → ℝ} (hf : MemLp f 2 volume) :
    ∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₀ →
      Integrable (fun x => (moll3 ε hε f x - f x) ^ 2) volume ∧ ∫ x, (moll3 ε hε f x - f x) ^ 2 < η := by
  intro η hη
  have hη10 : 0 < η / 10 := by positivity
  have hf2 : MemLp f (𝒞              2) volume := by simpa using hf
  obtain ⟨g, hg_cs, hg_diff, hg_cont, _⟩ :=
    hf2.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num) hη10
  have hfg_lp : MemLp (fun x => f x - g x) 2 volume :=
    hf.sub (hg_cont.memLp_of_hasCompactSupport hg_cs)
  have hfg_int : ∫ x, (f x - g x) ^ 2 < η / 9 := by
    have heq : ∫ x, (f x - g x) ^ 2 = ∫ x, ‖f x - g x‖ ^ (2 : ℝ) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [𝕎            , 𝒪               , sq_abs]
    linarith [show ∫ x, ‖f x - g x‖ ^ (2 : ℝ) ≤ η / 10 from hg_diff]
  obtain ⟨R, hR_sub⟩ := hg_cs.isCompact.isBounded.subset_ball (0 : Fin 3 → ℝ)
  let R1 : ℝ := max R 1 + 2
  have hR1 : 0 < R1 := by dsimp [R1]; positivity
  let B : Set (Fin 3 → ℝ) := Metric.closedBall 0 R1
  have hBvol : volume B < ⊤ := (ProperSpace.isCompact_closedBall 0 R1).measure_lt_top
  have huc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  let τ : ℝ := 𝒥         (η / (9 * (volume.real B + 1)))
  have hτ : 0 < τ := 𝒾.mpr             (div_pos hη (by positivity))
  obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuous_iff.mp huc τ hτ
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun ε hε hεlt => ?_⟩
  have hε1 : ε < 1 := hεlt.trans_le (min_le_left _ _)
  have hεδ : ε < δ := hεlt.trans_le (min_le_right _ _)
  obtain ⟨hk_cd, hk_cs, hk_nn, hk_zero, hk_int1, hk_int⟩ := mollKer_props hε
  have hmg_pt : ∀ x, |moll3 ε hε g x - g x| ≤ τ := by
    intro x
    rw [moll3_eq_sub hε]
    have hsub : (∫ z, mollKer ε hε z * g (x - z)) - g x =
        ∫ z, mollKer ε hε z * (g (x - z) - g x) := by
      have hi1 : Integrable (fun z => mollKer ε hε z * g (x - z)) volume :=
        (hk_cd.continuous.mul (hg_cont.comp (continuous_const.sub continuous_id'))).integrable_of_hasCompactSupport hk_cs.mul_right
      have hi2 : Integrable (fun z => mollKer ε hε z * g x) volume := hk_int.mul_const (g x)
      conv_lhs => rw [show g x = ∫ z, mollKer ε hε z * g x by rw [integral_mul_const, hk_int1, one_mul]]
      rw [← integral_sub hi1 hi2]; congr 1; ext z; ring
    rw [hsub]
    have hint : Integrable (fun z => mollKer ε hε z * (g (x - z) - g x)) volume :=
      (hk_cd.continuous.mul ((hg_cont.comp (continuous_const.sub continuous_id')).sub continuous_const)).integrable_of_hasCompactSupport hk_cs.mul_right
    calc |∫ z, mollKer ε hε z * (g (x - z) - g x)|
        ≤ ∫ z, |mollKer ε hε z * (g (x - z) - g x)| := abs_integral_le_integral_abs
      _ ≤ ∫ z, mollKer ε hε z * τ := by
          refine integral_mono hint.abs (hk_int.mul_const τ) fun z => ?_
          rw [abs_mul, abs_of_nonneg (hk_nn z)]
          by_cases hz : ‖z‖ < ε
          · apply mul_le_mul_of_nonneg_left _ (hk_nn z)
            have hd : dist (x - z) x < δ := by rw [dist_eq_norm]; simpa using hz.trans hεδ
            exact (𝒻            _ _ ▸ hucδ hd).le
          · rw [hk_zero z (not_lt.mp hz), zero_mul, zero_mul]
      _ = τ := by rw [integral_mul_const, hk_int1, one_mul]
  have hmg_supp : ∀ x, x ∉ B → moll3 ε hε g x - g x = 0 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hgt : R + 1 < ‖x‖ := by have : max R 1 ≥ R := le_max_left _ _; dsimp [R1] at hx; linarith
    have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have hb : ‖x‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR_sub h)
      linarith
    have hmx : moll3 ε hε g x = 0 := by
      rw [moll3_eq_sub hε]; apply integral_eq_zero_of_ae; refine Eventually.of_forall fun z => ?_
      by_cases hz : ‖z‖ < ε
      · have hgz : g (x - z) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
          have hb : ‖x - z‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR_sub h)
          have := norm_sub_norm_le x z; linarith
        change mollKer ε hε z * g (x - z) = 0; rw [hgz, mul_zero]
      · change mollKer ε hε z * g (x - z) = 0; rw [hk_zero z (not_lt.mp hz), zero_mul]
    rw [hmx, hgx, sub_self]
  have hmg_cont : Continuous (fun x => moll3 ε hε g x - g x) := by
    refine Continuous.sub ?_ hg_cont
    obtain ⟨Mg, hMg⟩ := hg_cs.exists_bound_of_continuous hg_cont
    rw [continuous_iff_continuousAt]; intro x0
    refine continuousAt_of_dominated (bound := fun z => mollKer ε hε z * (|Mg| + 1))
      (Eventually.of_forall fun x => (hk_cd.continuous.mul (hg_cont.comp (continuous_const.sub continuous_id'))).aestronglyMeasurable)
      (Eventually.of_forall fun x => Eventually.of_forall fun z => by
        change ‖mollKer ε hε z * g (x - z)‖ ≤ _; rw [norm_mul, 𝒩                   (hk_nn z)]
        exact mul_le_mul_of_nonneg_left ((hMg _).trans (by linarith [le_abs_self Mg])) (hk_nn z))
      (hk_int.mul_const _)
      (Eventually.of_forall fun z => ContinuousAt.mul continuousAt_const
        (hg_cont.comp (continuous_id'.sub continuous_const)).continuousAt) |> fun hc => by
      have heq : moll3 ε hε g = fun x => ∫ z, mollKer ε hε z * g (x - z) := by
        ext x; exact moll3_eq_sub hε g x
      rwa [heq]
  have hmg_int_lt : ∫ x, (moll3 ε hε g x - g x) ^ 2 < η / 9 := by
    have hsupp_eq : ∫ x, (moll3 ε hε g x - g x) ^ 2 = ∫ x in B, (moll3 ε hε g x - g x) ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hmg_supp x hx]).symm
    rw [hsupp_eq]
    calc ∫ x in B, (moll3 ε hε g x - g x) ^ 2
        ≤ ∫ _ in B, τ ^ 2 := setIntegral_mono_on
          ((hmg_cont.pow 2).continuousOn.integrableOn_compact (ProperSpace.isCompact_closedBall 0 R1))
          (integrableOn_const hBvol.ne) measurableSet_closedBall
          (fun x _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmg_pt x) 2)
      _ = volume.real B * τ ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ = volume.real B * (η / (9 * (volume.real B + 1))) := by
          dsimp [τ]; rw [𝒿            (div_nonneg hη.le (by positivity))]
      _ < η / 9 := by
          have hv : 0 ≤ volume.real B := 𝕘                    
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hmoll_lin : ∀ x, moll3 ε hε f x - moll3 ε hε g x = moll3 ε hε (fun y => f y - g y) x := by
    intro x; unfold moll3
    obtain ⟨Mk, hMk⟩ := hk_cs.exists_bound_of_continuous hk_cd.continuous
    have hint_k : ∀ {u : (Fin 3 → ℝ) → ℝ}, MemLp u 2 volume →
        Integrable (fun y => mollKer ε hε (x - y) * u y) volume := fun {u} hu => by
      have hku : MemLp (fun y => mollKer ε hε (x - y)) 2 volume :=
        (hk_cd.continuous.comp (continuous_const.sub continuous_id')).memLp_of_hasCompactSupport
          (hk_cs.comp_homeomorph (Homeomorph.subLeft x))
      exact hku.integrable_mul hu
    rw [← integral_sub (hint_k hf) (hint_k (hg_cont.memLp_of_hasCompactSupport hg_cs))]
    congr 1; ext y; ring
  have h1_int : Integrable (fun x => moll3 ε hε (fun y => f y - g y) x ^ 2) volume :=
    (moll3_sq_integral_le hε hfg_lp).1
  have h2_int : Integrable (fun x => (moll3 ε hε g x - g x) ^ 2) volume :=
    (hmg_cont.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (ProperSpace.isCompact_closedBall 0 R1)
        fun x hx => by_contra fun hn => hx (by simp [hmg_supp x hn]))
  have h3_int : Integrable (fun x => (g x - f x) ^ 2) volume := by
    exact hfg_lp.integrable_sq.congr (Eventually.of_forall fun x => by dsimp only; ring)
  have hsum_int : Integrable (fun x => 3 * moll3 ε hε (fun y => f y - g y) x ^ 2 +
      3 * (moll3 ε hε g x - g x) ^ 2 + 3 * (g x - f x) ^ 2) volume :=
    ((h1_int.const_mul 3).add (h2_int.const_mul 3)).add (h3_int.const_mul 3)
  have hpt3 : ∀ x, (moll3 ε hε f x - f x) ^ 2 ≤
      3 * moll3 ε hε (fun y => f y - g y) x ^ 2 +
      3 * (moll3 ε hε g x - g x) ^ 2 + 3 * (g x - f x) ^ 2 := fun x => by
    have hid : moll3 ε hε f x - f x =
        (moll3 ε hε f x - moll3 ε hε g x) + (moll3 ε hε g x - g x) + (g x - f x) := by ring
    rw [hid, hmoll_lin x]
    set a := moll3 ε hε (fun y => f y - g y) x
    set b := moll3 ε hε g x - g x
    set c := g x - f x
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hlhs_int : Integrable (fun x => (moll3 ε hε f x - f x) ^ 2) volume := by
    have hm1 : AEStronglyMeasurable (moll3 ε hε (fun y => f y - g y)) volume := by
      obtain ⟨h0, hh0_m, hh0_ae⟩ := hfg_lp.1
      refine ((StronglyMeasurable.integral_prod_right' (ν := volume) ((hk_cd.continuous.stronglyMeasurable.comp_measurable
        (measurable_fst.sub measurable_snd)).mul (hh0_m.comp_measurable measurable_snd))).aestronglyMeasurable).congr ?_
      exact Eventually.of_forall fun x => integral_congr_ae (by filter_upwards [hh0_ae] with y hy; change mollKer ε hε (x - y) * h0 y = mollKer ε hε (x - y) * (f y - g y); rw [hy])
    have hm_sub : AEStronglyMeasurable (fun x => moll3 ε hε f x - f x) volume :=
      ((hm1.add (hmg_cont.add hg_cont).aestronglyMeasurable).sub hf.1).congr
        (Eventually.of_forall fun x => by
          change moll3 ε hε (fun y => f y - g y) x + ((moll3 ε hε g x - g x) + g x) - f x = moll3 ε hε f x - f x
          linarith [hmoll_lin x])
    exact Integrable.mono' hsum_int (hm_sub.pow 2)
      (Eventually.of_forall fun x => by rw [𝒩                   (sq_nonneg _)]; exact hpt3 x)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ x, (moll3 ε hε f x - f x) ^ 2
      ≤ ∫ x, (3 * moll3 ε hε (fun y => f y - g y) x ^ 2 +
              3 * (moll3 ε hε g x - g x) ^ 2 + 3 * (g x - f x) ^ 2) :=
        integral_mono hlhs_int hsum_int hpt3
    _ = 3 * (∫ x, moll3 ε hε (fun y => f y - g y) x ^ 2) +
        3 * (∫ x, (moll3 ε hε g x - g x) ^ 2) + 3 * (∫ x, (f x - g x) ^ 2) := by
        have ha1 := integral_add ((h1_int.const_mul 3).add (h2_int.const_mul 3)) (h3_int.const_mul 3)
        have ha2 := integral_add (h1_int.const_mul 3) (h2_int.const_mul 3)
        dsimp only [Pi.add_apply] at ha1 ha2
        rw [ha1, ha2, integral_const_mul, integral_const_mul, integral_const_mul]
        have : (fun x => (g x - f x) ^ 2) = fun x => (f x - g x) ^ 2 := by ext x; ring
        rw [this]
    _ < 3 * (η / 9) + 3 * (η / 9) + 3 * (η / 9) := by
        have h1 := (moll3_sq_integral_le hε hfg_lp).2.trans_lt hfg_int
        linarith
    _ = η := by ring

lemma moll3_c1_and_weak_deriv {ε : ℝ} (hε : 0 < ε) (hε_sm : ε < 1 / 16)
    {f : (Fin 3 → ℝ) → ℝ} (hf : MemLp f 2 volume)
    {df : Fin 3 → (Fin 3 → ℝ) → ℝ}
    (hwk : ∀ i (φ : (Fin 3 → ℝ) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior (closedDisk 3) →
      (∫ x, df i x * φ x) = -(∫ x, f x * pderiv i φ x)) :
    (∀ x, DifferentiableAt ℝ (moll3 ε hε f) x ∧ Continuous (fun x => fderiv ℝ (moll3 ε hε f) x)) ∧
    ∀ x, rad x < 4 / 5 → ∀ i, pderiv i (moll3 ε hε f) x = moll3 ε hε (df i) x := by
  obtain ⟨hk_cd, hk_cs, _, hk_zero, _, _⟩ := mollKer_props hε
  have hdk_cd : ContDiff ℝ ∞ (fderiv ℝ (mollKer ε hε)) := hk_cd.fderiv_right (by simp)
  have hdk_cs : HasCompactSupport (fderiv ℝ (mollKer ε hε)) := hk_cs.fderiv ℝ
  obtain ⟨Md, hMd⟩ := hdk_cs.exists_bound_of_continuous hdk_cd.continuous
  have hMd0 : 0 ≤ Md := (norm_nonneg _).trans (hMd 0)
  have hhas : ∀ x0, HasFDerivAt (moll3 ε hε f)
      (∫ y, f y • fderiv ℝ (mollKer ε hε) (x0 - y)) x0 := by
    intro x0
    let B := Metric.closedBall x0 (ε + 1)
    have hBfin : volume B < ⊤ := (ProperSpace.isCompact_closedBall x0 (ε + 1)).measure_lt_top
    have hfB : IntegrableOn (fun y => ‖f y‖) B volume := by
      have : IsFiniteMeasure (volume.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact ((hf.restrict B).integrable one_le_two).norm
    let bnd : (Fin 3 → ℝ) → ℝ := B.indicator (fun y => (Md + 1) * ‖f y‖)
    have hbnd_int : Integrable bnd volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (hfB.const_mul (Md + 1))
    have hF' : ∀ x y, HasFDerivAt (fun w => mollKer ε hε (w - y) * f y)
        (f y • fderiv ℝ (mollKer ε hε) (x - y)) x := by
      intro x y
      have h1 : HasFDerivAt (fun w => mollKer ε hε (w - y)) (fderiv ℝ (mollKer ε hε) (x - y)) x := by
        exact ((hk_cd.differentiable inf_ne_zero (x - y)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).sub_const y)).congr_fderiv (by ext v; simp)
      simpa [mul_comm, smul_eq_mul] using h1.mul_const (f y)
    have hdom : ∀ x ∈ Metric.ball x0 1, ∀ y, ‖f y • fderiv ℝ (mollKer ε hε) (x - y)‖ ≤ bnd y := by
      intro x hx y
      by_cases hy : y ∈ B
      · simp only [bnd, 𝒶                    hy, norm_smul, mul_comm ‖f y‖]
        exact mul_le_mul_of_nonneg_right ((hMd _).trans (by linarith)) (norm_nonneg _)
      · have hgt : ε < ‖x - y‖ := by
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
          rw [Metric.mem_ball, dist_eq_norm] at hx
          have h3 := norm_add_le (x0 - x) (x - y)
          rw [sub_add_sub_cancel] at h3
          rw [norm_sub_rev x x0] at hx
          linarith [not_le.mp hy]
        have hev : mollKer ε hε =ᶠ[𝓝 (x - y)] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with z (hz : ε < ‖z‖)
          exact hk_zero z hz.le
        simp [bnd, 𝓔                       hy, hev.fderiv_eq]
    have hint0 : Integrable (fun y => mollKer ε hε (x0 - y) * f y) volume := by
      have hku : MemLp (fun y => mollKer ε hε (x0 - y)) 2 volume :=
        (hk_cd.continuous.comp (continuous_const.sub continuous_id')).memLp_of_hasCompactSupport
          (hk_cs.comp_homeomorph (Homeomorph.subLeft x0))
      exact hku.integrable_mul hf
    exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x y => mollKer ε hε (x - y) * f y) (Metric.ball_mem_nhds x0 zero_lt_one)
      (Eventually.of_forall fun x =>
        (hk_cd.continuous.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul hf.1)
      hint0
      (hf.1.smul (hdk_cd.continuous.comp (continuous_const.sub continuous_id')).aestronglyMeasurable)
      (Eventually.of_forall fun y => fun x hx => hdom x hx y)
      hbnd_int
      (Eventually.of_forall fun y x _ => hF' x y))
  have hfd_cont : Continuous (fun x => fderiv ℝ (moll3 ε hε f) x) := by
    rw [show (fun x => fderiv ℝ (moll3 ε hε f) x) =
        fun x => ∫ y, f y • fderiv ℝ (mollKer ε hε) (x - y) from funext fun x => (hhas x).fderiv]
    rw [continuous_iff_continuousAt]; intro x0
    let B := Metric.closedBall x0 (ε + 1)
    have hBfin : volume B < ⊤ := (ProperSpace.isCompact_closedBall x0 (ε + 1)).measure_lt_top
    have hfB : IntegrableOn (fun y => ‖f y‖) B volume := by
      have : IsFiniteMeasure (volume.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact ((hf.restrict B).integrable one_le_two).norm
    refine continuousAt_of_dominated (bound := B.indicator (fun y => (Md + 1) * ‖f y‖))
      (Eventually.of_forall fun x => hf.1.smul
        (hdk_cd.continuous.comp (continuous_const.sub continuous_id')).aestronglyMeasurable)
      ?_ ((integrable_indicator_iff measurableSet_closedBall).mpr (hfB.const_mul (Md + 1)))
      (Eventually.of_forall fun y => ContinuousAt.smul (f := fun _ : Fin 3 → ℝ => f y)
        (g := fun x => fderiv ℝ (mollKer ε hε) (x - y)) continuousAt_const
        (hdk_cd.continuous.comp (continuous_id'.sub continuous_const)).continuousAt)
    filter_upwards [Metric.ball_mem_nhds x0 zero_lt_one] with x hx
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ B
    · simp only [𝒶                    hy, norm_smul, mul_comm ‖f y‖]
      exact mul_le_mul_of_nonneg_right ((hMd _).trans (by linarith)) (norm_nonneg _)
    · have hgt : ε < ‖x - y‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hx
        have h3 := norm_add_le (x0 - x) (x - y); rw [sub_add_sub_cancel] at h3
        linarith [not_le.mp hy]
      have hev : mollKer ε hε =ᶠ[𝓝 (x - y)] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with z (hz : ε < ‖z‖)
        exact hk_zero z hz.le
      simp [𝓔                       hy, hev.fderiv_eq]
  refine ⟨fun x => ⟨(hhas x).differentiableAt, hfd_cont⟩, fun x hrx i => ?_⟩
  let φ : (Fin 3 → ℝ) → ℝ := fun y => mollKer ε hε (x - y)
  have hφ_cd : ContDiff ℝ ∞ φ := hk_cd.comp (contDiff_const.sub contDiff_id)
  have hφ_cs : HasCompactSupport φ := hk_cs.comp_homeomorph (Homeomorph.subLeft x)
  have hφ_ts : tsupport φ ⊆ interior (closedDisk 3) := by
    intro y hy
    have hlt : ‖x - y‖ ≤ ε := by
      by_contra hgt; replace hgt : ε < ‖x - y‖ := lt_of_not_ge hgt
      have : y ∉ tsupport φ := by
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [((isOpen_lt continuous_const (continuous_norm.comp (continuous_const.sub continuous_id')))).mem_nhds hgt]
          with w (hw : ε < ‖x - w‖) using hk_zero _ hw.le
      exact this hy
    rw [interior_closedDisk3]
    have hdiff : ∀ j : Fin 3, |x j - y j| ≤ ε := fun j => (norm_le_pi_norm (x - y) j).trans hlt
    have hrd : rad (x - y) ≤ 2 * ε := by
      rw [← 𝓥            (by positivity : 0 ≤ 2 * ε)]; apply 𝓛                
      unfold radSq; simp only [Pi.sub_apply]
      have h0 : (x 0 - y 0) ^ 2 ≤ ε ^ 2 := by nlinarith [abs_le.mp (hdiff 0)]
      have h1 : (x 1 - y 1) ^ 2 ≤ ε ^ 2 := by nlinarith [abs_le.mp (hdiff 1)]
      have h2 : (x 2 - y 2) ^ 2 ≤ ε ^ 2 := by nlinarith [abs_le.mp (hdiff 2)]
      have h3 : 0 ≤ ε ^ 2 := sq_nonneg ε
      linarith
    have htri : radSq y ≤ (rad x + rad (x - y)) ^ 2 := by
      have hcs : x 0 * (y 0 - x 0) + x 1 * (y 1 - x 1) + x 2 * (y 2 - x 2) ≤ rad x * rad (x - y) := by
        have : (x 0 * (y 0 - x 0) + x 1 * (y 1 - x 1) + x 2 * (y 2 - x 2)) ^ 2 ≤
            radSq x * radSq (x - y) := by
          unfold radSq; simp only [Pi.sub_apply]
          nlinarith [sq_nonneg (x 0 * (x 1 - y 1) - x 1 * (x 0 - y 0)),
            sq_nonneg (x 1 * (x 2 - y 2) - x 2 * (x 1 - y 1)),
            sq_nonneg (x 2 * (x 0 - y 0) - x 0 * (x 2 - y 2))]
        rw [← rad_sq, ← rad_sq, ← mul_pow] at this
        exact le_of_sq_le_sq this (mul_nonneg (𝓗                _) (𝓗                _))
      rw [add_sq, rad_sq, rad_sq]
      have hid : radSq y = radSq x + radSq (x - y) +
          2 * (x 0 * (y 0 - x 0) + x 1 * (y 1 - x 1) + x 2 * (y 2 - x 2)) := by
        unfold radSq; simp only [Pi.sub_apply]; ring
      linarith
    have hrsum : rad x + rad (x - y) < 1 := by linarith
    have hrnn : 0 ≤ rad x + rad (x - y) := add_nonneg (𝓗                _) (𝓗                _)
    change radSq y < 1
    nlinarith
  have hpd_φ : ∀ y, pderiv i φ y = -(fderiv ℝ (mollKer ε hε) (x - y) (Pi.single i 1)) := by
    intro y
    have h1 : HasFDerivAt φ (-(fderiv ℝ (mollKer ε hε) (x - y))) y := by
      have h0 := (hk_cd.differentiable inf_ne_zero (x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
      exact h0.congr_fderiv (by ext v; simp)
    simp [pderiv, h1.fderiv]
  have hclm : pderiv i (moll3 ε hε f) x =
      ∫ y, f y * (fderiv ℝ (mollKer ε hε) (x - y) (Pi.single i 1)) := by
    rw [pderiv, (hhas x).fderiv]
    have hint : Integrable (fun y => f y • fderiv ℝ (mollKer ε hε) (x - y)) volume := by
      have hku : MemLp (fun y => ‖fderiv ℝ (mollKer ε hε) (x - y)‖) 2 volume :=
        (continuous_norm.comp (hdk_cd.continuous.comp (continuous_const.sub continuous_id'))).memLp_of_hasCompactSupport
          (hdk_cs.norm.comp_homeomorph (Homeomorph.subLeft x))
      exact Integrable.mono' (hf.norm.integrable_mul hku)
        (hf.1.smul (hdk_cd.continuous.comp (continuous_const.sub continuous_id')).aestronglyMeasurable)
        (Eventually.of_forall fun y => by simp [norm_smul])
    have := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).integral_comp_comm hint
    simpa [smul_eq_mul] using this.symm
  rw [hclm]
  have hwk_i := hwk i φ hφ_cd hφ_cs hφ_ts
  simp_rw [hpd_φ, mul_neg, integral_neg, neg_neg] at hwk_i
  rw [← hwk_i]; unfold moll3 φ; congr 1; ext y; ring

/-- Stereographic projection `ℝ² → S²` (`sgn = 1` from south pole, `sgn = -1` from north pole). -/
def stereo (sgn : ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let D := 1 + u 0 ^ 2 + u 1 ^ 2
  ![2 * u 0 / D, 2 * u 1 / D, sgn * (1 - u 0 ^ 2 - u 1 ^ 2) / D]

def disk2 (R : ℝ) : Set (Fin 2 → ℝ) := {u | u 0 ^ 2 + u 1 ^ 2 < R ^ 2}
def cdisk2 (R : ℝ) : Set (Fin 2 → ℝ) := {u | u 0 ^ 2 + u 1 ^ 2 ≤ R ^ 2}
def sq2 (u : Fin 2 → ℝ) (δ : ℝ) : Set (Fin 2 → ℝ) :=
  {w | |w 0 - u 0| < δ ∧ |w 1 - u 1| < δ}

lemma stereo_radSq {sgn : ℝ} (hs : sgn ^ 2 = 1) (u : Fin 2 → ℝ) :
    radSq (stereo sgn u) = 1 := by
  have hD : 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by positivity
  unfold radSq stereo; dsimp
  field_simp [hD]; linear_combination (1 - u 0 ^ 2 - u 1 ^ 2) ^ 2 * hs

lemma stereo_rad {sgn : ℝ} (hs : sgn ^ 2 = 1) (u : Fin 2 → ℝ) :
    rad (stereo sgn u) = 1 := by simp [rad, stereo_radSq hs]

lemma stereo_ne_zero {sgn : ℝ} (hs : sgn ^ 2 = 1) (u : Fin 2 → ℝ) :
    stereo sgn u ≠ 0 := fun h => by have := stereo_radSq hs u; simp [h, radSq] at this

lemma stereo_inv2 (u : Fin 2 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 ≠ 0) :
    let R := u 0 ^ 2 + u 1 ^ 2
    stereo (-1) ![u 0 / R, u 1 / R] = stereo 1 u := by
  intro R
  have hD : 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by positivity
  have hD' : 1 + (u 0 / R) ^ 2 + (u 1 / R) ^ 2 ≠ 0 := by positivity
  ext i; fin_cases i <;> (dsimp [stereo, R]; field_simp [hu, hD, hD']; ring)

lemma stereo_contDiff (sgn : ℝ) : ContDiff ℝ ∞ (stereo sgn) := by
  rw [contDiff_pi]; intro i
  have hDc : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ => 1 + u 0 ^ 2 + u 1 ^ 2) :=
    (contDiff_const.add ((contDiff_apply ℝ ℝ 0).pow 2)).add ((contDiff_apply ℝ ℝ 1).pow 2)
  have hD : ∀ u : Fin 2 → ℝ, 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := fun u => by positivity
  fin_cases i <;> dsimp [stereo]
  · exact (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).div hDc hD
  · exact (contDiff_const.mul (contDiff_apply ℝ ℝ 1)).div hDc hD
  · exact (contDiff_const.mul ((contDiff_const.sub ((contDiff_apply ℝ ℝ 0).pow 2)).sub
      ((contDiff_apply ℝ ℝ 1).pow 2))).div hDc hD

lemma stereo_pderiv_bound {sgn : ℝ} (hs : sgn ^ 2 = 1) (u : Fin 2 → ℝ) (i : Fin 3) (k : Fin 2) :
    |fderiv ℝ (fun w => stereo sgn w i) u (Pi.single k 1)| ≤ 2 := by
  have hD : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
  have habs_s : |sgn| = 1 := sq_eq_one_iff.mp hs |>.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hcalc : ∀ (f : (Fin 2 → ℝ) → ℝ) (d : ℝ),
      HasDerivAt (fun s => f (𝒦               u k s)) d (u k) → DifferentiableAt ℝ f u →
      fderiv ℝ f u (Pi.single k 1) = d := fun f d hd hdf => by
    have hupd : HasDerivAt (𝒦               u k) (Pi.single k (1 : ℝ)) (u k) := by
      rw [hasDerivAt_pi]; intro j
      by_cases hj : j = k
      · subst hj; simpa using hasDerivAt_id' (u j)
      · simpa [𝓿                     hj, Pi.single_eq_of_ne hj] using hasDerivAt_const (u k) (u j)
    have hfd : HasFDerivAt f (fderiv ℝ f u) (𝒦               u k (u k)) := by
      simpa [𝓑                      ] using hdf.hasFDerivAt
    exact (by simpa [𝓓                ] using hfd.comp_hasDerivAt (u k) hupd :
      HasDerivAt (fun s => f (𝒦               u k s)) _ (u k)).unique hd
  have hdf : DifferentiableAt ℝ (fun w => stereo sgn w i) u :=
    ((contDiff_apply ℝ ℝ i).comp (stereo_contDiff sgn)).differentiable inf_ne_zero u
  have hD_d : HasDerivAt (fun s => 1 + 𝒦               u k s 0 ^ 2 + 𝒦               u k s 1 ^ 2)
      (2 * u k) (u k) := by
    fin_cases k
    · simpa using ((hasDerivAt_pow 2 (u 0)).const_add 1).add_const (u 1 ^ 2)
    · simpa using (hasDerivAt_pow 2 (u 1)).const_add (1 + u 0 ^ 2)
  have hD0d : HasDerivAt (fun s => 1 + s ^ 2 + u 1 ^ 2) (2 * u 0) (u 0) := by
    simpa using ((hasDerivAt_pow 2 (u 0)).const_add 1).add_const (u 1 ^ 2)
  have hD1d : HasDerivAt (fun s => 1 + u 0 ^ 2 + s ^ 2) (2 * u 1) (u 1) := by
    simpa using (hasDerivAt_pow 2 (u 1)).const_add (1 + u 0 ^ 2)
  have _ := hD_d
  fin_cases i <;> fin_cases k
  · have hd := (((hasDerivAt_id' (u 0)).const_mul 2).div hD0d hD.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun s => by dsimp [stereo, 𝓚                    , Pi.div_def])
    rw [hcalc _ _ hd hdf, abs_div, abs_pow, abs_of_pos hD, div_le_iff₀ (sq_pos_of_pos hD), abs_le]
    constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  · have hd := ((hasDerivAt_const (u 1) (2 * u 0)).div hD1d hD.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun s => by dsimp [stereo, 𝓚                    , Pi.div_def])
    rw [hcalc _ _ hd hdf, abs_div, abs_pow, abs_of_pos hD, div_le_iff₀ (sq_pos_of_pos hD), abs_le]
    constructor <;> nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 0 + u 1)]
  · have hd := ((hasDerivAt_const (u 0) (2 * u 1)).div hD0d hD.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun s => by dsimp [stereo, 𝓚                    , Pi.div_def])
    rw [hcalc _ _ hd hdf, abs_div, abs_pow, abs_of_pos hD, div_le_iff₀ (sq_pos_of_pos hD), abs_le]
    constructor <;> nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 0 + u 1)]
  · have hd := (((hasDerivAt_id' (u 1)).const_mul 2).div hD1d hD.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun s => by dsimp [stereo, 𝓚                    , Pi.div_def])
    rw [hcalc _ _ hd hdf, abs_div, abs_pow, abs_of_pos hD, div_le_iff₀ (sq_pos_of_pos hD), abs_le]
    constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  · have hn : HasDerivAt (fun s => sgn * (1 - s ^ 2 - u 1 ^ 2)) (sgn * (-2 * u 0)) (u 0) :=
      ((((hasDerivAt_const (u 0) (1 : ℝ)).sub (hasDerivAt_pow 2 (u 0))).sub_const (u 1 ^ 2)).const_mul sgn).congr_deriv (by ring)
    have hd := ((hn.div hD0d hD.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun s => by dsimp [stereo, 𝓚                    , Pi.div_def])).congr_deriv
      (show _ = sgn * (-4 * u 0 / (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2) by ring)
    rw [hcalc _ _ hd hdf, abs_mul, habs_s, one_mul, abs_div, abs_pow, abs_of_pos hD, div_le_iff₀ (sq_pos_of_pos hD), abs_le]
    constructor <;> nlinarith [sq_nonneg (u 0 - 1), sq_nonneg (u 0 + 1), sq_nonneg (u 1)]
  · have hn : HasDerivAt (fun s => sgn * (1 - u 0 ^ 2 - s ^ 2)) (sgn * (-2 * u 1)) (u 1) :=
      (((hasDerivAt_const (u 1) (1 - u 0 ^ 2)).sub (hasDerivAt_pow 2 (u 1))).const_mul sgn).congr_deriv (by ring)
    have hd := ((hn.div hD1d hD.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun s => by dsimp [stereo, 𝓚                    , Pi.div_def])).congr_deriv
      (show _ = sgn * (-4 * u 1 / (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2) by ring)
    rw [hcalc _ _ hd hdf, abs_mul, habs_s, one_mul, abs_div, abs_pow, abs_of_pos hD, div_le_iff₀ (sq_pos_of_pos hD), abs_le]
    constructor <;> nlinarith [sq_nonneg (u 1 - 1), sq_nonneg (u 1 + 1), sq_nonneg (u 0)]

/-- Spherical-stereographic Tonelli inequality on `Ioo (1/4) (3/4) × disk2 2`. -/
lemma lintegral_stereo_slice_le {sgn : ℝ} (hs : sgn ^ 2 = 1)
    {H : (Fin 3 → ℝ) → ENNReal} (hHm : Measurable H) :
    ∫⁻ r in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ u in disk2 2, H (r • stereo sgn u) ≤
      100 * ∫⁻ x in {x | rad x < 4 / 5}, H x := by
  let Φ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun p => p 0 • stereo sgn ![p 1, p 2]
  let U : Set (Fin 3 → ℝ) := {p | p 0 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ p 1 ^ 2 + p 2 ^ 2 < 4}
  have hUm : MeasurableSet U :=
    ((measurableSet_Ioo).preimage (measurable_pi_apply 0)).inter
      (measurableSet_lt (((measurable_pi_apply 1).pow_const 2).add ((measurable_pi_apply 2).pow_const 2))
        measurable_const)
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    (contDiff_apply ℝ ℝ 0).smul ((stereo_contDiff sgn).comp
      (contDiff_pi.mpr fun k => by fin_cases k <;> dsimp <;> exact contDiff_apply ℝ ℝ _))
  have hinj : InjOn Φ U := by
    intro p hp q hq heq
    have hrp : rad (Φ p) = p 0 := by
      unfold rad radSq Φ; simp only [Pi.smul_apply, smul_eq_mul]
      have : (p 0 * stereo sgn ![p 1, p 2] 0) ^ 2 + (p 0 * stereo sgn ![p 1, p 2] 1) ^ 2 +
          (p 0 * stereo sgn ![p 1, p 2] 2) ^ 2 = p 0 ^ 2 * radSq (stereo sgn ![p 1, p 2]) := by
        unfold radSq; ring
      rw [this, stereo_radSq hs, mul_one, 𝓥            (by linarith [hp.1.1])]
    have hrq : rad (Φ q) = q 0 := by
      unfold rad radSq Φ; simp only [Pi.smul_apply, smul_eq_mul]
      have : (q 0 * stereo sgn ![q 1, q 2] 0) ^ 2 + (q 0 * stereo sgn ![q 1, q 2] 1) ^ 2 +
          (q 0 * stereo sgn ![q 1, q 2] 2) ^ 2 = q 0 ^ 2 * radSq (stereo sgn ![q 1, q 2]) := by
        unfold radSq; ring
      rw [this, stereo_radSq hs, mul_one, 𝓥            (by linarith [hq.1.1])]
    have h0 : p 0 = q 0 := by rw [← hrp, ← hrq, heq]
    have hst : stereo sgn ![p 1, p 2] = stereo sgn ![q 1, q 2] := by
      dsimp only [Φ] at heq; rw [h0] at heq; exact smul_right_injective _ (by linarith [hq.1.1]) heq
    have hDp : 1 + p 1 ^ 2 + p 2 ^ 2 ≠ 0 := by positivity
    have hDq : 1 + q 1 ^ 2 + q 2 ^ 2 ≠ 0 := by positivity
    have h2 := congr_fun hst 2
    have hD_eq : 1 + p 1 ^ 2 + p 2 ^ 2 = 1 + q 1 ^ 2 + q 2 ^ 2 := by
      have : 1 + sgn * stereo sgn ![p 1, p 2] 2 = 2 / (1 + p 1 ^ 2 + p 2 ^ 2) := by
        dsimp [stereo]; field_simp [hDp]; linear_combination (1 - p 1 ^ 2 - p 2 ^ 2) * hs
      have h' : 1 + sgn * stereo sgn ![q 1, q 2] 2 = 2 / (1 + q 1 ^ 2 + q 2 ^ 2) := by
        dsimp [stereo]; field_simp [hDq]; linear_combination (1 - q 1 ^ 2 - q 2 ^ 2) * hs
      have he : 2 / (1 + p 1 ^ 2 + p 2 ^ 2) = 2 / (1 + q 1 ^ 2 + q 2 ^ 2) := by rw [← this, ← h', h2]
      field_simp [hDp, hDq] at he; linarith
    have hc0 := congr_fun hst 0; have hc1 := congr_fun hst 1
    dsimp [stereo] at hc0 hc1; rw [hD_eq] at hc0 hc1
    field_simp [hDq] at hc0 hc1
    ext i; fin_cases i <;> dsimp <;> linarith
  have hdet : ∀ p ∈ U, (1 / 100 : ℝ) ≤ |(fderiv ℝ Φ p).det| := by
    intro p hp
    let r := p 0; let a := p 1; let b := p 2; let D := 1 + a ^ 2 + b ^ 2
    have hD : 0 < D := by positivity
    have hmat : LinearMap.toMatrix' (fderiv ℝ Φ p).toLinearMap = 𝔞         ![
        ![2 * a / D, r * (2 * D - 4 * a ^ 2) / D ^ 2, r * (-4 * a * b) / D ^ 2],
        ![2 * b / D, r * (-4 * a * b) / D ^ 2, r * (2 * D - 4 * b ^ 2) / D ^ 2],
        ![sgn * (1 - a ^ 2 - b ^ 2) / D, r * sgn * (-4 * a) / D ^ 2, r * sgn * (-4 * b) / D ^ 2]] := by
      ext i j
      have hcol : (LinearMap.toMatrix' (fderiv ℝ Φ p).toLinearMap) i j =
          fderiv ℝ (fun q => Φ q i) p (Pi.single j 1) := by
        have hpr : fderiv ℝ (fun q => Φ q i) p =
            (ContinuousLinearMap.proj i).comp (fderiv ℝ Φ p) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp p
            (hΦ_cd.differentiable inf_ne_zero p).hasFDerivAt).fderiv
        simp [LinearMap.toMatrix'_apply, hpr]
      rw [hcol]
      have hDu : 1 + 𝒦               p j (p j) 1 ^ 2 + 𝒦               p j (p j) 2 ^ 2 = D := by
        rw [𝓑                      ]
      have hdfi : DifferentiableAt ℝ (fun q => Φ q i) p :=
        ((contDiff_apply ℝ ℝ i).comp hΦ_cd).differentiable inf_ne_zero p
      have huniq : ∀ d, HasDerivAt (fun s => Φ (𝒦               p j s) i) d (p j) →
          fderiv ℝ (fun q => Φ q i) p (Pi.single j 1) = d := fun d hd =>
        (hasDerivAt_update_of_diffAt hdfi j).unique hd
      fin_cases i <;> fin_cases j <;> apply huniq
      · simpa [Φ, stereo, D, a, b] using (hasDerivAt_id' r).mul_const (2 * a / D)
      · have hd := (((hasDerivAt_id' a).const_mul 2).div (((hasDerivAt_pow 2 a).const_add 1).add_const (b ^ 2)) hD.ne').const_mul r
        refine (by simpa [Φ, stereo] using hd : HasDerivAt _ _ a).congr_deriv (by dsimp [r, a, b, D]; ring)
      · have hd := ((hasDerivAt_const b (2 * a)).div ((hasDerivAt_pow 2 b).const_add (1 + a ^ 2)) hD.ne').const_mul r
        refine (by simpa [Φ, stereo] using hd : HasDerivAt _ _ b).congr_deriv (by dsimp [r, a, b, D]; ring)
      · simpa [Φ, stereo, D, a, b] using (hasDerivAt_id' r).mul_const (2 * b / D)
      · have hd := ((hasDerivAt_const a (2 * b)).div (((hasDerivAt_pow 2 a).const_add 1).add_const (b ^ 2)) hD.ne').const_mul r
        refine (by simpa [Φ, stereo] using hd : HasDerivAt _ _ a).congr_deriv (by dsimp [r, a, b, D]; ring)
      · have hd := (((hasDerivAt_id' b).const_mul 2).div ((hasDerivAt_pow 2 b).const_add (1 + a ^ 2)) hD.ne').const_mul r
        refine (by simpa [Φ, stereo] using hd : HasDerivAt _ _ b).congr_deriv (by dsimp [r, a, b, D]; ring)
      · simpa [Φ, stereo, D, a, b] using (hasDerivAt_id' r).mul_const (sgn * (1 - a ^ 2 - b ^ 2) / D)
      · have hn : HasDerivAt (fun s => sgn * (1 - s ^ 2 - b ^ 2)) (sgn * (-2 * a)) a :=
          ((((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_pow 2 a)).sub_const (b ^ 2)).const_mul sgn).congr_deriv (by ring)
        have hd1 : HasDerivAt (fun s => 1 + s ^ 2 + b ^ 2) (2 * a) a :=
          (((hasDerivAt_pow 2 a).const_add 1).add_const (b ^ 2)).congr_deriv (by ring)
        have heq : (fun s : ℝ => r * ((sgn * (1 - s ^ 2 - b ^ 2)) / (1 + s ^ 2 + b ^ 2))) =
            fun s => Φ (𝒦               p 1 s) 2 := by
          ext s; simp only [Φ, stereo, r, b, Pi.smul_apply, smul_eq_mul, 𝓌              ,
            𝒲                   , 𝒳                  , Fin.isValue, 𝓚                    , ↓reduceIte, Fin.reduceEq]
        exact (((hn.div hd1 hD.ne').const_mul r).congr_of_eventuallyEq
          (Eventually.of_forall fun s => congr_fun heq s)).congr_deriv (by
            change r * (_ / D ^ 2) = r * sgn * _ / D ^ 2
            have hD0 : D ≠ 0 := hD.ne'; field_simp [hD0]; ring)
      · have hn : HasDerivAt (fun s => sgn * (1 - a ^ 2 - s ^ 2)) (sgn * (-2 * b)) b :=
          (((hasDerivAt_const b (1 - a ^ 2)).sub (hasDerivAt_pow 2 b)).const_mul sgn).congr_deriv (by ring)
        have hd1 : HasDerivAt (fun s => 1 + a ^ 2 + s ^ 2) (2 * b) b :=
          ((hasDerivAt_pow 2 b).const_add (1 + a ^ 2)).congr_deriv (by ring)
        have heq : (fun s : ℝ => r * ((sgn * (1 - a ^ 2 - s ^ 2)) / (1 + a ^ 2 + s ^ 2))) =
            fun s => Φ (𝒦               p 2 s) 2 := by
          ext s; simp only [Φ, stereo, r, a, Pi.smul_apply, smul_eq_mul, 𝓌              ,
            𝒲                   , 𝒳                  , Fin.isValue, 𝓚                    , ↓reduceIte, Fin.reduceEq]
        exact (((hn.div hd1 hD.ne').const_mul r).congr_of_eventuallyEq
          (Eventually.of_forall fun s => congr_fun heq s)).congr_deriv (by
            change r * (_ / D ^ 2) = r * sgn * _ / D ^ 2
            have hD0 : D ≠ 0 := hD.ne'; field_simp [hD0]; ring)
    have hdet_eq : (fderiv ℝ Φ p).det = sgn * (4 * r ^ 2 / D ^ 2) := by
      change LinearMap.det (fderiv ℝ Φ p).toLinearMap = _
      rw [← LinearMap.det_toMatrix', hmat, 𝕯                   ]
      simp only [𝓶              , 𝒲                   , 𝒳                  , 𝓌              , Fin.isValue]
      have hD0 : D ≠ 0 := hD.ne'; field_simp [hD0]; dsimp [D]; ring
    have habs_s : |sgn| = 1 := (sq_eq_one_iff.mp hs).elim (fun h => by simp [h]) (fun h => by simp [h])
    rw [hdet_eq, abs_mul, habs_s, one_mul, abs_of_pos (by have := hp.1.1; positivity)]
    have hr1 : (1 / 4 : ℝ) < r := hp.1.1
    have hD5 : D < 5 := by dsimp [D, a, b]; linarith [hp.2]
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hD)]
    nlinarith
  have himg : Φ '' U ⊆ {x | rad x < 4 / 5} := by
    rintro _ ⟨p, hp, rfl⟩
    have hr : rad (Φ p) = p 0 := by
      unfold rad radSq Φ; simp only [Pi.smul_apply, smul_eq_mul]
      have : (p 0 * stereo sgn ![p 1, p 2] 0) ^ 2 + (p 0 * stereo sgn ![p 1, p 2] 1) ^ 2 +
          (p 0 * stereo sgn ![p 1, p 2] 2) ^ 2 = p 0 ^ 2 * radSq (stereo sgn ![p 1, p 2]) := by
        unfold radSq; ring
      rw [this, stereo_radSq hs, mul_one, 𝓥            (by linarith [hp.1.1])]
    change rad (Φ p) < 4 / 5; linarith [hp.1.2]
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hUm
    (fun p _ => (hΦ_cd.differentiable inf_ne_zero p).hasFDerivAt.hasFDerivWithinAt) hinj H
  -- Rewrite LHS as `∫⁻ p in U, H (Φ p)` via `piFinSuccAbove 0`
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have hlhs : ∫⁻ r in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ u in disk2 2, H (r • stereo sgn u) =
      ∫⁻ p in U, H (Φ p) := by
    have hpre : e ⁻¹' U = Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ disk2 2 := by
      have he : ∀ (r : ℝ) (u : Fin 2 → ℝ), e (r, u) 0 = r ∧ e (r, u) 1 = u 0 ∧ e (r, u) 2 = u 1 :=
        fun r u => ⟨rfl, rfl, rfl⟩
      ext ⟨r, u⟩; obtain ⟨h0, h1, h2⟩ := he r u
      simp only [U, disk2, mem_preimage, mem_prod, mem_ofPred_eq, h0, h1, h2]; norm_num
    have hcomp : ∀ r (u : Fin 2 → ℝ), H (Φ (e (r, u))) = H (r • stereo sgn u) := fun r u => by
      have h1 : e (r, u) 0 = r := rfl
      have h2 : (![e (r, u) 1, e (r, u) 2] : Fin 2 → ℝ) = u := by ext k; fin_cases k <;> rfl
      simp only [Φ, h1, h2]
    have hemb := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding (H ∘ Φ) U
    dsimp only [𝓓                ] at hemb
    rw [← hemb, hpre, ← Measure.prod_restrict,
      lintegral_prod (fun p => H (Φ (e p))) ((hHm.comp hΦ_cd.continuous.measurable).comp e.measurable).aemeasurable]
    simp_rw [hcomp]
  rw [hlhs]
  have h100 : (100 : ENNReal) = 𝒞              100 := by norm_num
  have h1 : ∫⁻ p in U, H (Φ p) ≤ 100 * ∫⁻ p in U, 𝒞              |(fderiv ℝ Φ p).det| * H (Φ p) := by
    rw [← lintegral_const_mul' 100 (fun p => 𝒞              |(fderiv ℝ Φ p).det| * H (Φ p)) (by norm_num)]
    refine setLIntegral_mono' hUm fun p hp => ?_
    rw [← mul_assoc, h100, ← 𝒱                  (by norm_num)]
    calc H (Φ p) = 1 * H (Φ p) := (one_mul _).symm
      _ ≤ 𝒞              (100 * |(fderiv ℝ Φ p).det|) * H (Φ p) := by
          exact mul_le_mul_left (𝔈                  ▸ 𝒴                        (by linarith [hdet p hp])) _
  exact h1.trans (mul_le_mul_right (hcov ▸ lintegral_mono_set himg) 100)

private lemma sub_sq_le_two (x y : ℝ) : (x - y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  linarith only [sq_nonneg (x + y)]

private lemma sq2_meas_vol (u : Fin 2 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    MeasurableSet (sq2 u δ) ∧ volume (sq2 u δ) = 𝒞              (4 * δ ^ 2) := by
  have ho : IsOpen (sq2 u δ) :=
    (isOpen_lt (continuous_abs.comp ((continuous_apply 0).sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp ((continuous_apply 1).sub continuous_const)) continuous_const)
  refine ⟨ho.measurableSet, ?_⟩
  have heq : sq2 u δ = 𝓳.pi        ![Ioo (u 0 - δ) (u 0 + δ), Ioo (u 1 - δ) (u 1 + δ)] := by
    ext w
    simp only [sq2, mem_ofPred_eq, 𝔹         , mem_univ, forall_const, Fin.forall_fin_two,
      Fin.isValue, 𝒲                   , 𝒳                  , mem_Ioo, abs_lt]
    exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ⟨⟨by linarith only [a], by linarith only [b]⟩, ⟨by linarith only [c], by linarith only [d]⟩⟩,
           fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ⟨⟨by linarith only [a], by linarith only [b]⟩, ⟨by linarith only [c], by linarith only [d]⟩⟩⟩
  have h0 : (u 0 + δ) - (u 0 - δ) = 2 * δ := by ring
  have h1 : (u 1 + δ) - (u 1 - δ) = 2 * δ := by ring
  rw [heq, volume_pi_pi, Fin.prod_univ_two]; dsimp only [Fin.isValue, 𝒲                   , 𝒳                  ]
  rw [𝓱              , 𝓱              , h0, h1, ← 𝒱                  (mul_nonneg zero_le_two hδ.le)]
  exact congr_arg 𝒞              (by ring)

private lemma sq2_sdiff_vol {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {v1 v2 : Fin 2 → ℝ}
    (hdv : dist v1 v2 < η) :
    volume (sq2 v1 δ \ sq2 v2 δ) ≤ 𝒞              (8 * (δ + 1) * η) := by
  rw [dist_pi_lt_iff hη] at hdv
  have hd0 : -(η) < v1 0 - v2 0 ∧ v1 0 - v2 0 < η := abs_lt.mp (by simpa only [𝒻           ] using hdv 0)
  have hd1 : -(η) < v1 1 - v2 1 ∧ v1 1 - v2 1 < η := abs_lt.mp (by simpa only [𝒻           ] using hdv 1)
  let S0a := 𝓳.pi        ![Icc (v1 0 - δ) (v1 0 - δ + η), Icc (v1 1 - δ) (v1 1 + δ)]
  let S0b := 𝓳.pi        ![Icc (v1 0 + δ - η) (v1 0 + δ), Icc (v1 1 - δ) (v1 1 + δ)]
  let S1a := 𝓳.pi        ![Icc (v1 0 - δ) (v1 0 + δ), Icc (v1 1 - δ) (v1 1 - δ + η)]
  let S1b := 𝓳.pi        ![Icc (v1 0 - δ) (v1 0 + δ), Icc (v1 1 + δ - η) (v1 1 + δ)]
  have hcov : sq2 v1 δ \ sq2 v2 δ ⊆ (S0a ∪ S0b) ∪ (S1a ∪ S1b) := by
    rintro w ⟨⟨h10, h11⟩, hn2⟩
    rw [abs_lt] at h10 h11
    have hbox : ∀ {J0 J1 : Set ℝ}, w 0 ∈ J0 → w 1 ∈ J1 → w ∈ 𝓳.pi        ![J0, J1] :=
      fun hw0 hw1 => Fin.forall_fin_two.mpr ⟨fun _ => hw0, fun _ => hw1⟩
    rcases not_and_or.mp hn2 with hn0 | hn1
    · left
      by_cases hl : w 0 ≤ v1 0 - δ + η
      · exact Or.inl (hbox ⟨by linarith only [h10.1], hl⟩ ⟨by linarith only [h11.1], by linarith only [h11.2]⟩)
      · refine Or.inr (hbox ⟨?_, by linarith only [h10.2]⟩ ⟨by linarith only [h11.1], by linarith only [h11.2]⟩)
        by_contra hr; exact hn0 (abs_lt.mpr ⟨by linarith only [hl, hd0.1], by linarith only [hr, hd0.2]⟩)
    · right
      by_cases hl : w 1 ≤ v1 1 - δ + η
      · exact Or.inl (hbox ⟨by linarith only [h10.1], by linarith only [h10.2]⟩ ⟨by linarith only [h11.1], hl⟩)
      · refine Or.inr (hbox ⟨by linarith only [h10.1], by linarith only [h10.2]⟩ ⟨?_, by linarith only [h11.2]⟩)
        by_contra hr; exact hn1 (abs_lt.mpr ⟨by linarith only [hl, hd1.1], by linarith only [hr, hd1.2]⟩)
  have hvol2 : ∀ a b c d : ℝ, a ≤ b →
      volume (𝓳.pi        ![Icc a b, Icc c d]) = 𝒞              ((b - a) * (d - c)) := fun a b c d hab => by
    rw [volume_pi_pi, Fin.prod_univ_two]; dsimp only [Fin.isValue, 𝒲                   , 𝒳                  ]
    rw [𝔄              , 𝔄              , ← 𝒱                  (sub_nonneg.mpr hab)]
  have h2d : 0 ≤ 2 * δ * η := mul_nonneg (mul_nonneg zero_le_two hδ.le) hη.le
  calc volume (sq2 v1 δ \ sq2 v2 δ)
      ≤ (volume S0a + volume S0b) + (volume S1a + volume S1b) :=
        (measure_mono hcov).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) (measure_union_le _ _)))
    _ = 𝒞              (8 * δ * η) := by
        rw [hvol2 _ _ _ _ (by linarith only [hη]), hvol2 _ _ _ _ (by linarith only [hη]),
            hvol2 _ _ _ _ (by linarith only [hδ]), hvol2 _ _ _ _ (by linarith only [hδ])]
        have e1 : (v1 0 - δ + η - (v1 0 - δ)) * (v1 1 + δ - (v1 1 - δ)) = 2 * δ * η := by ring
        have e2 : (v1 0 + δ - (v1 0 + δ - η)) * (v1 1 + δ - (v1 1 - δ)) = 2 * δ * η := by ring
        have e3 : (v1 0 + δ - (v1 0 - δ)) * (v1 1 - δ + η - (v1 1 - δ)) = 2 * δ * η := by ring
        have e4 : (v1 0 + δ - (v1 0 - δ)) * (v1 1 + δ - (v1 1 + δ - η)) = 2 * δ * η := by ring
        rw [e1, e2, e3, e4, ← 𝓜                  h2d h2d, ← 𝓜                  (add_nonneg h2d h2d) (add_nonneg h2d h2d)]
        exact congr_arg 𝒞              (by ring)
    _ ≤ 𝒞              (8 * (δ + 1) * η) := 𝒴                        (by linarith only [hη])

private lemma l2_sq_tendsto {Q : Set (Fin 2 → ℝ)} {fm : ℕ → (Fin 2 → ℝ) → ℝ} {f : (Fin 2 → ℝ) → ℝ}
    (hfm2 : ∀ m, IntegrableOn (fun w => fm m w ^ 2) Q volume)
    (hf2 : IntegrableOn (fun w => f w ^ 2) Q volume)
    (hdf : ∀ m, IntegrableOn (fun w => (fm m w - f w) ^ 2) Q volume)
    (hlim : Tendsto (fun m => ∫ w in Q, (fm m w - f w) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ w in Q, fm m w ^ 2) atTop (𝓝 (∫ w in Q, f w ^ 2)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hIf : 0 ≤ ∫ w in Q, f w ^ 2 := integral_nonneg fun _ => sq_nonneg _
  let I0 : ℝ := (∫ w in Q, f w ^ 2) + 1
  have hI0 : 0 < I0 := add_pos_of_nonneg_of_pos hIf zero_lt_one
  let τ : ℝ := min 1 (ε / (2 * I0))
  have hτ : 0 < τ := lt_min zero_lt_one (div_pos hε (mul_pos two_pos hI0))
  have hK : 0 < 1 + 1 / τ := add_pos zero_lt_one (one_div_pos.mpr hτ)
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / (2 * (1 + 1 / τ))) (div_pos hε (mul_pos two_pos hK))]
    with m hm
  rw [𝒻           , sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hm
  rw [𝒻           , ← integral_sub (hfm2 m) hf2]
  have hpt : ∀ w, |fm m w ^ 2 - f w ^ 2| ≤ τ * f w ^ 2 + (1 + 1 / τ) * (fm m w - f w) ^ 2 := fun w => by
    have h1 : fm m w ^ 2 - f w ^ 2 = (fm m w - f w) ^ 2 + 2 * f w * (fm m w - f w) := by ring
    have h2 : |2 * f w * (fm m w - f w)| ≤ τ * f w ^ 2 + (1 / τ) * (fm m w - f w) ^ 2 := by
      have hsq : 0 ≤ (𝒥         τ * |f w| - (1 / 𝒥         τ) * |fm m w - f w|) ^ 2 := sq_nonneg _
      have hs0 : 𝒥         τ ≠ 0 := (𝒾.mpr             hτ).ne'
      have hexp : (𝒥         τ * |f w| - (1 / 𝒥         τ) * |fm m w - f w|) ^ 2 =
          τ * f w ^ 2 + (1 / τ) * (fm m w - f w) ^ 2 - 2 * |f w| * |fm m w - f w| := by
        rw [sub_sq, mul_pow, mul_pow, 𝒿            hτ.le, one_div_pow, 𝒿            hτ.le, sq_abs, sq_abs]
        field_simp [hs0]; ring
      rw [abs_mul, abs_mul, abs_of_pos two_pos]; linarith only [hsq, hexp]
    have ha := abs_le.mp h2
    have hs := sq_nonneg (fm m w - f w)
    have hm1 : 0 ≤ τ * f w ^ 2 := mul_nonneg hτ.le (sq_nonneg (f w))
    have hm2 : 0 ≤ (1 / τ) * (fm m w - f w) ^ 2 := mul_nonneg (one_div_nonneg.mpr hτ.le) hs
    exact abs_le.mpr ⟨by linarith only [h1, ha.1, hs, hm1, hm2], by linarith only [h1, ha.2, hs]⟩
  calc |∫ w in Q, (fm m w ^ 2 - f w ^ 2)|
      ≤ ∫ w in Q, |fm m w ^ 2 - f w ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ w in Q, (τ * f w ^ 2 + (1 + 1 / τ) * (fm m w - f w) ^ 2) :=
        integral_mono ((hfm2 m).sub hf2).abs ((hf2.const_mul τ).add ((hdf m).const_mul _)) hpt
    _ = τ * (∫ w in Q, f w ^ 2) + (1 + 1 / τ) * (∫ w in Q, (fm m w - f w) ^ 2) := by
        rw [integral_add (hf2.const_mul τ) ((hdf m).const_mul _), integral_const_mul, integral_const_mul]
    _ < ε / 2 + ε / 2 := add_lt_add
        (calc τ * ∫ w in Q, f w ^ 2 ≤ (ε / (2 * I0)) * ∫ w in Q, f w ^ 2 :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hIf
            _ < (ε / (2 * I0)) * I0 := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε (mul_pos two_pos hI0))
            _ = ε / 2 := by have := hI0.ne'; field_simp)
        (calc (1 + 1 / τ) * ∫ w in Q, (fm m w - f w) ^ 2
              < (1 + 1 / τ) * (ε / (2 * (1 + 1 / τ))) := mul_lt_mul_of_pos_left hm hK
            _ = ε / 2 := by have := hK.ne'; field_simp)
    _ = ε := add_halves ε

private lemma coneJ_stereo_isometric {sgn : ℝ} (hs : sgn ^ 2 = 1) (u : Fin 2 → ℝ) :
    (coneJ (stereo sgn u))ᵀ * coneJ (stereo sgn u) = 1 := by
  by_cases hax : stereo sgn u ∈ offAxis
  · exact coneJ_isometric hax
  · have hst_ne : stereo sgn u ≠ 0 := stereo_ne_zero hs u
    have h00 : stereo sgn u 0 ^ 2 + stereo sgn u 1 ^ 2 = 0 := by
      simpa only [offAxis, rhoSq, mem_ofPred_eq, not_not] using hax
    have h01 : stereo sgn u 0 = 0 ∧ stereo sgn u 1 = 0 :=
      ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith only [h00, sq_nonneg (stereo sgn u 1)]) (sq_nonneg _)),
       sq_eq_zero_iff.mp (le_antisymm (by linarith only [h00, sq_nonneg (stereo sgn u 0)]) (sq_nonneg _))⟩
    have h2 : stereo sgn u 2 ≠ 0 := fun h => hst_ne (by ext k; fin_cases k; exacts [h01.1, h01.2, h])
    have hpole : ∀ t : ℝ, t ^ 2 = 1 → (poleJ t)ᵀ * poleJ t = 1 := fun t ht => by
      have hcs := 𝒷                      (alphaF t)
      ext i j; simp only [𝓆               , 𝓏                     , 𝓠               , Fin.sum_univ_five]
      fin_cases i <;> fin_cases j <;>
        simp only [poleJ, 𝓶              , 𝒲                   , 𝒳                  , 𝓌              ,
          Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq]
      · linear_combination hcs
      · ring
      · ring
      · ring
      · linear_combination hcs
      · ring
      · ring
      · ring
      · linear_combination ht
    rcases lt_or_gt_of_ne h2 with hn | hp
    · simp only [coneJ, hax, not_lt.mpr hn.le, ↓reduceIte, hn, hpole (-1) (by norm_num)]
    · simp only [coneJ, hax, hp, ↓reduceIte, hpole 1 (by norm_num)]

private lemma stereo_avg_cont {r0 δ : ℝ} (hδ : 0 < δ)
    {q0 : Fin 5 → (Fin 3 → ℝ) → ℝ} (hq0_m : ∀ a, Measurable (q0 a))
    {sgn : ℝ} (hsq_sub_2 : ∀ u ∈ cdisk2 (5 / 4), sq2 u δ ⊆ disk2 2)
    (hae : ∀ᵐ u ∂volume.restrict (disk2 2),
      (∑ a : Fin 5, q0 a (r0 • stereo sgn u) ^ 2 = 1) ∧
      (∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo sgn u) a i * q0 a (r0 • stereo sgn u) = 0) ∧
      (∀ a, |q0 a (r0 • stereo sgn u)| ≤ 1)) :
    ContinuousOn (fun (u : Fin 2 → ℝ) (a : Fin 5) =>
      (4 * δ ^ 2)⁻¹ * ∫ w in sq2 u δ, q0 a (r0 • stereo sgn w)) (cdisk2 1) := by
  have hsm : Measurable (fun w : Fin 2 → ℝ => r0 • stereo sgn w) :=
    ((stereo_contDiff sgn).continuous.const_smul r0).measurable
  rw [continuousOn_pi]; intro a u (hu : u 0 ^ 2 + u 1 ^ 2 ≤ 1 ^ 2)
  apply ContinuousWithinAt.const_mul
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hd1 : 0 < δ + 1 := add_pos hδ zero_lt_one
  let η : ℝ := min (1 / 8) (ε / (17 * (δ + 1)))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (mul_pos (by norm_num) hd1))
  refine ⟨η, hη, fun u' (hu' : u' 0 ^ 2 + u' 1 ^ 2 ≤ 1 ^ 2) hd => ?_⟩
  have hu54 : u ∈ cdisk2 (5 / 4) := show u 0 ^ 2 + u 1 ^ 2 ≤ (5 / 4) ^ 2 by linarith only [hu]
  have hu'54 : u' ∈ cdisk2 (5 / 4) := show u' 0 ^ 2 + u' 1 ^ 2 ≤ (5 / 4) ^ 2 by linarith only [hu']
  let f : (Fin 2 → ℝ) → ℝ := fun w => q0 a (r0 • stereo sgn w)
  have hf_int : ∀ S ⊆ disk2 2, volume S < ⊤ → IntegrableOn f S volume := fun S hS hSf =>
    Integrable.mono' (integrableOn_const (C := (1 : ℝ)) hSf.ne) ((hq0_m a).comp hsm).aestronglyMeasurable
      (by filter_upwards [ae_mono (Measure.restrict_mono hS le_rfl) hae] with w hw
          rw [𝒪               ]; exact hw.2.2 a)
  have hQu := sq2_meas_vol u hδ; have hQu' := sq2_meas_vol u' hδ
  have hQu_f : volume (sq2 u δ) < ⊤ := hQu.2.trans_lt 𝒹                    
  have hQu'_f : volume (sq2 u' δ) < ⊤ := hQu'.2.trans_lt 𝒹                    
  rw [𝒻           , ← integral_indicator hQu'.1, ← integral_indicator hQu.1,
      ← integral_sub ((integrable_indicator_iff hQu'.1).mpr (hf_int _ (hsq_sub_2 u' hu'54) hQu'_f))
        ((integrable_indicator_iff hQu.1).mpr (hf_int _ (hsq_sub_2 u hu54) hQu_f))]
  let D : Set (Fin 2 → ℝ) := (sq2 u' δ \ sq2 u δ) ∪ (sq2 u δ \ sq2 u' δ)
  have hDsub : D ⊆ disk2 2 := union_subset
    (sdiff_subset.trans (hsq_sub_2 u' hu'54)) (sdiff_subset.trans (hsq_sub_2 u hu54))
  have h8nn : 0 ≤ 8 * (δ + 1) * η := mul_nonneg (mul_nonneg (by norm_num) hd1.le) hη.le
  have hDvol : volume D ≤ 𝒞              (16 * (δ + 1) * η) :=
    (measure_union_le _ _).trans ((add_le_add (sq2_sdiff_vol hδ hη hd)
      (sq2_sdiff_vol hδ hη (by rwa [dist_comm]))).trans_eq
      ((𝓜                  h8nn h8nn).symm.trans (congr_arg 𝒞              (by ring))))
  have hDf : volume D < ⊤ := hDvol.trans_lt 𝒹                    
  have hrest : ∫ w, ((sq2 u' δ).indicator f w - (sq2 u δ).indicator f w) =
      ∫ w in D, ((sq2 u' δ).indicator f w - (sq2 u δ).indicator f w) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      by_cases h1 : w ∈ sq2 u' δ <;> by_cases h2 : w ∈ sq2 u δ
      · simp only [𝒶                    h1, 𝒶                    h2, sub_self]
      · exact absurd (Or.inl ⟨h1, h2⟩) hw
      · exact absurd (Or.inr ⟨h2, h1⟩) hw
      · simp only [𝓔                       h1, 𝓔                       h2, sub_self]).symm
  rw [hrest, ← 𝒪               ]
  calc ‖∫ w in D, ((sq2 u' δ).indicator f w - (sq2 u δ).indicator f w)‖
      ≤ 1 * volume.real D := norm_setIntegral_le_of_norm_le_const_ae hDf (by
          filter_upwards [ae_mono (Measure.restrict_mono hDsub le_rfl) hae] with w hw
          by_cases h1 : w ∈ sq2 u' δ <;> by_cases h2 : w ∈ sq2 u δ
          · simp only [𝒶                    h1, 𝒶                    h2, sub_self, norm_zero, zero_le_one]
          · simp only [𝒶                    h1, 𝓔                       h2, sub_zero, 𝒪               ]; exact hw.2.2 a
          · simp only [𝓔                       h1, 𝒶                    h2, zero_sub, norm_neg, 𝒪               ]; exact hw.2.2 a
          · simp only [𝓔                       h1, 𝓔                       h2, sub_self, norm_zero, zero_le_one])
    _ ≤ 16 * (δ + 1) * η := by
        rw [one_mul]
        exact ((𝓰                        hDf.ne 𝓐                    ).mpr hDvol).trans_eq
          (𝓇                     (by linarith only [h8nn]))
    _ < ε := calc 16 * (δ + 1) * η ≤ 16 * (δ + 1) * (ε / (17 * (δ + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (by norm_num) hd1.le)
          _ = (16 * (δ + 1) / (17 * (δ + 1))) * ε := by ring
          _ = (16 / 17 : ℝ) * ε := by rw [mul_div_mul_right 16 17 hd1.ne']
          _ < ε := by linarith only [hε]

/-- 1D segment Cauchy-Schwarz bound on an open interval `Ioo c d`. -/
private lemma seg_sq_le_lintegral {c d a b : ℝ} (ha : a ∈ Ioo c d) (hb : b ∈ Ioo c d)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ Ioo c d, HasDerivAt f (f' t) t) (hfc : ContinuousOn f' (Ioo c d)) :
    𝒞              ((f b - f a) ^ 2) ≤
      𝒞              (d - c) * ∫⁻ t in Ioo c d, 𝒞              (f' t ^ 2) := by
  have hdc : 0 ≤ d - c := by linarith [ha.1, ha.2]
  have hord : ∀ x y : ℝ, x ∈ Ioo c d → y ∈ Ioo c d → x ≤ y →
      𝒞              ((f y - f x) ^ 2) ≤
        𝒞              (d - c) * ∫⁻ t in Ioo c d, 𝒞              (f' t ^ 2) := by
    intro x y hx hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        𝕚                  , zero_le]
    have hsub : Icc x y ⊆ Ioo c d := fun t ht => ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩
    have hsub' : Ioc x y ⊆ Ioo c d := fun t ht => hsub ⟨ht.1.le, ht.2⟩
    have hfi : IntegrableOn f' (Ioc x y) volume :=
      ((hfc.mono hsub).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hf2i : IntegrableOn (fun t => f' t ^ 2) (Ioc x y) volume :=
      (((hfc.mono hsub).pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hftc : ∫ t in Ioc x y, f' t = f y - f x := by
      rw [← intervalIntegral.integral_of_le hxy]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hf t (hsub (by rwa [Set.uIcc_of_le hxy] at ht)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr hfi)
    have hlen : 0 < y - x := sub_pos.mpr hlt
    set m : ℝ := (f y - f x) / (y - x)
    have hnn : 0 ≤ ∫ t in Ioc x y, (f' t - m) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hvol : volume.real (Ioc x y) = y - x := by
      rw [Measure.real, 𝕂              , 𝓇                     hlen.le]
    have hfin : volume (Ioc x y) < ⊤ := by rw [𝕂              ]; exact 𝒹                    
    have hexp : (fun t => (f' t - m) ^ 2) = fun t => (f' t ^ 2 - (2 * m) * f' t) + m ^ 2 := by
      ext t; ring
    have ha1 := integral_add (hf2i.sub (hfi.const_mul (2 * m))) (integrableOn_const (C := m ^ 2) hfin.ne)
    have hb1 := integral_sub hf2i (hfi.const_mul (2 * m))
    dsimp only [Pi.sub_apply] at ha1
    rw [hexp, ha1, hb1, integral_const_mul, setIntegral_const, hvol, smul_eq_mul, hftc] at hnn
    have hcs : (f y - f x) ^ 2 ≤ (d - c) * ∫ t in Ioc x y, f' t ^ 2 := by
      have h1 : (f y - f x) ^ 2 ≤ (y - x) * ∫ t in Ioc x y, f' t ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hnn hlen.le
        have hid : (y - x) * ((∫ t in Ioc x y, f' t ^ 2) - 2 * m * (f y - f x) + (y - x) * m ^ 2) =
            (y - x) * (∫ t in Ioc x y, f' t ^ 2) - (f y - f x) ^ 2 := by
          dsimp only [m]; field_simp [hlen.ne']; ring
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [hx.1, hy.2])
        (integral_nonneg fun _ => sq_nonneg _))
    refine (𝒴                        hcs).trans ?_
    rw [𝒱                  hdc,
      ofReal_integral_eq_lintegral_ofReal hf2i (Eventually.of_forall fun _ => sq_nonneg _)]
    exact mul_le_mul_right (lintegral_mono_set hsub') _
  rcases le_total a b with h | h
  · exact hord a b ha hb h
  · rw [show (f b - f a) ^ 2 = (f a - f b) ^ 2 by ring]; exact hord b a hb ha h

/-- 2D square Poincaré inequality for `C¹` functions. -/
lemma sq2_poincare {u : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ) {v : (Fin 2 → ℝ) → ℝ}
    (hv : ∀ w ∈ sq2 u δ, DifferentiableAt ℝ v w)
    (_hvc : ContinuousOn v (sq2 u δ))
    (hdv : ∀ k : Fin 2, ContinuousOn (fun w => fderiv ℝ v w (Pi.single k 1)) (sq2 u δ))
    (hdv_int : IntegrableOn (fun w => fderiv ℝ v w (Pi.single 0 1) ^ 2 +
      fderiv ℝ v w (Pi.single 1 1) ^ 2) (sq2 u δ) volume)
    (hv_int : IntegrableOn v (sq2 u δ) volume)
    (hv2_int : IntegrableOn (fun w => v w ^ 2) (sq2 u δ) volume) :
    let Q := sq2 u δ
    let A := 4 * δ ^ 2
    let avg := A⁻¹ * ∫ y in Q, v y
    A⁻¹ * ∫ w in Q, (v w - avg) ^ 2 ≤
      32 * ∫ z in Q, (fderiv ℝ v z (Pi.single 0 1) ^ 2 + fderiv ℝ v z (Pi.single 1 1) ^ 2) := by
  intro Q A avg
  have hA : 0 < A := by dsimp [A]; positivity
  let I0 : Set ℝ := Ioo (u 0 - δ) (u 0 + δ)
  let I1 : Set ℝ := Ioo (u 1 - δ) (u 1 + δ)
  let e : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow.symm
  have hmp0 : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have heQ : e ⁻¹' Q = I0 ×ˢ I1 := by
    ext ⟨a, b⟩
    change |a - u 0| < δ ∧ |b - u 1| < δ ↔ a ∈ I0 ∧ b ∈ I1
    simp only [I0, I1, mem_Ioo, abs_lt]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
           fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hmpQ : MeasurePreserving e ((volume.restrict I0).prod (volume.restrict I1)) (volume.restrict Q) := by
    rw [Measure.prod_restrict, ← heQ]
    exact hmp0.restrict_preimage_emb e.measurableEmbedding Q
  have hlen0 : (u 0 + δ) - (u 0 - δ) = 2 * δ := by ring
  have hlen1 : (u 1 + δ) - (u 1 - δ) = 2 * δ := by ring
  have hvI0 : volume I0 = 𝒞              (2 * δ) := by rw [𝓱              , hlen0]
  have hvI1 : volume I1 = 𝒞              (2 * δ) := by rw [𝓱              , hlen1]
  have hQm : MeasurableSet Q :=
    ((isOpen_lt (continuous_abs.comp ((continuous_apply 0).sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp ((continuous_apply 1).sub continuous_const)) continuous_const)).measurableSet
  have hQvol : volume Q = 𝒞              A := by
    have heq : Q = 𝓳.pi        ![I0, I1] := by
      ext w; simp only [Q, sq2, I0, I1, 𝔹         , mem_univ, forall_const, Fin.forall_fin_two,
        Fin.isValue, 𝒲                   , 𝒳                  , mem_Ioo, abs_lt]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
             fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    rw [heq, volume_pi_pi, Fin.prod_univ_two]; dsimp only [Fin.isValue, 𝒲                   , 𝒳                  ]
    rw [hvI0, hvI1, ← 𝒱                  (by positivity)]
    congr 1; dsimp only [A]; ring
  have hQfin : volume Q ≠ ⊤ := by rw [hQvol]; exact 𝓐                    
  have hQreal : volume.real Q = A := by rw [Measure.real, hQvol, 𝓇                     hA.le]
  let d0 : (Fin 2 → ℝ) → ENNReal := fun w => 𝒞              (fderiv ℝ v w (Pi.single 0 1) ^ 2)
  let d1 : (Fin 2 → ℝ) → ENNReal := fun w => 𝒞              (fderiv ℝ v w (Pi.single 1 1) ^ 2)
  let g : (Fin 2 → ℝ) → ℝ := fun w =>
    fderiv ℝ v w (Pi.single 0 1) ^ 2 + fderiv ℝ v w (Pi.single 1 1) ^ 2
  have hmemQ : ∀ {a b : ℝ}, a ∈ I0 → b ∈ I1 → (![a, b] : Fin 2 → ℝ) ∈ Q := fun {a b} ha hb =>
    ⟨show |a - u 0| < δ from abs_lt.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩,
     show |b - u 1| < δ from abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
  have hQmem : ∀ {w : Fin 2 → ℝ}, w ∈ Q → w 0 ∈ I0 ∧ w 1 ∈ I1 := fun {w} ⟨h0, h1⟩ =>
    ⟨⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h0).2]⟩,
     ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩
  have hseg : ∀ x ∈ Q, ∀ y ∈ Q, 𝒞              ((v y - v x) ^ 2) ≤
      2 * (𝒞              (2 * δ) * ∫⁻ t in I0, d0 ![t, y 1]) +
      2 * (𝒞              (2 * δ) * ∫⁻ s in I1, d1 ![x 0, s]) := by
    intro x hx y hy
    obtain ⟨hx0, hx1⟩ := hQmem hx; obtain ⟨hy0, hy1⟩ := hQmem hy
    have hy_eq : (![y 0, y 1] : Fin 2 → ℝ) = y := by ext k; fin_cases k <;> rfl
    have hx_eq : (![x 0, x 1] : Fin 2 → ℝ) = x := by ext k; fin_cases k <;> rfl
    have hs0 : 𝒞              ((v y - v ![x 0, y 1]) ^ 2) ≤
        𝒞              (2 * δ) * ∫⁻ t in I0, d0 ![t, y 1] := by
      conv_lhs => rw [← hy_eq]
      rw [← hlen0]
      refine seg_sq_le_lintegral (f := fun t => v ![t, y 1])
        (f' := fun t => fderiv ℝ v ![t, y 1] (Pi.single 0 1)) hx0 hy0 (fun t ht => ?_) ?_
      · have hlin : HasDerivAt (fun r : ℝ => (![r, y 1] : Fin 2 → ℝ)) (Pi.single 0 1) t := by
          rw [hasDerivAt_pi]; intro k; fin_cases k
          · simpa using hasDerivAt_id' t
          · simpa using hasDerivAt_const t (y 1)
        exact (hv _ (hmemQ ht hy1)).hasFDerivAt.comp_hasDerivAt t hlin
      · exact (hdv 0).comp (continuous_pi fun k => by
          fin_cases k; exacts [continuous_id', continuous_const]).continuousOn (fun t ht => hmemQ ht hy1)
    have hs1 : 𝒞              ((v ![x 0, y 1] - v x) ^ 2) ≤
        𝒞              (2 * δ) * ∫⁻ s in I1, d1 ![x 0, s] := by
      conv_lhs => rw [← hx_eq]
      rw [← hlen1]
      refine seg_sq_le_lintegral (f := fun s => v ![x 0, s])
        (f' := fun s => fderiv ℝ v ![x 0, s] (Pi.single 1 1)) hx1 hy1 (fun s hs => ?_) ?_
      · have hlin : HasDerivAt (fun r : ℝ => (![x 0, r] : Fin 2 → ℝ)) (Pi.single 1 1) s := by
          rw [hasDerivAt_pi]; intro k; fin_cases k
          · simpa using hasDerivAt_const s (x 0)
          · simpa using hasDerivAt_id' s
        exact (hv _ (hmemQ hx0 hs)).hasFDerivAt.comp_hasDerivAt s hlin
      · exact (hdv 1).comp (continuous_pi fun k => by
          fin_cases k; exacts [continuous_const, continuous_id']).continuousOn (fun s hs => hmemQ hx0 hs)
    have h2 : (v y - v x) ^ 2 ≤ 2 * (v y - v ![x 0, y 1]) ^ 2 + 2 * (v ![x 0, y 1] - v x) ^ 2 := by
      have := sq_nonneg ((v y - v ![x 0, y 1]) - (v ![x 0, y 1] - v x)); linarith
    calc 𝒞              ((v y - v x) ^ 2)
        ≤ 𝒞              (2 * (v y - v ![x 0, y 1]) ^ 2 + 2 * (v ![x 0, y 1] - v x) ^ 2) :=
          𝒴                        h2
      _ = 2 * 𝒞              ((v y - v ![x 0, y 1]) ^ 2) +
          2 * 𝒞              ((v ![x 0, y 1] - v x) ^ 2) := by
          rw [𝓜                  (by positivity) (by positivity),
              𝒱                  zero_le_two, 𝒱                  zero_le_two]
          norm_num
      _ ≤ _ := add_le_add (mul_le_mul_right hs0 2) (mul_le_mul_right hs1 2)
  have hind_m : ∀ k : Fin 2,
      Measurable (fun w => 𝒞              (Q.indicator (fun z => fderiv ℝ v z (Pi.single k 1) ^ 2) w)) :=
    fun k => 𝓋.comp                         (measurable_of_isOpen fun U hU => by
      let fk : (Fin 2 → ℝ) → ℝ := fun z => fderiv ℝ v z (Pi.single k 1) ^ 2
      obtain ⟨V, hVo, hVU⟩ := continuousOn_iff'.mp (show ContinuousOn fk Q from (hdv k).pow 2) U hU
      have hVm : MeasurableSet (Q ∩ fk ⁻¹' U) := by
        rw [𝕊             , hVU]; exact hVo.measurableSet.inter hQm
      by_cases h0 : (0 : ℝ) ∈ U
      · have hpre : Q.indicator fk ⁻¹' U = (Q ∩ fk ⁻¹' U) ∪ Qᶜ := by
          ext z; by_cases hz : z ∈ Q <;> simp [hz, h0]
        rw [hpre]; exact hVm.union hQm.compl
      · have hpre : Q.indicator fk ⁻¹' U = Q ∩ fk ⁻¹' U := by
          ext z; by_cases hz : z ∈ Q <;> simp [hz, h0]
        rw [hpre]; exact hVm)
  have hslice0_m : Measurable (fun b : ℝ => ∫⁻ t in I0,
      𝒞              (Q.indicator (fun z => fderiv ℝ v z (Pi.single 0 1) ^ 2) ![t, b])) :=
    ((hind_m 0).comp e.measurable).lintegral_prod_left'
  have hslice1_m : Measurable (fun a : ℝ => ∫⁻ s in I1,
      𝒞              (Q.indicator (fun z => fderiv ℝ v z (Pi.single 1 1) ^ 2) ![a, s])) :=
    ((hind_m 1).comp e.measurable).lintegral_prod_right'
  let fk0 (k : Fin 2) (z : Fin 2 → ℝ) : ℝ := fderiv ℝ v z (Pi.single k 1) ^ 2
  let indF (k : Fin 2) (w : Fin 2 → ℝ) : ENNReal := 𝒞              (Q.indicator (fk0 k) w)
  have hint0 : (∫⁻ y in Q, ∫⁻ t in I0, d0 ![t, y 1]) = 𝒞              (2 * δ) * ∫⁻ z in Q, d0 z := by
    let sl0 : ℝ → ENNReal := fun b => ∫⁻ t in I0, indF 0 ![t, b]
    trans ∫⁻ y in Q, sl0 (y 1)
    · exact setLIntegral_congr_fun hQm fun y hy => setLIntegral_congr_fun measurableSet_Ioo fun t ht =>
        congr_arg 𝒞              (𝒶                    (hmemQ ht (hQmem hy).2) (fk0 0)).symm
    rw [← hmpQ.lintegral_comp_emb e.measurableEmbedding]
    have hsm0 : AEMeasurable (fun p : ℝ × ℝ => sl0 p.2) ((volume.restrict I0).prod (volume.restrict I1)) :=
      (hslice0_m.comp measurable_snd).aemeasurable
    trans ∫⁻ b in I1, ∫⁻ _ in I0, sl0 b
    · exact lintegral_prod_symm (fun p : ℝ × ℝ => sl0 p.2) hsm0
    simp only [lintegral_const, Measure.restrict_apply_univ, hvI0]
    rw [lintegral_mul_const' _ _ 𝓐                    , mul_comm]; congr 1
    change (∫⁻ b in I1, ∫⁻ t in I0, indF 0 (e (t, b))) = _
    rw [← lintegral_prod_symm (fun p : ℝ × ℝ => indF 0 (e p)) ((hind_m 0).comp e.measurable).aemeasurable,
        hmpQ.lintegral_comp_emb e.measurableEmbedding]
    exact setLIntegral_congr_fun hQm fun z hz => congr_arg 𝒞              (𝒶                    hz (fk0 0))
  have hint1 : (∫⁻ x in Q, ∫⁻ s in I1, d1 ![x 0, s]) = 𝒞              (2 * δ) * ∫⁻ z in Q, d1 z := by
    let sl1 : ℝ → ENNReal := fun a => ∫⁻ s in I1, indF 1 ![a, s]
    trans ∫⁻ x in Q, sl1 (x 0)
    · exact setLIntegral_congr_fun hQm fun x hx => setLIntegral_congr_fun measurableSet_Ioo fun s hs =>
        congr_arg 𝒞              (𝒶                    (hmemQ (hQmem hx).1 hs) (fk0 1)).symm
    rw [← hmpQ.lintegral_comp_emb e.measurableEmbedding]
    have hsm1 : AEMeasurable (fun p : ℝ × ℝ => sl1 p.1) ((volume.restrict I0).prod (volume.restrict I1)) :=
      (hslice1_m.comp measurable_fst).aemeasurable
    trans ∫⁻ a in I0, ∫⁻ _ in I1, sl1 a
    · exact lintegral_prod (fun p : ℝ × ℝ => sl1 p.1) hsm1
    simp only [lintegral_const, Measure.restrict_apply_univ, hvI1]
    rw [lintegral_mul_const' _ _ 𝓐                    , mul_comm]; congr 1
    change (∫⁻ a in I0, ∫⁻ s in I1, indF 1 (e (a, s))) = _
    rw [← lintegral_prod (fun p : ℝ × ℝ => indF 1 (e p)) ((hind_m 1).comp e.measurable).aemeasurable,
        hmpQ.lintegral_comp_emb e.measurableEmbedding]
    exact setLIntegral_congr_fun hQm fun z hz => congr_arg 𝒞              (𝒶                    hz (fk0 1))
  have hm0 : AEMeasurable (fun y : Fin 2 → ℝ =>
      2 * (𝒞              (2 * δ) * ∫⁻ t in I0, d0 ![t, y 1])) (volume.restrict Q) :=
    ((((hslice0_m.comp (measurable_pi_apply 1)).const_mul _).const_mul 2).aemeasurable).congr
      (Filter.Eventually.mono (self_mem_ae_restrict hQm) fun y hy =>
        congr_arg (2 * ·) (congr_arg (𝒞              (2 * δ) * ·)
          (setLIntegral_congr_fun measurableSet_Ioo fun t ht =>
            congr_arg 𝒞              (𝒶                    (hmemQ ht (hQmem hy).2) (fk0 0)))))
  have hpair : ∫⁻ x in Q, ∫⁻ y in Q, 𝒞              ((v y - v x) ^ 2) ≤
      𝒞              (32 * δ ^ 2 * A) * ∫⁻ z in Q, 𝒞              (g z) := by
    calc ∫⁻ x in Q, ∫⁻ y in Q, 𝒞              ((v y - v x) ^ 2)
        ≤ (2 * (𝒞              (2 * δ) * (𝒞              (2 * δ) * ∫⁻ z in Q, d0 z))) * volume Q +
          (2 * (𝒞              (2 * δ) * (𝒞              (2 * δ) * ∫⁻ z in Q, d1 z))) * volume Q := by
          let c0 : ENNReal := 2 * (𝒞              (2 * δ) * (𝒞              (2 * δ) * ∫⁻ z in Q, d0 z))
          trans ∫⁻ x in Q, (c0 + (2 * (𝒞              (2 * δ) * ∫⁻ s in I1, d1 ![x 0, s])) * volume Q)
          · refine setLIntegral_mono' hQm fun x hx =>
              (setLIntegral_mono' hQm fun y hy => hseg x hx y hy).trans (le_of_eq ?_)
            rw [lintegral_add_left' hm0, lintegral_const, Measure.restrict_apply_univ,
                lintegral_const_mul' 2 _ (by norm_num),
                lintegral_const_mul' (𝒞              (2 * δ)) _ 𝓐                    , hint0]
          · rw [lintegral_add_left measurable_const _, lintegral_const, Measure.restrict_apply_univ,
                lintegral_mul_const' _ _ hQfin, lintegral_const_mul' 2 _ (by norm_num),
                lintegral_const_mul' (𝒞              (2 * δ)) _ 𝓐                    , hint1]
      _ = 𝒞              (8 * δ ^ 2 * A) * ((∫⁻ z in Q, d0 z) + (∫⁻ z in Q, d1 z)) := by
          have hc : (2 : ENNReal) * 𝒞              (2 * δ) * 𝒞              (2 * δ) * volume Q =
              𝒞              (8 * δ ^ 2 * A) := by
            rw [hQvol, show (2 : ENNReal) = 𝒞              2 by norm_num,
                ← 𝒱                  zero_le_two, ← 𝒱                  (by positivity),
                ← 𝒱                  (by positivity)]
            congr 1; ring
          rw [mul_add, ← hc]; ring
      _ ≤ 𝒞              (32 * δ ^ 2 * A) * ∫⁻ z in Q, 𝒞              (g z) := by
          have hg_eq : (∫⁻ z in Q, d0 z) + (∫⁻ z in Q, d1 z) = ∫⁻ z in Q, 𝒞              (g z) := by
            have hd0m : AEMeasurable d0 (volume.restrict Q) :=
              𝓋.comp_aemeasurable                        
                (((hdv 0).pow 2).aestronglyMeasurable hQm).aemeasurable
            rw [← lintegral_add_left' hd0m]
            exact lintegral_congr fun z => (𝓜                  (sq_nonneg _) (sq_nonneg _)).symm
          rw [hg_eq]
          exact mul_le_mul_left (𝒴                        (by nlinarith [hδ, hA])) _
  have hpair_val : ∫ x in Q, ∫ y in Q, (v y - v x) ^ 2 = 2 * A * ∫ w in Q, (v w - avg) ^ 2 := by
    have hinner : ∀ x, ∫ y in Q, (v y - v x) ^ 2 =
        (∫ y in Q, v y ^ 2) - 2 * v x * (A * avg) + A * v x ^ 2 := fun x => by
      have : (fun y => (v y - v x) ^ 2) = fun y => v y ^ 2 - 2 * v x * v y + v x ^ 2 := by ext y; ring
      have ha := integral_add (hv2_int.sub (hv_int.const_mul (2 * v x))) (integrableOn_const (C := v x ^ 2) hQfin)
      have hb := integral_sub hv2_int (hv_int.const_mul (2 * v x))
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb
      rw [this, ha, hb, integral_const_mul, setIntegral_const, hQreal, smul_eq_mul]
      have hAavg : A * avg = ∫ y in Q, v y := by dsimp [avg]; rw [mul_inv_cancel_left₀ hA.ne']
      rw [hAavg]
    simp_rw [hinner]
    have hi1 : IntegrableOn (fun _ : Fin 2 → ℝ => ∫ y in Q, v y ^ 2) Q := integrableOn_const hQfin
    have hi2 : IntegrableOn (fun x => 2 * (A * avg) * v x) Q := hv_int.const_mul _
    have hi3 : IntegrableOn (fun x => A * v x ^ 2) Q := hv2_int.const_mul A
    have hsub1 : (fun x => (∫ y in Q, v y ^ 2) - 2 * v x * (A * avg) + A * v x ^ 2) =
        fun x => (∫ y in Q, v y ^ 2) - 2 * (A * avg) * v x + A * v x ^ 2 := by ext x; ring
    have ha0 := integral_add (hi1.sub hi2) hi3
    have hb0 := integral_sub hi1 hi2
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha0 hb0
    rw [hsub1, ha0, hb0, integral_const_mul, integral_const_mul, setIntegral_const, hQreal, smul_eq_mul]
    have hvar_val : ∫ w in Q, (v w - avg) ^ 2 =
        (∫ w in Q, v w ^ 2) - 2 * avg * (A * avg) + A * avg ^ 2 := by
      have : (fun w => (v w - avg) ^ 2) = fun w => v w ^ 2 - 2 * avg * v w + avg ^ 2 := by ext w; ring
      have ha := integral_add (hv2_int.sub (hv_int.const_mul (2 * avg))) (integrableOn_const (C := avg ^ 2) hQfin)
      have hb := integral_sub hv2_int (hv_int.const_mul (2 * avg))
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb
      rw [this, ha, hb, integral_const_mul, setIntegral_const, hQreal, smul_eq_mul]
      have hAavg : A * avg = ∫ y in Q, v y := by dsimp [avg]; rw [mul_inv_cancel_left₀ hA.ne']
      rw [hAavg]
    have hAavg : ∫ x in Q, v x = A * avg := by dsimp [avg]; rw [mul_inv_cancel_left₀ hA.ne']
    rw [hvar_val, hAavg]; ring
  have hlhs_lin : 𝒞              (2 * A * ∫ w in Q, (v w - avg) ^ 2) =
      ∫⁻ x in Q, ∫⁻ y in Q, 𝒞              ((v y - v x) ^ 2) := by
    rw [← hpair_val]
    have hint_out : IntegrableOn (fun x => ∫ y in Q, (v y - v x) ^ 2) Q := by
      have : (fun x => ∫ y in Q, (v y - v x) ^ 2) =
          fun x => (∫ y in Q, v y ^ 2) - 2 * (∫ y in Q, v y) * v x + A * v x ^ 2 := by
        ext x
        have : (fun y => (v y - v x) ^ 2) = fun y => v y ^ 2 - 2 * v x * v y + v x ^ 2 := by ext y; ring
        have ha := integral_add (hv2_int.sub (hv_int.const_mul (2 * v x))) (integrableOn_const (C := v x ^ 2) hQfin)
        have hb := integral_sub hv2_int (hv_int.const_mul (2 * v x))
        dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb
        rw [this, ha, hb, integral_const_mul, setIntegral_const, hQreal, smul_eq_mul]; ring
      rw [this]
      exact ((integrableOn_const hQfin).sub (hv_int.const_mul _)).add (hv2_int.const_mul A)
    rw [ofReal_integral_eq_lintegral_ofReal hint_out
      (Eventually.of_forall fun x => integral_nonneg fun y => sq_nonneg _)]
    refine lintegral_congr fun x =>
      ofReal_integral_eq_lintegral_ofReal (by
        have : (fun y => (v y - v x) ^ 2) = fun y => (v y ^ 2 - (2 * v x) * v y) + v x ^ 2 := by ext y; ring
        rw [this]; exact (hv2_int.sub (hv_int.const_mul _)).add (integrableOn_const (C := v x ^ 2) hQfin))
        (Eventually.of_forall fun _ => sq_nonneg _)
  have hrhs_lin : 𝒞              (32 * δ ^ 2 * A * ∫ z in Q, g z) =
      𝒞              (32 * δ ^ 2 * A) * ∫⁻ z in Q, 𝒞              (g z) := by
    rw [𝒱                  (by positivity),
      ofReal_integral_eq_lintegral_ofReal hdv_int (Eventually.of_forall fun _ => by dsimp [g]; positivity)]
  rw [← hlhs_lin, ← hrhs_lin] at hpair
  have hreal : 2 * A * ∫ w in Q, (v w - avg) ^ 2 ≤ 32 * δ ^ 2 * A * ∫ z in Q, g z :=
    (𝔗                            (mul_nonneg (by positivity)
      (integral_nonneg fun _ => by dsimp [g]; positivity))).mp hpair
  have h8 : 32 * δ ^ 2 * A = 8 * A ^ 2 := by dsimp [A]; ring
  rw [h8] at hreal
  have hdiv : ∫ w in Q, (v w - avg) ^ 2 ≤ 4 * A * ∫ z in Q, g z := by
    have : 2 * A * (∫ w in Q, (v w - avg) ^ 2) ≤ 2 * A * (4 * A * ∫ z in Q, g z) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  calc A⁻¹ * ∫ w in Q, (v w - avg) ^ 2
      ≤ A⁻¹ * (4 * A * ∫ z in Q, g z) := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hA.le)
    _ = 4 * ∫ z in Q, g z := by field_simp [hA.ne']
    _ ≤ 32 * ∫ z in Q, g z := mul_le_mul_of_nonneg_right (by norm_num)
        (integral_nonneg fun _ => by dsimp [g]; positivity)

/-- Uniform smallness of set integrals over small-measure sets (elementary truncation). -/
lemma exists_measure_lt_setIntegral_lt {G : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    (hDm : MeasurableSet D) (hG_nn : ∀ u ∈ D, 0 ≤ G u) (hG_int : IntegrableOn G D volume)
    {η : ℝ} (hη : 0 < η) :
    ∃ κ > (0 : ℝ), ∀ E ⊆ D, MeasurableSet E → volume E ≤ 𝒞              κ →
      ∫ u in E, G u < η := by
  have hlim : Tendsto (fun n : ℕ => ∫ u in D, (G u - min (G u) (n : ℝ))) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (F := fun n u => G u - min (G u) (n : ℝ)) (f := fun _ => 0) G
      (fun n => hG_int.1.sub (hG_int.1.inf aestronglyMeasurable_const))
      hG_int
      (fun n => by
        filter_upwards [self_mem_ae_restrict hDm] with u hu
        have h1 : 0 ≤ min (G u) (n : ℝ) := le_min (hG_nn u hu) (𝔛               n)
        change ‖G u - min (G u) (n : ℝ)‖ ≤ G u
        rw [𝒩                   (sub_nonneg.mpr (min_le_left _ _))]; linarith)
      (by
        filter_upwards [self_mem_ae_restrict hDm] with u _
        obtain ⟨N, hN⟩ := exists_nat_ge (G u)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        rw [min_eq_left (hN.trans (Nat.cast_le.mpr hn)), sub_self])
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hlim (η / 2) (half_pos hη)).exists
  rw [𝒻           , sub_zero, abs_of_nonneg
    (setIntegral_nonneg hDm fun u _ => sub_nonneg.mpr (min_le_left _ _))] at hn
  let K : ℝ := (n : ℝ) + 1
  have hK : 0 < K := by positivity
  refine ⟨η / (2 * K), div_pos hη (by positivity), fun E hED hEm hEvol => ?_⟩
  have hEfin : volume E < ⊤ := lt_of_le_of_lt hEvol 𝒹                    
  have hmin_int : IntegrableOn (fun u => min (G u) (n : ℝ)) D volume :=
    Integrable.mono' hG_int (hG_int.1.inf aestronglyMeasurable_const) (by
      filter_upwards [self_mem_ae_restrict hDm] with u hu
      rw [𝒩                   (le_min (hG_nn u hu) (𝔛               n))]
      exact min_le_left _ _)
  have hsplit : ∫ u in E, G u = (∫ u in E, (G u - min (G u) (n : ℝ))) + ∫ u in E, min (G u) (n : ℝ) := by
    have hadd := integral_add ((hG_int.sub hmin_int).mono_set hED) (hmin_int.mono_set hED)
    exact (setIntegral_congr_fun hEm fun u _ => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring).trans hadd
  have h1 : ∫ u in E, (G u - min (G u) (n : ℝ)) ≤ ∫ u in D, (G u - min (G u) (n : ℝ)) :=
    setIntegral_mono_set (hG_int.sub hmin_int)
      (by filter_upwards [self_mem_ae_restrict hDm] with u _ using sub_nonneg.mpr (min_le_left _ _))
      hED.eventuallyLE
  have h2 : ∫ u in E, min (G u) (n : ℝ) ≤ (n : ℝ) * (η / (2 * K)) := by
    calc ∫ u in E, min (G u) (n : ℝ)
        ≤ ∫ _ in E, (n : ℝ) := setIntegral_mono_on (hmin_int.mono_set hED)
          (integrableOn_const hEfin.ne) hEm (fun u _ => min_le_right _ _)
      _ = (n : ℝ) * volume.real E := by simp [mul_comm]
      _ ≤ (n : ℝ) * (η / (2 * K)) := mul_le_mul_of_nonneg_left
          ((𝓰                        hEfin.ne 𝓐                    ).mpr hEvol |>.trans_eq
            (𝓇                     (by positivity))) (𝔛               n)
  have h3 : (n : ℝ) * (η / (2 * K)) ≤ η / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    dsimp [K]; nlinarith
  linarith

/-- Extraction of northern and southern continuous nowhere-vanishing normal sections `s₊, s₋`
agreeing up to positive inner product along the equator. -/
def StereoSliceGood (r0 sgn : ℝ) (q0 : Fin 5 → (Fin 3 → ℝ) → ℝ)
    (G : (Fin 2 → ℝ) → ℝ) : Prop :=
  (∀ᵐ u ∂volume.restrict (disk2 2),
    (∑ a : Fin 5, q0 a (r0 • stereo sgn u) ^ 2 = 1) ∧
    (∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo sgn u) a i * q0 a (r0 • stereo sgn u) = 0) ∧
    (∀ a, |q0 a (r0 • stereo sgn u)| ≤ 1)) ∧
  IntegrableOn G (disk2 2) volume ∧
  (∀ u ∈ disk2 2, 0 ≤ G u) ∧
  (∀ (u : Fin 2 → ℝ) (δ : ℝ), u ∈ cdisk2 (5 / 4) → 0 < δ → δ < 1 / 4 →
    (4 * δ ^ 2)⁻¹ * ∫ w in sq2 u δ, ∑ a : Fin 5,
      (q0 a (r0 • stereo sgn w) - (4 * δ ^ 2)⁻¹ * ∫ y in sq2 u δ, q0 a (r0 • stereo sgn y)) ^ 2 ≤
    768 * ∫ z in sq2 u δ, G z)

/-- Square Poincaré inequality on `sq2 u δ` for a smooth 3D map pulled back along `r0 • stereo sgn`. -/
lemma moll_sq2_poincare {r0 sgn : ℝ} (hr0 : r0 ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (hs : sgn ^ 2 = 1)
    {f : (Fin 3 → ℝ) → Fin 5 → ℝ}
    (hf_diff : ∀ a x, DifferentiableAt ℝ (fun y => f y a) x)
    (hf_cont : ∀ a, Continuous (fun x => f x a))
    (hdpf_cont : ∀ a i, Continuous (pderiv i (fun x => f x a)))
    {u : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hQ_cpct : sq2 u δ ⊆ cdisk2 2) (hcd2_cpct : IsCompact (cdisk2 2)) :
    let Q := sq2 u δ
    let A := 4 * δ ^ 2
    A⁻¹ * ∫ w in Q, ∑ a : Fin 5,
      (f (r0 • stereo sgn w) a - A⁻¹ * ∫ y in Q, f (r0 • stereo sgn y) a) ^ 2 ≤
    768 * ∫ z in Q, ∑ a : Fin 5, ∑ i : Fin 3,
      pderiv i (fun y => f y a) (r0 • stereo sgn z) ^ 2 := by
  intro Q A
  have hQm : MeasurableSet Q :=
    ((isOpen_lt (continuous_abs.comp ((continuous_apply 0).sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp ((continuous_apply 1).sub continuous_const)) continuous_const)).measurableSet
  let v : Fin 5 → (Fin 2 → ℝ) → ℝ := fun a w => f (r0 • stereo sgn w) a
  have hst_c : Continuous (fun w : Fin 2 → ℝ => r0 • stereo sgn w) :=
    ((stereo_contDiff sgn).continuous.const_smul r0)
  have hv_c : ∀ a, Continuous (v a) := fun a => (hf_cont a).comp hst_c
  have hchain : ∀ a z (k : Fin 2),
      fderiv ℝ (v a) z (Pi.single k 1) =
        r0 * ∑ i : Fin 3, pderiv i (fun y => f y a) (r0 • stereo sgn z) *
          fderiv ℝ (fun w => stereo sgn w i) z (Pi.single k 1) := by
    intro a z k
    have h1 := (hf_diff a (r0 • stereo sgn z)).hasFDerivAt
    have h2 : HasFDerivAt (fun w => r0 • stereo sgn w) (r0 • fderiv ℝ (stereo sgn) z) z :=
      ((stereo_contDiff sgn).differentiable inf_ne_zero z).hasFDerivAt.const_smul r0
    have h12 : HasFDerivAt (v a)
        ((fderiv ℝ (fun y => f y a) (r0 • stereo sgn z)).comp (r0 • fderiv ℝ (stereo sgn) z)) z :=
      HasFDerivAt.comp (g := fun y => f y a) z h1 h2
    rw [h12.fderiv]; simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_eq_mul]
    congr 1
    set w3 : Fin 3 → ℝ := (fderiv ℝ (stereo sgn) z) (Pi.single k 1)
    have hw3 : w3 = ∑ i : Fin 3, w3 i • Pi.single i 1 := by
      ext j; simp [𝔶               , Pi.single_apply]
    conv_lhs => rw [hw3]
    rw [map_sum]; refine 𝓂                rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    have hpr : fderiv ℝ (fun w => stereo sgn w i) z =
        (ContinuousLinearMap.proj i).comp (fderiv ℝ (stereo sgn) z) :=
      (HasFDerivAt.comp (g := fun y : Fin 3 → ℝ => y i) z (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
        ((stereo_contDiff sgn).differentiable inf_ne_zero z).hasFDerivAt).fderiv
    rw [hpr]; rfl
  have hdv_c : ∀ a (k : Fin 2), Continuous (fun z => fderiv ℝ (v a) z (Pi.single k 1)) := fun a k => by
    have : (fun z => fderiv ℝ (v a) z (Pi.single k 1)) = fun z =>
        r0 * ∑ i : Fin 3, pderiv i (fun y => f y a) (r0 • stereo sgn z) *
          fderiv ℝ (fun w => stereo sgn w i) z (Pi.single k 1) := funext (hchain a · k)
    rw [this]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((hdpf_cont a i).comp hst_c).mul ?_)
    have hci : ContDiff ℝ ∞ (fun w => stereo sgn w i) :=
      (contDiff_apply ℝ ℝ i).comp (stereo_contDiff sgn)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).continuous.comp
      (hci.continuous_fderiv inf_ne_zero)
  have hgrad_le : ∀ a z,
      fderiv ℝ (v a) z (Pi.single 0 1) ^ 2 + fderiv ℝ (v a) z (Pi.single 1 1) ^ 2 ≤
        24 * ∑ i : Fin 3, pderiv i (fun y => f y a) (r0 • stereo sgn z) ^ 2 := fun a z => by
    have hk : ∀ k : Fin 2, fderiv ℝ (v a) z (Pi.single k 1) ^ 2 ≤
        12 * ∑ i : Fin 3, pderiv i (fun y => f y a) (r0 • stereo sgn z) ^ 2 := fun k => by
      rw [hchain a z k, mul_pow]
      set c : Fin 3 → ℝ := fun i => pderiv i (fun y => f y a) (r0 • stereo sgn z)
      set d : Fin 3 → ℝ := fun i => fderiv ℝ (fun w => stereo sgn w i) z (Pi.single k 1)
      have hd : ∀ i, |d i| ≤ 2 := fun i => stereo_pderiv_bound hs z i k
      have hd2 : ∀ i, d i ^ 2 ≤ 4 := fun i => by
        have := mul_self_le_mul_self (abs_nonneg _) (hd i); rw [← sq, sq_abs] at this; linarith
      have hcs : (∑ i : Fin 3, c i * d i) ^ 2 ≤ 12 * ∑ i : Fin 3, c i ^ 2 := by
        simp only [Fin.sum_univ_three]
        have h3 : (c 0 * d 0 + c 1 * d 1 + c 2 * d 2) ^ 2 ≤
            3 * ((c 0 * d 0) ^ 2 + (c 1 * d 1) ^ 2 + (c 2 * d 2) ^ 2) := by
          nlinarith [sq_nonneg (c 0 * d 0 - c 1 * d 1), sq_nonneg (c 1 * d 1 - c 2 * d 2),
            sq_nonneg (c 2 * d 2 - c 0 * d 0)]
        have p0 : (c 0 * d 0) ^ 2 ≤ 4 * c 0 ^ 2 := by rw [mul_pow]; nlinarith [hd2 0, sq_nonneg (c 0)]
        have p1 : (c 1 * d 1) ^ 2 ≤ 4 * c 1 ^ 2 := by rw [mul_pow]; nlinarith [hd2 1, sq_nonneg (c 1)]
        have p2 : (c 2 * d 2) ^ 2 ≤ 4 * c 2 ^ 2 := by rw [mul_pow]; nlinarith [hd2 2, sq_nonneg (c 2)]
        linarith
      have hr2 : r0 ^ 2 ≤ 1 := by nlinarith [hr0.1, hr0.2]
      have hnn : 0 ≤ (∑ i : Fin 3, c i * d i) ^ 2 := sq_nonneg _
      calc r0 ^ 2 * (∑ i : Fin 3, c i * d i) ^ 2
          ≤ 1 * (∑ i : Fin 3, c i * d i) ^ 2 := mul_le_mul_of_nonneg_right hr2 hnn
        _ ≤ 12 * ∑ i : Fin 3, c i ^ 2 := by linarith
    linarith [hk 0, hk 1]
  have hg2_i : ∀ a, IntegrableOn
      (fun z => ∑ i : Fin 3, pderiv i (fun y => f y a) (r0 • stereo sgn z) ^ 2) Q volume := fun a =>
    (((continuous_finsetSum _ fun i _ => ((hdpf_cont a i).comp hst_c).pow 2).continuousOn).integrableOn_compact
      hcd2_cpct).mono_set hQ_cpct
  have hpa : ∀ a, A⁻¹ * ∫ w in Q, (v a w - A⁻¹ * ∫ y in Q, v a y) ^ 2 ≤
      768 * ∫ z in Q, ∑ i : Fin 3, pderiv i (fun y => f y a) (r0 • stereo sgn z) ^ 2 := fun a => by
    have hg1_i : IntegrableOn (fun z => fderiv ℝ (v a) z (Pi.single 0 1) ^ 2 +
        fderiv ℝ (v a) z (Pi.single 1 1) ^ 2) Q volume :=
      (((((hdv_c a 0).pow 2).add ((hdv_c a 1).pow 2)).continuousOn).integrableOn_compact
        hcd2_cpct).mono_set hQ_cpct
    have hvd : ∀ w ∈ Q, DifferentiableAt ℝ (v a) w := fun w _ =>
      (HasFDerivAt.comp (g := fun y => f y a) (f := fun z => r0 • stereo sgn z) w
        (hf_diff a (r0 • stereo sgn w)).hasFDerivAt
        (((stereo_contDiff sgn).differentiable inf_ne_zero w).hasFDerivAt.const_smul r0)).differentiableAt
    calc A⁻¹ * ∫ w in Q, (v a w - A⁻¹ * ∫ y in Q, v a y) ^ 2
        ≤ 32 * ∫ z in Q, (fderiv ℝ (v a) z (Pi.single 0 1) ^ 2 +
            fderiv ℝ (v a) z (Pi.single 1 1) ^ 2) :=
          sq2_poincare hδ hvd (hv_c a).continuousOn (fun k => (hdv_c a k).continuousOn) hg1_i
            (((hv_c a).continuousOn.integrableOn_compact hcd2_cpct).mono_set hQ_cpct)
            ((((hv_c a).pow 2).continuousOn.integrableOn_compact hcd2_cpct).mono_set hQ_cpct)
      _ ≤ 32 * ∫ z in Q, 24 * ∑ i : Fin 3, pderiv i (fun y => f y a) (r0 • stereo sgn z) ^ 2 :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on hg1_i ((hg2_i a).const_mul 24) hQm
            (fun z _ => hgrad_le a z)) (by norm_num)
      _ = 768 * ∫ z in Q, ∑ i : Fin 3, pderiv i (fun y => f y a) (r0 • stereo sgn z) ^ 2 := by
          rw [integral_const_mul]; ring
  have hvi : ∀ a, IntegrableOn (fun w => (v a w - A⁻¹ * ∫ y in Q, v a y) ^ 2) Q volume := fun a =>
    (((Continuous.pow ((hv_c a).sub continuous_const) 2).continuousOn).integrableOn_compact
      hcd2_cpct).mono_set hQ_cpct
  have hfs : (∫ w in Q, ∑ a : Fin 5, (v a w - A⁻¹ * ∫ y in Q, v a y) ^ 2) =
      ∑ a : Fin 5, ∫ w in Q, (v a w - A⁻¹ * ∫ y in Q, v a y) ^ 2 :=
    integral_finsetSum 𝓉           (fun a _ => hvi a)
  have hgs : (∫ z in Q, ∑ a : Fin 5, ∑ i : Fin 3, pderiv i (fun y => f y a) (r0 • stereo sgn z) ^ 2) =
      ∑ a : Fin 5, ∫ z in Q, ∑ i : Fin 3, pderiv i (fun y => f y a) (r0 • stereo sgn z) ^ 2 :=
    integral_finsetSum 𝓉           (fun a _ => hg2_i a)
  rw [hfs, hgs, 𝓍             , 𝓍             ]
  exact 𝓡                 fun a _ => hpa a

lemma stereo_slice_good_of_ae {r0 : ℝ} (hr0 : r0 ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    {q0 : Fin 5 → (Fin 3 → ℝ) → ℝ} (hq0_m : ∀ a, StronglyMeasurable (q0 a))
    {dq0 : Fin 5 → Fin 3 → (Fin 3 → ℝ) → ℝ} (hdq0_m : ∀ a i, StronglyMeasurable (dq0 a i))
    {qm : ℕ → (Fin 3 → ℝ) → Fin 5 → ℝ}
    (hqm_diff : ∀ m a x, DifferentiableAt ℝ (fun y => qm m y a) x)
    (hqm_cont : ∀ m a, Continuous (fun x => qm m x a))
    (hdpqm_cont : ∀ m a i, Continuous (pderiv i (fun x => qm m x a)))
    {badS : Set (Fin 3 → ℝ)} (hbadS_m : MeasurableSet badS)
    (hbad_sub : {x : Fin 3 → ℝ |
      (∑ a : Fin 5, q0 a x ^ 2 ≠ 1) ∨
      (∃ i : Fin 3, ∑ a : Fin 5, coneJ x a i * q0 a x ≠ 0)} ∩ {x | rad x < 4 / 5} ⊆ badS) :
    let Hgrad : (Fin 3 → ℝ) → ENNReal := fun x =>
      𝒞              (∑ a : Fin 5, ∑ i : Fin 3, dq0 a i x ^ 2)
    let Herr : (Fin 3 → ℝ) → ENNReal := fun x =>
      ∑' m : ℕ, 𝒞             
        ((∑ a : Fin 5, (qm m x a - q0 a x) ^ 2) +
         (∑ a : Fin 5, ∑ i : Fin 3, (pderiv i (fun y => qm m y a) x - dq0 a i x) ^ 2))
    let Gsl : ℝ → (Fin 2 → ℝ) → ℝ := fun sgn u =>
      ∑ a : Fin 5, ∑ i : Fin 3, dq0 a i (r0 • stereo sgn u) ^ 2
    ∀ sgn : ℝ, sgn ^ 2 = 1 →
      ((∫⁻ u in disk2 2, badS.indicator 1 (r0 • stereo sgn u) = 0) ∧
       (∫⁻ u in disk2 2, Hgrad (r0 • stereo sgn u) < ⊤) ∧
       (∫⁻ u in disk2 2, Herr (r0 • stereo sgn u) < ⊤)) →
      (∀ᵐ u ∂volume.restrict (disk2 2),
        (∑ a : Fin 5, q0 a (r0 • stereo sgn u) ^ 2 = 1) ∧
        (∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo sgn u) a i * q0 a (r0 • stereo sgn u) = 0) ∧
        (∀ a, |q0 a (r0 • stereo sgn u)| ≤ 1)) ∧
      IntegrableOn (Gsl sgn) (disk2 2) volume ∧
      (∀ (u : Fin 2 → ℝ) (δ : ℝ), u ∈ cdisk2 (5 / 4) → 0 < δ → δ < 1 / 4 →
        (4 * δ ^ 2)⁻¹ * ∫ w in sq2 u δ, ∑ a : Fin 5,
          (q0 a (r0 • stereo sgn w) - (4 * δ ^ 2)⁻¹ * ∫ y in sq2 u δ, q0 a (r0 • stereo sgn y)) ^ 2 ≤
        768 * ∫ z in sq2 u δ, Gsl sgn z) := by
  intro Hgrad Herr Gsl sgn hs ⟨hbad0, hgf, hef⟩
  have hr0_pos : 0 < r0 := by linarith [hr0.1]
  have hD2m : MeasurableSet (disk2 2) :=
    measurableSet_lt (((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2)) measurable_const
  have hsm : Measurable (fun u : Fin 2 → ℝ => r0 • stereo sgn u) :=
    (Continuous.smul (f := fun _ : Fin 2 → ℝ => r0) continuous_const (stereo_contDiff sgn).continuous).measurable
  have hae_nb : ∀ᵐ u ∂volume.restrict (disk2 2), r0 • stereo sgn u ∉ badS := by
    have h0 := (lintegral_eq_zero_iff ((measurable_one.indicator hbadS_m).comp hsm)).mp hbad0
    filter_upwards [h0] with u hu hmem
    simp [𝒶                    hmem] at hu
  have hae_unit : ∀ᵐ u ∂volume.restrict (disk2 2),
      (∑ a : Fin 5, q0 a (r0 • stereo sgn u) ^ 2 = 1) ∧
      (∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo sgn u) a i * q0 a (r0 • stereo sgn u) = 0) ∧
      (∀ a, |q0 a (r0 • stereo sgn u)| ≤ 1) := by
    filter_upwards [hae_nb] with u hu
    have hinB : r0 • stereo sgn u ∈ {x : Fin 3 → ℝ | rad x < 4 / 5} := by
      change rad (r0 • stereo sgn u) < 4 / 5
      have : rad (r0 • stereo sgn u) = r0 := by
        unfold rad radSq; simp only [Pi.smul_apply, smul_eq_mul]
        have : (r0 * stereo sgn u 0) ^ 2 + (r0 * stereo sgn u 1) ^ 2 + (r0 * stereo sgn u 2) ^ 2 =
            r0 ^ 2 * radSq (stereo sgn u) := by unfold radSq; ring
        rw [this, stereo_radSq hs, mul_one, 𝓥            hr0_pos.le]
      linarith [hr0.2]
    have hnb : ¬ ((∑ a : Fin 5, q0 a (r0 • stereo sgn u) ^ 2 ≠ 1) ∨
        ∃ i : Fin 3, ∑ a : Fin 5, coneJ (r0 • stereo sgn u) a i * q0 a (r0 • stereo sgn u) ≠ 0) :=
      fun hb => hu (hbad_sub ⟨hb, hinB⟩)
    rw [not_or, not_ne_iff, not_exists] at hnb
    replace hnb : (∑ a : Fin 5, q0 a (r0 • stereo sgn u) ^ 2 = 1) ∧
        ∀ i : Fin 3, ∑ a : Fin 5, coneJ (r0 • stereo sgn u) a i * q0 a (r0 • stereo sgn u) = 0 :=
      ⟨hnb.1, fun i => not_ne_iff.mp (hnb.2 i)⟩
    have hJ0 : coneJ (r0 • stereo sgn u) = coneJ (stereo sgn u) :=
      coneJ_smul hr0_pos (stereo_ne_zero hs u)
    refine ⟨hnb.1, fun i => by rw [← hJ0]; exact hnb.2 i, fun a => ?_⟩
    have hsq : q0 a (r0 • stereo sgn u) ^ 2 ≤ 1 := by
      rw [← hnb.1]; exact 𝓎                    (f := fun b : Fin 5 => q0 b (r0 • stereo sgn u) ^ 2) (fun b _ => sq_nonneg _) (𝓒               a)
    exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)
  have hG_int : IntegrableOn (Gsl sgn) (disk2 2) volume := by
    refine ⟨(𝓀                     _ fun a _ => 𝓀                     _ fun i _ =>
      (((hdq0_m a i).measurable.comp hsm).pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    refine lt_of_le_of_lt (lintegral_mono fun u => ?_) hgf
    have hnn : 0 ≤ Gsl sgn u := 𝒰                 fun _ _ => 𝒰                 fun _ _ => sq_nonneg _
    rw [← ofReal_norm, 𝒩                   hnn]
  -- Convergence of `qm m (r0 • stereo sgn ·)` in L² on `disk2 2`
  have herr_lim : Tendsto (fun m : ℕ => ∫⁻ u in disk2 2, 𝒞             
      ((∑ a : Fin 5, (qm m (r0 • stereo sgn u) a - q0 a (r0 • stereo sgn u)) ^ 2) +
       (∑ a : Fin 5, ∑ i : Fin 3,
         (pderiv i (fun y => qm m y a) (r0 • stereo sgn u) - dq0 a i (r0 • stereo sgn u)) ^ 2)))
      atTop (𝓝 0) := by
    have hfm : ∀ m, Measurable (fun u : Fin 2 → ℝ => 𝒞             
        ((∑ a : Fin 5, (qm m (r0 • stereo sgn u) a - q0 a (r0 • stereo sgn u)) ^ 2) +
         (∑ a : Fin 5, ∑ i : Fin 3,
           (pderiv i (fun y => qm m y a) (r0 • stereo sgn u) - dq0 a i (r0 • stereo sgn u)) ^ 2))) :=
      fun m => (𝓋.comp                        
        ((𝓀                     _ fun a _ => (((hqm_cont m a).measurable.sub (hq0_m a).measurable).pow_const 2)).add
         (𝓀                     _ fun a _ => 𝓀                     _ fun i _ =>
           (((hdpqm_cont m a i).measurable.sub (hdq0_m a i).measurable).pow_const 2)))).comp hsm
    rw [lintegral_tsum fun m => (hfm m).aemeasurable] at hef
    exact 𝕙                                         hef.ne
  refine ⟨hae_unit, hG_int, fun u δ hu hδ hδ4 => ?_⟩
  let Q := sq2 u δ
  let A := 4 * δ ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hQ_sub : Q ⊆ disk2 2 := by
    intro w hw
    change w 0 ^ 2 + w 1 ^ 2 < 2 ^ 2
    have hu' : u 0 ^ 2 + u 1 ^ 2 ≤ (5 / 4) ^ 2 := hu
    have hw0 := abs_lt.mp hw.1; have hw1 := abs_lt.mp hw.2
    have h1 : (w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2 < 2 * (1 / 4) ^ 2 := by
      have a0 : (w 0 - u 0) ^ 2 < δ ^ 2 := by nlinarith
      have a1 : (w 1 - u 1) ^ 2 < δ ^ 2 := by nlinarith
      nlinarith
    have h2 : w 0 ^ 2 + w 1 ^ 2 ≤ (5 / 3) * (u 0 ^ 2 + u 1 ^ 2) + 4 * ((w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2) := by
      nlinarith [sq_nonneg (u 0 - (3 / 2 : ℝ) * (w 0 - u 0)),
                 sq_nonneg (u 1 - (3 / 2 : ℝ) * (w 1 - u 1))]
    linarith
  have hQ_open : IsOpen Q :=
    (isOpen_lt (continuous_abs.comp ((continuous_apply 0).sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp ((continuous_apply 1).sub continuous_const)) continuous_const)
  have hQm : MeasurableSet Q := hQ_open.measurableSet
  have hQvol : volume Q = 𝒞              A := by
    have heq : Q = 𝓳.pi        ![Ioo (u 0 - δ) (u 0 + δ), Ioo (u 1 - δ) (u 1 + δ)] := by
      ext w; simp only [Q, sq2, 𝔹         , mem_univ, forall_const, Fin.forall_fin_two,
        Fin.isValue, 𝒲                   , 𝒳                  , mem_Ioo, abs_lt]
      constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [heq, volume_pi_pi, Fin.prod_univ_two]; dsimp [A]; simp only [𝓱              ]
    rw [← 𝒱                  (by linarith)]; congr 1; ring
  have hQfin : volume Q < ⊤ := by rw [hQvol]; exact 𝒹                    
  have hQreal : volume.real Q = A := by simp [Measure.real, hQvol, 𝓇                     hA.le]
  -- Apply `sq2_poincare` to smooth `vm m a w := qm m (r0 • stereo sgn w) a`, then let `m → ∞`.
  let vm : ℕ → Fin 5 → (Fin 2 → ℝ) → ℝ := fun m a w => qm m (r0 • stereo sgn w) a
  let v0 : Fin 5 → (Fin 2 → ℝ) → ℝ := fun a w => q0 a (r0 • stereo sgn w)
  let Gm : ℕ → (Fin 2 → ℝ) → ℝ := fun m z =>
    ∑ a : Fin 5, ∑ i : Fin 3, pderiv i (fun y => qm m y a) (r0 • stereo sgn z) ^ 2
  have hQ_cpct : Q ⊆ cdisk2 2 := fun w hw => show w 0 ^ 2 + w 1 ^ 2 ≤ 2 ^ 2 from le_of_lt (hQ_sub hw)
  have hcd2_cpct : IsCompact (cdisk2 2) := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const) ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨2, fun w hw => ?_⟩
    have hw' : w 0 ^ 2 + w 1 ^ 2 ≤ 2 ^ 2 := hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    have hw0 : 0 ≤ w 0 ^ 2 := sq_nonneg (w 0)
    have hw1 : 0 ≤ w 1 ^ 2 := sq_nonneg (w 1)
    intro k; fin_cases k <;> (dsimp; rw [abs_le]; constructor <;> nlinarith)
  have hpoin_m : ∀ m : ℕ, A⁻¹ * ∫ w in Q, ∑ a : Fin 5,
      (vm m a w - A⁻¹ * ∫ y in Q, vm m a y) ^ 2 ≤ 768 * ∫ z in Q, Gm m z := fun m =>
    moll_sq2_poincare hr0 hs (hqm_diff m) (hqm_cont m) (hdpqm_cont m) hδ hQ_cpct hcd2_cpct
  -- Pass `m → ∞` using `herr_lim` and `(x)^2 ≤ (1 + η) y^2 + (1 + 1/η) (x - y)^2`.
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hvm_err : ∀ a, Tendsto (fun m => ∫ w in Q, (vm m a w - v0 a w) ^ 2) atTop (𝓝 0) := by
    intro a
    have hlin : Tendsto (fun m => ∫⁻ w in Q, 𝒞              ((vm m a w - v0 a w) ^ 2)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr_lim (fun _ => bot_le)
        fun m => (lintegral_mono_set hQ_sub).trans (lintegral_mono fun w => 𝒴                       
          ((𝓎                    (f := fun b => (vm m b w - v0 b w) ^ 2) (fun _ _ => sq_nonneg _)
            (𝓒               a)).trans (le_add_of_nonneg_right
              (𝒰                 fun _ _ => 𝒰                 fun _ _ => sq_nonneg _))))
    have hv0_int : IntegrableOn (fun w => v0 a w ^ 2) Q :=
      Integrable.mono' (integrableOn_const hQfin.ne (C := (1 : ℝ)))
        (((hq0_m a).measurable.comp hsm).pow_const 2).aestronglyMeasurable
        (by filter_upwards [ae_mono (Measure.restrict_mono hQ_sub le_rfl) hae_unit] with w hw
            rw [𝒩                   (sq_nonneg _), ← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (hw.2.2 a))
    have hdiff_int : ∀ m, IntegrableOn (fun w => (vm m a w - v0 a w) ^ 2) Q := fun m => by
      have hvm2 : IntegrableOn (fun w => vm m a w ^ 2) Q :=
        ((((hqm_cont m a).comp (Continuous.smul (f := fun _ : Fin 2 → ℝ => r0) continuous_const (stereo_contDiff sgn).continuous)).pow 2).continuousOn.integrableOn_compact
          hcd2_cpct).mono_set hQ_cpct
      exact Integrable.mono' ((hvm2.const_mul 2).add (hv0_int.const_mul 2))
        ((((hqm_cont m a).measurable.sub (hq0_m a).measurable).comp hsm).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun w => by
          rw [𝒩                   (sq_nonneg _)]; dsimp; nlinarith [sq_nonneg (vm m a w + v0 a w)])
    have := (𝔣                      𝔧                  ).comp hlin
    simp only [𝔨                  , 𝓓                ] at this
    refine this.congr' (Eventually.of_forall fun m => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hdiff_int m) (Eventually.of_forall fun _ => sq_nonneg _),
        𝓇                     (integral_nonneg fun _ => sq_nonneg _)]
  have hdvm_err : ∀ a i, Tendsto (fun m => ∫ z in Q,
      (pderiv i (fun y => qm m y a) (r0 • stereo sgn z) - dq0 a i (r0 • stereo sgn z)) ^ 2)
      atTop (𝓝 0) := by
    intro a i
    have hlin : Tendsto (fun m => ∫⁻ z in Q, 𝒞             
        ((pderiv i (fun y => qm m y a) (r0 • stereo sgn z) - dq0 a i (r0 • stereo sgn z)) ^ 2))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr_lim (fun _ => bot_le)
        fun m => (lintegral_mono_set hQ_sub).trans (lintegral_mono fun z => 𝒴                       
          (((𝓎                    (f := fun j : Fin 3 => (pderiv j (fun y => qm m y a) (r0 • stereo sgn z) - dq0 a j (r0 • stereo sgn z)) ^ 2) (fun _ _ => sq_nonneg _) (𝓒               i)).trans
            (𝓎                    (f := fun b => ∑ j : Fin 3,
              (pderiv j (fun y => qm m y b) (r0 • stereo sgn z) - dq0 b j (r0 • stereo sgn z)) ^ 2)
              (fun _ _ => 𝒰                 fun _ _ => sq_nonneg _) (𝓒               a))).trans
            (le_add_of_nonneg_left (𝒰                 fun _ _ => sq_nonneg _))))
    have hd0_int : IntegrableOn (fun z => dq0 a i (r0 • stereo sgn z) ^ 2) Q :=
      Integrable.mono' (hG_int.mono_set hQ_sub)
        (((hdq0_m a i).measurable.comp hsm).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [𝒩                   (sq_nonneg _)]
          exact (𝓎                    (f := fun j : Fin 3 => dq0 a j (r0 • stereo sgn z) ^ 2) (fun _ _ => sq_nonneg _) (𝓒               i)).trans
            (𝓎                    (f := fun b => ∑ j : Fin 3, dq0 b j (r0 • stereo sgn z) ^ 2)
              (fun _ _ => 𝒰                 fun _ _ => sq_nonneg _) (𝓒               a)))
    have hdiff_int : ∀ m, IntegrableOn (fun z =>
        (pderiv i (fun y => qm m y a) (r0 • stereo sgn z) - dq0 a i (r0 • stereo sgn z)) ^ 2) Q := fun m => by
      have hm2 : IntegrableOn (fun z => pderiv i (fun y => qm m y a) (r0 • stereo sgn z) ^ 2) Q :=
        ((((hdpqm_cont m a i).comp (Continuous.smul (f := fun _ : Fin 2 → ℝ => r0) continuous_const (stereo_contDiff sgn).continuous)).pow 2).continuousOn.integrableOn_compact
          hcd2_cpct).mono_set hQ_cpct
      exact Integrable.mono' ((hm2.const_mul 2).add (hd0_int.const_mul 2))
        ((((hdpqm_cont m a i).measurable.sub (hdq0_m a i).measurable).comp hsm).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [𝒩                   (sq_nonneg _)]; dsimp
          exact sub_sq_le_two _ _)
    have := (𝔣                      𝔧                  ).comp hlin
    simp only [𝔨                  , 𝓓                ] at this
    refine this.congr' (Eventually.of_forall fun m => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hdiff_int m) (Eventually.of_forall fun _ => sq_nonneg _),
        𝓇                     (integral_nonneg fun _ => sq_nonneg _)]
  -- Note `L²` convergence `‖f_m - f‖₂ → 0` gives `∫ f_m² → ∫ f²` via `|f_m² - f²| ≤ τ f² + (1 + 1/τ)(f_m - f)²`.
  have hrhs_t : Tendsto (fun m => 768 * ∫ z in Q, Gm m z) atTop (𝓝 (768 * ∫ z in Q, Gsl sgn z)) := by
    have hterm : ∀ a i, Tendsto (fun m => ∫ z in Q,
        pderiv i (fun y => qm m y a) (r0 • stereo sgn z) ^ 2) atTop
        (𝓝 (∫ z in Q, dq0 a i (r0 • stereo sgn z) ^ 2)) := fun a i => by
      have hd0 : IntegrableOn (fun z => dq0 a i (r0 • stereo sgn z) ^ 2) Q :=
        Integrable.mono' (hG_int.mono_set hQ_sub)
          (((hdq0_m a i).measurable.comp hsm).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [𝒩                   (sq_nonneg _)]
            exact (𝓎                    (f := fun j : Fin 3 => dq0 a j (r0 • stereo sgn z) ^ 2) (fun _ _ => sq_nonneg _) (𝓒               i)).trans
              (𝓎                    (f := fun b => ∑ j : Fin 3, dq0 b j (r0 • stereo sgn z) ^ 2)
                (fun _ _ => 𝒰                 fun _ _ => sq_nonneg _) (𝓒               a)))
      have hfm2 : ∀ m, IntegrableOn (fun z => pderiv i (fun y => qm m y a) (r0 • stereo sgn z) ^ 2) Q :=
        fun m => ((((hdpqm_cont m a i).comp (Continuous.smul (f := fun _ : Fin 2 → ℝ => r0) continuous_const (stereo_contDiff sgn).continuous)).pow 2).continuousOn.integrableOn_compact
          hcd2_cpct).mono_set hQ_cpct
      exact l2_sq_tendsto hfm2 hd0 (fun m => Integrable.mono' (((hfm2 m).const_mul 2).add (hd0.const_mul 2))
        ((((hdpqm_cont m a i).measurable.sub (hdq0_m a i).measurable).comp hsm).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [𝒩                   (sq_nonneg _)]; dsimp; exact sub_sq_le_two _ _))
        (hdvm_err a i)
    have hsum : Tendsto (fun m => ∑ a : Fin 5, ∑ i : Fin 3, ∫ z in Q,
        pderiv i (fun y => qm m y a) (r0 • stereo sgn z) ^ 2) atTop
        (𝓝 (∑ a : Fin 5, ∑ i : Fin 3, ∫ z in Q, dq0 a i (r0 • stereo sgn z) ^ 2)) :=
      tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun i _ => hterm a i
    have hst_c : Continuous (fun z : Fin 2 → ℝ => r0 • stereo sgn z) :=
      (stereo_contDiff sgn).continuous.const_smul r0
    have heq_m : ∀ m : ℕ,
        768 * (∑ a : Fin 5, ∑ i : Fin 3, ∫ z in Q, pderiv i (fun y => qm m y a) (r0 • stereo sgn z) ^ 2) =
        768 * ∫ z in Q, Gm m z := fun m => by
      congr 1
      have hmi : ∀ a i, IntegrableOn (fun z => pderiv i (fun y => qm m y a) (r0 • stereo sgn z) ^ 2) Q volume :=
        fun a i => (((((hdpqm_cont m a i).comp hst_c).pow 2).continuousOn).integrableOn_compact hcd2_cpct).mono_set hQ_cpct
      have h1 : ∀ a : Fin 5, (∑ i : Fin 3, ∫ z in Q, pderiv i (fun y => qm m y a) (r0 • stereo sgn z) ^ 2) =
          ∫ z in Q, ∑ i : Fin 3, pderiv i (fun y => qm m y a) (r0 • stereo sgn z) ^ 2 :=
        fun a => (integral_finsetSum 𝓉           (fun i _ => hmi a i)).symm
      simp_rw [h1]
      exact (integral_finsetSum 𝓉           (fun a _ => integrable_finsetSum 𝓉           (fun i _ => hmi a i))).symm
    have heq_0 : 768 * (∑ a : Fin 5, ∑ i : Fin 3, ∫ z in Q, dq0 a i (r0 • stereo sgn z) ^ 2) =
        768 * ∫ z in Q, Gsl sgn z := by
      congr 1
      have hd0 : ∀ a i, IntegrableOn (fun z => dq0 a i (r0 • stereo sgn z) ^ 2) Q volume := fun a i =>
        Integrable.mono' (hG_int.mono_set hQ_sub) (((hdq0_m a i).measurable.comp hsm).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [𝒩                   (sq_nonneg _)]
            exact (𝓎                    (f := fun j : Fin 3 => dq0 a j (r0 • stereo sgn z) ^ 2) (fun _ _ => sq_nonneg _) (𝓒               i)).trans
              (𝓎                    (f := fun b => ∑ j : Fin 3, dq0 b j (r0 • stereo sgn z) ^ 2)
                (fun _ _ => 𝒰                 fun _ _ => sq_nonneg _) (𝓒               a)))
      have h1 : ∀ a : Fin 5, (∑ i : Fin 3, ∫ z in Q, dq0 a i (r0 • stereo sgn z) ^ 2) =
          ∫ z in Q, ∑ i : Fin 3, dq0 a i (r0 • stereo sgn z) ^ 2 :=
        fun a => (integral_finsetSum 𝓉           (fun i _ => hd0 a i)).symm
      simp_rw [h1]
      exact (integral_finsetSum 𝓉           (fun a _ => integrable_finsetSum 𝓉           (fun i _ => hd0 a i))).symm
    rw [← heq_0]
    exact (hsum.const_mul 768).congr heq_m
  have hlhs_t : Tendsto (fun m => A⁻¹ * ∫ w in Q, ∑ a : Fin 5,
      (vm m a w - A⁻¹ * ∫ y in Q, vm m a y) ^ 2) atTop
      (𝓝 (A⁻¹ * ∫ w in Q, ∑ a : Fin 5, (v0 a w - A⁻¹ * ∫ y in Q, v0 a y) ^ 2)) := by
    have hv0_b : ∀ a, ∀ᵐ w ∂volume.restrict Q, |v0 a w| ≤ 1 := fun a => by
      filter_upwards [ae_mono (Measure.restrict_mono hQ_sub le_rfl) hae_unit] with w hw using hw.2.2 a
    have hv0_2 : ∀ a, IntegrableOn (fun w => v0 a w ^ 2) Q := fun a =>
      Integrable.mono' (integrableOn_const hQfin.ne (C := (1 : ℝ)))
        (((hq0_m a).measurable.comp hsm).pow_const 2).aestronglyMeasurable
        (by filter_upwards [hv0_b a] with w hw; rw [𝒩                   (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hw)
    have hterm : ∀ a : Fin 5, Tendsto (fun m => ∫ w in Q, (vm m a w - A⁻¹ * ∫ y in Q, vm m a y) ^ 2)
        atTop (𝓝 (∫ w in Q, (v0 a w - A⁻¹ * ∫ y in Q, v0 a y) ^ 2)) := fun a => by
      let fm : ℕ → (Fin 2 → ℝ) → ℝ := fun m w => vm m a w - A⁻¹ * ∫ y in Q, vm m a y
      let f : (Fin 2 → ℝ) → ℝ := fun w => v0 a w - A⁻¹ * ∫ y in Q, v0 a y
      have hfm2 : ∀ m, IntegrableOn (fun w => fm m w ^ 2) Q := fun m =>
        (((((hqm_cont m a).comp (Continuous.smul (f := fun _ : Fin 2 → ℝ => r0) continuous_const (stereo_contDiff sgn).continuous)).sub continuous_const).pow 2).continuousOn.integrableOn_compact hcd2_cpct).mono_set hQ_cpct
      have hf2 : IntegrableOn (fun w => f w ^ 2) Q :=
        Integrable.mono' (((hv0_2 a).const_mul 2).add (integrableOn_const hQfin.ne (C := 2 * (A⁻¹ * ∫ y in Q, v0 a y) ^ 2)))
          ((((hq0_m a).measurable.comp hsm).sub measurable_const).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun w => by rw [𝒩                   (sq_nonneg _)]; dsimp [f]; exact sub_sq_le_two _ _)
      have hdf : ∀ m, IntegrableOn (fun w => (fm m w - f w) ^ 2) Q := fun m =>
        Integrable.mono' (((hfm2 m).const_mul 2).add (hf2.const_mul 2))
          ((((((hqm_cont m a).comp (Continuous.smul (f := fun _ : Fin 2 → ℝ => r0) continuous_const (stereo_contDiff sgn).continuous)).measurable.sub measurable_const).sub
            (((hq0_m a).measurable.comp hsm).sub measurable_const)).pow_const 2)).aestronglyMeasurable
          (Eventually.of_forall fun w => by rw [𝒩                   (sq_nonneg _)]; dsimp; nlinarith [sq_nonneg (fm m w + f w)])
      refine l2_sq_tendsto hfm2 hf2 hdf ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (hvm_err a).const_mul 4) (fun _ => integral_nonneg fun _ => sq_nonneg _) fun m => ?_
      have hvm_i : IntegrableOn (vm m a) Q :=
        (((hqm_cont m a).comp (Continuous.smul (f := fun _ : Fin 2 → ℝ => r0) continuous_const (stereo_contDiff sgn).continuous)).continuousOn.integrableOn_compact hcd2_cpct).mono_set hQ_cpct
      have hv0_i : IntegrableOn (v0 a) Q :=
        Integrable.mono' (integrableOn_const hQfin.ne (C := (1 : ℝ)))
          ((hq0_m a).measurable.comp hsm).aestronglyMeasurable
          (by filter_upwards [hv0_b a] with w hw; rwa [𝒪               ])
      have hdm2 : IntegrableOn (fun w => (vm m a w - v0 a w) ^ 2) Q :=
        Integrable.mono' ((((((hqm_cont m a).comp (Continuous.smul (f := fun _ : Fin 2 → ℝ => r0) continuous_const (stereo_contDiff sgn).continuous)).pow 2).continuousOn.integrableOn_compact hcd2_cpct).mono_set hQ_cpct |>.const_mul 2).add ((hv0_2 a).const_mul 2))
          ((((hqm_cont m a).measurable.sub (hq0_m a).measurable).comp hsm).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun w => by rw [𝒩                   (sq_nonneg _)]; dsimp; nlinarith [sq_nonneg (vm m a w + v0 a w)])
      have havg_sq : (A⁻¹ * (∫ y in Q, vm m a y) - A⁻¹ * (∫ y in Q, v0 a y)) ^ 2 ≤
          A⁻¹ * ∫ y in Q, (vm m a y - v0 a y) ^ 2 := by
        rw [← mul_sub, ← integral_sub hvm_i hv0_i]
        let c := A⁻¹ * ∫ y in Q, (vm m a y - v0 a y)
        have hnn : 0 ≤ ∫ y in Q, ((vm m a y - v0 a y) - c) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun y => ((vm m a y - v0 a y) - c) ^ 2) =
            fun y => (vm m a y - v0 a y) ^ 2 - 2 * c * (vm m a y - v0 a y) + c ^ 2 := by ext y; ring
        have ha := integral_add (hdm2.sub ((hvm_i.sub hv0_i).const_mul (2 * c))) (integrableOn_const (C := c ^ 2) hQfin.ne)
        have hb := integral_sub hdm2 ((hvm_i.sub hv0_i).const_mul (2 * c))
        dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb
        rw [hexp, ha, hb, integral_const_mul, setIntegral_const, hQreal, smul_eq_mul] at hnn
        have hAc : ∫ y in Q, (vm m a y - v0 a y) = A * c := by dsimp [c]; rw [mul_inv_cancel_left₀ hA.ne']
        rw [hAc] at hnn
        have : A * c ^ 2 ≤ ∫ y in Q, (vm m a y - v0 a y) ^ 2 := by nlinarith
        calc c ^ 2 = A⁻¹ * (A * c ^ 2) := by field_simp [hA.ne']
          _ ≤ A⁻¹ * ∫ y in Q, (vm m a y - v0 a y) ^ 2 := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hA.le)
      calc ∫ w in Q, (fm m w - f w) ^ 2
          ≤ ∫ w in Q, (2 * (vm m a w - v0 a w) ^ 2 +
              2 * (A⁻¹ * (∫ y in Q, vm m a y) - A⁻¹ * (∫ y in Q, v0 a y)) ^ 2) :=
            integral_mono (hdf m) ((hdm2.const_mul 2).add (integrableOn_const hQfin.ne)) fun w => by
              simpa only [fm, f, show (vm m a w - A⁻¹ * ∫ y in Q, vm m a y) - (v0 a w - A⁻¹ * ∫ y in Q, v0 a y) =
                (vm m a w - v0 a w) - (A⁻¹ * (∫ y in Q, vm m a y) - A⁻¹ * (∫ y in Q, v0 a y)) by ring]
                using sub_sq_le_two (vm m a w - v0 a w) (A⁻¹ * (∫ y in Q, vm m a y) - A⁻¹ * (∫ y in Q, v0 a y))
        _ = 2 * (∫ w in Q, (vm m a w - v0 a w) ^ 2) +
            2 * A * (A⁻¹ * (∫ y in Q, vm m a y) - A⁻¹ * (∫ y in Q, v0 a y)) ^ 2 := by
            have ha := integral_add (hdm2.const_mul 2) (integrableOn_const (C := 2 * (A⁻¹ * (∫ y in Q, vm m a y) - A⁻¹ * (∫ y in Q, v0 a y)) ^ 2) hQfin.ne)
            rw [ha, integral_const_mul, setIntegral_const, hQreal, smul_eq_mul]; ring
        _ ≤ 4 * ∫ w in Q, (vm m a w - v0 a w) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_left havg_sq (mul_nonneg two_pos.le hA.le)
            have h2A : 2 * A * (A⁻¹ * ∫ y in Q, (vm m a y - v0 a y) ^ 2) =
                2 * ∫ y in Q, (vm m a y - v0 a y) ^ 2 := by
              rw [← mul_assoc, mul_assoc 2 A A⁻¹, mul_inv_cancel₀ hA.ne', mul_one]
            linarith
    have hsum : Tendsto (fun m => A⁻¹ * ∑ a : Fin 5, ∫ w in Q, (vm m a w - A⁻¹ * ∫ y in Q, vm m a y) ^ 2)
        atTop (𝓝 (A⁻¹ * ∑ a : Fin 5, ∫ w in Q, (v0 a w - A⁻¹ * ∫ y in Q, v0 a y) ^ 2)) :=
      (tendsto_finsetSum 𝓉           fun a _ => hterm a).const_mul A⁻¹
    have heq_m : ∀ m : ℕ,
        A⁻¹ * (∑ a : Fin 5, ∫ w in Q, (vm m a w - A⁻¹ * ∫ y in Q, vm m a y) ^ 2) =
        A⁻¹ * ∫ w in Q, ∑ a : Fin 5, (vm m a w - A⁻¹ * ∫ y in Q, vm m a y) ^ 2 := fun m => by
      congr 1
      have hmi : ∀ a : Fin 5, IntegrableOn (fun w => (vm m a w - A⁻¹ * ∫ y in Q, vm m a y) ^ 2) Q volume :=
        fun a => (((Continuous.pow (((hqm_cont m a).comp ((stereo_contDiff sgn).continuous.const_smul r0)).sub continuous_const) 2).continuousOn).integrableOn_compact hcd2_cpct).mono_set hQ_cpct
      exact (integral_finsetSum 𝓉           (fun a _ => hmi a)).symm
    have heq_0 : A⁻¹ * (∑ a : Fin 5, ∫ w in Q, (v0 a w - A⁻¹ * ∫ y in Q, v0 a y) ^ 2) =
        A⁻¹ * ∫ w in Q, ∑ a : Fin 5, (v0 a w - A⁻¹ * ∫ y in Q, v0 a y) ^ 2 := by
      congr 1
      have h0i : ∀ a : Fin 5, IntegrableOn (fun w => (v0 a w - A⁻¹ * ∫ y in Q, v0 a y) ^ 2) Q volume :=
        fun a => Integrable.mono' (((hv0_2 a).const_mul 2).add (integrableOn_const (C := 2 * (A⁻¹ * ∫ y in Q, v0 a y) ^ 2) hQfin.ne))
          ((((hq0_m a).measurable.comp hsm).sub measurable_const).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun w => by rw [𝒩                   (sq_nonneg _)]; dsimp only [Pi.add_apply]; exact sub_sq_le_two _ _)
      exact (integral_finsetSum 𝓉           (fun a _ => h0i a)).symm
    rw [← heq_0]
    exact hsum.congr heq_m
  have hle := le_of_tendsto_of_tendsto hlhs_t hrhs_t (Eventually.of_forall hpoin_m)
  linarith

lemma exists_good_stereo_slice
    {Q : (Fin 3 → ℝ) → Matrix (Fin 5) (Fin 5) ℝ}
    (hQ : IsW12NormalSection (show (3 : ℕ) ≤ 5 by omega) Q)
    (hiso : ∀ᵐ x ∂(diskMeasure 3),
      IsPositiveIsometricSum (show (3 : ℕ) ≤ 5 by omega)
        (1 : Matrix (Fin 5) (Fin 5) ℝ) (coneJ x) (Q x)) :
    ∃ (r0 : ℝ) (q0 : Fin 5 → (Fin 3 → ℝ) → ℝ) (GP GM : (Fin 2 → ℝ) → ℝ),
      0 < r0 ∧ (∀ a, Measurable (q0 a)) ∧
      StereoSliceGood r0 1 q0 GP ∧ StereoSliceGood r0 (-1) q0 GM := by
  obtain ⟨q, dq, hq_lp, hdq_lp, hwk, hq_ae⟩ := extract_unit_normal_w12 hQ hiso
  -- Fast subsequence of 3D mollifications `ε m ∈ (0, 1/16)`
  have hex_eps : ∀ m : ℕ, ∃ (ε : ℝ) (hε : 0 < ε), ε < 1 / 16 ∧
      (∀ a, Integrable (fun x => (moll3 ε hε (fun y => q y a) x - q x a) ^ 2) volume ∧
        ∫ x, (moll3 ε hε (fun y => q y a) x - q x a) ^ 2 < (1 / 4 : ℝ) ^ m) ∧
      (∀ a i, Integrable (fun x => (moll3 ε hε (dq a i) x - dq a i x) ^ 2) volume ∧
        ∫ x, (moll3 ε hε (dq a i) x - dq a i x) ^ 2 < (1 / 4 : ℝ) ^ m) := by
    intro m
    have hm : (0 : ℝ) < (1 / 4 : ℝ) ^ m := by positivity
    have h1 := fun a => moll3_sub_sq_tendsto (hq_lp a) _ hm
    have h2 := fun a i => moll3_sub_sq_tendsto (hdq_lp a i) _ hm
    choose e1 he1_pos he1 using h1
    choose e2 he2_pos he2 using h2
    obtain ⟨ε0, hε0_pos, hε0_le1, hε0_le2, hε0_16⟩ :
        ∃ ε0 > (0 : ℝ), (∀ a, ε0 ≤ e1 a) ∧ (∀ a i, ε0 ≤ e2 a i) ∧ ε0 ≤ 1 / 16 := by
      let S : Finset ℝ := insert (1 / 16 : ℝ)
        ((𝓉.image           e1) ∪ (𝓉.biUnion           fun a => 𝓉.image           (e2 a)))
      have hne : S.Nonempty := 𝕽                      _ _
      refine ⟨S.min' hne, ?_, fun a => S.min'_le _ (by simp [S]),
        fun a i => S.min'_le _ (by simp [S]), S.min'_le _ (by simp [S])⟩
      change 0 < S.min' hne; rw [𝕻                 ]; intro r hr
      simp only [S, 𝕸                , 𝕷               , 𝕹               , 𝕺                 ,
        𝓒              , true_and] at hr
      rcases hr with rfl | ⟨a, rfl⟩ | ⟨a, i, rfl⟩
      · norm_num
      · exact he1_pos a
      · exact he2_pos a i
    refine ⟨ε0 / 2, half_pos hε0_pos, by linarith,
      fun a => he1 a _ (half_pos hε0_pos) (lt_of_lt_of_le (half_lt_self hε0_pos) (hε0_le1 a)),
      fun a i => he2 a i _ (half_pos hε0_pos) (lt_of_lt_of_le (half_lt_self hε0_pos) (hε0_le2 a i))⟩
  choose εs hεs_pos hεs_lt hεs_q hεs_dq using hex_eps
  let B45 : Set (Fin 3 → ℝ) := {x | rad x < 4 / 5}
  have hB45_m : MeasurableSet B45 :=
    measurableSet_lt (𝒸.measurable.comp                    contDiff_radSq.continuous.measurable)
      measurable_const
  have hB45_sub : B45 ⊆ interior (closedDisk 3) := fun x (hx : rad x < 4 / 5) => by
    rw [interior_closedDisk3]; change radSq x < 1
    have h0 : 0 ≤ rad x := 𝓗                (radSq x)
    rw [← rad_sq]; nlinarith
  -- Pick measurable representatives for Tonelli slicing
  choose q0 hq0_m hq0_ae using fun a => (hq_lp a).1
  choose dq0 hdq0_m hdq0_ae using fun a i => (hdq_lp a i).1
  let qm : ℕ → (Fin 3 → ℝ) → Fin 5 → ℝ := fun m x a => moll3 (εs m) (hεs_pos m) (fun y => q y a) x
  have hqm_reg := fun m a => moll3_c1_and_weak_deriv (hεs_pos m) (hεs_lt m) (hq_lp a) (hwk a)
  have hqm_cont : ∀ m a, Continuous (fun x => qm m x a) := fun m a =>
    (show Differentiable ℝ (fun x => qm m x a) from fun x => ((hqm_reg m a).1 x).1).continuous
  have hdpqm_cont : ∀ m a i, Continuous (pderiv i (fun x => qm m x a)) := fun m a i =>
    ((hqm_reg m a).1 0).2.clm_apply continuous_const
  -- Measurable bad set on `B45`
  have hJ_m : ∀ a i, Measurable (fun x => coneJ x a i) := fun a i => by
    have hcont : ContinuousOn (fun x => coneJ x a i) {x | x ≠ 0} := fun x hx =>
      ((continuous_apply i).continuousAt.comp
        ((continuous_apply a).continuousAt.comp
          ((continuousOn_coneJ x hx).continuousAt (isOpen_ne.mem_nhds hx)))).continuousWithinAt
    refine measurable_of_isOpen fun U hU => ?_
    have hVm : MeasurableSet ({x : Fin 3 → ℝ | x ≠ 0} ∩ (fun x => coneJ x a i) ⁻¹' U) := by
      obtain ⟨V, hVo, hVU⟩ := continuousOn_iff'.mp hcont U hU
      rw [𝕊             , hVU]; exact hVo.measurableSet.inter isOpen_ne.measurableSet
    by_cases h0 : coneJ 0 a i ∈ U
    · have : (fun x => coneJ x a i) ⁻¹' U = ({x | x ≠ 0} ∩ (fun x => coneJ x a i) ⁻¹' U) ∪ {0} := by
        ext x; by_cases hx : x = 0 <;> simp [hx, h0]
      rw [this]; exact hVm.union (measurableSet_singleton 0)
    · have : (fun x => coneJ x a i) ⁻¹' U = {x | x ≠ 0} ∩ (fun x => coneJ x a i) ⁻¹' U := by
        ext x; by_cases hx : x = 0 <;> simp [hx, h0]
      rw [this]; exact hVm
  let bad : Set (Fin 3 → ℝ) :=
    {x | (∑ a : Fin 5, q0 a x ^ 2 ≠ 1) ∨
         (∃ i : Fin 3, ∑ a : Fin 5, coneJ x a i * q0 a x ≠ 0) ∨
         (∃ a, q x a ≠ q0 a x) ∨ (∃ a i, dq a i x ≠ dq0 a i x)}
  obtain ⟨badS, hbadS_m, hbad_sub, hbadS_null⟩ :
      ∃ S : Set (Fin 3 → ℝ), MeasurableSet S ∧ bad ∩ B45 ⊆ S ∧ volume S = 0 := by
    have hnull : volume (bad ∩ B45) = 0 := by
      have hae_disk : ∀ᵐ x ∂volume.restrict B45,
          (∑ a : Fin 5, q x a ^ 2 = 1) ∧ (∀ i, ∑ a : Fin 5, coneJ x a i * q x a = 0) :=
        ae_mono (Measure.restrict_mono hB45_sub le_rfl) hq_ae
      have hae_q0 : ∀ᵐ x ∂volume, ∀ a, q x a = q0 a x := ae_all_iff.mpr hq0_ae
      have hae_dq0 : ∀ᵐ x ∂volume, ∀ a i, dq a i x = dq0 a i x :=
        ae_all_iff.mpr fun a => ae_all_iff.mpr (hdq0_ae a)
      rw [← Measure.restrict_apply' hB45_m]
      refine measure_mono_null (fun x (hx : x ∈ bad) => show ¬(x ∉ bad) from not_not.mpr hx) (ae_iff.mp ?_)
      filter_upwards [hae_disk, ae_restrict_of_ae hae_q0, ae_restrict_of_ae hae_dq0]
        with x ⟨h1, h2⟩ h3 h4
      simp only [bad, mem_ofPred_eq, not_or, not_exists, not_ne_iff]
      exact ⟨by simpa only [← h3] using h1, fun i => by simpa only [← h3] using h2 i, h3, h4⟩
    exact ⟨toMeasurable volume (bad ∩ B45), measurableSet_toMeasurable _ _,
      subset_toMeasurable _ _, (measure_toMeasurable _).trans hnull⟩
  let Hgrad : (Fin 3 → ℝ) → ENNReal := fun x =>
    𝒞              (∑ a : Fin 5, ∑ i : Fin 3, dq0 a i x ^ 2)
  let Herr : (Fin 3 → ℝ) → ENNReal := fun x =>
    ∑' m : ℕ, 𝒞             
      ((∑ a : Fin 5, (qm m x a - q0 a x) ^ 2) +
       (∑ a : Fin 5, ∑ i : Fin 3, (pderiv i (fun y => qm m y a) x - dq0 a i x) ^ 2))
  have hHg_m : Measurable Hgrad := 𝓋.comp                        
    (𝓀                     _ fun a _ => 𝓀                     _ fun i _ => ((hdq0_m a i).measurable.pow_const 2))
  have hHe_m : Measurable Herr := Measurable.tsum fun m => 𝓋.comp                        
    ((𝓀                     _ fun a _ => (((hqm_cont m a).measurable.sub (hq0_m a).measurable).pow_const 2)).add
     (𝓀                     _ fun a _ => 𝓀                     _ fun i _ =>
       (((hdpqm_cont m a i).measurable.sub (hdq0_m a i).measurable).pow_const 2)))
  have hHg_fin : ∫⁻ x in B45, Hgrad x < ⊤ := by
    have hint : Integrable (fun x => ∑ a : Fin 5, ∑ i : Fin 3, dq0 a i x ^ 2) volume :=
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ =>
        ((hdq_lp a i).ae_eq (hdq0_ae a i)).integrable_sq
    refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => 𝒰                 fun _ _ => 𝒰                 fun _ _ => sq_nonneg _)]
    exact 𝒹                    
  have hHe_fin : ∫⁻ x in B45, Herr x < ⊤ := by
    have hfm : ∀ m : ℕ, Measurable (fun x : Fin 3 → ℝ => 𝒞             
        ((∑ a : Fin 5, (qm m x a - q0 a x) ^ 2) +
         (∑ a : Fin 5, ∑ i : Fin 3, (pderiv i (fun y => qm m y a) x - dq0 a i x) ^ 2))) :=
      fun m => 𝓋.comp                        
        ((𝓀                     𝓉           fun a _ => (((hqm_cont m a).measurable.sub (hq0_m a).measurable).pow_const 2)).add
         (𝓀                     𝓉           fun a _ => 𝓀                     𝓉           fun i _ =>
           (((hdpqm_cont m a i).measurable.sub (hdq0_m a i).measurable).pow_const 2)))
    dsimp only [Herr]; rw [lintegral_tsum fun m => (hfm m).aemeasurable]
    have hterm : ∀ m : ℕ, ∫⁻ x in B45, 𝒞             
        ((∑ a : Fin 5, (qm m x a - q0 a x) ^ 2) +
         (∑ a : Fin 5, ∑ i : Fin 3, (pderiv i (fun y => qm m y a) x - dq0 a i x) ^ 2)) ≤
        𝒞              (20 * (1 / 4 : ℝ) ^ m) := by
      intro m
      have hae_eq : ∀ᵐ x ∂volume.restrict B45,
          𝒞              ((∑ a : Fin 5, (qm m x a - q0 a x) ^ 2) +
            (∑ a : Fin 5, ∑ i : Fin 3, (pderiv i (fun y => qm m y a) x - dq0 a i x) ^ 2)) =
          (∑ a : Fin 5, 𝒞              ((qm m x a - q x a) ^ 2)) +
          (∑ a : Fin 5, ∑ i : Fin 3, 𝒞             
            ((moll3 (εs m) (hεs_pos m) (dq a i) x - dq a i x) ^ 2)) := by
        filter_upwards [self_mem_ae_restrict hB45_m,
          ae_restrict_of_ae (ae_all_iff.mpr hq0_ae),
          ae_restrict_of_ae (ae_all_iff.mpr fun a => ae_all_iff.mpr (hdq0_ae a))]
          with x hx h1 h2
        rw [𝓜                  (𝒰                 fun _ _ => sq_nonneg _)
              (𝒰                 fun _ _ => 𝒰                 fun _ _ => sq_nonneg _),
            𝓵                            (fun _ _ => sq_nonneg _)]
        congr 1
        · exact 𝓂                rfl fun a _ => by rw [h1 a]
        · rw [𝓵                            (fun _ _ => 𝒰                 fun _ _ => sq_nonneg _)]
          refine 𝓂                rfl fun a _ => ?_
          rw [𝓵                            (fun _ _ => sq_nonneg _)]
          exact 𝓂                rfl fun i _ => by rw [h2 a i, (hqm_reg m a).2 x hx i]
      rw [lintegral_congr_ae hae_eq]
      have hqa_le : ∀ a : Fin 5, ∫⁻ x in B45, 𝒞              ((qm m x a - q x a) ^ 2) ≤
          𝒞              ((1 / 4 : ℝ) ^ m) := fun a =>
        (setLIntegral_le_lintegral _ _).trans
          ((ofReal_integral_eq_lintegral_ofReal (hεs_q m a).1
            (Eventually.of_forall fun _ => sq_nonneg _)).symm.trans_le
            (𝒴                        (hεs_q m a).2.le))
      have hdqa_le : ∀ a : Fin 5, ∀ i : Fin 3,
          ∫⁻ x in B45, 𝒞              ((moll3 (εs m) (hεs_pos m) (dq a i) x - dq a i x) ^ 2) ≤
          𝒞              ((1 / 4 : ℝ) ^ m) := fun a i =>
        (setLIntegral_le_lintegral _ _).trans
          ((ofReal_integral_eq_lintegral_ofReal (hεs_dq m a i).1
            (Eventually.of_forall fun _ => sq_nonneg _)).symm.trans_le
            (𝒴                        (hεs_dq m a i).2.le))
      have h1aem : ∀ a : Fin 5, AEMeasurable (fun x => 𝒞              ((qm m x a - q x a) ^ 2)) (volume.restrict B45) :=
        fun a => 𝔚.comp_aestronglyMeasurable                        
          (((hqm_cont m a).aestronglyMeasurable.sub (hq_lp a).1.restrict).pow 2) |>.aemeasurable
      have h2aem : ∀ a : Fin 5, ∀ i : Fin 3, AEMeasurable
          (fun x => 𝒞              ((moll3 (εs m) (hεs_pos m) (dq a i) x - dq a i x) ^ 2)) (volume.restrict B45) :=
        fun a i => 𝔚.comp_aestronglyMeasurable                        
          (((hdpqm_cont m a i).aestronglyMeasurable.congr (by
            filter_upwards [self_mem_ae_restrict hB45_m] with x hx using (hqm_reg m a).2 x hx i) |>.sub
            (hdq_lp a i).1.restrict).pow 2) |>.aemeasurable
      have hadd_l := lintegral_add_left' (μ := volume.restrict B45)
        (f := fun x => ∑ a : Fin 5, 𝒞              ((qm m x a - q x a) ^ 2))
        (g := fun x => ∑ a : Fin 5, ∑ i : Fin 3, 𝒞              ((moll3 (εs m) (hεs_pos m) (dq a i) x - dq a i x) ^ 2))
        (𝔢                       𝓉           fun a _ => h1aem a)
      have hs1 := lintegral_finsetSum' (μ := volume.restrict B45) 𝓉           (f := fun (a : Fin 5) x => 𝒞              ((qm m x a - q x a) ^ 2)) (fun a _ => h1aem a)
      have hs2 := lintegral_finsetSum' (μ := volume.restrict B45) 𝓉           (f := fun (a : Fin 5) x => ∑ i : Fin 3, 𝒞              ((moll3 (εs m) (hεs_pos m) (dq a i) x - dq a i x) ^ 2)) (fun a _ => 𝔢                       𝓉           fun i _ => h2aem a i)
      rw [hadd_l, hs1, hs2]
      calc _ ≤ (∑ _ : Fin 5, 𝒞              ((1 / 4 : ℝ) ^ m)) +
               (∑ a : Fin 5, ∑ _ : Fin 3, 𝒞              ((1 / 4 : ℝ) ^ m)) :=
            add_le_add (𝓡                 fun a _ => hqa_le a)
              (𝓡                 fun a _ => (lintegral_finsetSum' _ fun i _ => h2aem a i).trans_le
                (𝓡                 fun i _ => hdqa_le a i))
        _ = 𝒞              (20 * (1 / 4 : ℝ) ^ m) := by
            simp only [𝕶               , 𝕿              , nsmul_eq_mul]
            rw [show ((5 : ℕ) : ENNReal) = 𝒞              5 by norm_num,
                show ((3 : ℕ) : ENNReal) = 𝒞              3 by norm_num,
                ← 𝒱                  (by norm_num), ← 𝒱                  (by norm_num),
                ← 𝒱                  (by norm_num), ← 𝓜                  (by positivity) (by positivity)]
            congr 1; ring
    calc ∑' m, _ ≤ ∑' m : ℕ, 𝒞              (20 * (1 / 4 : ℝ) ^ m) := 𝔦                    hterm
      _ = 𝒞              (∑' m : ℕ, 20 * (1 / 4 : ℝ) ^ m) :=
          (𝔔                             (fun m => by positivity)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 20)).symm
      _ < ⊤ := 𝒹                    
  -- Simultaneous good slice `r₀ ∈ Ioo (1/4) (3/4)` for both `sgn = 1` and `sgn = -1`
  have hgood_sgn : ∀ sgn : ℝ, sgn ^ 2 = 1 → ∀ᵐ r ∂volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4)),
      (∫⁻ u in disk2 2, badS.indicator 1 (r • stereo sgn u) = 0) ∧
      (∫⁻ u in disk2 2, Hgrad (r • stereo sgn u) < ⊤) ∧
      (∫⁻ u in disk2 2, Herr (r • stereo sgn u) < ⊤) := by
    intro sgn hs
    have hD2m : MeasurableSet (disk2 2) :=
      measurableSet_lt (((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2)) measurable_const
    have hcomp_m : ∀ {F : (Fin 3 → ℝ) → ENNReal}, Measurable F →
        Measurable (fun r : ℝ => ∫⁻ u in disk2 2, F (r • stereo sgn u)) := fun {F} hF =>
      Measurable.lintegral_prod_right' (hF.comp (measurable_fst.smul ((stereo_contDiff sgn).continuous.measurable.comp measurable_snd)))
    have h1 : ∀ᵐ r ∂volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4)),
        ∫⁻ u in disk2 2, badS.indicator 1 (r • stereo sgn u) = 0 := by
      refine (lintegral_eq_zero_iff (hcomp_m (measurable_one.indicator hbadS_m))).mp ?_
      refine le_antisymm ?_ bot_le
      calc _ ≤ 100 * ∫⁻ x in B45, badS.indicator 1 x :=
            lintegral_stereo_slice_le hs (measurable_one.indicator hbadS_m)
        _ ≤ 100 * ∫⁻ x, badS.indicator 1 x := mul_le_mul_right (setLIntegral_le_lintegral _ _) 100
        _ = 0 := by rw [lintegral_indicator hbadS_m]; simp [hbadS_null]
    have h2 : ∀ᵐ r ∂volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4)),
        ∫⁻ u in disk2 2, Hgrad (r • stereo sgn u) < ⊤ :=
      ae_lt_top (hcomp_m hHg_m) (lt_of_le_of_lt (lintegral_stereo_slice_le hs hHg_m)
        (𝔬                  (by simp) hHg_fin)).ne
    have h3 : ∀ᵐ r ∂volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4)),
        ∫⁻ u in disk2 2, Herr (r • stereo sgn u) < ⊤ :=
      ae_lt_top (hcomp_m hHe_m) (lt_of_le_of_lt (lintegral_stereo_slice_le hs hHe_m)
        (𝔬                  (by simp) hHe_fin)).ne
    filter_upwards [h1, h2, h3] with r a b c using ⟨a, b, c⟩
  have hpos_Ioo : (0 : ENNReal) < volume (Ioo (1 / 4 : ℝ) (3 / 4)) := by
    rw [𝓱              ]; norm_num
  have hae_all : ∀ᵐ r ∂volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4)),
      r ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧
      ((∫⁻ u in disk2 2, badS.indicator 1 (r • stereo 1 u) = 0) ∧
       (∫⁻ u in disk2 2, Hgrad (r • stereo 1 u) < ⊤) ∧
       (∫⁻ u in disk2 2, Herr (r • stereo 1 u) < ⊤)) ∧
      ((∫⁻ u in disk2 2, badS.indicator 1 (r • stereo (-1) u) = 0) ∧
       (∫⁻ u in disk2 2, Hgrad (r • stereo (-1) u) < ⊤) ∧
       (∫⁻ u in disk2 2, Herr (r • stereo (-1) u) < ⊤)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo,
      hgood_sgn 1 (by norm_num), hgood_sgn (-1) (by norm_num)] with r a b c using ⟨a, b, c⟩
  have : NeBot (ae (volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4)))) :=
    ae_neBot.mpr fun h => hpos_Ioo.ne' (by simpa using congr_arg (fun μ : Measure ℝ => μ univ) h)
  obtain ⟨r0, hr0, hP, hM⟩ := hae_all.exists
  have hr0_pos : 0 < r0 := by linarith [hr0.1]
  have hD2m : MeasurableSet (disk2 2) :=
    measurableSet_lt (((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2)) measurable_const
  -- Derived slice properties for `sgn ∈ {1, -1}`
  let Gsl : ℝ → (Fin 2 → ℝ) → ℝ := fun sgn u =>
    ∑ a : Fin 5, ∑ i : Fin 3, dq0 a i (r0 • stereo sgn u) ^ 2
  have hsl_props := stereo_slice_good_of_ae hr0 hq0_m hdq0_m
    (fun m a x => ((hqm_reg m a).1 x).1) hqm_cont hdpqm_cont hbadS_m
    (fun x ⟨hx1, hx2⟩ => hbad_sub ⟨hx1.elim Or.inl (fun h => Or.inr (Or.inl h)), hx2⟩)
  obtain ⟨hP_ae, hP_Gint, hP_poin⟩ := hsl_props 1 (by norm_num) hP
  obtain ⟨hM_ae, hM_Gint, hM_poin⟩ := hsl_props (-1) (by norm_num) hM
  refine ⟨r0, q0, Gsl 1, Gsl (-1), hr0_pos, fun a => (hq0_m a).measurable,
    ⟨hP_ae, hP_Gint, fun _ _ => 𝒰                 fun _ _ => 𝒰                 fun _ _ => sq_nonneg _, hP_poin⟩,
    ⟨hM_ae, hM_Gint, fun _ _ => 𝒰                 fun _ _ => 𝒰                 fun _ _ => sq_nonneg _, hM_poin⟩⟩

lemma stereo_sec_props {r0 δ : ℝ} (hδ : 0 < δ) (hδ8 : δ < 1 / 8)
    {q0 : Fin 5 → (Fin 3 → ℝ) → ℝ} (hq0_m : ∀ a, Measurable (q0 a)) :
    let A : ℝ := 4 * δ ^ 2
    let avgF : ℝ → (Fin 2 → ℝ) → Fin 5 → ℝ := fun sgn u a =>
      A⁻¹ * ∫ w in sq2 u δ, q0 a (r0 • stereo sgn w)
    let secF : ℝ → (Fin 2 → ℝ) → Fin 5 → ℝ := fun sgn u a =>
      avgF sgn u a - ∑ i : Fin 3, (∑ b : Fin 5, coneJ (stereo sgn u) b i * avgF sgn u b) *
        coneJ (stereo sgn u) a i
    ∀ sgn : ℝ, sgn ^ 2 = 1 →
      (∀ᵐ u ∂volume.restrict (disk2 2),
        (∑ a : Fin 5, q0 a (r0 • stereo sgn u) ^ 2 = 1) ∧
        (∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo sgn u) a i * q0 a (r0 • stereo sgn u) = 0) ∧
        (∀ a, |q0 a (r0 • stereo sgn u)| ≤ 1)) →
      (∀ u ∈ cdisk2 (5 / 4),
        A⁻¹ * ∫ w in sq2 u δ, ∑ a : Fin 5, (q0 a (r0 • stereo sgn w) - avgF sgn u a) ^ 2 < 1 / 2000) →
      (∀ u ∈ cdisk2 (3 / 2), ∀ w ∈ cdisk2 (3 / 2), dist w u < δ →
        ∀ a i, |coneJ (stereo sgn w) a i - coneJ (stereo sgn u) a i| < 1 / 200) →
      ContinuousOn (secF sgn) (cdisk2 1) ∧
      (∀ u ∈ cdisk2 1, ∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo sgn u) a i * secF sgn u a = 0) ∧
      (∀ u ∈ cdisk2 1, 1 / 2 < ∑ a : Fin 5, secF sgn u a ^ 2 ∧ ∑ a : Fin 5, secF sgn u a ^ 2 ≤ 2) ∧
      (∀ u ∈ cdisk2 1, ∑ a : Fin 5, (secF sgn u a - avgF sgn u a) ^ 2 < 1 / 200) := by
  intro A avgF secF sgn hs hae hvar hJosc
  have hA : 0 < A := by dsimp [A]; positivity
  have hsq_vol : ∀ u : Fin 2 → ℝ, MeasurableSet (sq2 u δ) ∧ volume (sq2 u δ) = 𝒞              A :=
    fun u => sq2_meas_vol u hδ
  have hsq_sub_32 : ∀ u ∈ cdisk2 (5 / 4), sq2 u δ ⊆ cdisk2 (3 / 2) := fun u hu w hw => by
    have hu' : u 0 ^ 2 + u 1 ^ 2 ≤ (5 / 4) ^ 2 := hu
    have d0 : (w 0 - u 0) ^ 2 < (1 / 8) ^ 2 := by have := abs_lt.mp hw.1; nlinarith
    have d1 : (w 1 - u 1) ^ 2 < (1 / 8) ^ 2 := by have := abs_lt.mp hw.2; nlinarith
    change w 0 ^ 2 + w 1 ^ 2 ≤ (3 / 2) ^ 2
    nlinarith [sq_nonneg (u 0 - 3 * (w 0 - u 0)), sq_nonneg (u 1 - 3 * (w 1 - u 1))]
  have hsq_sub_2 : ∀ u ∈ cdisk2 (5 / 4), sq2 u δ ⊆ disk2 2 := fun u hu w hw => by
    have : w 0 ^ 2 + w 1 ^ 2 ≤ (3 / 2) ^ 2 := hsq_sub_32 u hu hw
    change w 0 ^ 2 + w 1 ^ 2 < 2 ^ 2; linarith
  have hsm : Measurable (fun w : Fin 2 → ℝ => r0 • stereo sgn w) :=
    (Continuous.smul (f := fun _ : Fin 2 → ℝ => r0) continuous_const (stereo_contDiff sgn).continuous).measurable
  have hJiso_all : ∀ u : Fin 2 → ℝ, (coneJ (stereo sgn u))ᵀ * coneJ (stereo sgn u) = 1 :=
    coneJ_stereo_isometric hs
  have havg_cont : ContinuousOn (avgF sgn) (cdisk2 1) := stereo_avg_cont hδ hq0_m hsq_sub_2 hae
  have hJc : ∀ a i, ContinuousOn (fun u => coneJ (stereo sgn u) a i) (cdisk2 1) := fun a i =>
    (continuous_apply i).comp_continuousOn ((continuous_apply a).comp_continuousOn
      (continuousOn_coneJ.comp (stereo_contDiff sgn).continuous.continuousOn
        fun u _ => stereo_ne_zero hs u))
  have hsec_cont : ContinuousOn (secF sgn) (cdisk2 1) := by
    rw [continuousOn_pi]; intro a
    exact ((continuous_apply a).comp_continuousOn havg_cont).sub
      (continuousOn_finsetSum _ fun i _ =>
        (continuousOn_finsetSum _ fun b _ => (hJc b i).mul ((continuous_apply b).comp_continuousOn havg_cont)).mul
          (hJc a i))
  have horth : ∀ u ∈ cdisk2 1, ∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo sgn u) a i * secF sgn u a = 0 := by
    intro u _ i
    have hJJ : ∀ i j : Fin 3, ∑ a : Fin 5, coneJ (stereo sgn u) a i * coneJ (stereo sgn u) a j =
        if i = j then 1 else 0 := fun i j => by
      have := congr_fun (congr_fun (hJiso_all u) i) j
      simpa [𝓆               , 𝓏                     , 𝓠               ] using this
    dsimp only [secF]
    simp_rw [mul_sub, 𝓢                     , 𝓍             ]
    rw [𝔀              ]
    have hsum : (∑ x : Fin 3, ∑ y : Fin 5, coneJ (stereo sgn u) y i *
        ((∑ b : Fin 5, coneJ (stereo sgn u) b x * avgF sgn u b) * coneJ (stereo sgn u) y x)) =
        ∑ b : Fin 5, coneJ (stereo sgn u) b i * avgF sgn u b := by
      have : ∀ x : Fin 3, (∑ y : Fin 5, coneJ (stereo sgn u) y i *
          ((∑ b : Fin 5, coneJ (stereo sgn u) b x * avgF sgn u b) * coneJ (stereo sgn u) y x)) =
          (∑ b : Fin 5, coneJ (stereo sgn u) b x * avgF sgn u b) * (if i = x then 1 else 0) := fun x => by
        rw [← hJJ i x, 𝓍             ]; refine 𝓂                rfl fun y _ => by ring
      simp_rw [this]; simp
    rw [hsum, sub_self]
  have hproj_small : ∀ u ∈ cdisk2 1, ∀ i : Fin 3,
      |∑ b : Fin 5, coneJ (stereo sgn u) b i * avgF sgn u b| ≤ 1 / 40 := by
    intro u (hu : u 0 ^ 2 + u 1 ^ 2 ≤ 1 ^ 2) i
    have hu54 : u ∈ cdisk2 (5 / 4) := by change u 0 ^ 2 + u 1 ^ 2 ≤ _; linarith
    have hu32 : u ∈ cdisk2 (3 / 2) := by change u 0 ^ 2 + u 1 ^ 2 ≤ _; linarith
    have hQu := hsq_vol u
    have hQf : volume (sq2 u δ) < ⊤ := by rw [hQu.2]; exact 𝒹                    
    have hQr : volume.real (sq2 u δ) = A := by simp [Measure.real, hQu.2, 𝓇                     hA.le]
    have hqi : ∀ b, IntegrableOn (fun w => q0 b (r0 • stereo sgn w)) (sq2 u δ) := fun b =>
      Integrable.mono' (integrableOn_const hQf.ne (C := (1 : ℝ)))
        ((hq0_m b).comp hsm).aestronglyMeasurable
        (by filter_upwards [ae_mono (Measure.restrict_mono (hsq_sub_2 u hu54) le_rfl) hae] with w hw
            rw [𝒪               ]; exact hw.2.2 b)
    have hrew : ∑ b : Fin 5, coneJ (stereo sgn u) b i * avgF sgn u b =
        A⁻¹ * ∫ w in sq2 u δ, ∑ b : Fin 5,
          (coneJ (stereo sgn u) b i - coneJ (stereo sgn w) b i) * q0 b (r0 • stereo sgn w) := by
      dsimp only [avgF]
      simp_rw [← mul_assoc, mul_comm (coneJ (stereo sgn u) _ i) A⁻¹, mul_assoc]
      rw [← 𝓍             ]; refine congr_arg (A⁻¹ * ·) ?_
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun b _ => (hqi b).const_mul _]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (hsq_sub_2 u hu54) le_rfl) hae] with w hw
      have : ∑ b : Fin 5, (coneJ (stereo sgn u) b i - coneJ (stereo sgn w) b i) * q0 b (r0 • stereo sgn w) =
          (∑ b : Fin 5, coneJ (stereo sgn u) b i * q0 b (r0 • stereo sgn w)) -
          (∑ b : Fin 5, coneJ (stereo sgn w) b i * q0 b (r0 • stereo sgn w)) := by
        rw [← 𝓢                     ]; exact 𝓂                rfl fun b _ => by ring
      rw [this, hw.2.1 i, sub_zero]
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hA), ← 𝒪               ]
    calc A⁻¹ * ‖∫ w in sq2 u δ, ∑ b : Fin 5,
            (coneJ (stereo sgn u) b i - coneJ (stereo sgn w) b i) * q0 b (r0 • stereo sgn w)‖
        ≤ A⁻¹ * ((5 / 200 : ℝ) * volume.real (sq2 u δ)) := mul_le_mul_of_nonneg_left
          (norm_setIntegral_le_of_norm_le_const_ae hQf (by
            filter_upwards [self_mem_ae_restrict hQu.1,
              ae_mono (Measure.restrict_mono (hsq_sub_2 u hu54) le_rfl) hae] with w hw hwa
            rw [𝒪               ]
            have hd : dist w u < δ := by
              rw [dist_pi_lt_iff hδ]; intro k; fin_cases k <;> simpa [𝒻           ] using (by first | exact hw.1 | exact hw.2)
            refine (𝖀                         _ _).trans ?_
            calc ∑ b : Fin 5, |(coneJ (stereo sgn u) b i - coneJ (stereo sgn w) b i) * q0 b (r0 • stereo sgn w)|
                ≤ ∑ _ : Fin 5, (1 / 200 : ℝ) := 𝓡                 fun b _ => by
                  rw [abs_mul, abs_sub_comm]
                  exact (mul_le_mul (hJosc u hu32 w (hsq_sub_32 u hu54 hw) hd b i).le
                    (hwa.2.2 b) (abs_nonneg _) (by norm_num)).trans (by norm_num)
              _ = 5 / 200 := by norm_num)) (inv_nonneg.mpr hA.le)
      _ = 1 / 40 := by rw [hQr]; field_simp [hA.ne']; norm_num
  have hdiff_sq : ∀ u ∈ cdisk2 1, ∑ a : Fin 5, (secF sgn u a - avgF sgn u a) ^ 2 =
      ∑ i : Fin 3, (∑ b : Fin 5, coneJ (stereo sgn u) b i * avgF sgn u b) ^ 2 := by
    intro u _
    have hJJ : ∀ i j : Fin 3, ∑ a : Fin 5, coneJ (stereo sgn u) a i * coneJ (stereo sgn u) a j =
        if i = j then 1 else 0 := fun i j => by
      have := congr_fun (congr_fun (hJiso_all u) i) j
      simpa [𝓆               , 𝓏                     , 𝓠               ] using this
    set c : Fin 3 → ℝ := fun i => ∑ b : Fin 5, coneJ (stereo sgn u) b i * avgF sgn u b
    have hsub : ∀ a, (secF sgn u a - avgF sgn u a) ^ 2 =
        (c 0 * coneJ (stereo sgn u) a 0 + c 1 * coneJ (stereo sgn u) a 1 +
         c 2 * coneJ (stereo sgn u) a 2) ^ 2 := fun a => by
      dsimp [secF, c]; simp only [Fin.sum_univ_three]; ring
    simp_rw [hsub]; change (∑ a : Fin 5, _) = ∑ i : Fin 3, c i ^ 2
    simp only [Fin.sum_univ_three]
    have h00 := hJJ 0 0; have h11 := hJJ 1 1; have h22 := hJJ 2 2
    have h01 := hJJ 0 1; have h02 := hJJ 0 2; have h12 := hJJ 1 2
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Fin.sum_univ_five] at h00 h11 h22 h01 h02 h12 ⊢
    linear_combination c 0 ^ 2 * h00 + c 1 ^ 2 * h11 + c 2 ^ 2 * h22 +
      2 * c 0 * c 1 * h01 + 2 * c 0 * c 2 * h02 + 2 * c 1 * c 2 * h12
  have hdiff_lt : ∀ u ∈ cdisk2 1, ∑ a : Fin 5, (secF sgn u a - avgF sgn u a) ^ 2 < 1 / 200 := by
    intro u hu; rw [hdiff_sq u hu]
    have hsq : ∀ i : Fin 3, (∑ b : Fin 5, coneJ (stereo sgn u) b i * avgF sgn u b) ^ 2 ≤ (1 / 40) ^ 2 :=
      fun i => sq_le_sq.mpr (by simpa using hproj_small u hu i)
    simp only [Fin.sum_univ_three]; linarith [hsq 0, hsq 1, hsq 2]
  have hnorm : ∀ u ∈ cdisk2 1, 1 / 2 < ∑ a : Fin 5, secF sgn u a ^ 2 ∧ ∑ a : Fin 5, secF sgn u a ^ 2 ≤ 2 := by
    intro u (hu : u 0 ^ 2 + u 1 ^ 2 ≤ 1 ^ 2)
    have hu54 : u ∈ cdisk2 (5 / 4) := by change u 0 ^ 2 + u 1 ^ 2 ≤ _; linarith
    have hQu := hsq_vol u
    have hQf : volume (sq2 u δ) < ⊤ := by rw [hQu.2]; exact 𝒹                    
    have hQr : volume.real (sq2 u δ) = A := by simp [Measure.real, hQu.2, 𝓇                     hA.le]
    -- Identity: `1 - ∑ a, (avgF sgn u a)^2 = A⁻¹ * ∫ w in sq2 u δ, ∑ a, (q0 a (r0 • stereo sgn w) - avgF sgn u a)^2`
    have hqi : ∀ a, IntegrableOn (fun w => q0 a (r0 • stereo sgn w)) (sq2 u δ) := fun a =>
      Integrable.mono' (integrableOn_const hQf.ne (C := (1 : ℝ)))
        ((hq0_m a).comp hsm).aestronglyMeasurable
        (by filter_upwards [ae_mono (Measure.restrict_mono (hsq_sub_2 u hu54) le_rfl) hae] with w hw
            rw [𝒪               ]; exact hw.2.2 a)
    have hq2i : ∀ a, IntegrableOn (fun w => q0 a (r0 • stereo sgn w) ^ 2) (sq2 u δ) := fun a =>
      Integrable.mono' (integrableOn_const hQf.ne (C := (1 : ℝ)))
        (((hq0_m a).comp hsm).pow_const 2).aestronglyMeasurable
        (by filter_upwards [ae_mono (Measure.restrict_mono (hsq_sub_2 u hu54) le_rfl) hae] with w hw
            rw [𝒩                   (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hw.2.2 a))
    have hvar_id : A⁻¹ * ∫ w in sq2 u δ, ∑ a : Fin 5, (q0 a (r0 • stereo sgn w) - avgF sgn u a) ^ 2 =
        1 - ∑ a : Fin 5, avgF sgn u a ^ 2 := by
      have hexp_a : ∀ a, ∫ w in sq2 u δ, (q0 a (r0 • stereo sgn w) - avgF sgn u a) ^ 2 =
          (∫ w in sq2 u δ, q0 a (r0 • stereo sgn w) ^ 2) - A * avgF sgn u a ^ 2 := fun a => by
        have : (fun w => (q0 a (r0 • stereo sgn w) - avgF sgn u a) ^ 2) =
            fun w => q0 a (r0 • stereo sgn w) ^ 2 - 2 * avgF sgn u a * q0 a (r0 • stereo sgn w) + avgF sgn u a ^ 2 := by
          ext w; ring
        have ha := integral_add ((hq2i a).sub ((hqi a).const_mul (2 * avgF sgn u a))) (integrableOn_const (C := avgF sgn u a ^ 2) hQf.ne)
        have hb := integral_sub (hq2i a) ((hqi a).const_mul (2 * avgF sgn u a))
        dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb
        rw [this, ha, hb, integral_const_mul, setIntegral_const, hQr, smul_eq_mul]
        have hAa : ∫ w in sq2 u δ, q0 a (r0 • stereo sgn w) = A * avgF sgn u a := by
          dsimp [avgF]; rw [mul_inv_cancel_left₀ hA.ne']
        rw [hAa]; ring
      have hai : ∀ a, IntegrableOn (fun w => (q0 a (r0 • stereo sgn w) - avgF sgn u a) ^ 2) (sq2 u δ) := fun a => by
        have : (fun w => (q0 a (r0 • stereo sgn w) - avgF sgn u a) ^ 2) =
            fun w => q0 a (r0 • stereo sgn w) ^ 2 - 2 * avgF sgn u a * q0 a (r0 • stereo sgn w) + avgF sgn u a ^ 2 := by
          ext w; ring
        rw [this]; exact ((hq2i a).sub ((hqi a).const_mul _)).add (integrableOn_const hQf.ne)
      rw [integral_finsetSum _ fun a _ => hai a]
      simp_rw [hexp_a, 𝓢                     , ← integral_finsetSum _ fun a _ => hq2i a, ← 𝓍             ]
      have h1 : ∫ w in sq2 u δ, ∑ a : Fin 5, q0 a (r0 • stereo sgn w) ^ 2 = A := by
        calc _ = ∫ _ in sq2 u δ, (1 : ℝ) := integral_congr_ae (by
                filter_upwards [ae_mono (Measure.restrict_mono (hsq_sub_2 u hu54) le_rfl) hae] with w hw using hw.1)
          _ = A := by simp [hQr]
      rw [h1]; field_simp [hA.ne']
    have havg_sq : 1 - 1 / 2000 < ∑ a : Fin 5, avgF sgn u a ^ 2 ∧ ∑ a : Fin 5, avgF sgn u a ^ 2 ≤ 1 := by
      have hv := hvar u hu54; rw [hvar_id] at hv
      have hnn : 0 ≤ 1 - ∑ a : Fin 5, avgF sgn u a ^ 2 := by
        rw [← hvar_id]; exact mul_nonneg (inv_nonneg.mpr hA.le)
          (integral_nonneg fun _ => 𝒰                 fun _ _ => sq_nonneg _)
      exact ⟨by linarith, by linarith⟩
    -- Pythagoras: `∑ sec² = ∑ avg² - ∑ (sec - avg)²`
    have hpyth : ∑ a : Fin 5, secF sgn u a ^ 2 =
        (∑ a : Fin 5, avgF sgn u a ^ 2) - ∑ a : Fin 5, (secF sgn u a - avgF sgn u a) ^ 2 := by
      have hcross : ∑ a : Fin 5, secF sgn u a * (avgF sgn u a - secF sgn u a) = 0 := by
        have : ∀ a, secF sgn u a * (avgF sgn u a - secF sgn u a) =
            ∑ i : Fin 3, (∑ b : Fin 5, coneJ (stereo sgn u) b i * avgF sgn u b) *
              (coneJ (stereo sgn u) a i * secF sgn u a) := fun a => by
          dsimp [secF]; simp only [sub_sub_cancel, 𝓍             ]; exact 𝓂                rfl fun i _ => by ring
        simp_rw [this]; rw [𝔀              ]
        simp_rw [← 𝓍             , horth u hu, mul_zero, 𝕵                    ]
      have : (∑ a : Fin 5, avgF sgn u a ^ 2) - (∑ a : Fin 5, secF sgn u a ^ 2) -
          (∑ a : Fin 5, (secF sgn u a - avgF sgn u a) ^ 2) =
          2 * ∑ a : Fin 5, secF sgn u a * (avgF sgn u a - secF sgn u a) := by
        rw [𝓍             , ← 𝓢                     , ← 𝓢                     ]
        exact 𝓂                rfl fun a _ => by ring
      linarith
    have hdlt := hdiff_lt u hu
    have hdnn : 0 ≤ ∑ a : Fin 5, (secF sgn u a - avgF sgn u a) ^ 2 :=
      𝒰                 fun _ _ => sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  exact ⟨hsec_cont, horth, hnorm, hdiff_lt⟩

/-- Planar inversion `w ↦ w / (w 0^2 + w 1^2)` intertwining `stereo 1` and `stereo (-1)`. -/
def inv2 (w : Fin 2 → ℝ) : Fin 2 → ℝ := ![w 0 / (w 0 ^ 2 + w 1 ^ 2), w 1 / (w 0 ^ 2 + w 1 ^ 2)]

lemma contDiffAt_inv2 {w : Fin 2 → ℝ} (hR : w 0 ^ 2 + w 1 ^ 2 ≠ 0) : ContDiffAt ℝ ∞ inv2 w := by
  have hRc : ContDiffAt ℝ ∞ (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) w :=
    (((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2)).contDiffAt
  rw [contDiffAt_pi]; intro k; fin_cases k <;> dsimp [inv2]
  · exact (contDiff_apply ℝ ℝ 0).contDiffAt.div hRc hR
  · exact (contDiff_apply ℝ ℝ 1).contDiffAt.div hRc hR

/-- Inversion `inv2 w = w / (w 0^2 + w 1^2)` properties on the small square
    `sq2 ![cos φ, sin φ] (δ / 8)` for `0 < δ < 1 / 8`. -/
lemma inv2_sq2_props {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ < 1 / 8) (φ : ℝ) :
    let u : Fin 2 → ℝ := ![𝒢        φ, 𝒜        φ]
    let K : Set (Fin 2 → ℝ) := sq2 u (δ / 8)
    (∀ w ∈ K, (3 / 4 : ℝ) < w 0 ^ 2 + w 1 ^ 2 ∧ w 0 ^ 2 + w 1 ^ 2 < 5 / 4) ∧
    (∀ w ∈ K, inv2 w ∈ sq2 u δ) ∧
    InjOn inv2 K ∧
    (∀ w ∈ K, ∃ L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      HasFDerivWithinAt inv2 L K w ∧ (1 / 2 : ℝ) ≤ |L.det|) := by
  intro u K
  have hu_norm : u 0 ^ 2 + u 1 ^ 2 = 1 := 𝒷                      φ
  have hK_R : ∀ w ∈ K, (3 / 4 : ℝ) < w 0 ^ 2 + w 1 ^ 2 ∧ w 0 ^ 2 + w 1 ^ 2 < 5 / 4 := by
    intro w ⟨h0, h1⟩
    have d0 : |w 0 - u 0| < 1 / 64 := by linarith
    have d1 : |w 1 - u 1| < 1 / 64 := by linarith
    have hu0 : |u 0| ≤ 1 := 𝒯                   φ
    have hu1' : |u 1| ≤ 1 := 𝒵                   φ
    rw [abs_lt] at d0 d1; rw [abs_le] at hu0 hu1'
    have : w 0 ^ 2 + w 1 ^ 2 - (u 0 ^ 2 + u 1 ^ 2) =
        (w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2 + 2 * u 0 * (w 0 - u 0) + 2 * u 1 * (w 1 - u 1) := by ring
    constructor <;> nlinarith
  have hinv_mem : ∀ w ∈ K, inv2 w ∈ sq2 u δ := by
    intro w hw
    have ⟨hRlo, _⟩ := hK_R w hw
    have hRpos : 0 < w 0 ^ 2 + w 1 ^ 2 := by linarith
    have hRdiff : |1 - (w 0 ^ 2 + w 1 ^ 2)| < (5 / 8) * δ := by
      have h1 : |w 0 - u 0| < δ / 8 := hw.1
      have h2 : |w 1 - u 1| < δ / 8 := hw.2
      have hs0' : (w 0 - u 0) ^ 2 < (1 / 2) * (δ / 8) := by
        calc (w 0 - u 0) ^ 2 = |w 0 - u 0| ^ 2 := (sq_abs _).symm
          _ ≤ (δ / 8) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1.le 2
          _ = (δ / 8) * (δ / 8) := sq _
          _ < (1 / 2) * (δ / 8) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
      have hs1' : (w 1 - u 1) ^ 2 < (1 / 2) * (δ / 8) := by
        calc (w 1 - u 1) ^ 2 = |w 1 - u 1| ^ 2 := (sq_abs _).symm
          _ ≤ (δ / 8) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2.le 2
          _ = (δ / 8) * (δ / 8) := sq _
          _ < (1 / 2) * (δ / 8) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
      have hid : 1 - (w 0 ^ 2 + w 1 ^ 2) =
          -((w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2 + 2 * u 0 * (w 0 - u 0) + 2 * u 1 * (w 1 - u 1)) := by
        linear_combination -hu_norm
      rw [hid, abs_neg]
      have m0 : |2 * u 0 * (w 0 - u 0)| ≤ 2 * (δ / 8) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        have hp0 : |u 0| * |w 0 - u 0| ≤ δ / 8 :=
          (mul_le_of_le_one_left (abs_nonneg _) (𝒯                   φ)).trans h1.le
        linarith
      have m1 : |2 * u 1 * (w 1 - u 1)| ≤ 2 * (δ / 8) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        have hp1 : |u 1| * |w 1 - u 1| ≤ δ / 8 :=
          (mul_le_of_le_one_left (abs_nonneg _) (𝒵                   φ)).trans h2.le
        linarith
      have htri : |(w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2 + 2 * u 0 * (w 0 - u 0) + 2 * u 1 * (w 1 - u 1)| ≤
          (w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2 + |2 * u 0 * (w 0 - u 0)| + |2 * u 1 * (w 1 - u 1)| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (le_of_eq (abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)))) le_rfl)) le_rfl)
      linarith
    have hcoord : ∀ k : Fin 2, |w k / (w 0 ^ 2 + w 1 ^ 2) - u k| < δ := fun k => by
      have hwk : |w k - u k| < δ / 8 := by fin_cases k; exacts [hw.1, hw.2]
      have huk : |u k| ≤ 1 := by fin_cases k; exacts [𝒯                   φ, 𝒵                   φ]
      have hid : w k / (w 0 ^ 2 + w 1 ^ 2) - u k =
          ((w k - u k) + u k * (1 - (w 0 ^ 2 + w 1 ^ 2))) / (w 0 ^ 2 + w 1 ^ 2) := by
        field_simp [hRpos.ne']; ring
      rw [hid, abs_div, abs_of_pos hRpos, div_lt_iff₀ hRpos]
      have hnum : |(w k - u k) + u k * (1 - (w 0 ^ 2 + w 1 ^ 2))| ≤
          |w k - u k| + |1 - (w 0 ^ 2 + w 1 ^ 2)| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) huk))
      have h34 : (3 / 4 : ℝ) * δ < δ * (w 0 ^ 2 + w 1 ^ 2) := by
        have := mul_lt_mul_of_pos_left hRlo hδ; linarith
      linarith
    exact ⟨hcoord 0, hcoord 1⟩
  have hinv_inj : InjOn inv2 K := by
    intro w1 hw1 w2 hw2 heq
    have hR1 : 0 < w1 0 ^ 2 + w1 1 ^ 2 := by linarith [(hK_R w1 hw1).1]
    have hR2 : 0 < w2 0 ^ 2 + w2 1 ^ 2 := by linarith [(hK_R w2 hw2).1]
    have h0 : w1 0 / (w1 0 ^ 2 + w1 1 ^ 2) = w2 0 / (w2 0 ^ 2 + w2 1 ^ 2) := by simpa [inv2] using congr_fun heq 0
    have h1 : w1 1 / (w1 0 ^ 2 + w1 1 ^ 2) = w2 1 / (w2 0 ^ 2 + w2 1 ^ 2) := by simpa [inv2] using congr_fun heq 1
    have hsq : inv2 w1 0 ^ 2 + inv2 w1 1 ^ 2 = (w1 0 ^ 2 + w1 1 ^ 2)⁻¹ := by
      dsimp [inv2]; field_simp [hR1.ne']
    have hsq2 : inv2 w2 0 ^ 2 + inv2 w2 1 ^ 2 = (w2 0 ^ 2 + w2 1 ^ 2)⁻¹ := by
      dsimp [inv2]; field_simp [hR2.ne']
    have hReq : w1 0 ^ 2 + w1 1 ^ 2 = w2 0 ^ 2 + w2 1 ^ 2 :=
      inv_injective (by rw [← hsq, ← hsq2, heq])
    rw [hReq] at h0 h1
    ext k; fin_cases k
    · exact (div_left_inj' hR2.ne').mp h0
    · exact (div_left_inj' hR2.ne').mp h1
  refine ⟨hK_R, hinv_mem, hinv_inj, fun w hw => ?_⟩
  have ⟨hRlo, hRhi⟩ := hK_R w hw
  have hR : 0 < w 0 ^ 2 + w 1 ^ 2 := by linarith
  have hcd : ContDiffAt ℝ ∞ inv2 w := contDiffAt_inv2 hR.ne'
  have hdw : DifferentiableAt ℝ inv2 w := hcd.differentiableAt inf_ne_zero
  refine ⟨fderiv ℝ inv2 w, hdw.hasFDerivAt.hasFDerivWithinAt, ?_⟩
  let a := w 0; let b := w 1; let R := a ^ 2 + b ^ 2
  have hmat : LinearMap.toMatrix' (fderiv ℝ inv2 w).toLinearMap = 𝔞         ![
      ![(b ^ 2 - a ^ 2) / R ^ 2, -2 * a * b / R ^ 2],
      ![-2 * a * b / R ^ 2, (a ^ 2 - b ^ 2) / R ^ 2]] := by
    ext i j
    have hpi : HasFDerivAt (fun y : Fin 2 → ℝ => inv2 y i)
        ((ContinuousLinearMap.proj i).comp (fderiv ℝ inv2 w)) w :=
      HasFDerivAt.comp (g := fun z : Fin 2 → ℝ => z i) w (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).hasFDerivAt hdw.hasFDerivAt
    have hcol : (LinearMap.toMatrix' (fderiv ℝ inv2 w).toLinearMap) i j =
        fderiv ℝ (fun y => inv2 y i) w (Pi.single j 1) := by
      simp [LinearMap.toMatrix'_apply, hpi.fderiv]
    rw [hcol]
    have huniq : ∀ d, HasDerivAt (fun s => inv2 (𝒦               w j s) i) d (w j) →
        fderiv ℝ (fun y => inv2 y i) w (Pi.single j 1) = d := fun d hd => by
      have hupd : HasDerivAt (𝒦               w j) (Pi.single j (1 : ℝ)) (w j) := by
        rw [hasDerivAt_pi]; intro m
        by_cases hm : m = j
        · subst hm; simpa using hasDerivAt_id' (w m)
        · simpa [𝓿                     hm, Pi.single_eq_of_ne hm] using hasDerivAt_const (w j) (w m)
      have hfd : HasFDerivAt (fun y => inv2 y i) (fderiv ℝ (fun y => inv2 y i) w)
          (𝒦               w j (w j)) := by simpa [𝓑                      ] using hpi.differentiableAt.hasFDerivAt
      exact (by simpa [𝓓                ] using hfd.comp_hasDerivAt (w j) hupd :
        HasDerivAt (fun s => inv2 (𝒦               w j s) i) _ (w j)).unique hd
    fin_cases i <;> fin_cases j <;> apply huniq
    · have hd : HasDerivAt (fun s : ℝ => s / (s ^ 2 + b ^ 2)) _ a :=
        (hasDerivAt_id' a).div ((hasDerivAt_pow 2 a).add_const (b ^ 2)) hR.ne'
      have heq : (fun s : ℝ => s / (s ^ 2 + b ^ 2)) = fun s => inv2 (𝒦               w 0 s) 0 := by
        ext s; simp [inv2, b]
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall (congr_fun heq))).congr_deriv
        (show _ = (b ^ 2 - a ^ 2) / R ^ 2 by dsimp only [a, b, R]; ring)
    · have hd : HasDerivAt (fun s : ℝ => a / (a ^ 2 + s ^ 2)) _ b :=
        (hasDerivAt_const b a).div ((hasDerivAt_pow 2 b).const_add (a ^ 2)) hR.ne'
      have heq : (fun s : ℝ => a / (a ^ 2 + s ^ 2)) = fun s => inv2 (𝒦               w 1 s) 0 := by
        ext s; simp [inv2, a]
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall (congr_fun heq))).congr_deriv
        (show _ = -2 * a * b / R ^ 2 by dsimp only [a, b, R]; ring)
    · have hd : HasDerivAt (fun s : ℝ => b / (s ^ 2 + b ^ 2)) _ a :=
        (hasDerivAt_const a b).div ((hasDerivAt_pow 2 a).add_const (b ^ 2)) hR.ne'
      have heq : (fun s : ℝ => b / (s ^ 2 + b ^ 2)) = fun s => inv2 (𝒦               w 0 s) 1 := by
        ext s; simp [inv2, b]
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall (congr_fun heq))).congr_deriv
        (show _ = -2 * a * b / R ^ 2 by dsimp only [a, b, R]; ring)
    · have hd : HasDerivAt (fun s : ℝ => s / (a ^ 2 + s ^ 2)) _ b :=
        (hasDerivAt_id' b).div ((hasDerivAt_pow 2 b).const_add (a ^ 2)) hR.ne'
      have heq : (fun s : ℝ => s / (a ^ 2 + s ^ 2)) = fun s => inv2 (𝒦               w 1 s) 1 := by
        ext s; simp [inv2, a]
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall (congr_fun heq))).congr_deriv
        (show _ = (a ^ 2 - b ^ 2) / R ^ 2 by dsimp only [a, b, R]; ring)
  have hdeq : (fderiv ℝ inv2 w).det = -(1 / R ^ 2) := by
    change LinearMap.det (fderiv ℝ inv2 w).toLinearMap = _
    rw [← LinearMap.det_toMatrix', hmat, 𝕮                 ]
    simp only [𝓶              , 𝒲                   , 𝒳                  , Fin.isValue]
    have hR0 : R ≠ 0 := hR.ne'; field_simp [hR0]; dsimp only [R]; ring
  rw [hdeq, abs_neg, abs_of_pos (by positivity), div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hR)]
  have hRhi' : R < 5 / 4 := hRhi
  nlinarith

/-- Along the equator `u = ![cos φ, sin φ]`, northern and southern local averages satisfy
    `∑ a, (avgF 1 u a - avgF (-1) u a)^2 < 1 / 4` via planar inversion on `sq2 u (δ / 8)`. -/
lemma equator_avg_close {r0 δ : ℝ} (hδ : 0 < δ) (hδ8 : δ < 1 / 8)
    {q0 : Fin 5 → (Fin 3 → ℝ) → ℝ} (hq0_m : ∀ a, Measurable (q0 a))
    (hP_ae : ∀ᵐ u ∂volume.restrict (disk2 2),
      (∑ a : Fin 5, q0 a (r0 • stereo 1 u) ^ 2 = 1) ∧
      (∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo 1 u) a i * q0 a (r0 • stereo 1 u) = 0) ∧
      (∀ a, |q0 a (r0 • stereo 1 u)| ≤ 1))
    (hM_ae : ∀ᵐ u ∂volume.restrict (disk2 2),
      (∑ a : Fin 5, q0 a (r0 • stereo (-1) u) ^ 2 = 1) ∧
      (∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo (-1) u) a i * q0 a (r0 • stereo (-1) u) = 0) ∧
      (∀ a, |q0 a (r0 • stereo (-1) u)| ≤ 1))
    (hsq_vol : ∀ u : Fin 2 → ℝ, MeasurableSet (sq2 u δ) ∧ volume (sq2 u δ) = 𝒞              (4 * δ ^ 2))
    (hsq_sub_2 : ∀ u ∈ cdisk2 (5 / 4), sq2 u δ ⊆ disk2 2)
    {avgF : ℝ → (Fin 2 → ℝ) → Fin 5 → ℝ}
    (hvarP : ∀ u ∈ cdisk2 (5 / 4),
      (4 * δ ^ 2)⁻¹ * ∫ w in sq2 u δ, ∑ a : Fin 5, (q0 a (r0 • stereo 1 w) - avgF 1 u a) ^ 2 < 1 / 2000)
    (hvarM : ∀ u ∈ cdisk2 (5 / 4),
      (4 * δ ^ 2)⁻¹ * ∫ w in sq2 u δ, ∑ a : Fin 5, (q0 a (r0 • stereo (-1) w) - avgF (-1) u a) ^ 2 < 1 / 2000)
    (φ : ℝ) :
    ∑ a : Fin 5, (avgF 1 ![𝒢        φ, 𝒜        φ] a - avgF (-1) ![𝒢        φ, 𝒜        φ] a) ^ 2 < 1 / 4 := by
  let A : ℝ := 4 * δ ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  let u : Fin 2 → ℝ := ![𝒢        φ, 𝒜        φ]
  have hu_norm : u 0 ^ 2 + u 1 ^ 2 = 1 := 𝒷                      φ
  have hu54 : u ∈ cdisk2 (5 / 4) := by change u 0 ^ 2 + u 1 ^ 2 ≤ (5 / 4) ^ 2; linarith
  let K : Set (Fin 2 → ℝ) := sq2 u (δ / 8)
  have hK_sub : K ⊆ sq2 u δ := fun w ⟨h0, h1⟩ => ⟨by linarith, by linarith⟩
  have hKm : MeasurableSet K := (sq2_meas_vol u (div_pos hδ (by norm_num))).1
  have hKvol : volume K = 𝒞              (A / 64) :=
    (sq2_meas_vol u (div_pos hδ (by norm_num))).2.trans (congr_arg 𝒞              (by dsimp only [A]; ring))
  obtain ⟨hK_R, hinv_mem, hinv_inj, hinv_det⟩ := inv2_sq2_props hδ hδ8 φ
  let D0 := ∑ a : Fin 5, (avgF 1 u a - avgF (-1) u a) ^ 2
  have hlin : 𝒞              (D0 * (A / 64)) ≤ 𝒞              (6 * A / 2000) := by
    have hpt : ∀ w ∈ K, 𝒞              D0 ≤
        2 * 𝒞              (∑ a : Fin 5, (q0 a (r0 • stereo 1 w) - avgF 1 u a) ^ 2) +
        2 * 𝒞              (∑ a : Fin 5, (q0 a (r0 • stereo (-1) (inv2 w)) - avgF (-1) u a) ^ 2) := by
      intro w hw
      have hRne : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by linarith [(hK_R w hw).1]
      have hst : stereo (-1) (inv2 w) = stereo 1 w := stereo_inv2 w hRne
      rw [hst]
      have hle : D0 ≤ 2 * ∑ a : Fin 5, (q0 a (r0 • stereo 1 w) - avgF 1 u a) ^ 2 +
          2 * ∑ a : Fin 5, (q0 a (r0 • stereo 1 w) - avgF (-1) u a) ^ 2 := by
        dsimp [D0]; rw [𝓍             , 𝓍             , ← 𝓫                     ]
        refine 𝓡                 fun a _ => ?_
        simpa only [show avgF 1 u a - avgF (-1) u a = (q0 a (r0 • stereo 1 w) - avgF (-1) u a) - (q0 a (r0 • stereo 1 w) - avgF 1 u a) by ring, add_comm] using sub_sq_le_two (q0 a (r0 • stereo 1 w) - avgF (-1) u a) (q0 a (r0 • stereo 1 w) - avgF 1 u a)
      refine (𝒴                        hle).trans ?_
      rw [𝓜                  (by positivity) (by positivity),
          𝒱                  (by norm_num), 𝒱                  (by norm_num)]; norm_num
    have hF_m : ∀ sgn : ℝ, Measurable (fun w : Fin 2 → ℝ =>
        𝒞              (∑ a : Fin 5, (q0 a (r0 • stereo sgn w) - avgF sgn u a) ^ 2)) :=
      fun sgn => 𝓋.comp                         (𝓀                     _ fun a _ =>
        (((hq0_m a).comp (Continuous.smul (f := fun _ : Fin 2 → ℝ => r0) continuous_const (stereo_contDiff sgn).continuous).measurable).sub
          measurable_const).pow_const 2)
    have hinv_m : Measurable inv2 := by
      rw [measurable_pi_iff]; intro k; fin_cases k <;> dsimp [inv2] <;>
        exact (measurable_pi_apply _).div (((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2))
    have h1_le : ∫⁻ w in K, 𝒞              (∑ a : Fin 5, (q0 a (r0 • stereo 1 w) - avgF 1 u a) ^ 2) ≤
        𝒞              (A / 2000) := by
      refine (lintegral_mono_set hK_sub).trans ?_
      have hQf : volume (sq2 u δ) < ⊤ := by rw [(hsq_vol u).2]; exact 𝒹                    
      have hint : IntegrableOn (fun w => ∑ a : Fin 5, (q0 a (r0 • stereo 1 w) - avgF 1 u a) ^ 2) (sq2 u δ) :=
        integrable_finsetSum _ fun a _ => Integrable.mono'
          (integrableOn_const hQf.ne (C := (2 + 2 * avgF 1 u a ^ 2)))
          ((((hq0_m a).comp (((stereo_contDiff 1).continuous.const_smul r0)).measurable).sub
            measurable_const).pow_const 2).aestronglyMeasurable
          (by filter_upwards [ae_mono (Measure.restrict_mono (hsq_sub_2 u hu54) le_rfl) hP_ae] with w hw
              rw [𝒩                   (sq_nonneg _)]
              have hsq : q0 a (r0 • stereo 1 w) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hw.2.2 a)
              nlinarith [sq_nonneg (q0 a (r0 • stereo 1 w) + avgF 1 u a)])
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => 𝒰                 fun _ _ => sq_nonneg _)]
      apply 𝒴                       
      have := (mul_lt_mul_of_pos_left (hvarP u hu54) hA)
      rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul] at this; linarith
    have h2_le : ∫⁻ w in K, 𝒞             
        (∑ a : Fin 5, (q0 a (r0 • stereo (-1) (inv2 w)) - avgF (-1) u a) ^ 2) ≤
        2 * 𝒞              (A / 2000) := by
      have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hKm
        (f' := fun w => fderiv ℝ inv2 w)
        (fun w hw => by
          have hR : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by linarith [(hK_R w hw).1]
          have hcd : ContDiffAt ℝ ∞ inv2 w := contDiffAt_inv2 hR
          exact (hcd.differentiableAt inf_ne_zero).hasFDerivAt.hasFDerivWithinAt)
        hinv_inj (fun z => 𝒞              (∑ a : Fin 5, (q0 a (r0 • stereo (-1) z) - avgF (-1) u a) ^ 2))
      have hjac : ∫⁻ w in K, 𝒞              (∑ a : Fin 5, (q0 a (r0 • stereo (-1) (inv2 w)) - avgF (-1) u a) ^ 2) ≤
          2 * ∫⁻ w in K, 𝒞              |(fderiv ℝ inv2 w).det| *
            𝒞              (∑ a : Fin 5, (q0 a (r0 • stereo (-1) (inv2 w)) - avgF (-1) u a) ^ 2) := by
        rw [← lintegral_const_mul' _ _ (by norm_num)]
        refine setLIntegral_mono' hKm fun w hw => ?_
        obtain ⟨L, hLw, hLd⟩ := hinv_det w hw
        have hLeq : L = fderiv ℝ inv2 w := by
          have hK_open : IsOpen K :=
            (isOpen_lt (continuous_abs.comp ((continuous_apply 0).sub continuous_const)) continuous_const).inter
              (isOpen_lt (continuous_abs.comp ((continuous_apply 1).sub continuous_const)) continuous_const)
          exact (hLw.hasFDerivAt (hK_open.mem_nhds hw)).fderiv.symm
        rw [hLeq] at hLd
        rw [← mul_assoc, show (2 : ENNReal) = 𝒞              2 by norm_num, ← 𝒱                  (by norm_num)]
        calc _ = 1 * 𝒞              (∑ a : Fin 5, (q0 a (r0 • stereo (-1) (inv2 w)) - avgF (-1) u a) ^ 2) := (one_mul _).symm
          _ ≤ _ := mul_le_mul_left (by rw [← 𝔈                 ]; exact 𝒴                        (by linarith)) _
      have hQf : volume (sq2 u δ) < ⊤ := by rw [(hsq_vol u).2]; exact 𝒹                    
      have hint : IntegrableOn (fun z => ∑ a : Fin 5, (q0 a (r0 • stereo (-1) z) - avgF (-1) u a) ^ 2) (sq2 u δ) :=
        integrable_finsetSum _ fun a _ => Integrable.mono'
          (integrableOn_const hQf.ne (C := (2 + 2 * avgF (-1) u a ^ 2)))
          ((((hq0_m a).comp (Continuous.smul (f := fun _ : Fin 2 → ℝ => r0) continuous_const (stereo_contDiff (-1)).continuous).measurable).sub
            measurable_const).pow_const 2).aestronglyMeasurable
          (by filter_upwards [ae_mono (Measure.restrict_mono (hsq_sub_2 u hu54) le_rfl) hM_ae] with z hz
              rw [𝒩                   (sq_nonneg _)]
              have hsq : q0 a (r0 • stereo (-1) z) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hz.2.2 a)
              nlinarith [sq_nonneg (q0 a (r0 • stereo (-1) z) + avgF (-1) u a)])
      refine hjac.trans (mul_le_mul_right ?_ 2)
      rw [← hcov]
      refine (lintegral_mono_set ((by rintro _ ⟨w, hw, rfl⟩; exact hinv_mem w hw : inv2 '' K ⊆ sq2 u δ))).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => 𝒰                 fun _ _ => sq_nonneg _)]
      apply 𝒴                       
      have := mul_lt_mul_of_pos_left (hvarM u hu54) hA
      rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul] at this; linarith
    calc 𝒞              (D0 * (A / 64))
        = 𝒞              D0 * volume K := by
            rw [hKvol, 𝒱                  (𝒰                 fun _ _ => sq_nonneg _)]
      _ = ∫⁻ _ in K, 𝒞              D0 := by rw [setLIntegral_const]
      _ ≤ ∫⁻ w in K, (2 * 𝒞              (∑ a : Fin 5, (q0 a (r0 • stereo 1 w) - avgF 1 u a) ^ 2) +
            2 * 𝒞              (∑ a : Fin 5, (q0 a (r0 • stereo (-1) (inv2 w)) - avgF (-1) u a) ^ 2)) :=
          setLIntegral_mono' hKm hpt
      _ = 2 * (∫⁻ w in K, 𝒞              (∑ a : Fin 5, (q0 a (r0 • stereo 1 w) - avgF 1 u a) ^ 2)) +
          2 * (∫⁻ w in K, 𝒞              (∑ a : Fin 5, (q0 a (r0 • stereo (-1) (inv2 w)) - avgF (-1) u a) ^ 2)) := by
          rw [lintegral_add_left ((hF_m 1).const_mul 2),
              lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2 * 𝒞              (A / 2000) + 2 * (2 * 𝒞              (A / 2000)) :=
          add_le_add (mul_le_mul_right h1_le 2) (mul_le_mul_right h2_le 2)
      _ = 𝒞              (6 * A / 2000) := by
          rw [← mul_assoc, show (2 : ENNReal) * 2 = 4 by norm_num,
              show (2 : ENNReal) = 𝒞              2 by norm_num,
              show (4 : ENNReal) = 𝒞              4 by norm_num,
              ← 𝒱                  (by norm_num), ← 𝒱                  (by norm_num),
              ← 𝓜                  (by positivity) (by positivity)]
          congr 1; ring
  have hreal : D0 * (A / 64) ≤ 6 * A / 2000 :=
    (𝔗                            (by positivity)).mp hlin
  have : D0 ≤ 6 * 64 / 2000 := by
    have h1 : A * (D0 / 64) ≤ A * (6 / 2000) := by linarith
    have h2 := le_of_mul_le_mul_left h1 hA; linarith
  linarith

theorem exists_hemisphere_normal_sections
    {Q : (Fin 3 → ℝ) → Matrix (Fin 5) (Fin 5) ℝ}
    (hQ : IsW12NormalSection (show (3 : ℕ) ≤ 5 by omega) Q)
    (hiso : ∀ᵐ x ∂(diskMeasure 3),
      IsPositiveIsometricSum (show (3 : ℕ) ≤ 5 by omega)
        (1 : Matrix (Fin 5) (Fin 5) ℝ) (coneJ x) (Q x)) :
    ∃ (sP sM : (Fin 2 → ℝ) → Fin 5 → ℝ),
      ContinuousOn sP (cdisk2 1) ∧ ContinuousOn sM (cdisk2 1) ∧
      (∀ u ∈ cdisk2 1, ∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo 1 u) a i * sP u a = 0) ∧
      (∀ u ∈ cdisk2 1, ∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo (-1) u) a i * sM u a = 0) ∧
      (∀ u ∈ cdisk2 1, 1 / 2 < ∑ a : Fin 5, sP u a ^ 2 ∧ ∑ a : Fin 5, sP u a ^ 2 ≤ 2) ∧
      (∀ u ∈ cdisk2 1, 1 / 2 < ∑ a : Fin 5, sM u a ^ 2 ∧ ∑ a : Fin 5, sM u a ^ 2 ≤ 2) ∧
      (∀ φ : ℝ, 0 < ∑ a : Fin 5,
        sP ![𝒢        φ, 𝒜        φ] a * sM ![𝒢        φ, 𝒜        φ] a) := by
  obtain ⟨r0, q0, GP, GM, _, hq0_m,
    ⟨hP_ae, hGP_int, hGP_nn, hP_poin⟩,
    ⟨hM_ae, hGM_int, hGM_nn, hM_poin⟩⟩ := exists_good_stereo_slice hQ hiso
  have hD2_m : MeasurableSet (disk2 2) :=
    (isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
      continuous_const).measurableSet
  obtain ⟨κP, hκP, hGP_sm⟩ :=
    exists_measure_lt_setIntegral_lt hD2_m hGP_nn hGP_int (show (0 : ℝ) < 1 / (2000 * 768) by norm_num)
  obtain ⟨κM, hκM, hGM_sm⟩ :=
    exists_measure_lt_setIntegral_lt hD2_m hGM_nn hGM_int (show (0 : ℝ) < 1 / (2000 * 768) by norm_num)
  have hcd32_cpct : IsCompact (cdisk2 (3 / 2)) := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const) ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨2, fun w hw => ?_⟩
    have hw' : w 0 ^ 2 + w 1 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    have hw0 : 0 ≤ w 0 ^ 2 := sq_nonneg (w 0)
    have hw1 : 0 ≤ w 1 ^ 2 := sq_nonneg (w 1)
    intro k; fin_cases k <;> (dsimp; rw [abs_le]; constructor <;> nlinarith)
  have hJst_uc : ∀ sgn : ℝ, sgn ^ 2 = 1 → ∃ δJ > (0 : ℝ),
      ∀ u ∈ cdisk2 (3 / 2), ∀ w ∈ cdisk2 (3 / 2), dist w u < δJ →
        ∀ a i, |coneJ (stereo sgn w) a i - coneJ (stereo sgn u) a i| < 1 / 200 := fun sgn hs => by
    have hc : ContinuousOn (fun u => coneJ (stereo sgn u)) (cdisk2 (3 / 2)) :=
      continuousOn_coneJ.comp (stereo_contDiff sgn).continuous.continuousOn
        (fun u _ => stereo_ne_zero hs u)
    have hpt : ∀ p : Fin 5 × Fin 3, ∃ d > (0 : ℝ),
        ∀ u ∈ cdisk2 (3 / 2), ∀ w ∈ cdisk2 (3 / 2), dist w u < d →
          |coneJ (stereo sgn w) p.1 p.2 - coneJ (stereo sgn u) p.1 p.2| < 1 / 200 := fun p => by
      have hcp : ContinuousOn (fun u => coneJ (stereo sgn u) p.1 p.2) (cdisk2 (3 / 2)) :=
        (continuous_apply p.2).comp_continuousOn ((continuous_apply p.1).comp_continuousOn hc)
      obtain ⟨d, hd, huc⟩ := Metric.uniformContinuousOn_iff.mp
        (hcd32_cpct.uniformContinuousOn_of_continuous hcp) (1 / 200) (by norm_num)
      exact ⟨d, hd, fun u hu w hw h => by simpa [𝒻           ] using huc w hw u hu h⟩
    choose df hdf_pos hdf using hpt
    refine ⟨𝓉.inf'           𝕱                    df,
      (𝕼                  _).mpr (fun p _ => hdf_pos p),
      fun u hu w hw hd a i => hdf (a, i) u hu w hw
        (hd.trans_le (𝕾              df (𝓒               (a, i))))⟩
  obtain ⟨δJP, hδJP, hucP⟩ := hJst_uc 1 (by norm_num)
  obtain ⟨δJM, hδJM, hucM⟩ := hJst_uc (-1) (by norm_num)
  let δ : ℝ := (1 / 2) * min (1 / 8)
    (min (𝒥         (κP / 4)) (min (𝒥         (κM / 4)) (min δJP δJM)))
  have hmin_pos : 0 < min (1 / 8 : ℝ)
      (min (𝒥         (κP / 4)) (min (𝒥         (κM / 4)) (min δJP δJM))) :=
    lt_min (by norm_num) (lt_min (𝒾.mpr             (by positivity))
      (lt_min (𝒾.mpr             (by positivity)) (lt_min hδJP hδJM)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt_min : δ < min (1 / 8 : ℝ)
      (min (𝒥         (κP / 4)) (min (𝒥         (κM / 4)) (min δJP δJM))) := by
    dsimp [δ]; linarith
  have hδ8 : δ < 1 / 8 := hδ_lt_min.trans_le (min_le_left _ _)
  have hδκP : δ < 𝒥         (κP / 4) := hδ_lt_min.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδκM : δ < 𝒥         (κM / 4) :=
    hδ_lt_min.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδJP_lt : δ < δJP :=
    hδ_lt_min.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδJM_lt : δ < δJM :=
    hδ_lt_min.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let A : ℝ := 4 * δ ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hA_le_P : A ≤ κP := by
    have : δ ^ 2 ≤ κP / 4 := by
      calc δ ^ 2 ≤ 𝒥         (κP / 4) ^ 2 := pow_le_pow_left₀ hδ.le hδκP.le 2
        _ = κP / 4 := 𝒿            (by positivity)
    dsimp [A]; linarith
  have hA_le_M : A ≤ κM := by
    have : δ ^ 2 ≤ κM / 4 := by
      calc δ ^ 2 ≤ 𝒥         (κM / 4) ^ 2 := pow_le_pow_left₀ hδ.le hδκM.le 2
        _ = κM / 4 := 𝒿            (by positivity)
    dsimp [A]; linarith
  have hsq_vol : ∀ u : Fin 2 → ℝ, MeasurableSet (sq2 u δ) ∧ volume (sq2 u δ) = 𝒞              A :=
    fun u => sq2_meas_vol u hδ
  have hsq_sub_2 : ∀ u ∈ cdisk2 (5 / 4), sq2 u δ ⊆ disk2 2 := fun u hu w hw => by
    have hu' : u 0 ^ 2 + u 1 ^ 2 ≤ (5 / 4) ^ 2 := hu
    have d0 : (w 0 - u 0) ^ 2 < (1 / 8) ^ 2 := by have := abs_lt.mp hw.1; nlinarith
    have d1 : (w 1 - u 1) ^ 2 < (1 / 8) ^ 2 := by have := abs_lt.mp hw.2; nlinarith
    change w 0 ^ 2 + w 1 ^ 2 < 2 ^ 2
    nlinarith [sq_nonneg (u 0 - 3 * (w 0 - u 0)), sq_nonneg (u 1 - 3 * (w 1 - u 1))]
  let avgF : ℝ → (Fin 2 → ℝ) → Fin 5 → ℝ := fun sgn u a =>
    A⁻¹ * ∫ w in sq2 u δ, q0 a (r0 • stereo sgn w)
  let secF : ℝ → (Fin 2 → ℝ) → Fin 5 → ℝ := fun sgn u a =>
    avgF sgn u a - ∑ i : Fin 3, (∑ b : Fin 5, coneJ (stereo sgn u) b i * avgF sgn u b) *
      coneJ (stereo sgn u) a i
  have hvarP : ∀ u ∈ cdisk2 (5 / 4),
      A⁻¹ * ∫ w in sq2 u δ, ∑ a : Fin 5, (q0 a (r0 • stereo 1 w) - avgF 1 u a) ^ 2 < 1 / 2000 :=
    fun u hu => (hP_poin u δ hu hδ (by linarith)).trans_lt (by
      have := hGP_sm (sq2 u δ) (hsq_sub_2 u hu) (hsq_vol u).1
        ((hsq_vol u).2.trans_le (𝒴                        hA_le_P))
      linarith)
  have hvarM : ∀ u ∈ cdisk2 (5 / 4),
      A⁻¹ * ∫ w in sq2 u δ, ∑ a : Fin 5, (q0 a (r0 • stereo (-1) w) - avgF (-1) u a) ^ 2 < 1 / 2000 :=
    fun u hu => (hM_poin u δ hu hδ (by linarith)).trans_lt (by
      have := hGM_sm (sq2 u δ) (hsq_sub_2 u hu) (hsq_vol u).1
        ((hsq_vol u).2.trans_le (𝒴                        hA_le_M))
      linarith)
  obtain ⟨hcP, hoP, hnP, hdP⟩ := stereo_sec_props hδ hδ8 hq0_m 1 (by norm_num) hP_ae hvarP
    (fun u hu w hw hd => hucP u hu w hw (hd.trans hδJP_lt))
  obtain ⟨hcM, hoM, hnM, hdM⟩ := stereo_sec_props hδ hδ8 hq0_m (-1) (by norm_num) hM_ae hvarM
    (fun u hu w hw hd => hucM u hu w hw (hd.trans hδJM_lt))
  refine ⟨secF 1, secF (-1), hcP, hcM, hoP, hoM, hnP, hnM, fun φ => ?_⟩
  let u : Fin 2 → ℝ := ![𝒢        φ, 𝒜        φ]
  have hu_norm : u 0 ^ 2 + u 1 ^ 2 = 1 := 𝒷                      φ
  have hu1 : u ∈ cdisk2 1 := by change u 0 ^ 2 + u 1 ^ 2 ≤ 1 ^ 2; linarith
  have hu54 : u ∈ cdisk2 (5 / 4) := by change u 0 ^ 2 + u 1 ^ 2 ≤ (5 / 4) ^ 2; linarith
  have havg_close : ∑ a : Fin 5, (avgF 1 u a - avgF (-1) u a) ^ 2 < 1 / 4 :=
    equator_avg_close hδ hδ8 hq0_m hP_ae hM_ae hsq_vol hsq_sub_2 hvarP hvarM φ
  have hsec_close : ∑ a : Fin 5, (secF 1 u a - secF (-1) u a) ^ 2 < 1 := by
    have h3 : ∑ a : Fin 5, (secF 1 u a - secF (-1) u a) ^ 2 ≤
        3 * (∑ a : Fin 5, (secF 1 u a - avgF 1 u a) ^ 2) +
        3 * (∑ a : Fin 5, (avgF 1 u a - avgF (-1) u a) ^ 2) +
        3 * (∑ a : Fin 5, (secF (-1) u a - avgF (-1) u a) ^ 2) := by
      simp_rw [𝓍             , ← 𝓫                     ]
      refine 𝓡                 fun a _ => ?_
      set x1 := secF 1 u a - avgF 1 u a
      set x2 := avgF 1 u a - avgF (-1) u a
      set x3 := avgF (-1) u a - secF (-1) u a
      have : secF 1 u a - secF (-1) u a = x1 + x2 + x3 := by dsimp [x1, x2, x3]; ring
      have : (secF (-1) u a - avgF (-1) u a) ^ 2 = x3 ^ 2 := by dsimp [x3]; ring
      nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x2 - x3), sq_nonneg (x3 - x1)]
    linarith [hdP u hu1, hdM u hu1, havg_close]
  have hid : 2 * (∑ a : Fin 5, secF 1 u a * secF (-1) u a) =
      (∑ a : Fin 5, secF 1 u a ^ 2) + (∑ a : Fin 5, secF (-1) u a ^ 2) -
      (∑ a : Fin 5, (secF 1 u a - secF (-1) u a) ^ 2) := by
    rw [𝓍             , ← 𝓫                     , ← 𝓢                     ]
    exact 𝓂                rfl fun a _ => by ring
  linarith [(hnP u hu1).1, (hnM u hu1).1, hsec_close]

/-! ### Section 4: Global normal frame, elementary winding number, and Euler-number contradiction -/

def merW2 (θ : ℝ) : Fin 5 → ℝ :=
  let s := 𝒜        θ
  ![0, -(s ^ 3 / 2), 0, 𝒥         (uP (s ^ 2)), 0]

def merLam (θ : ℝ) : ℝ := 𝒢        θ * 𝒥         (tfP (𝒜        θ ^ 2))
def merMu (θ : ℝ) : ℝ := 𝒜        θ ^ 3 * gP (𝒜        θ ^ 2) / 𝒥         (uP (𝒜        θ ^ 2))

def merN1 (θ : ℝ) : Fin 5 → ℝ :=
  ![merE0 θ 2 * merPhat θ 4 - merE0 θ 4 * merPhat θ 2, 0,
    merE0 θ 4 * merPhat θ 0 - merE0 θ 0 * merPhat θ 4, 0,
    merE0 θ 0 * merPhat θ 2 - merE0 θ 2 * merPhat θ 0]

def merN2 (θ : ℝ) : Fin 5 → ℝ := fun a => -merMu θ * merPhat θ a + merLam θ * merW2 θ a

def frameN1 (θ φ : ℝ) : Fin 5 → ℝ :=
  rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ)) (merN1 θ)

def frameN2 (θ φ : ℝ) : Fin 5 → ℝ :=
  rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ)) (merN2 θ)

lemma full_frame_orthonormal {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    let B : Fin 5 → Fin 5 → ℝ := fun k =>
      rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ))
        ((![merE0 θ, merE1 θ, merE2 θ, merN1 θ, merN2 θ] : Fin 5 → Fin 5 → ℝ) k)
    ∀ k l : Fin 5, (∑ a : Fin 5, B k a * B l a) = if k = l then 1 else 0 := by
  intro B k l
  simp only [B, dot5_rot5]
  have hs : 0 < 𝒜        θ := 𝒽                            hθ.1 hθ.2
  have ht0 : 0 ≤ 𝒜        θ ^ 2 := sq_nonneg _
  have ht1 : 𝒜        θ ^ 2 ≤ 1 := 𝓊                  θ
  have hu : 0 < uP (𝒜        θ ^ 2) := by linarith [(uP_bounds ht0 ht1).1]
  have hv : 0 < vP (𝒜        θ ^ 2) := by linarith [(vP_bounds ht0 ht1).1]
  have htf : 0 < tfP (𝒜        θ ^ 2) := by linarith [tfP_pos ht0 ht1]
  have hq : 0 ≤ qP (𝒜        θ ^ 2) := by linarith [(qP_bounds ht0 ht1).1]
  have hsu0 : 𝒥         (uP (𝒜        θ ^ 2)) ≠ 0 := (𝒾.mpr             hu).ne'
  have hsv0 : 𝒥         (vP (𝒜        θ ^ 2)) ≠ 0 := (𝒾.mpr             hv).ne'
  have hstf0 : 𝒥         (tfP (𝒜        θ ^ 2)) ≠ 0 := (𝒾.mpr             htf).ne'
  have he0_norm : merE0 θ 0 ^ 2 + merE0 θ 2 ^ 2 + merE0 θ 4 ^ 2 = 1 := by
    have := merE_orthonormal hθ 0 0
    simpa [Fin.sum_univ_five, merE0, sq] using this
  have hph_norm : merPhat θ 0 ^ 2 + merPhat θ 2 ^ 2 + merPhat θ 4 ^ 2 = 1 := by
    dsimp [merPhat]
    simp only [div_pow, mul_pow, 𝒿            hu.le, 𝒿            hv.le, 𝒿            htf.le]
    have : (1 - (𝒜        θ ^ 2) ^ 3) ^ 2 / (uP (𝒜        θ ^ 2) * tfP (𝒜        θ ^ 2)) +
        (𝒜        θ ^ 3) ^ 2 / tfP (𝒜        θ ^ 2) +
        (-(𝒜        θ * (1 - 3 * (𝒜        θ ^ 2) ^ 3 / 4))) ^ 2 /
          (vP (𝒜        θ ^ 2) * tfP (𝒜        θ ^ 2)) =
        tfP (𝒜        θ ^ 2) / tfP (𝒜        θ ^ 2) := by
      unfold tfP; field_simp [hu.ne', hv.ne', htf.ne']
    rw [this, div_self htf.ne']
  have he0_ph : merE0 θ 0 * merPhat θ 0 + merE0 θ 2 * merPhat θ 2 + merE0 θ 4 * merPhat θ 4 = 0 := by
    dsimp [merE0, merPhat]; field_simp [hsu0, hsv0, hstf0]; ring
  have hw2_norm : merW2 θ 1 ^ 2 + merW2 θ 3 ^ 2 = 1 := by
    dsimp [merW2]; rw [𝒿            hu.le]; unfold uP; ring
  have he2_w2 : merE2 θ 1 * merW2 θ 1 + merE2 θ 3 * merW2 θ 3 = 0 := by dsimp [merE2, merW2]; ring
  have he1_decomp : ∀ a, merE1 θ a = merLam θ * merPhat θ a + merMu θ * merW2 θ a := by
    intro a; fin_cases a <;> dsimp [merE1, merLam, merPhat, merMu, merW2]
    · field_simp [hsu0, hstf0]; ring
    · ring
    · field_simp [hstf0]; ring
    · field_simp [hsu0]; ring
    · field_simp [hsv0, hstf0]; ring
  have hlm_norm : merLam θ ^ 2 + merMu θ ^ 2 = 1 := by
    dsimp [merLam, merMu]
    rw [mul_pow, div_pow, mul_pow, 𝒿            htf.le, 𝒿            hu.le,
        show gP (𝒜        θ ^ 2) ^ 2 = qP (𝒜        θ ^ 2) / vP (𝒜        θ ^ 2) from
          𝒿            (div_nonneg hq hv.le),
        show 𝒢        θ ^ 2 = 1 - 𝒜        θ ^ 2 by linarith [𝓘                      θ]]
    have hid := tfP_identity ht0 ht1
    have : (𝒜        θ ^ 3) ^ 2 * (qP (𝒜        θ ^ 2) / vP (𝒜        θ ^ 2)) / uP (𝒜        θ ^ 2) =
        (𝒜        θ ^ 2) ^ 3 * qP (𝒜        θ ^ 2) / (uP (𝒜        θ ^ 2) * vP (𝒜        θ ^ 2)) := by
      field_simp [hu.ne', hv.ne']
    linarith
  have hn1_norm : ∑ a : Fin 5, merN1 θ a * merN1 θ a = 1 := by
    simp only [Fin.sum_univ_five, merN1]; dsimp
    linear_combination (merPhat θ 0 ^ 2 + merPhat θ 2 ^ 2 + merPhat θ 4 ^ 2) * he0_norm +
      hph_norm - (merE0 θ 0 * merPhat θ 0 + merE0 θ 2 * merPhat θ 2 + merE0 θ 4 * merPhat θ 4) * he0_ph
  have hE := merE_orthonormal hθ
  have hdot_even_odd : ∀ (u : Fin 5 → ℝ), u 1 = 0 → u 3 = 0 →
      (∑ a : Fin 5, u a * merW2 θ a = 0) ∧ (∑ a : Fin 5, u a * merE2 θ a = 0) :=
    fun u h1 h3 => ⟨by simp [Fin.sum_univ_five, merW2, h1, h3], by simp [Fin.sum_univ_five, merE2, h1, h3]⟩
  have hn1_orth_e0 : ∑ a : Fin 5, merE0 θ a * merN1 θ a = 0 := by
    simp [Fin.sum_univ_five, merN1, merE0]; ring
  have hn1_orth_ph : ∑ a : Fin 5, merPhat θ a * merN1 θ a = 0 := by
    simp [Fin.sum_univ_five, merN1, merPhat]; ring
  have hn1_orth_e1 : ∑ a : Fin 5, merE1 θ a * merN1 θ a = 0 := by
    simp_rw [he1_decomp]; simp [Fin.sum_univ_five, merN1, merW2]
    have := hn1_orth_ph; simp [Fin.sum_univ_five, merN1] at this; linear_combination merLam θ * this
  have hn1_orth_n2 : ∑ a : Fin 5, merN1 θ a * merN2 θ a = 0 := by
    simp [Fin.sum_univ_five, merN1, merN2, merW2]
    have := hn1_orth_ph; simp [Fin.sum_univ_five, merN1] at this; linear_combination -merMu θ * this
  have he0_orth_n2 : ∑ a : Fin 5, merE0 θ a * merN2 θ a = 0 := by
    simp [Fin.sum_univ_five, merE0, merN2, merPhat, merW2]
    dsimp [merE0, merPhat] at he0_ph; linear_combination -merMu θ * he0_ph
  have he2_orth_n2 : ∑ a : Fin 5, merE2 θ a * merN2 θ a = 0 := by
    simp only [Fin.sum_univ_five, merN2, merE2, merPhat]; dsimp
    dsimp [merE2] at he2_w2; linear_combination merLam θ * he2_w2
  have he1_orth_n2 : ∑ a : Fin 5, merE1 θ a * merN2 θ a = 0 := by
    simp_rw [he1_decomp]; simp [Fin.sum_univ_five, merN2, merPhat, merW2]
    dsimp [merPhat, merW2] at hph_norm hw2_norm
    linear_combination -merLam θ * merMu θ * hph_norm + merLam θ * merMu θ * hw2_norm
  have hn2_norm : ∑ a : Fin 5, merN2 θ a * merN2 θ a = 1 := by
    simp [Fin.sum_univ_five, merN2, merPhat, merW2]
    dsimp [merPhat, merW2] at hph_norm hw2_norm
    linear_combination merMu θ ^ 2 * hph_norm + merLam θ ^ 2 * hw2_norm + hlm_norm
  have hsym : ∀ u v : Fin 5 → ℝ, (∑ a, u a * v a) = ∑ a, v a * u a :=
    fun u v => 𝓂                rfl fun a _ => mul_comm _ _
  fin_cases k <;> fin_cases l <;>
    (simp only [Fin.isValue, 𝒲                   , 𝒳                  , 𝓌              ,
       ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq])
  · exact hE 0 0
  · exact hE 0 1
  · exact hE 0 2
  · exact hn1_orth_e0
  · exact he0_orth_n2
  · exact hE 1 0
  · exact hE 1 1
  · exact hE 1 2
  · exact hn1_orth_e1
  · exact he1_orth_n2
  · exact hE 2 0
  · exact hE 2 1
  · exact hE 2 2
  · rw [hsym]; exact (hdot_even_odd _ rfl rfl).2
  · exact he2_orth_n2
  · rw [hsym]; exact hn1_orth_e0
  · rw [hsym]; exact hn1_orth_e1
  · exact (hdot_even_odd _ rfl rfl).2
  · exact hn1_norm
  · exact hn1_orth_n2
  · rw [hsym]; exact he0_orth_n2
  · rw [hsym]; exact he1_orth_n2
  · rw [hsym]; exact he2_orth_n2
  · rw [hsym]; exact hn1_orth_n2
  · exact hn2_norm

/-- Parseval identity on the 2D normal plane `col(coneJ (sphPt 1 θ φ))⊥`. -/
lemma normal_parseval {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) {v w : Fin 5 → ℝ}
    (hv : ∀ i : Fin 3, ∑ a : Fin 5, coneJ (sphPt 1 θ φ) a i * v a = 0) :
    (∑ a, v a * frameN1 θ φ a) * (∑ a, w a * frameN1 θ φ a) +
    (∑ a, v a * frameN2 θ φ a) * (∑ a, w a * frameN2 θ φ a) = ∑ a, v a * w a := by
  let B : Fin 5 → Fin 5 → ℝ := fun k =>
    rot5 (φ + alphaF (𝒢        θ)) (2 * φ + betaF (𝒢        θ))
      ((![merE0 θ, merE1 θ, merE2 θ, merN1 θ, merN2 θ] : Fin 5 → Fin 5 → ℝ) k)
  let M : Matrix (Fin 5) (Fin 5) ℝ := fun a k => B k a
  have hMtM : Mᵀ * M = 1 := by
    ext k l; simp only [𝓆               , 𝓏                     , 𝓠               ]
    exact full_frame_orthonormal hθ φ k l
  have hMMt : M * Mᵀ = 1 := mul_eq_one_comm.mp hMtM
  obtain ⟨m0, m1, m2⟩ := coneJ_mulVec_sph zero_lt_one hθ φ
  have hv_col : ∀ u : Fin 3 → ℝ, ∑ a : Fin 5, ((coneJ (sphPt 1 θ φ)).mulVec u) a * v a = 0 := fun u => by
    simp only [𝓣            , dotProduct, Fin.sum_univ_three, add_mul, 𝓫                     ]
    have : ∀ i : Fin 3, ∑ a : Fin 5, coneJ (sphPt 1 θ φ) a i * u i * v a =
        u i * ∑ a : Fin 5, coneJ (sphPt 1 θ φ) a i * v a := fun i => by
      rw [𝓍             ]; exact 𝓂                rfl fun a _ => by ring
    rw [this 0, this 1, this 2, hv 0, hv 1, hv 2]; ring
  have hv0 : ∑ a, v a * B 0 a = 0 := by
    have := hv_col ![𝒜        θ * 𝒢        φ, 𝒜        θ * 𝒜        φ, 𝒢        θ]
    rw [m0] at this; simpa [B, mul_comm] using this
  have hv1 : ∑ a, v a * B 1 a = 0 := by
    have := hv_col ![𝒢        θ * 𝒢        φ, 𝒢        θ * 𝒜        φ, -𝒜        θ]
    rw [m1] at this; simpa [B, mul_comm] using this
  have hv2 : ∑ a, v a * B 2 a = 0 := by
    have := hv_col ![-𝒜        φ, 𝒢        φ, 0]
    rw [m2] at this; simpa [B, mul_comm] using this
  have hfull : ∑ k : Fin 5, (∑ a, v a * B k a) * (∑ b, w b * B k b) = ∑ a, v a * w a := by
    calc ∑ k : Fin 5, (∑ a, v a * B k a) * (∑ b, w b * B k b)
        = ∑ a : Fin 5, ∑ b : Fin 5, v a * w b * ((M * Mᵀ) a b) := by
          simp only [𝓆               , 𝓏                     ]
          calc ∑ k : Fin 5, (∑ a, v a * B k a) * ∑ b, w b * B k b
              = ∑ k : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, (v a * B k a) * (w b * B k b) :=
                𝓂                rfl fun k _ => by
                  rw [𝕳             ]; exact 𝓂                rfl fun a _ => 𝓍              _ _ _
            _ = ∑ a : Fin 5, ∑ k : Fin 5, ∑ b : Fin 5, (v a * B k a) * (w b * B k b) := 𝔀              
            _ = ∑ a : Fin 5, ∑ b : Fin 5, v a * w b * ∑ k : Fin 5, M a k * M b k :=
                𝓂                rfl fun a _ => 𝔀.trans              
                  (𝓂                rfl fun b _ => by
                    rw [𝓍             ]; exact 𝓂                rfl fun k _ => by dsimp [M]; ring)
      _ = ∑ a, v a * w a := by simp [hMMt, 𝓠               ]
  rw [Fin.sum_univ_five, hv0, hv1, hv2] at hfull
  simpa [B, frameN1, frameN2] using hfull

lemma continuousOn_merN :
    ContinuousOn merN1 (Ioo 0 Real.pi) ∧ ContinuousOn merN2 (Ioo 0 Real.pi) ∧
    Tendsto merN1 (𝓝[>] 0) (𝓝 ![0, 0, 1, 0, 0]) ∧
    Tendsto merN2 (𝓝[>] 0) (𝓝 ![0, 0, 0, 1, 0]) ∧
    Tendsto merN1 (𝓝[<] Real.pi) (𝓝 ![0, 0, 1, 0, 0]) ∧
    Tendsto merN2 (𝓝[<] Real.pi) (𝓝 ![0, 0, 0, -1, 0]) := by
  have hu_pos : ∀ θ : ℝ, 0 < uP (𝒜        θ ^ 2) := fun θ =>
    by linarith [(uP_bounds (sq_nonneg _) (𝓊                  θ)).1]
  have hv_pos : ∀ θ : ℝ, 0 < vP (𝒜        θ ^ 2) := fun θ =>
    by linarith [(vP_bounds (sq_nonneg _) (𝓊                  θ)).1]
  have htf_pos : ∀ θ : ℝ, 0 < tfP (𝒜        θ ^ 2) := fun θ =>
    by linarith [tfP_pos (sq_nonneg _) (𝓊                  θ)]
  have hgp_c : Continuous (fun θ => gP (𝒜        θ ^ 2)) := by
    rw [continuous_iff_continuousAt]; intro θ
    exact (contDiffOn_gP.continuousOn.continuousAt (isOpen_Ioo.mem_nhds
      ⟨by linarith [sq_nonneg (𝒜        θ)], by linarith [𝓊                  θ]⟩)).comp
      (𝒬.pow                   2).continuousAt
  have hu_c : Continuous (fun θ => uP (𝒜        θ ^ 2)) := contDiff_uP.continuous.comp (𝒬.pow                   2)
  have hv_c : Continuous (fun θ => vP (𝒜        θ ^ 2)) := contDiff_vP.continuous.comp (𝒬.pow                   2)
  have htf_c : Continuous (fun θ => tfP (𝒜        θ ^ 2)) := by
    unfold tfP
    exact ((((continuous_const.sub ((𝒬.pow                   2).pow 3)).pow 2).div hu_c fun θ => (hu_pos θ).ne').add
      ((𝒬.pow                   2).pow 3)).add
      (((𝒬.pow                   2).mul
        ((continuous_const.sub (((𝒬.pow                   2).pow 3).const_mul 3 |>.div_const 4)).pow 2)).div
        hv_c fun θ => (hv_pos θ).ne')
  have he0_c : Continuous merE0 := by
    rw [continuous_pi_iff]; intro a; fin_cases a <;> dsimp [merE0]
    · exact 𝒬.mul                   (𝒸.comp                    hu_c)
    · exact continuous_const
    · exact ((𝒬.pow                   2).pow 2).div_const 4
    · exact continuous_const
    · exact 𝒸.comp                    hv_c
  have hph_c : Continuous merPhat := by
    rw [continuous_pi_iff]; intro a; fin_cases a <;> dsimp [merPhat]
    · exact (continuous_const.sub ((𝒬.pow                   2).pow 3)).div
        ((𝒸.comp                    hu_c).mul (𝒸.comp                    htf_c))
        fun θ => mul_ne_zero (𝒾.mpr             (hu_pos θ)).ne' (𝒾.mpr             (htf_pos θ)).ne'
    · exact continuous_const
    · exact (𝒬.pow                   3).div (𝒸.comp                    htf_c)
        fun θ => (𝒾.mpr             (htf_pos θ)).ne'
    · exact continuous_const
    · exact (𝒬.mul                   (continuous_const.sub (((𝒬.pow                   2).pow 3).const_mul 3 |>.div_const 4))).neg.div
        ((𝒸.comp                    hv_c).mul (𝒸.comp                    htf_c))
        fun θ => mul_ne_zero (𝒾.mpr             (hv_pos θ)).ne' (𝒾.mpr             (htf_pos θ)).ne'
  have hw2_c : Continuous merW2 := by
    rw [continuous_pi_iff]; intro a; fin_cases a <;> dsimp [merW2]
    · exact continuous_const
    · exact ((𝒬.pow                   3).div_const 2).neg
    · exact continuous_const
    · exact 𝒸.comp                    hu_c
    · exact continuous_const
  have hn1_c : Continuous merN1 := by
    rw [continuous_pi_iff]; intro a; fin_cases a <;> dsimp [merN1] <;>
      first | exact continuous_const |
        exact (((continuous_apply _).comp he0_c).mul ((continuous_apply _).comp hph_c)).sub
              (((continuous_apply _).comp he0_c).mul ((continuous_apply _).comp hph_c))
  have hlam_c : Continuous merLam := 𝓃.mul                   (𝒸.comp                    htf_c)
  have hmu_c : Continuous merMu :=
    ((𝒬.pow                   3).mul hgp_c).div (𝒸.comp                    hu_c)
      fun θ => (𝒾.mpr             (hu_pos θ)).ne'
  have hn2_c : Continuous merN2 := by
    rw [continuous_pi_iff]; intro a
    exact (hmu_c.neg.mul ((continuous_apply a).comp hph_c)).add
      (hlam_c.mul ((continuous_apply a).comp hw2_c))
  have hval : merN1 0 = ![0, 0, 1, 0, 0] ∧ merN2 0 = ![0, 0, 0, 1, 0] ∧
      merN1 Real.pi = ![0, 0, 1, 0, 0] ∧ merN2 Real.pi = ![0, 0, 0, -1, 0] := by
    have hu0 : uP 0 = 1 := by unfold uP; norm_num
    have hv0 : vP 0 = 1 := by unfold vP; norm_num
    have htf0 : tfP 0 = 1 := by unfold tfP; rw [hu0, hv0]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext a; fin_cases a <;>
      simp [merN1, merN2, merE0, merPhat, merW2, merLam, merMu, hu0, hv0, htf0])
  exact ⟨hn1_c.continuousOn, hn2_c.continuousOn,
    hval.1 ▸ hn1_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    hval.2.1 ▸ hn2_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    hval.2.2.1 ▸ hn1_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    hval.2.2.2 ▸ hn2_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

lemma stereo1_tan_half {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2 + 1 / 4)) (φ : ℝ) :
    stereo 1 ![𝓅        (θ / 2) * 𝒢        φ, 𝓅        (θ / 2) * 𝒜        φ] = sphPt 1 θ φ := by
  have hcos : 0 < 𝒢        (θ / 2) := 𝔥                      
    ⟨by linarith [hθ.1, 𝓲          ], by linarith [hθ.2, 𝖌               ]⟩
  have ht2 : (𝓅        (θ / 2) * 𝒢        φ) ^ 2 + (𝓅        (θ / 2) * 𝒜        φ) ^ 2 =
      𝓅        (θ / 2) ^ 2 := by
    linear_combination 𝓅        (θ / 2) ^ 2 * 𝒷                      φ
  have h1t : 1 + 𝓅        (θ / 2) ^ 2 = 1 / 𝒢        (θ / 2) ^ 2 := by
    rw [𝓪                      ]; field_simp [hcos.ne']
    linear_combination 𝒷                      (θ / 2)
  have hsh : 𝒜        θ = 2 * 𝒜        (θ / 2) * 𝒢        (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]; exact 𝔘                (θ / 2)
  have hch : 𝒢        θ = 𝒢        (θ / 2) ^ 2 - 𝒜        (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]; exact 𝔑                 (θ / 2)
  ext k; fin_cases k <;> dsimp [stereo, sphPt]
  · rw [show 1 + (𝓅        (θ / 2) * 𝒢        φ) ^ 2 + (𝓅        (θ / 2) * 𝒜        φ) ^ 2 =
      1 / 𝒢        (θ / 2) ^ 2 by linarith, 𝓪                      , hsh]
    field_simp [hcos.ne']
  · rw [show 1 + (𝓅        (θ / 2) * 𝒢        φ) ^ 2 + (𝓅        (θ / 2) * 𝒜        φ) ^ 2 =
      1 / 𝒢        (θ / 2) ^ 2 by linarith, 𝓪                      , hsh]
    field_simp [hcos.ne']
  · rw [show 1 + (𝓅        (θ / 2) * 𝒢        φ) ^ 2 + (𝓅        (θ / 2) * 𝒜        φ) ^ 2 =
      1 / 𝒢        (θ / 2) ^ 2 by linarith,
      show 1 - (𝓅        (θ / 2) * 𝒢        φ) ^ 2 - (𝓅        (θ / 2) * 𝒜        φ) ^ 2 =
      1 - 𝓅        (θ / 2) ^ 2 by linarith, 𝓪                      , hch]
    field_simp [hcos.ne']

lemma stereoM1_cot_half {θ : ℝ} (hθ : θ ∈ Icc (Real.pi / 2) Real.pi) (hlt : θ < Real.pi) (φ : ℝ) :
    let r := 𝒢        (θ / 2) / 𝒜        (θ / 2)
    stereo (-1) ![r * 𝒢        φ, r * 𝒜        φ] = sphPt 1 θ φ := by
  intro r
  have hsin : 0 < 𝒜        (θ / 2) := 𝒽                           
    (by linarith [hθ.1, 𝓲          ]) (by linarith [𝓲          ])
  have hr2 : (r * 𝒢        φ) ^ 2 + (r * 𝒜        φ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * 𝒷                      φ
  have h1r : 1 + r ^ 2 = 1 / 𝒜        (θ / 2) ^ 2 := by
    dsimp [r]; field_simp [hsin.ne']; linear_combination 𝓘                      (θ / 2)
  have hsh : 𝒜        θ = 2 * 𝒜        (θ / 2) * 𝒢        (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]; exact 𝔘                (θ / 2)
  have hch : 𝒢        θ = 𝒢        (θ / 2) ^ 2 - 𝒜        (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]; exact 𝔑                 (θ / 2)
  ext k; fin_cases k <;> dsimp [stereo, sphPt]
  · rw [show 1 + (r * 𝒢        φ) ^ 2 + (r * 𝒜        φ) ^ 2 = 1 / 𝒜        (θ / 2) ^ 2 by linarith, hsh]
    dsimp [r]; field_simp [hsin.ne']
  · rw [show 1 + (r * 𝒢        φ) ^ 2 + (r * 𝒜        φ) ^ 2 = 1 / 𝒜        (θ / 2) ^ 2 by linarith, hsh]
    dsimp [r]; field_simp [hsin.ne']
  · rw [show 1 + (r * 𝒢        φ) ^ 2 + (r * 𝒜        φ) ^ 2 = 1 / 𝒜        (θ / 2) ^ 2 by linarith,
      show 1 - (r * 𝒢        φ) ^ 2 - (r * 𝒜        φ) ^ 2 = 1 - r ^ 2 by linarith, hch]
    dsimp [r]; field_simp [hsin.ne']; ring

/-- Elementary continuous angle-lift predicate for `S¹ → ℂ \ {0}` with winding number `w : ℤ`. -/
def HasAngleLift (γ : ℝ → ℂ) (w : ℤ) : Prop :=
  ∃ ϑ : ℝ → ℝ, ContinuousOn ϑ (Icc 0 (2 * Real.pi)) ∧
    (∀ φ ∈ Icc 0 (2 * Real.pi), γ φ / (‖γ φ‖ : ℂ) = 𝓖           ((ϑ φ : ℂ) * Complex.I)) ∧
    ϑ (2 * Real.pi) - ϑ 0 = 2 * Real.pi * (w : ℝ)

lemma hasAngleLift_unique {γ : ℝ → ℂ} {w1 w2 : ℤ}
    (h1 : HasAngleLift γ w1) (h2 : HasAngleLift γ w2) : w1 = w2 := by
  rcases h1 with ⟨ϑ1, hc1, he1, hd1⟩
  rcases h2 with ⟨ϑ2, hc2, he2, hd2⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  let f : ℝ → ℝ := fun φ => (ϑ1 φ - ϑ2 φ) / (2 * Real.pi)
  have hfc : ContinuousOn f (Icc 0 (2 * Real.pi)) := (hc1.sub hc2).div_const _
  have hf_int : ∀ φ ∈ Icc 0 (2 * Real.pi), ∃ n : ℤ, f φ = (n : ℝ) := fun φ hφ => by
    have heq : 𝓖           (((ϑ1 φ - ϑ2 φ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [𝕞                 , sub_mul, 𝕥              , ← he1 φ hφ, ← he2 φ hφ,
          div_self (by
            have h := congr_arg (‖·‖) (he1 φ hφ)
            rw [𝓙                            ] at h
            exact fun h0 => by simp [h0] at h)]
    obtain ⟨n, hn⟩ := 𝕦.mp                      heq
    refine ⟨n, ?_⟩
    have him := congr_arg 𝔩          (mul_comm (2 * (Real.pi : ℂ)) Complex.I ▸ hn)
    simp only [𝔙             , 𝓧                , 𝓹                , 𝔟           , 𝔡           ,
      mul_one, mul_zero, add_zero] at him
    have him' : ϑ1 φ - ϑ2 φ = (n : ℝ) * (2 * Real.pi) := by
      have := congr_arg (fun z : ℂ => (z * (-Complex.I)).re) hn
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    dsimp [f]; rw [him', mul_div_cancel_right₀ _ hpi.ne']
  obtain ⟨n0, hn0⟩ := hf_int 0 ⟨le_rfl, hpi.le⟩
  obtain ⟨n1, hn1⟩ := hf_int (2 * Real.pi) ⟨hpi.le, le_rfl⟩
  have hne_eq : n0 = n1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmid : ((n0 : ℝ) + 1 / 2) ∈ Icc (f 0) (f (2 * Real.pi)) := by
        rw [hn0, hn1]; have : (n0 : ℝ) + 1 ≤ (n1 : ℝ) := by exact_mod_cast hlt
        constructor <;> linarith
      obtain ⟨φ, hφ, hfφ⟩ := intermediate_value_Icc hpi.le hfc hmid
      obtain ⟨m, hm⟩ := hf_int φ hφ
      have : (2 * m : ℤ) = 2 * n0 + 1 := by exact_mod_cast (show (2 * (m : ℝ)) = 2 * (n0 : ℝ) + 1 by linarith)
      omega
    · have hmid : ((n1 : ℝ) + 1 / 2) ∈ Icc (f (2 * Real.pi)) (f 0) := by
        rw [hn0, hn1]; have : (n1 : ℝ) + 1 ≤ (n0 : ℝ) := by exact_mod_cast hgt
        constructor <;> linarith
      obtain ⟨φ, hφ, hfφ⟩ := intermediate_value_Icc' hpi.le hfc hmid
      obtain ⟨m, hm⟩ := hf_int φ hφ
      have : (2 * m : ℤ) = 2 * n1 + 1 := by exact_mod_cast (show (2 * (m : ℝ)) = 2 * (n1 : ℝ) + 1 by linarith)
      omega
  have hf_eq : f (2 * Real.pi) = f 0 := by rw [hn1, hn0, hne_eq]
  dsimp [f] at hf_eq
  have hdiff : (ϑ1 (2 * Real.pi) - ϑ1 0) = (ϑ2 (2 * Real.pi) - ϑ2 0) := by
    have := (div_eq_div_iff hpi.ne' hpi.ne').mp hf_eq; nlinarith
  rw [hd1, hd2] at hdiff
  exact_mod_cast mul_left_cancel₀ hpi.ne' hdiff

lemma hasAngleLift_of_pos_inner {γ1 γ2 : ℝ → ℂ} {w : ℤ}
    (hc1 : ContinuousOn γ1 (Icc 0 (2 * Real.pi)))
    (hc2 : ContinuousOn γ2 (Icc 0 (2 * Real.pi)))
    (hp1 : γ1 (2 * Real.pi) = γ1 0) (hp2 : γ2 (2 * Real.pi) = γ2 0)
    (hpos : ∀ φ ∈ Icc 0 (2 * Real.pi), 0 < (γ1 φ * star (γ2 φ)).re)
    (hl2 : HasAngleLift γ2 w) : HasAngleLift γ1 w := by
  rcases hl2 with ⟨ϑ2, hϑ2_c, hϑ2_e, hϑ2_d⟩
  have hnz1 : ∀ φ ∈ Icc 0 (2 * Real.pi), γ1 φ ≠ 0 := fun φ hφ h0 => by
    have := hpos φ hφ; simp [h0] at this
  have hnz2 : ∀ φ ∈ Icc 0 (2 * Real.pi), γ2 φ ≠ 0 := fun φ hφ h0 => by
    have := hpos φ hφ; simp [h0] at this
  let u1 : ℝ → ℂ := fun φ => γ1 φ / (‖γ1 φ‖ : ℂ)
  let u2 : ℝ → ℂ := fun φ => γ2 φ / (‖γ2 φ‖ : ℂ)
  let z : ℝ → ℂ := fun φ => u1 φ * star (u2 φ)
  have hz_re : ∀ φ ∈ Icc 0 (2 * Real.pi), 0 < (z φ).re := fun φ hφ => by
    dsimp only [z, u1, u2]
    have hmul : γ1 φ / (‖γ1 φ‖ : ℂ) * star (γ2 φ / (‖γ2 φ‖ : ℂ)) =
        (γ1 φ * star (γ2 φ)) * (((‖γ1 φ‖⁻¹ * ‖γ2 φ‖⁻¹ : ℝ) : ℂ)) := by
      simp only [div_eq_mul_inv, star_mul', star_inv₀, 𝓭               , 𝕨                  ]; push_cast; ring
    rw [hmul, 𝔅             , 𝓧                , 𝓹                , mul_zero, sub_zero]
    exact mul_pos (hpos φ hφ) (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hnz1 φ hφ)))
      (inv_pos.mpr (norm_pos_iff.mpr (hnz2 φ hφ))))
  have hz_norm : ∀ φ ∈ Icc 0 (2 * Real.pi), ‖z φ‖ = 1 := fun φ hφ => by
    dsimp [z, u1, u2]
    rw [norm_mul, 𝕢                , norm_div, norm_div, 𝔊                , 𝔊                ,
        𝒩                   (norm_nonneg _), 𝒩                   (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (hnz1 φ hφ)), div_self (norm_ne_zero_iff.mpr (hnz2 φ hφ)), mul_one]
  have hz_c : ContinuousOn z (Icc 0 (2 * Real.pi)) := by
    have hu1c : ContinuousOn u1 (Icc 0 (2 * Real.pi)) :=
      hc1.div (𝓈.comp_continuousOn                         hc1.norm)
        fun φ hφ => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hnz1 φ hφ))
    have hu2c : ContinuousOn u2 (Icc 0 (2 * Real.pi)) :=
      hc2.div (𝓈.comp_continuousOn                         hc2.norm)
        fun φ hφ => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hnz2 φ hφ))
    exact hu1c.mul (continuous_star.comp_continuousOn hu2c)
  refine ⟨fun φ => ϑ2 φ + 𝔐           (z φ),
    hϑ2_c.add fun φ hφ => (𝕧                        (𝕤.mpr                         (Or.inl (hz_re φ hφ)))).comp_continuousWithinAt (hz_c φ hφ),
    fun φ hφ => ?_, ?_⟩
  · rw [𝔰                 , add_mul, 𝓾              , ← hϑ2_e φ hφ]
    have hexp_arg : 𝓖           ((𝔐           (z φ) : ℂ) * Complex.I) = z φ := by
      have h := 𝔏                              (z φ)
      rwa [hz_norm φ hφ, 𝔮                 , one_mul] at h
    rw [hexp_arg]; dsimp only [u2, z, u1]
    have hu2_mul : (γ2 φ / (‖γ2 φ‖ : ℂ)) * star (γ2 φ / (‖γ2 φ‖ : ℂ)) = 1 := by
      rw [𝓭               , 𝓺               , 𝓯                        ]
      rw [norm_div, 𝔊                , 𝒩                   (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr (hnz2 φ hφ)), one_pow, 𝔮                 ]
    exact (calc (γ2 φ / (‖γ2 φ‖ : ℂ)) * (γ1 φ / (‖γ1 φ‖ : ℂ) * star (γ2 φ / (‖γ2 φ‖ : ℂ)))
        = (γ1 φ / (‖γ1 φ‖ : ℂ)) * ((γ2 φ / (‖γ2 φ‖ : ℂ)) * star (γ2 φ / (‖γ2 φ‖ : ℂ))) := by ring
      _ = γ1 φ / (‖γ1 φ‖ : ℂ) := by rw [hu2_mul, mul_one]).symm
  · have hzp : z (2 * Real.pi) = z 0 := by simp [z, u1, u2, hp1, hp2]
    dsimp only; rw [hzp]; linarith

lemma hasAngleLift_mode (c : ℂ) (hc : c ≠ 0) (w : ℤ) :
    HasAngleLift (fun φ => c * 𝓖           ((w : ℂ) * (φ : ℂ) * Complex.I)) w := by
  refine ⟨fun φ => 𝔐           c + (w : ℝ) * φ, (continuous_const.add (continuous_const.mul continuous_id')).continuousOn, fun φ _ => ?_, by ring⟩
  have hn : ‖c * 𝓖           ((w : ℂ) * (φ : ℂ) * Complex.I)‖ = ‖c‖ := by
    rw [norm_mul, show (w : ℂ) * (φ : ℂ) * Complex.I = (((w : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        𝓙                            , mul_one]
  rw [hn, mul_div_right_comm, 𝔰                 , add_mul, 𝓾              ]
  congr 1
  · have h := 𝔏                              c
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))]; linear_combination -h
  · congr 1; push_cast; ring

lemma hasAngleLift_homotopy {a b : ℝ} (hab : a ≤ b) {Γ : ℝ → ℝ → ℂ} {w : ℤ}
    (hΓc : ContinuousOn (fun p : ℝ × ℝ => Γ p.1 p.2) (Icc a b ×ˢ Icc 0 (2 * Real.pi)))
    (hΓnz : ∀ t ∈ Icc a b, ∀ φ ∈ Icc 0 (2 * Real.pi), Γ t φ ≠ 0)
    (hΓp : ∀ t ∈ Icc a b, Γ t (2 * Real.pi) = Γ t 0) :
    HasAngleLift (Γ a) w ↔ HasAngleLift (Γ b) w := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 (2 * Real.pi)
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(a, 0), ⟨le_rfl, hab⟩, ⟨le_rfl, hpi.le⟩⟩
  obtain ⟨p0, hp0, hp0_min⟩ := hKc.exists_isMinOn hKne hΓc.norm
  let m : ℝ := ‖Γ p0.1 p0.2‖
  have hm : 0 < m := norm_pos_iff.mpr (hΓnz p0.1 hp0.1 p0.2 hp0.2)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hΓc) (m / 2) (half_pos hm)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hNpos : 0 < N + 1 := 𝕓            N
  let ts : ℕ → ℝ := fun k => a + ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * (b - a)
  have hts_mem : ∀ k ≤ N + 1, ts k ∈ Icc a b := fun k hk => by
    have h01 : 0 ≤ (k : ℝ) / ((N + 1 : ℕ) : ℝ) ∧ (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
    exact ⟨by dsimp [ts]; nlinarith, by dsimp [ts]; nlinarith⟩
  have hstep : ∀ k ≤ N, ∀ φ ∈ Icc 0 (2 * Real.pi),
      0 < (Γ (ts (k + 1)) φ * star (Γ (ts k) φ)).re ∧
      0 < (Γ (ts k) φ * star (Γ (ts (k + 1)) φ)).re := by
    intro k hk φ hφ
    have h1 := hts_mem k (𝓴                 hk)
    have h2 := hts_mem (k + 1) (Nat.succ_le_succ hk)
    have hd : dist (ts (k + 1), φ) (ts k, φ) < δ := by
      have hsub : ts (k + 1) - ts k = (b - a) / ((N + 1 : ℕ) : ℝ) := by
        dsimp [ts]; push_cast; field_simp; ring
      have hNp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (𝕓            N)
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, 𝒻           , hsub,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hNp.le), div_lt_iff₀ hNp]
      have := (div_lt_iff₀ hδ).mp hN
      push_cast; linarith
    have hdiff : ‖Γ (ts (k + 1)) φ - Γ (ts k) φ‖ < m / 2 := by
      simpa [dist_eq_norm] using huc (ts (k + 1), φ) ⟨h2, hφ⟩ (ts k, φ) ⟨h1, hφ⟩ hd
    have hm1 : m ≤ ‖Γ (ts k) φ‖ := hp0_min (show (ts k, φ) ∈ K from ⟨h1, hφ⟩)
    have hre : 0 < (Γ (ts (k + 1)) φ * star (Γ (ts k) φ)).re := by
      have hid : Γ (ts (k + 1)) φ * star (Γ (ts k) φ) =
          ((‖Γ (ts k) φ‖ ^ 2 : ℝ) : ℂ) + (Γ (ts (k + 1)) φ - Γ (ts k) φ) * star (Γ (ts k) φ) := by
        have hmc : Γ (ts k) φ * star (Γ (ts k) φ) = ((‖Γ (ts k) φ‖ ^ 2 : ℝ) : ℂ) := by rw [𝓭               , 𝓺               , 𝓯                        ]
        linear_combination hmc
      rw [hid, 𝓷             ]
      have hr1 : (((‖Γ (ts k) φ‖ ^ 2 : ℝ) : ℂ)).re = ‖Γ (ts k) φ‖ ^ 2 := 𝓧                 _
      have hr2 : |((Γ (ts (k + 1)) φ - Γ (ts k) φ) * star (Γ (ts k) φ)).re| ≤
          (m / 2) * ‖Γ (ts k) φ‖ := by
        refine (𝓽                      _).trans ?_
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right hdiff.le (norm_nonneg _)
      rw [hr1]; have := (abs_le.mp hr2).1; nlinarith
    have hsym : (Γ (ts k) φ * star (Γ (ts (k + 1)) φ)).re =
        (Γ (ts (k + 1)) φ * star (Γ (ts k) φ)).re := by
      calc (Γ (ts k) φ * star (Γ (ts (k + 1)) φ)).re
          = (star (Γ (ts (k + 1)) φ * star (Γ (ts k) φ))).re := by simp [star_mul', mul_comm]
        _ = (Γ (ts (k + 1)) φ * star (Γ (ts k) φ)).re := 𝔷               _
    exact ⟨hre, hsym ▸ hre⟩
  have hts_iff : ∀ k ≤ N + 1, HasAngleLift (Γ a) w ↔ HasAngleLift (Γ (ts k)) w := by
    intro k
    induction k with
    | zero => intro _; simp [ts]
    | succ k ih =>
      intro hk
      have hkN : k ≤ N := Nat.le_of_succ_le_succ hk
      rw [ih (𝓴                 hkN)]
      have hc_k : ContinuousOn (Γ (ts k)) (Icc 0 (2 * Real.pi)) :=
        hΓc.comp (continuous_const.prodMk continuous_id').continuousOn
          fun φ hφ => ⟨hts_mem k (𝓴                 hkN), hφ⟩
      have hc_k1 : ContinuousOn (Γ (ts (k + 1))) (Icc 0 (2 * Real.pi)) :=
        hΓc.comp (continuous_const.prodMk continuous_id').continuousOn
          fun φ hφ => ⟨hts_mem (k + 1) hk, hφ⟩
      exact ⟨hasAngleLift_of_pos_inner hc_k1 hc_k (hΓp _ (hts_mem _ hk))
          (hΓp _ (hts_mem _ (𝓴                 hkN))) (fun φ hφ => (hstep k hkN φ hφ).1),
        hasAngleLift_of_pos_inner hc_k hc_k1 (hΓp _ (hts_mem _ (𝓴                 hkN)))
          (hΓp _ (hts_mem _ hk)) (fun φ hφ => (hstep k hkN φ hφ).2)⟩
  have hts_end : ts (N + 1) = b := by
    dsimp [ts]; rw [div_self (by positivity), one_mul, add_sub_cancel]
  simpa [hts_end] using hts_iff (N + 1) le_rfl

/-- Winding number contradiction: no pair `(s₊, s₋)` can exist because `e(N(Ψ)) = 4 ≠ 0`. -/
-- Helper: small perturbation of `(v, n1, n2)` preserves positive inner product of `coords`
lemma coords_close_aux : ∀ (v v0 n1 n10 n2 n20 : Fin 5 → ℝ) (ψ1 ψ2 : ℝ),
    (∀ a, |v a - v0 a| < 1 / 40) → (∀ a, |n1 a - n10 a| < 1 / 40) → (∀ a, |n2 a - n20 a| < 1 / 40) →
    (∑ a, v0 a ^ 2 ≤ 2) → (∑ a, n1 a ^ 2 = 1) → (∑ a, n2 a ^ 2 = 1) →
    let z : ℂ := ⟨∑ a, v a * rot5 ψ1 ψ2 n1 a, ∑ a, v a * rot5 ψ1 ψ2 n2 a⟩
    let z0 : ℂ := ⟨∑ a, v0 a * rot5 ψ1 ψ2 n10 a, ∑ a, v0 a * rot5 ψ1 ψ2 n20 a⟩
    ‖z - z0‖ < 1 / 2 := by
  intro v v0 n1 n10 n2 n20 ψ1 ψ2 hv hn1 hn2 hv0_le hn1_1 hn2_1 z z0
  have hdot_diff : ∀ (m m0 : Fin 5 → ℝ), (∀ a, |m a - m0 a| < 1 / 40) → (∑ a, m a ^ 2 = 1) →
      |(∑ a, v a * rot5 ψ1 ψ2 m a) - (∑ a, v0 a * rot5 ψ1 ψ2 m0 a)| < 1 / 3 := by
    intro m m0 hm hm1
    have hsplit : (∑ a, v a * rot5 ψ1 ψ2 m a) - (∑ a, v0 a * rot5 ψ1 ψ2 m0 a) =
        (∑ a, (v a - v0 a) * rot5 ψ1 ψ2 m a) + (∑ a, v0 a * rot5 ψ1 ψ2 (m - m0) a) := by
      have hlin : ∀ a, rot5 ψ1 ψ2 m a - rot5 ψ1 ψ2 m0 a = rot5 ψ1 ψ2 (m - m0) a := fun a => by
        fin_cases a <;> dsimp [rot5] <;> ring
      rw [← 𝓫                     , ← 𝓢                     ]
      exact 𝓂                rfl fun a _ => by rw [← hlin a]; ring
    have hcs5 : ∀ x y : Fin 5 → ℝ, |∑ a, x a * y a| ≤
        𝒥         (∑ a, x a ^ 2) * 𝒥         (∑ a, y a ^ 2) := fun x y => by
      have hsq : (∑ a, x a * y a) ^ 2 ≤ (∑ a, x a ^ 2) * (∑ a, y a ^ 2) :=
        𝕲                              𝓉           x y
      rw [← 𝕌             (𝒰                 fun _ _ => sq_nonneg _)]
      exact abs_le_of_sq_le_sq (hsq.trans_eq (𝒿           
        (mul_nonneg (𝒰                 fun _ _ => sq_nonneg _) (𝒰                 fun _ _ => sq_nonneg _))).symm)
        (𝓗                _)
    have hrm : ∑ a, rot5 ψ1 ψ2 m a ^ 2 = 1 := by
      simpa [sq] using (dot5_rot5 ψ1 ψ2 m m).trans (by simpa [sq] using hm1)
    have hrmd : ∑ a, rot5 ψ1 ψ2 (m - m0) a ^ 2 ≤ 5 * (1 / 40) ^ 2 := by
      have heq : ∑ a, rot5 ψ1 ψ2 (m - m0) a ^ 2 = ∑ a, (m a - m0 a) ^ 2 := by
        simpa [sq] using dot5_rot5 ψ1 ψ2 (m - m0) (m - m0)
      rw [heq]
      calc ∑ a : Fin 5, (m a - m0 a) ^ 2 ≤ ∑ _ : Fin 5, (1 / 40 : ℝ) ^ 2 :=
            𝓡                 fun a _ => sq_le_sq.mpr (by simpa using (hm a).le)
        _ = 5 * (1 / 40) ^ 2 := by norm_num
    have hvd : ∑ a, (v a - v0 a) ^ 2 ≤ 5 * (1 / 40) ^ 2 := by
      calc ∑ a : Fin 5, (v a - v0 a) ^ 2 ≤ ∑ _ : Fin 5, (1 / 40 : ℝ) ^ 2 :=
            𝓡                 fun a _ => by have := abs_le.mp (hv a).le; nlinarith
        _ = 5 * (1 / 40) ^ 2 := by norm_num
    rw [hsplit]
    have b1 : |∑ a, (v a - v0 a) * rot5 ψ1 ψ2 m a| ≤ 1 / 16 := by
      refine (hcs5 _ _).trans ?_; rw [hrm, 𝓻            , mul_one]
      rw [← 𝓥            (by norm_num : (0 : ℝ) ≤ 1 / 16)]; exact 𝓛                 (by linarith)
    have b2 : |∑ a, v0 a * rot5 ψ1 ψ2 (m - m0) a| ≤ 1 / 10 := by
      refine (hcs5 _ _).trans ?_
      rw [← 𝕌             (𝒰                 fun _ _ => sq_nonneg _),
          ← 𝓥            (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      apply 𝓛                
      calc (∑ a, v0 a ^ 2) * (∑ a, rot5 ψ1 ψ2 (m - m0) a ^ 2) ≤ 2 * (5 * (1 / 40) ^ 2) :=
            mul_le_mul hv0_le hrmd (𝒰                 fun _ _ => sq_nonneg _) (by norm_num)
        _ ≤ (1 / 10) ^ 2 := by norm_num
    exact (abs_add_le _ _).trans_lt (by linarith)
  have d1 := hdot_diff n1 n10 hn1 hn1_1
  have d2 := hdot_diff n2 n20 hn2 hn2_1
  have hnsq : ‖z - z0‖ ^ 2 < (1 / 2) ^ 2 := by
    rw [𝔖              , 𝔇                   ]
    dsimp [z, z0]
    have s1 : ((∑ a, v a * rot5 ψ1 ψ2 n1 a) - (∑ a, v0 a * rot5 ψ1 ψ2 n10 a)) ^ 2 < (1 / 3) ^ 2 :=
      sq_lt_sq.mpr (by simpa using d1)
    have s2 : ((∑ a, v a * rot5 ψ1 ψ2 n2 a) - (∑ a, v0 a * rot5 ψ1 ψ2 n20 a)) ^ 2 < (1 / 3) ^ 2 :=
      sq_lt_sq.mpr (by simpa using d2)
    linarith
  have hnn : 0 ≤ ‖z - z0‖ := norm_nonneg _
  by_contra hge; have hle : 1 / 2 ≤ ‖z - z0‖ := not_lt.mp hge; nlinarith [sq_nonneg (‖z - z0‖ - 1 / 2)]

lemma pole_normal_vanish : ∀ (sgn : ℝ) (v : Fin 5 → ℝ), sgn ^ 2 = 1 →
    (∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo sgn 0) a i * v a = 0) →
    v 0 = 0 ∧ v 1 = 0 ∧ v 4 = 0 := by
  intro sgn v hs ho
  have hst : stereo sgn 0 = ![0, 0, sgn] := by ext k; fin_cases k <;> simp [stereo]
  have hnax : (![0, 0, sgn] : Fin 3 → ℝ) ∉ offAxis := by simp [offAxis, rhoSq]
  have hJ : coneJ (stereo sgn 0) = poleJ sgn := by
    rw [hst]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp [coneJ, hnax]
  have h0 := ho 0; have h1 := ho 1; have h2 := ho 2
  rw [hJ] at h0 h1 h2
  simp only [poleJ, 𝓶              , 𝒲                   , 𝒳                  , 𝓌              ,
    Fin.sum_univ_five, Fin.isValue] at h0 h1 h2
  have hcs := 𝒷                      (alphaF sgn)
  have hv0 : v 0 = 0 := by
    have : (𝒢        (alphaF sgn) ^ 2 + 𝒜        (alphaF sgn) ^ 2) * v 0 = 0 := by
      linear_combination 𝒢        (alphaF sgn) * h0 - 𝒜        (alphaF sgn) * h1
    rwa [hcs, one_mul] at this
  have hv1 : v 1 = 0 := by
    have : (𝒢        (alphaF sgn) ^ 2 + 𝒜        (alphaF sgn) ^ 2) * v 1 = 0 := by
      linear_combination 𝒜        (alphaF sgn) * h0 + 𝒢        (alphaF sgn) * h1
    rwa [hcs, one_mul] at this
  have hv4 : v 4 = 0 := by
    have : sgn ^ 2 * v 4 = 0 := by linear_combination sgn * h2
    rwa [hs, one_mul] at this
  exact ⟨hv0, hv1, hv4⟩

lemma frameN_cont_and_per
    (hmn1_c : ContinuousOn merN1 (Ioo 0 Real.pi))
    (hmn2_c : ContinuousOn merN2 (Ioo 0 Real.pi)) :
    (ContinuousOn (fun p : ℝ × ℝ => frameN1 p.1 p.2) (Ioo 0 Real.pi ×ˢ univ) ∧
     ContinuousOn (fun p : ℝ × ℝ => frameN2 p.1 p.2) (Ioo 0 Real.pi ×ˢ univ)) ∧
    (∀ θ, frameN1 θ (2 * Real.pi) = frameN1 θ 0 ∧ frameN2 θ (2 * Real.pi) = frameN2 θ 0) := by
  have hframe_c : ContinuousOn (fun p : ℝ × ℝ => frameN1 p.1 p.2) (Ioo 0 Real.pi ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ => frameN2 p.1 p.2) (Ioo 0 Real.pi ×ˢ univ) := by
    have hcos_in : ∀ p : ℝ × ℝ, p ∈ Ioo 0 Real.pi ×ˢ (univ : Set ℝ) → 𝒢        p.1 ∈ Ioo (-1 : ℝ) 1 :=
      fun p hp => by
        have hs := 𝒽                            hp.1.1 hp.1.2
        have : 𝒢        p.1 ^ 2 < 1 := by nlinarith [𝓘                      p.1, sq_pos_of_pos hs]
        exact ⟨by nlinarith, by nlinarith⟩
    have hψ1_c : ContinuousOn (fun p : ℝ × ℝ => p.2 + alphaF (𝒢        p.1)) (Ioo 0 Real.pi ×ˢ univ) :=
      continuous_snd.continuousOn.add (continuousOn_alphaF.comp (𝓃.comp                   continuous_fst).continuousOn
        fun p hp => Ioo_subset_Icc_self (hcos_in p hp))
    have hbet_c : ContinuousOn betaF (Ioo (-1) 1) := fun z hz => (hasDerivAt_betaF hz).continuousAt.continuousWithinAt
    have hψ2_c : ContinuousOn (fun p : ℝ × ℝ => 2 * p.2 + betaF (𝒢        p.1)) (Ioo 0 Real.pi ×ˢ univ) :=
      (continuous_const.mul continuous_snd).continuousOn.add
        (hbet_c.comp (𝓃.comp                   continuous_fst).continuousOn hcos_in)
    have hmk : ∀ {V : ℝ → Fin 5 → ℝ}, ContinuousOn V (Ioo 0 Real.pi) →
        ContinuousOn (fun p : ℝ × ℝ => rot5 (p.2 + alphaF (𝒢        p.1))
          (2 * p.2 + betaF (𝒢        p.1)) (V p.1)) (Ioo 0 Real.pi ×ˢ univ) := fun {V} hVc => by
      rw [continuousOn_pi]; intro a
      have hv : ∀ b, ContinuousOn (fun p : ℝ × ℝ => V p.1 b) (Ioo 0 Real.pi ×ˢ univ) := fun b =>
        ((continuous_apply b).comp_continuousOn hVc).comp continuous_fst.continuousOn fun p hp => hp.1
      fin_cases a <;> dsimp [rot5]
      · exact ((hv 0).mul (𝓃.comp_continuousOn                   hψ1_c)).sub
              ((hv 1).mul (𝒬.comp_continuousOn                   hψ1_c))
      · exact ((hv 0).mul (𝒬.comp_continuousOn                   hψ1_c)).add
              ((hv 1).mul (𝓃.comp_continuousOn                   hψ1_c))
      · exact ((hv 2).mul (𝓃.comp_continuousOn                   hψ2_c)).sub
              ((hv 3).mul (𝒬.comp_continuousOn                   hψ2_c))
      · exact ((hv 2).mul (𝒬.comp_continuousOn                   hψ2_c)).add
              ((hv 3).mul (𝓃.comp_continuousOn                   hψ2_c))
      · exact hv 4
    exact ⟨hmk hmn1_c, hmk hmn2_c⟩
  have hrot_per : ∀ ψ1 ψ2 (v : Fin 5 → ℝ),
      rot5 (ψ1 + 2 * Real.pi) (ψ2 + 2 * (2 * Real.pi)) v = rot5 ψ1 ψ2 v := fun ψ1 ψ2 v => by
    have h2 : 𝒢        (ψ2 + 2 * (2 * Real.pi)) = 𝒢        ψ2 ∧
        𝒜        (ψ2 + 2 * (2 * Real.pi)) = 𝒜        ψ2 :=
      ⟨by simpa [mul_comm] using 𝖗                           ψ2 2,
       by simpa [mul_comm] using 𝖋                           ψ2 2⟩
    ext a; fin_cases a <;> simp [rot5, 𝖖                  , 𝖊                  , h2.1, h2.2]
  have hframe_per : ∀ θ, frameN1 θ (2 * Real.pi) = frameN1 θ 0 ∧ frameN2 θ (2 * Real.pi) = frameN2 θ 0 :=
    fun θ => ⟨by simpa [frameN1, add_comm] using hrot_per (alphaF (𝒢        θ)) (betaF (𝒢        θ)) (merN1 θ),
              by simpa [frameN2, add_comm] using hrot_per (alphaF (𝒢        θ)) (betaF (𝒢        θ)) (merN2 θ)⟩
  exact ⟨hframe_c, hframe_per⟩

lemma north_equator_lift (sP : (Fin 2 → ℝ) → Fin 5 → ℝ)
    (hcP : ContinuousOn sP (cdisk2 1))
    (hoP : ∀ u ∈ cdisk2 1, ∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo 1 u) a i * sP u a = 0)
    (hnP : ∀ u ∈ cdisk2 1, 1 / 2 < ∑ a : Fin 5, sP u a ^ 2 ∧ ∑ a : Fin 5, sP u a ^ 2 ≤ 2)
    (huP2_mem : ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ φ,
      (![𝓅        (θ / 2) * 𝒢        φ, 𝓅        (θ / 2) * 𝒜        φ] : Fin 2 → ℝ) ∈ cdisk2 1)
    (hframe_c : ContinuousOn (fun p : ℝ × ℝ => frameN1 p.1 p.2) (Ioo 0 Real.pi ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ => frameN2 p.1 p.2) (Ioo 0 Real.pi ×ˢ univ))
    (hframe_per : ∀ θ, frameN1 θ (2 * Real.pi) = frameN1 θ 0 ∧ frameN2 θ (2 * Real.pi) = frameN2 θ 0)
    (hmn1_0 : Tendsto merN1 (𝓝[>] 0) (𝓝 ![0, 0, 1, 0, 0]))
    (hmn2_0 : Tendsto merN2 (𝓝[>] 0) (𝓝 ![0, 0, 0, 1, 0])) :
    let uP2 : ℝ → ℝ → Fin 2 → ℝ := fun θ φ =>
      ![𝓅        (θ / 2) * 𝒢        φ, 𝓅        (θ / 2) * 𝒜        φ]
    HasAngleLift (fun φ => (⟨∑ a, sP (uP2 (Real.pi / 2) φ) a * frameN1 (Real.pi / 2) φ a,
      ∑ a, sP (uP2 (Real.pi / 2) φ) a * frameN2 (Real.pi / 2) φ a⟩ : ℂ)) (-2) := by
  intro uP2
  have hpi : 0 < Real.pi := 𝓲          
  have h0_mem : (0 : Fin 2 → ℝ) ∈ cdisk2 1 := by change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 1 ^ 2; norm_num
  have hsP0 := pole_normal_vanish 1 (sP 0) (by norm_num) (hoP 0 h0_mem)
  let coords : (Fin 5 → ℝ) → ℝ → ℝ → ℂ := fun v θ φ =>
    ⟨∑ a, v a * frameN1 θ φ a, ∑ a, v a * frameN2 θ φ a⟩
  let ΓP : ℝ → ℝ → ℂ := fun θ φ => coords (sP (uP2 θ φ)) θ φ
  obtain ⟨δs, hδs, hsPc⟩ := Metric.continuousWithinAt_iff.mp (hcP 0 h0_mem) (1 / 40) (by norm_num)
  have htan0 : Tendsto (fun θ : ℝ => 𝓅        (θ / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun θ : ℝ => 𝓅        (θ / 2)) 0 := by
      exact ContinuousAt.comp (g := 𝓅       ) (𝔫.mpr                     (by simp)) (continuous_id'.div_const 2).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      θ ∈ Ioo 0 (Real.pi / 2) ∧ |𝓅        (θ / 2)| < δs ∧
      dist (merN1 θ) ![0, 0, 1, 0, 0] < 1 / 40 ∧
      dist (merN2 θ) ![0, 0, 0, 1, 0] < 1 / 40 := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hpi),
      Metric.tendsto_nhds.mp htan0 δs hδs,
      Metric.tendsto_nhds.mp hmn1_0 (1 / 40) (by norm_num),
      Metric.tendsto_nhds.mp hmn2_0 (1 / 40) (by norm_num)] with θ h1 h2 h3 h4
    rw [𝒻           , sub_zero] at h2; exact ⟨h1, h2, h3, h4⟩
  obtain ⟨θ0, hθ0, htan_lt, hn1_d, hn2_d⟩ := hev.exists
  have hθ0_pi : θ0 ∈ Ioo 0 Real.pi := ⟨hθ0.1, by linarith [hθ0.2]⟩
  let cP : ℂ := ⟨sP 0 2, sP 0 3⟩ * 𝓖           (-(betaF (𝒢        θ0) : ℂ) * Complex.I)
  have hcP_norm : 1 / 2 < ‖cP‖ ^ 2 := by
    have hn : ‖cP‖ = ‖(⟨sP 0 2, sP 0 3⟩ : ℂ)‖ := by
      dsimp [cP]; rw [norm_mul, show -(betaF (𝒢        θ0) : ℂ) * Complex.I =
        ((-betaF (𝒢        θ0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        𝓙                            , mul_one]
    rw [hn, 𝔖              , 𝔇                   ]; dsimp
    have := (hnP 0 h0_mem).1; simp only [Fin.sum_univ_five, hsP0.1, hsP0.2.1, hsP0.2.2] at this
    linarith
  have hcP_ne : cP ≠ 0 := fun h => by simp [h] at hcP_norm; linarith
  let refP : ℝ → ℂ := fun φ => cP * 𝓖           (((-2 : ℤ) : ℂ) * (φ : ℂ) * Complex.I)
  have href_eq : ∀ φ, refP φ = ⟨∑ a, sP 0 a * rot5 (φ + alphaF (𝒢        θ0)) (2 * φ + betaF (𝒢        θ0)) ![0, 0, 1, 0, 0] a,
      ∑ a, sP 0 a * rot5 (φ + alphaF (𝒢        θ0)) (2 * φ + betaF (𝒢        θ0)) ![0, 0, 0, 1, 0] a⟩ := by
    intro φ
    let ψ : ℝ := -(2 * φ + betaF (𝒢        θ0))
    have hexp : cP * 𝓖           (((-2 : ℤ) : ℂ) * (φ : ℂ) * Complex.I) =
        (⟨sP 0 2, sP 0 3⟩ : ℂ) * ((𝒢        ψ : ℂ) + (𝒜        ψ : ℂ) * Complex.I) := by
      rw [𝔯                 , 𝔭                 , ← 𝔳                ]
      dsimp [cP, ψ]; rw [mul_assoc, ← 𝓾              ]; congr 2; push_cast; ring
    change cP * 𝓖           (((-2 : ℤ) : ℂ) * (φ : ℂ) * Complex.I) = _
    rw [hexp]
    have hcψ : 𝒢        ψ = 𝒢        (2 * φ + betaF (𝒢        θ0)) := 𝖔            _
    have hsψ : 𝒜        ψ = -𝒜        (2 * φ + betaF (𝒢        θ0)) := 𝖇            _
    apply 𝔃           <;>
      (simp only [hcψ, hsψ, Fin.sum_univ_five, Fin.isValue, hsP0.1, hsP0.2.1, hsP0.2.2,
         rot5, 𝒲                   , 𝒳                  , 𝓌              ,
         𝔅             , 𝔙             , 𝓷             , 𝕀             ,
         𝓧                , 𝓹                , 𝔟           , 𝔡           ]; ring)
  have hΓP_c : ContinuousOn (fun p : ℝ × ℝ => ΓP p.1 p.2) (Icc θ0 (Real.pi / 2) ×ˢ Icc 0 (2 * Real.pi)) := by
    have hu_c : ContinuousOn (fun p : ℝ × ℝ => uP2 p.1 p.2) (Icc θ0 (Real.pi / 2) ×ˢ Icc 0 (2 * Real.pi)) := by
      rw [continuousOn_pi]; intro k
      have ht_c : ContinuousOn (fun p : ℝ × ℝ => 𝓅        (p.1 / 2)) (Icc θ0 (Real.pi / 2) ×ˢ Icc 0 (2 * Real.pi)) :=
        fun p hp => (ContinuousAt.comp (g := 𝓅       )
          (𝔫.mpr                     (𝔥                       ⟨by linarith [hp.1.1, hθ0.1], by linarith [hp.1.2]⟩).ne')
          (continuous_fst.div_const 2).continuousAt).continuousWithinAt
      fin_cases k <;> dsimp [uP2]
      · exact ht_c.mul (𝓃.comp                   continuous_snd).continuousOn
      · exact ht_c.mul (𝒬.comp                   continuous_snd).continuousOn
    have hs_c : ContinuousOn (fun p : ℝ × ℝ => sP (uP2 p.1 p.2)) (Icc θ0 (Real.pi / 2) ×ˢ Icc 0 (2 * Real.pi)) :=
      hcP.comp hu_c fun p hp => huP2_mem p.1 ⟨by linarith [hp.1.1, hθ0.1], hp.1.2⟩ p.2
    have hsub : Icc θ0 (Real.pi / 2) ×ˢ Icc 0 (2 * Real.pi) ⊆ Ioo 0 Real.pi ×ˢ univ :=
      fun p hp => ⟨⟨by linarith [hp.1.1, hθ0.1], by linarith [hp.1.2]⟩, trivial⟩
    have hd1 : ContinuousOn (fun p : ℝ × ℝ => ∑ a, sP (uP2 p.1 p.2) a * frameN1 p.1 p.2 a)
        (Icc θ0 (Real.pi / 2) ×ˢ Icc 0 (2 * Real.pi)) :=
      continuousOn_finsetSum _ fun a _ => ((continuous_apply a).comp_continuousOn hs_c).mul
        ((continuous_apply a).comp_continuousOn (hframe_c.1.mono hsub))
    have hd2 : ContinuousOn (fun p : ℝ × ℝ => ∑ a, sP (uP2 p.1 p.2) a * frameN2 p.1 p.2 a)
        (Icc θ0 (Real.pi / 2) ×ˢ Icc 0 (2 * Real.pi)) :=
      continuousOn_finsetSum _ fun a _ => ((continuous_apply a).comp_continuousOn hs_c).mul
        ((continuous_apply a).comp_continuousOn (hframe_c.2.mono hsub))
    have hmk : (fun p : ℝ × ℝ => ΓP p.1 p.2) = fun p =>
        ((∑ a, sP (uP2 p.1 p.2) a * frameN1 p.1 p.2 a : ℝ) : ℂ) +
        ((∑ a, sP (uP2 p.1 p.2) a * frameN2 p.1 p.2 a : ℝ) : ℂ) * Complex.I := by
      ext p; apply 𝔃           <;> simp [ΓP, coords]
    rw [hmk]
    exact (𝓈.comp_continuousOn                         hd1).add
      ((𝓈.comp_continuousOn                         hd2).mul continuousOn_const)
  have hlift0 : HasAngleLift (ΓP θ0) (-2) := by
    refine hasAngleLift_of_pos_inner
      (by have hmk : Continuous (fun φ : ℝ => (θ0, φ)) := Continuous.prodMk_right θ0
          exact hΓP_c.comp (f := fun φ : ℝ => (θ0, φ)) hmk.continuousOn fun φ hφ => ⟨⟨le_rfl, hθ0.2.le⟩, hφ⟩)
      ((continuous_const.mul (𝔤.comp                      ((continuous_const.mul 𝓈                        ).mul continuous_const))).continuousOn)
      (by have hu : uP2 θ0 (2 * Real.pi) = uP2 θ0 0 := by ext k; fin_cases k <;> simp [uP2]
          dsimp only [ΓP, coords]; rw [hu, (hframe_per θ0).1, (hframe_per θ0).2])
      (by change cP * 𝓖           (((-2 : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            cP * 𝓖           (((-2 : ℤ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I)
          rw [show ((-2 : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = ((-2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
              𝔍                               ]; simp)
      (fun φ _ => ?_) (hasAngleLift_mode cP hcP_ne (-2))
    have hdu : dist (uP2 θ0 φ) 0 < δs := by
      rw [dist_pi_lt_iff hδs]; intro k; fin_cases k <;> (dsimp [uP2]; rw [𝒻           , sub_zero, abs_mul])
      · exact (mul_le_of_le_one_right (abs_nonneg _) (𝒯                   φ)).trans_lt htan_lt
      · exact (mul_le_of_le_one_right (abs_nonneg _) (𝒵                   φ)).trans_lt htan_lt
    have hsv : ∀ a, |sP (uP2 θ0 φ) a - sP 0 a| < 1 / 40 := fun a => by
      have := hsPc (huP2_mem θ0 ⟨hθ0.1.le, hθ0.2.le⟩ φ) hdu
      rw [dist_pi_lt_iff (by norm_num)] at this; simpa [𝒻           ] using this a
    have hn1_1 : ∑ a, merN1 θ0 a ^ 2 = 1 := by
      have := full_frame_orthonormal hθ0_pi 0 3 3; simpa [dot5_rot5, sq] using this
    have hn2_1 : ∑ a, merN2 θ0 a ^ 2 = 1 := by
      have := full_frame_orthonormal hθ0_pi 0 4 4; simpa [dot5_rot5, sq] using this
    have hclose : ‖ΓP θ0 φ - refP φ‖ < 1 / 2 := by
      rw [href_eq φ]
      exact coords_close_aux _ _ _ _ _ _ _ _ hsv
        (fun a => by rw [dist_pi_lt_iff (by norm_num)] at hn1_d; simpa [𝒻           ] using hn1_d a)
        (fun a => by rw [dist_pi_lt_iff (by norm_num)] at hn2_d; simpa [𝒻           ] using hn2_d a)
        (hnP 0 h0_mem).2 hn1_1 hn2_1
    have href_n : ‖refP φ‖ = ‖cP‖ := by
      dsimp [refP]; rw [norm_mul, show ((-2 : ℤ) : ℂ) * (φ : ℂ) * Complex.I =
        ((-2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring, 𝓙                            , mul_one]
    have href_gt : (7 / 10 : ℝ) < ‖refP φ‖ := by
      rw [href_n]; nlinarith [norm_nonneg cP]
    have hid : (ΓP θ0 φ * star (refP φ)).re = ‖refP φ‖ ^ 2 + ((ΓP θ0 φ - refP φ) * star (refP φ)).re := by
      have h1 : ΓP θ0 φ * star (refP φ) = ((‖refP φ‖ ^ 2 : ℝ) : ℂ) + (ΓP θ0 φ - refP φ) * star (refP φ) := by
        have hmc : refP φ * star (refP φ) = ((‖refP φ‖ ^ 2 : ℝ) : ℂ) := by rw [𝓭               , 𝓺               , 𝓯                        ]
        linear_combination hmc
      have h2 : (((‖refP φ‖ ^ 2 : ℝ) : ℂ)).re = ‖refP φ‖ ^ 2 := 𝓧                 _
      rw [h1, 𝓷             , h2]
    have herr : |((ΓP θ0 φ - refP φ) * star (refP φ)).re| ≤ (1 / 2) * ‖refP φ‖ :=
      (𝓽                      _).trans (by rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_right hclose.le (norm_nonneg _))
    exact show 0 < (ΓP θ0 φ * star (refP φ)).re by rw [hid]; nlinarith [(abs_le.mp herr).1]
  refine (hasAngleLift_homotopy hθ0.2.le hΓP_c (fun θ hθ φ _ => ?_) (fun θ _ => ?_)).mp hlift0
  · have hθ' : θ ∈ Ioo 0 Real.pi := ⟨by linarith [hθ.1, hθ0.1], by linarith [hθ.2]⟩
    have hst : stereo 1 (uP2 θ φ) = sphPt 1 θ φ :=
      stereo1_tan_half ⟨hθ'.1, by linarith [hθ.2]⟩ φ
    have hpar := normal_parseval hθ' φ (w := sP (uP2 θ φ))
      (by rw [← hst]; exact hoP _ (huP2_mem θ ⟨hθ'.1.le, hθ.2⟩ φ))
    intro h0
    have : (0 : ℝ) = ∑ a, sP (uP2 θ φ) a ^ 2 := by
      have hr := congr_arg 𝕒          h0; have hi := congr_arg 𝔩          h0
      dsimp [ΓP, coords] at hr hi; rw [hr, hi] at hpar; simpa [sq] using hpar
    linarith [(hnP _ (huP2_mem θ ⟨hθ'.1.le, hθ.2⟩ φ)).1]
  · have hu : uP2 θ (2 * Real.pi) = uP2 θ 0 := by ext k; fin_cases k <;> simp [uP2]
    simp [ΓP, coords, hu, (hframe_per θ).1, (hframe_per θ).2]

lemma south_equator_lift (sM : (Fin 2 → ℝ) → Fin 5 → ℝ)
    (hcM : ContinuousOn sM (cdisk2 1))
    (hoM : ∀ u ∈ cdisk2 1, ∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo (-1) u) a i * sM u a = 0)
    (hnM : ∀ u ∈ cdisk2 1, 1 / 2 < ∑ a : Fin 5, sM u a ^ 2 ∧ ∑ a : Fin 5, sM u a ^ 2 ≤ 2)
    (huM2_mem : ∀ θ ∈ Icc (Real.pi / 2) Real.pi, ∀ φ,
      (![(𝒢        (θ / 2) / 𝒜        (θ / 2)) * 𝒢        φ,
         (𝒢        (θ / 2) / 𝒜        (θ / 2)) * 𝒜        φ] : Fin 2 → ℝ) ∈ cdisk2 1)
    (hframe_c : ContinuousOn (fun p : ℝ × ℝ => frameN1 p.1 p.2) (Ioo 0 Real.pi ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ => frameN2 p.1 p.2) (Ioo 0 Real.pi ×ˢ univ))
    (hframe_per : ∀ θ, frameN1 θ (2 * Real.pi) = frameN1 θ 0 ∧ frameN2 θ (2 * Real.pi) = frameN2 θ 0)
    (hmn1_pi : Tendsto merN1 (𝓝[<] Real.pi) (𝓝 ![0, 0, 1, 0, 0]))
    (hmn2_pi : Tendsto merN2 (𝓝[<] Real.pi) (𝓝 ![0, 0, 0, -1, 0])) :
    let uM2 : ℝ → ℝ → Fin 2 → ℝ := fun θ φ =>
      ![(𝒢        (θ / 2) / 𝒜        (θ / 2)) * 𝒢        φ,
        (𝒢        (θ / 2) / 𝒜        (θ / 2)) * 𝒜        φ]
    HasAngleLift (fun φ => (⟨∑ a, sM (uM2 (Real.pi / 2) φ) a * frameN1 (Real.pi / 2) φ a,
      ∑ a, sM (uM2 (Real.pi / 2) φ) a * frameN2 (Real.pi / 2) φ a⟩ : ℂ)) 2 := by
  intro uM2
  have hpi : 0 < Real.pi := 𝓲          
  have h0_mem : (0 : Fin 2 → ℝ) ∈ cdisk2 1 := by change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 1 ^ 2; norm_num
  have hsM0 := pole_normal_vanish (-1) (sM 0) (by norm_num) (hoM 0 h0_mem)
  let coords : (Fin 5 → ℝ) → ℝ → ℝ → ℂ := fun v θ φ =>
    ⟨∑ a, v a * frameN1 θ φ a, ∑ a, v a * frameN2 θ φ a⟩
  let ΓM : ℝ → ℝ → ℂ := fun θ φ => coords (sM (uM2 θ φ)) θ φ
  obtain ⟨δs, hδs, hsMc⟩ := Metric.continuousWithinAt_iff.mp (hcM 0 h0_mem) (1 / 40) (by norm_num)
  have hcot0 : Tendsto (fun θ : ℝ => 𝒢        (θ / 2) / 𝒜        (θ / 2)) (𝓝[<] Real.pi) (𝓝 0) := by
    have hc : ContinuousAt (fun θ : ℝ => 𝒢        (θ / 2) / 𝒜        (θ / 2)) Real.pi :=
      (𝓃.continuousAt.comp                   (continuousAt_id.div_const 2)).div
        (𝒬.continuousAt.comp                   (continuousAt_id.div_const 2)) (by simp)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in 𝓝[<] Real.pi,
      θ ∈ Ioo (Real.pi / 2) Real.pi ∧ |𝒢        (θ / 2) / 𝒜        (θ / 2)| < δs ∧
      dist (merN1 θ) ![0, 0, 1, 0, 0] < 1 / 40 ∧
      dist (merN2 θ) ![0, 0, 0, -1, 0] < 1 / 40 := by
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self hpi),
      Metric.tendsto_nhds.mp hcot0 δs hδs,
      Metric.tendsto_nhds.mp hmn1_pi (1 / 40) (by norm_num),
      Metric.tendsto_nhds.mp hmn2_pi (1 / 40) (by norm_num)] with θ h1 h2 h3 h4
    rw [𝒻           , sub_zero] at h2; exact ⟨h1, h2, h3, h4⟩
  obtain ⟨θ1, hθ1, hcot_lt, hn1_d, hn2_d⟩ := hev.exists
  have hθ1_pi : θ1 ∈ Ioo 0 Real.pi := ⟨by linarith [hθ1.1], hθ1.2⟩
  let cM : ℂ := ⟨sM 0 2, -sM 0 3⟩ * 𝓖           ((betaF (𝒢        θ1) : ℂ) * Complex.I)
  have hcM_norm : 1 / 2 < ‖cM‖ ^ 2 := by
    have hn : ‖cM‖ = ‖(⟨sM 0 2, -sM 0 3⟩ : ℂ)‖ := by
      dsimp [cM]; rw [norm_mul, 𝓙                            , mul_one]
    rw [hn, 𝔖              , 𝔇                   ]; dsimp
    have := (hnM 0 h0_mem).1; simp only [Fin.sum_univ_five, hsM0.1, hsM0.2.1, hsM0.2.2] at this
    linarith
  have hcM_ne : cM ≠ 0 := fun h => by simp [h] at hcM_norm; linarith
  let refM : ℝ → ℂ := fun φ => cM * 𝓖           (((2 : ℤ) : ℂ) * (φ : ℂ) * Complex.I)
  have href_eq : ∀ φ, refM φ = ⟨∑ a, sM 0 a * rot5 (φ + alphaF (𝒢        θ1)) (2 * φ + betaF (𝒢        θ1)) ![0, 0, 1, 0, 0] a,
      ∑ a, sM 0 a * rot5 (φ + alphaF (𝒢        θ1)) (2 * φ + betaF (𝒢        θ1)) ![0, 0, 0, -1, 0] a⟩ := by
    intro φ
    let ψ : ℝ := 2 * φ + betaF (𝒢        θ1)
    have hexp : cM * 𝓖           (((2 : ℤ) : ℂ) * (φ : ℂ) * Complex.I) =
        (⟨sM 0 2, -sM 0 3⟩ : ℂ) * ((𝒢        ψ : ℂ) + (𝒜        ψ : ℂ) * Complex.I) := by
      rw [𝔯                 , 𝔭                 , ← 𝔳                ]
      dsimp [cM, ψ]; rw [mul_assoc, ← 𝓾              ]; congr 2; push_cast; ring
    change cM * 𝓖           (((2 : ℤ) : ℂ) * (φ : ℂ) * Complex.I) = _
    rw [hexp]
    apply 𝔃           <;>
      (simp only [ψ, Fin.sum_univ_five, Fin.isValue, hsM0.1, hsM0.2.1, hsM0.2.2,
         rot5, 𝒲                   , 𝒳                  , 𝓌              ,
         𝔅             , 𝔙             , 𝓷             , 𝕀             ,
         𝓧                , 𝓹                , 𝔟           , 𝔡           ]; ring)
  have hΓM_c : ContinuousOn (fun p : ℝ × ℝ => ΓM p.1 p.2) (Icc (Real.pi / 2) θ1 ×ˢ Icc 0 (2 * Real.pi)) := by
    have hu_c : ContinuousOn (fun p : ℝ × ℝ => uM2 p.1 p.2) (Icc (Real.pi / 2) θ1 ×ˢ Icc 0 (2 * Real.pi)) := by
      rw [continuousOn_pi]; intro k
      have hr_c : ContinuousOn (fun p : ℝ × ℝ => 𝒢        (p.1 / 2) / 𝒜        (p.1 / 2))
          (Icc (Real.pi / 2) θ1 ×ˢ Icc 0 (2 * Real.pi)) :=
        ((𝓃.comp                   (continuous_fst.div_const 2)).continuousOn).div
          ((𝒬.comp                   (continuous_fst.div_const 2)).continuousOn)
          fun p hp => (𝒽                            (by linarith [hp.1.1]) (by linarith [hp.1.2, hθ1.2])).ne'
      fin_cases k <;> dsimp [uM2]
      · exact hr_c.mul (𝓃.comp                   continuous_snd).continuousOn
      · exact hr_c.mul (𝒬.comp                   continuous_snd).continuousOn
    have hs_c : ContinuousOn (fun p : ℝ × ℝ => sM (uM2 p.1 p.2)) (Icc (Real.pi / 2) θ1 ×ˢ Icc 0 (2 * Real.pi)) :=
      hcM.comp hu_c fun p hp => huM2_mem p.1 ⟨hp.1.1, by linarith [hp.1.2, hθ1.2]⟩ p.2
    have hsub : Icc (Real.pi / 2) θ1 ×ˢ Icc 0 (2 * Real.pi) ⊆ Ioo 0 Real.pi ×ˢ univ :=
      fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2, hθ1.2]⟩, trivial⟩
    have hd1 : ContinuousOn (fun p : ℝ × ℝ => ∑ a, sM (uM2 p.1 p.2) a * frameN1 p.1 p.2 a)
        (Icc (Real.pi / 2) θ1 ×ˢ Icc 0 (2 * Real.pi)) :=
      continuousOn_finsetSum _ fun a _ => ((continuous_apply a).comp_continuousOn hs_c).mul
        ((continuous_apply a).comp_continuousOn (hframe_c.1.mono hsub))
    have hd2 : ContinuousOn (fun p : ℝ × ℝ => ∑ a, sM (uM2 p.1 p.2) a * frameN2 p.1 p.2 a)
        (Icc (Real.pi / 2) θ1 ×ˢ Icc 0 (2 * Real.pi)) :=
      continuousOn_finsetSum _ fun a _ => ((continuous_apply a).comp_continuousOn hs_c).mul
        ((continuous_apply a).comp_continuousOn (hframe_c.2.mono hsub))
    have hmk : (fun p : ℝ × ℝ => ΓM p.1 p.2) = fun p =>
        ((∑ a, sM (uM2 p.1 p.2) a * frameN1 p.1 p.2 a : ℝ) : ℂ) +
        ((∑ a, sM (uM2 p.1 p.2) a * frameN2 p.1 p.2 a : ℝ) : ℂ) * Complex.I := by
      ext p; apply 𝔃           <;> simp [ΓM, coords]
    rw [hmk]
    exact (𝓈.comp_continuousOn                         hd1).add
      ((𝓈.comp_continuousOn                         hd2).mul continuousOn_const)
  have hlift1 : HasAngleLift (ΓM θ1) 2 := by
    refine hasAngleLift_of_pos_inner
      (by have hmk : Continuous (fun φ : ℝ => (θ1, φ)) := Continuous.prodMk_right θ1
          exact hΓM_c.comp (f := fun φ : ℝ => (θ1, φ)) hmk.continuousOn fun φ hφ => ⟨⟨hθ1.1.le, le_rfl⟩, hφ⟩)
      ((continuous_const.mul (𝔤.comp                      ((continuous_const.mul 𝓈                        ).mul continuous_const))).continuousOn)
      (by have hu : uM2 θ1 (2 * Real.pi) = uM2 θ1 0 := by ext k; fin_cases k <;> simp [uM2]
          dsimp only [ΓM, coords]; rw [hu, (hframe_per θ1).1, (hframe_per θ1).2])
      (by change cM * 𝓖           (((2 : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            cM * 𝓖           (((2 : ℤ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I)
          rw [show ((2 : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = ((2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
              𝔍                               ]; simp)
      (fun φ _ => ?_) (hasAngleLift_mode cM hcM_ne 2)
    have hdu : dist (uM2 θ1 φ) 0 < δs := by
      rw [dist_pi_lt_iff hδs]; intro k; fin_cases k <;> (dsimp [uM2]; rw [𝒻           , sub_zero, abs_mul])
      · exact (mul_le_of_le_one_right (abs_nonneg _) (𝒯                   φ)).trans_lt hcot_lt
      · exact (mul_le_of_le_one_right (abs_nonneg _) (𝒵                   φ)).trans_lt hcot_lt
    have hsv : ∀ a, |sM (uM2 θ1 φ) a - sM 0 a| < 1 / 40 := fun a => by
      have := hsMc (huM2_mem θ1 ⟨hθ1.1.le, hθ1.2.le⟩ φ) hdu
      rw [dist_pi_lt_iff (by norm_num)] at this; simpa [𝒻           ] using this a
    have hn1_1 : ∑ a, merN1 θ1 a ^ 2 = 1 := by
      have := full_frame_orthonormal hθ1_pi 0 3 3; simpa [dot5_rot5, sq] using this
    have hn2_1 : ∑ a, merN2 θ1 a ^ 2 = 1 := by
      have := full_frame_orthonormal hθ1_pi 0 4 4; simpa [dot5_rot5, sq] using this
    have hclose : ‖ΓM θ1 φ - refM φ‖ < 1 / 2 := by
      rw [href_eq φ]
      exact coords_close_aux _ _ _ _ _ _ _ _ hsv
        (fun a => by rw [dist_pi_lt_iff (by norm_num)] at hn1_d; simpa [𝒻           ] using hn1_d a)
        (fun a => by rw [dist_pi_lt_iff (by norm_num)] at hn2_d; simpa [𝒻           ] using hn2_d a)
        (hnM 0 h0_mem).2 hn1_1 hn2_1
    have href_n : ‖refM φ‖ = ‖cM‖ := by
      dsimp [refM]; rw [norm_mul, show ((2 : ℤ) : ℂ) * (φ : ℂ) * Complex.I =
        ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring, 𝓙                            , mul_one]
    have href_gt : (7 / 10 : ℝ) < ‖refM φ‖ := by
      rw [href_n]; nlinarith [norm_nonneg cM]
    have hid : (ΓM θ1 φ * star (refM φ)).re = ‖refM φ‖ ^ 2 + ((ΓM θ1 φ - refM φ) * star (refM φ)).re := by
      have h1 : ΓM θ1 φ * star (refM φ) = ((‖refM φ‖ ^ 2 : ℝ) : ℂ) + (ΓM θ1 φ - refM φ) * star (refM φ) := by
        have hmc : refM φ * star (refM φ) = ((‖refM φ‖ ^ 2 : ℝ) : ℂ) := by rw [𝓭               , 𝓺               , 𝓯                        ]
        linear_combination hmc
      have h2 : (((‖refM φ‖ ^ 2 : ℝ) : ℂ)).re = ‖refM φ‖ ^ 2 := 𝓧                 _
      rw [h1, 𝓷             , h2]
    have herr : |((ΓM θ1 φ - refM φ) * star (refM φ)).re| ≤ (1 / 2) * ‖refM φ‖ :=
      (𝓽                      _).trans (by rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_right hclose.le (norm_nonneg _))
    exact show 0 < (ΓM θ1 φ * star (refM φ)).re by rw [hid]; nlinarith [(abs_le.mp herr).1]
  refine (hasAngleLift_homotopy hθ1.1.le hΓM_c (fun θ hθ φ _ => ?_) (fun θ _ => ?_)).mpr hlift1
  · have hlt_pi : θ < Real.pi := lt_of_le_of_lt hθ.2 hθ1.2
    have hθ' : θ ∈ Ioo 0 Real.pi := ⟨by linarith [hθ.1], hlt_pi⟩
    have hst : stereo (-1) (uM2 θ φ) = sphPt 1 θ φ :=
      stereoM1_cot_half ⟨hθ.1, hlt_pi.le⟩ hlt_pi φ
    have hpar := normal_parseval hθ' φ (w := sM (uM2 θ φ))
      (by rw [← hst]; exact hoM _ (huM2_mem θ ⟨hθ.1, hlt_pi.le⟩ φ))
    intro h0
    have : (0 : ℝ) = ∑ a, sM (uM2 θ φ) a ^ 2 := by
      have hr := congr_arg 𝕒          h0; have hi := congr_arg 𝔩          h0
      dsimp [ΓM, coords] at hr hi; rw [hr, hi] at hpar; simpa [sq] using hpar
    linarith [(hnM _ (huM2_mem θ ⟨hθ.1, hlt_pi.le⟩ φ)).1]
  · have hu : uM2 θ (2 * Real.pi) = uM2 θ 0 := by ext k; fin_cases k <;> simp [uM2]
    simp [ΓM, coords, hu, (hframe_per θ).1, (hframe_per θ).2]

theorem no_hemisphere_normal_sections
    (sP sM : (Fin 2 → ℝ) → Fin 5 → ℝ)
    (hcP : ContinuousOn sP (cdisk2 1)) (hcM : ContinuousOn sM (cdisk2 1))
    (hoP : ∀ u ∈ cdisk2 1, ∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo 1 u) a i * sP u a = 0)
    (hoM : ∀ u ∈ cdisk2 1, ∀ i : Fin 3, ∑ a : Fin 5, coneJ (stereo (-1) u) a i * sM u a = 0)
    (hnP : ∀ u ∈ cdisk2 1, 1 / 2 < ∑ a : Fin 5, sP u a ^ 2 ∧ ∑ a : Fin 5, sP u a ^ 2 ≤ 2)
    (hnM : ∀ u ∈ cdisk2 1, 1 / 2 < ∑ a : Fin 5, sM u a ^ 2 ∧ ∑ a : Fin 5, sM u a ^ 2 ≤ 2)
    (heq : ∀ φ : ℝ, 0 < ∑ a : Fin 5,
      sP ![𝒢        φ, 𝒜        φ] a * sM ![𝒢        φ, 𝒜        φ] a) : False := by
  let coords (v : Fin 5 → ℝ) (θ φ : ℝ) : ℂ :=
    ⟨∑ a : Fin 5, v a * frameN1 θ φ a, ∑ a : Fin 5, v a * frameN2 θ φ a⟩
  let uP2 (θ φ : ℝ) : Fin 2 → ℝ := ![𝓅        (θ / 2) * 𝒢        φ, 𝓅        (θ / 2) * 𝒜        φ]
  let uM2 (θ φ : ℝ) : Fin 2 → ℝ :=
    let r := 𝒢        (θ / 2) / 𝒜        (θ / 2); ![r * 𝒢        φ, r * 𝒜        φ]
  let ΓP (θ φ : ℝ) : ℂ := coords (sP (uP2 θ φ)) θ φ
  let ΓM (θ φ : ℝ) : ℂ := coords (sM (uM2 θ φ)) θ φ
  have hpi : 0 < Real.pi := 𝓲          
  have huP2_mem : ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ φ, uP2 θ φ ∈ cdisk2 1 := fun θ hθ φ => by
    change (𝓅        (θ / 2) * 𝒢        φ) ^ 2 + (𝓅        (θ / 2) * 𝒜        φ) ^ 2 ≤ 1 ^ 2
    have htan : 0 ≤ 𝓅        (θ / 2) ∧ 𝓅        (θ / 2) ≤ 1 := by
      refine ⟨𝖃                                          (by linarith [hθ.1]) (by linarith [hθ.2]), ?_⟩
      rw [← 𝔱                   ]
      exact 𝔪.monotoneOn                     (by constructor <;> linarith [hθ.1, hθ.2])
        (by constructor <;> linarith) (by linarith [hθ.2])
    have : (𝓅        (θ / 2) * 𝒢        φ) ^ 2 + (𝓅        (θ / 2) * 𝒜        φ) ^ 2 =
        𝓅        (θ / 2) ^ 2 := by linear_combination 𝓅        (θ / 2) ^ 2 * 𝒷                      φ
    rw [this]; nlinarith
  have huM2_mem : ∀ θ ∈ Icc (Real.pi / 2) Real.pi, ∀ φ, uM2 θ φ ∈ cdisk2 1 := fun θ hθ φ => by
    let r := 𝒢        (θ / 2) / 𝒜        (θ / 2)
    change (r * 𝒢        φ) ^ 2 + (r * 𝒜        φ) ^ 2 ≤ 1 ^ 2
    have hsc : 0 ≤ 𝒢        (θ / 2) ∧ 𝒢        (θ / 2) ≤ 𝒜        (θ / 2) ∧ 0 < 𝒜        (θ / 2) := by
      have hs : 0 < 𝒜        (θ / 2) := 𝒽                            (by linarith [hθ.1]) (by linarith [hθ.2])
      have hc : 0 ≤ 𝒢        (θ / 2) := 𝖓                          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hle : 𝒢        (θ / 2) ≤ 𝒜        (θ / 2) := by
        by_cases h0 : 𝒢        (θ / 2) = 0
        · linarith
        · have hcp : 0 < 𝒢        (θ / 2) := lt_of_le_of_ne hc (Ne.symm h0)
          have h1 : (1 : ℝ) ≤ 𝓅        (θ / 2) := by
            rw [← 𝔱                   ]
            by_cases he : θ = Real.pi
            · exfalso; apply h0; rw [he]; exact 𝖑                  
            · exact 𝔪.monotoneOn                     (by constructor <;> linarith [𝓲          ])
                (by have hlt := lt_of_le_of_ne hθ.2 he; constructor <;> linarith [hθ.1, 𝓲          ]) (by linarith [hθ.1])
          rwa [𝓪                      , one_le_div hcp] at h1
      exact ⟨hc, hle, hs⟩
    have hr01 : 0 ≤ r ∧ r ≤ 1 := ⟨div_nonneg hsc.1 hsc.2.2.le, (div_le_one hsc.2.2).mpr hsc.2.1⟩
    have : (r * 𝒢        φ) ^ 2 + (r * 𝒜        φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * 𝒷                      φ
    rw [this]; nlinarith
  -- Continuity of `frameN1, frameN2` on `Ioo 0 π × ℝ` and `2π`-periodicity in `φ`
  obtain ⟨hmn1_c, hmn2_c, hmn1_0, hmn2_0, hmn1_pi, hmn2_pi⟩ := continuousOn_merN
  obtain ⟨hframe_c, hframe_per⟩ := frameN_cont_and_per hmn1_c hmn2_c
  have hliftP : HasAngleLift (ΓP (Real.pi / 2)) (-2) :=
    north_equator_lift sP hcP hoP hnP huP2_mem hframe_c hframe_per hmn1_0 hmn2_0
  have hliftM : HasAngleLift (ΓM (Real.pi / 2)) 2 :=
    south_equator_lift sM hcM hoM hnM huM2_mem hframe_c hframe_per hmn1_pi hmn2_pi
  have hhalf_eq : ∀ φ, uP2 (Real.pi / 2) φ = ![𝒢        φ, 𝒜        φ] ∧
      uM2 (Real.pi / 2) φ = ![𝒢        φ, 𝒜        φ] := fun φ => by
    have hq : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    exact ⟨by ext k; fin_cases k <;> simp [uP2, hq],
           by ext k; fin_cases k <;> simp [uM2, hq, 𝖒                   , 𝖆                   ]⟩
  have heq_c : ∀ {S : (Fin 2 → ℝ) → Fin 5 → ℝ}, ContinuousOn S (cdisk2 1) →
      ContinuousOn (fun φ => coords (S ![𝒢        φ, 𝒜        φ]) (Real.pi / 2) φ) (Icc 0 (2 * Real.pi)) :=
    fun {S} hSc => by
      have hs : ContinuousOn (fun φ : ℝ => S ![𝒢        φ, 𝒜        φ]) (Icc 0 (2 * Real.pi)) :=
        hSc.comp (continuous_pi fun k => by fin_cases k <;> dsimp; exacts [𝓃                  , 𝒬                  ]).continuousOn
          fun φ _ => by change 𝒢        φ ^ 2 + 𝒜        φ ^ 2 ≤ 1 ^ 2; linarith [𝒷                      φ]
      have hpr : Continuous (fun φ : ℝ => (Real.pi / 2, φ)) := Continuous.prodMk_right (Real.pi / 2)
      have hfn1 : ContinuousOn (frameN1 (Real.pi / 2)) (Icc 0 (2 * Real.pi)) :=
        hframe_c.1.comp (f := fun φ : ℝ => (Real.pi / 2, φ)) hpr.continuousOn
          fun _ _ => ⟨⟨half_pos hpi, half_lt_self hpi⟩, trivial⟩
      have hfn2 : ContinuousOn (frameN2 (Real.pi / 2)) (Icc 0 (2 * Real.pi)) :=
        hframe_c.2.comp (f := fun φ : ℝ => (Real.pi / 2, φ)) hpr.continuousOn
          fun _ _ => ⟨⟨half_pos hpi, half_lt_self hpi⟩, trivial⟩
      have hd1 : ContinuousOn (fun φ => ∑ a, S ![𝒢        φ, 𝒜        φ] a * frameN1 (Real.pi / 2) φ a) (Icc 0 (2 * Real.pi)) :=
        continuousOn_finsetSum _ fun a _ => ((continuous_apply a).comp_continuousOn hs).mul
          ((continuous_apply a).comp_continuousOn hfn1)
      have hd2 : ContinuousOn (fun φ => ∑ a, S ![𝒢        φ, 𝒜        φ] a * frameN2 (Real.pi / 2) φ a) (Icc 0 (2 * Real.pi)) :=
        continuousOn_finsetSum _ fun a _ => ((continuous_apply a).comp_continuousOn hs).mul
          ((continuous_apply a).comp_continuousOn hfn2)
      have hmk : (fun φ => coords (S ![𝒢        φ, 𝒜        φ]) (Real.pi / 2) φ) = fun φ =>
          ((∑ a, S ![𝒢        φ, 𝒜        φ] a * frameN1 (Real.pi / 2) φ a : ℝ) : ℂ) +
          ((∑ a, S ![𝒢        φ, 𝒜        φ] a * frameN2 (Real.pi / 2) φ a : ℝ) : ℂ) * Complex.I := by
        ext φ; apply 𝔃           <;> simp [coords]
      rw [hmk]
      exact (𝓈.comp_continuousOn                         hd1).add
        ((𝓈.comp_continuousOn                         hd2).mul continuousOn_const)
  have hliftM_neg2 : HasAngleLift (ΓM (Real.pi / 2)) (-2) := by
    refine hasAngleLift_of_pos_inner
      ((heq_c hcM).congr fun φ _ => by simp [ΓM, (hhalf_eq φ).2])
      ((heq_c hcP).congr fun φ _ => by simp [ΓP, (hhalf_eq φ).1])
      (by dsimp only [ΓM, coords]; rw [(hhalf_eq (2 * Real.pi)).2, (hhalf_eq 0).2, 𝕄              , 𝕃              , 𝕐            , 𝕍            , (hframe_per _).1, (hframe_per _).2])
      (by dsimp only [ΓP, coords]; rw [(hhalf_eq (2 * Real.pi)).1, (hhalf_eq 0).1, 𝕄              , 𝕃              , 𝕐            , 𝕍            , (hframe_per _).1, (hframe_per _).2])
      (fun φ _ => ?_) hliftP
    simp only [ΓM, ΓP, (hhalf_eq φ).1, (hhalf_eq φ).2, coords, 𝔅             ,
      𝓭               , 𝔷              , 𝕩              , mul_neg, sub_neg_eq_add]
    have hst : stereo 1 ![𝒢        φ, 𝒜        φ] = sphPt 1 (Real.pi / 2) φ := by
      rw [← (hhalf_eq φ).1]; exact stereo1_tan_half ⟨half_pos hpi, by linarith⟩ φ
    have hpar := normal_parseval ⟨half_pos hpi, half_lt_self hpi⟩ φ
      (v := sP ![𝒢        φ, 𝒜        φ]) (w := sM ![𝒢        φ, 𝒜        φ])
      (by rw [← hst]; exact hoP _ (by change 𝒢        φ ^ 2 + 𝒜        φ ^ 2 ≤ 1 ^ 2; linarith [𝒷                      φ]))
    have hcomm : (∑ a, sM ![𝒢        φ, 𝒜        φ] a * frameN1 (Real.pi / 2) φ a) *
        (∑ a, sP ![𝒢        φ, 𝒜        φ] a * frameN1 (Real.pi / 2) φ a) +
        (∑ a, sM ![𝒢        φ, 𝒜        φ] a * frameN2 (Real.pi / 2) φ a) *
        (∑ a, sP ![𝒢        φ, 𝒜        φ] a * frameN2 (Real.pi / 2) φ a) =
        ∑ a, sP ![𝒢        φ, 𝒜        φ] a * sM ![𝒢        φ, 𝒜        φ] a := by linarith
    rw [hcomm]; exact heq φ
  have hcontra : (-2 : ℤ) = 2 := hasAngleLift_unique hliftM_neg2 hliftM
  omega

end

end Mo286784Disproof

open scoped ContDiff Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286784.main) := by
  intro hmain
  let hk : (3 : ℕ) < 5 := by omega
  let g : (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 5) ℝ := fun _ => 1
  have hg_smooth : ∀ a b : Fin 5, ContDiff ℝ ∞ (fun p => g p a b) := fun _ _ => contDiff_const
  have hg_pos : ∀ p : Fin 5 → ℝ, (g p).PosDef := fun _ => Matrix.PosDef.one
  have hiso_F : ∀ᵐ x ∂(OMA.S_mo_286784.diskMeasure 3),
      (Mo286784Disproof.coneJ x)ᵀ * Mo286784Disproof.coneJ x =
        (g (OMA.S_mo_286784.diskEmbedding hk.le x)).submatrix
          (Fin.castLE hk.le) (Fin.castLE hk.le) := by
    filter_upwards [Mo286784Disproof.offAxis_ae_disk] with x hx
    rw [Mo286784Disproof.coneJ_isometric hx]
    ext i j; simp [g, 𝓠               , Fin.ext_iff]
  obtain ⟨Q, hQ, hQiso⟩ := hmain 5 g hg_smooth hg_pos 3 hk
    Mo286784Disproof.coneF Mo286784Disproof.coneJ Mo286784Disproof.coneF_hasW22Jacobian hiso_F
  obtain ⟨sP, sM, hcP, hcM, hoP, hoM, hnP, hnM, heq⟩ :=
    Mo286784Disproof.exists_hemisphere_normal_sections hQ hQiso
  exact Mo286784Disproof.no_hemisphere_normal_sections sP sM hcP hcM hoP hoM hnP hnM heq
