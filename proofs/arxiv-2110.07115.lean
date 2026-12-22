import OMAStatements.S_arxiv_2110_07115
import Mathlib
open Algebra renaming algebraMap_eq_smul_one → 𝕆,left_comm → 𝕻,smul_def → 𝖀,linearMap → ė
open Bool renaming false_eq_true → 𝔤
open Complex renaming exp_nat_mul → 𝔓,conj_ofReal → 𝔔,exp_add → 𝔯,ofReal_pow → 𝕀,exp → 𝕊,exp_pi_mul_I → 𝕨,conj_mul' → 𝕺,exp_zero → 𝕾,exp_conj → 𝕿,conj_I → 𝖆,star_def → Ď,ofReal_zero → ď,ofReal_one → Đ,ofReal_add → đ,norm_natCast → Ē,continuous_ofReal → ē,coe_algebraMap → Ĕ,I_mul_I → Ė
open Filter renaming eventually_gt_atTop → 𝕞,Tendsto → 𝖌,atTop → 𝖑,tendsto_id → œ,tendsto_atTop_mono → Ŕ,eventually_ge_atTop → ŕ
open Filter.Eventually renaming of_forall → 𝓦
open Finite renaming injective_iff_bijective → 𝓨
open Finset renaming mem_filter → 𝒞,univ → 𝒢,mem_univ → 𝒥,sum_congr → 𝒦,range → 𝒪,mem_range → 𝒬,card_filter_add_card_filter_not → 𝒯,mem_singleton → 𝒵,mem_insert → 𝒶,card_le_card → 𝒷,mem_image → 𝒻,sum_eq_single → 𝓀,card_univ → 𝓁,mul_sum → 𝓅,sum_ite_eq' → 𝓆,sum_eq_zero → 𝓊,sum_comm → 𝓏,sum_add_distrib → 𝓒,filter_eq_empty_iff → 𝓙,card_eq_zero → 𝓧,card_insert_of_notMem → 𝓬,mem_union_left → 𝓭,sum_apply → 𝓯,mem_erase → 𝓰,card_pair → 𝓱,prod_eq_zero → 𝓵,card_bij → 𝓹,mem_product → 𝓻,card_le_one → 𝓼,sum_le_sum → 𝔂,sum_filter → 𝔃,mem_union → 𝔉,add_sum_erase → 𝔏,card_pos → 𝔒,prod_congr → 𝔧,coe_filter → 𝔨,mem_image_of_mem → 𝔬,sum_sub_distrib → 𝔰,mem_union_right → 𝔱,sum_mul → 𝔶,mem_map → 𝔷,prod_univ_sum → 𝔸,disjoint_left → 𝔹,sum_mul_sum → 𝕂,card_filter → 𝕃,coe_range → 𝕏,card_union_of_disjoint → 𝕓,ssubset_iff_subset_ne → 𝕘,card_le_card_of_injOn → 𝕙,mem_coe → 𝕜,card_image_of_injOn → 𝕝,card_erase_of_mem → 𝕠,prod_mul_distrib → 𝕣,single_le_sum → 𝕭,filter_congr → 𝕯,card_product → 𝕰,card_lt_card → 𝕱,card_le_two → 𝕹,sum_ite_eq → 𝕽,sum_const → 𝖃,card_map → 𝖅,sum_bij → 𝖋,univ_sigma_univ → Ĳ,univ_eq_empty → ĳ,sum_singleton → Ĵ,sum_range_succ' → ĵ,sum_product' → Ķ,sum_product → ķ,sum_le_sum_of_subset → ĸ,sum_insert → Ĺ,sum_image → ĺ,sum_filter_add_sum_filter_not → Ļ,sum_eq_zero_iff_of_nonneg → ļ,sum_empty → Ľ,sum_biUnion → ľ,prod_sigma → Ŀ,prod_le_one → ŀ,prod_empty → Ł,prod_const_one → ł,prod_const → Ń,notMem_erase → ń,ne_of_mem_erase → Ņ,mem_sdiff → ņ,mem_of_mem_erase → Ň,filter_true_of_mem → ň,filter_false_of_mem → ŉ,eq_univ_of_forall → Ŋ,card_sdiff_add_card_eq_card → ŋ,card_le_univ → Ō,card_le_three → ō,card_image_le → Ŏ,card_image_iff → ŏ,card_eq_sum_ones → Ő,card_eq_sum_card_fiberwise → ő,card_empty → Œ
open Fintype renaming card → 𝒜,equivFin → 𝒱,card_subtype → 𝒸,card_fin → 𝒿,card_prod → 𝓎,sum_prod_type → 𝓘,card_congr → 𝓪,card_fun → 𝓮,card_eq_zero_iff → 𝓷,card_sum → 𝔅,card_le_of_surjective → 𝔊,card_sigma → 𝔙,card_pos_iff → 𝔵,card_le_of_injective → 𝕒,card_bool → 𝕸,sum_equiv → Ă,sum_eq_single → ă,prod_subtype_mul_prod_subtype → Ą,prod_equiv → ą,piFinset_univ → Ć,linearIndependent_iff → ć,card_subtype_le → Ĉ,card_subtype_compl → ĉ,card_pi → Ċ,card_perm → ċ,card_lt_of_surjective_not_injective → Č,card_coe → č
open Function renaming Injective → 𝒾,comp_apply → 𝓌,Involutive → 𝓐,update_of_ne → 𝓫,update → 𝕎,update_self → 𝖞,onFun → 𝖟,comp_def → Ā,Surjective → ā
open Function.Embedding renaming coeFn_mk → 𝓣,nonempty_of_card_le → 𝔟
open Function.Involutive renaming coe_toPerm → 𝔭,toPerm → 𝖇
open List renaming length_cons → 𝒩,cons_append → 𝓇,map_cons → 𝓉,ofFn → 𝓍,map_append → 𝓑,length_append → 𝓜,map_nil → 𝓡,getElem?_eq_getElem → 𝓥,mem_cons_of_mem → 𝓲,exists_cons_of_ne_nil → 𝓳,length_drop → 𝓴,append_nil → 𝓽,mem_cons_self → 𝓾,length_eq_zero_iff → 𝓿,getElem?_cons_zero → 𝔀,map_ofFn → 𝔑,nil_append → 𝔗,length_pos_iff → 𝔘,IsChain → 𝔚,prod_cons → 𝔡,getElem?_take → 𝔢,getElem?_drop → 𝔣,count_append → 𝔪,append_assoc → 𝔫,length_take → 𝔮,mem_append → 𝔳,head?_cons → 𝔴,get_eq_getElem → 𝕁,prod_nil → 𝕄,reverseRecOn → 𝕍,count → 𝕟,getElem?_eq_some_iff → 𝕡,count_singleton_self → 𝕢,map_map → 𝕩,isChain_cons_cons → 𝕫,getElem_cons_succ → 𝕬,length → 𝕴,mem_append_left → 𝕶,count_singleton → 𝕷,mem_singleton → 𝖂,cons_ne_nil → 𝖊,foldl_cons → 𝖎,tail_cons → 𝖐,mem_cons → 𝖒,mem_map → 𝖓,take_zero → Ś,take_succ_cons → ś,prod_replicate → Ŝ,prod_append → ŝ,ofFn_zero → Ş,ofFn_succ → ş
open Matrix renaming smul_mul → 𝒰,mul_apply → 𝒲,of_apply → 𝒳,mul_smul → 𝒴,single → 𝒹,conjTranspose_apply → 𝓂,conjTranspose_smul → 𝓃,trace → 𝓈,one_apply → 𝓓,one_mul → 𝓔,mul_add → 𝓖,add_mul → 𝓗,smul_apply → 𝓠,conjTranspose_one → 𝓢,conjTranspose_add → 𝓸,mul_sub → 𝔁,nonsing_inv_mul → 𝔄,of → 𝔇,mul_assoc → 𝔈,diag → 𝔎,single_apply → 𝔖,sub_mul → 𝔜,mul_one → 𝔞,one_apply_ne → 𝔾,add_apply → 𝕌,diagonal_conjTranspose → 𝕐,diagonal → 𝕕,isUnit_iff_isUnit_det → 𝕖,diagonal_mul_diagonal → 𝕗,transpose_apply → 𝕤,submatrix_apply → 𝕥,inv_eq_left_inv → 𝕦,trace_mul_comm → 𝕧,transpose_mul → 𝕪,diagonal_one → 𝕮,sub_apply → 𝖁,det_one → 𝖉,mulVec → 𝖍,unitaryGroup → ę,transpose_transpose → Ě,transpose → ě,trace_smul → Ĝ,trace_one → ĝ,trace_add → Ğ,sum_apply → ğ,star_eq_conjTranspose → Ġ,one_mulVec → ġ,one_apply_eq → Ģ,nonsing_inv_mul_cancel_left → ģ,neg_apply → Ĥ,mul_diagonal → ĥ,mulVec_sub → Ħ,mulVec_mulVec → ħ,mulVec_injective_iff_isUnit → Ĩ,mem_unitaryGroup_iff → ĩ,map_one → Ī,map_mul → ī,map_apply → Ĭ,inv_submatrix_equiv → ĭ,diagonal_mul → Į,det_smul → į,conjTranspose_sub → İ,conjTranspose_mul → ı
open Nat renaming pow_le_pow_right → 𝒽,add_sub_cancel → 𝓋,cast_ne_zero → 𝓚,sub_add_cancel → 𝔥,eq_zero_or_pos → 𝔦,strong_induction_on → 𝔲,le_zero → 𝕛,le_mul_self → 𝖏,lt_or_ge → 𝖔,zero_le → 𝖖
open Option renaming mem_def → 𝔛,mem_map_of_mem → Ę
open Option.some renaming injEq → 𝓛
open Real renaming norm_eq_abs → 𝕔,sin → 𝕲,cos → 𝕳,hasDerivAt_sin → ŗ,hasDerivAt_cos → Ř,cos_sq_add_sin_sq → ř
open Set renaming mem_setOf_eq → 𝓶,range → 𝔐,mem_singleton_iff → 𝕵,mem_Iio → 𝕼,mem_ofPred_eq → 𝖈
open Set.Finite renaming mem_toFinset → 𝕚,coe_toFinset → 𝖘


-- arxiv-2110.07115 (realigned Haar unitaries are asymptotically free), handle muhuuh.
-- Built by workers wCW (Weingarten box model, genus bound, (C2)/(C3), R1), wCZ (limit side and
-- main_of_R1), h15 (Weingarten asymptotics), wBX (Haar projection kit, k0 moments).

section
namespace OMA.HaarProj
open MeasureTheory
open scoped Matrix
noncomputable section
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
def toMat (v : ι × ι → ℂ) : Matrix ι ι ℂ := 𝔇         fun i j => v (i, j)
@[simp] lemma toMat_apply (v : ι × ι → ℂ) (i j : ι) : toMat v i j = v (i, j) := rfl
lemma toMat_add (v w : ι × ι → ℂ) : toMat (v + w) = toMat v + toMat w := by
  ext i j; simp
lemma toMat_smul (c : ℂ) (v : ι × ι → ℂ) : toMat (c • v) = c • toMat v := by
  ext i j; simp
def commutant (G : Set (Matrix ι ι ℂ)) : Submodule ℂ (ι × ι → ℂ) where
  carrier := {v | ∀ g ∈ G, g * toMat v = toMat v * g}
  add_mem' := by
    intro v w hv hw g hg
    simp only [𝓶               ] at hv hw ⊢
    rw [toMat_add, 𝓖             , 𝓗             , hv g hg, hw g hg]
  zero_mem' := by
    intro g _
    have : toMat (0 : ι × ι → ℂ) = 0 := by ext i j; simp
    simp [this]
  smul_mem' := by
    intro c v hv g hg
    simp only [𝓶               ] at hv ⊢
    rw [toMat_smul, 𝒴              , 𝒰              , hv g hg]
lemma norm_entry_le_one {g : Matrix ι ι ℂ} (hg : gᴴ * g = 1) (i j : ι) : ‖g i j‖ ≤ 1 := by
  have h := congrFun (congrFun hg j) j
  simp only [𝒲               , 𝓂                         , Ģ                  ] at h
  have h2 : (∑ k, ‖g k j‖ ^ 2 : ℝ) = 1 := by
    have : (∑ k, ((‖g k j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [← h]
      refine 𝒦                rfl fun k _ => ?_
      rw [𝕀                 , ← 𝕺                ]
      rfl
    exact_mod_cast this
  have h3 : ‖g i j‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact 𝕭                    (f := fun k => ‖g k j‖ ^ 2) (fun k _ => by positivity)
      (𝒥               i)
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3
structure HaarData (μ : Measure Ω) (M : Ω → Matrix ι ι ℂ) (G : Set (Matrix ι ι ℂ)) : Prop where
  prob : IsProbabilityMeasure μ
  meas : ∀ F : Matrix ι ι ℂ → ℂ, Continuous F → AEStronglyMeasurable (fun ω => F (M ω)) μ
  mem : ∀ᵐ ω ∂μ, M ω ∈ G
  unit : ∀ g ∈ G, gᴴ * g = 1 ∧ g * gᴴ = 1
  inv : ∀ g ∈ G, ∀ F : Matrix ι ι ℂ → ℂ, Continuous F →
    ∫ ω, F (g * M ω) ∂μ = ∫ ω, F (M ω) ∂μ
variable {μ : Measure Ω} {M : Ω → Matrix ι ι ℂ} {G : Set (Matrix ι ι ℂ)}
lemma HaarData.bdd (h : HaarData μ M G) : ∀ᵐ ω ∂μ, ∀ i j, ‖M ω i j‖ ≤ 1 := by
  filter_upwards [h.mem] with ω hω i j
  exact norm_entry_le_one (h.unit _ hω).1 i j
lemma HaarData.integrable_entry (h : HaarData μ M G) (i k j l : ι) (c : ℂ) :
    Integrable (fun ω => M ω i k * c * star (M ω j l)) μ := by
  have := h.prob
  refine Integrable.of_bound
    (((h.meas _ (continuous_apply_apply i k)).mul aestronglyMeasurable_const).mul
    (h.meas _ (continuous_apply_apply j l)).star) (‖c‖) ?_
  filter_upwards [h.bdd] with ω hω
  rw [norm_mul, norm_mul, norm_star]
  have h1 := hω i k
  have h2 := hω j l
  calc ‖M ω i k‖ * ‖c‖ * ‖M ω j l‖ ≤ 1 * ‖c‖ * 1 := by gcongr
    _ = ‖c‖ := by ring
lemma conj_entry (A X : Matrix ι ι ℂ) (i j : ι) :
    (A * X * Aᴴ) i j = ∑ k, ∑ l, A i k * X k l * star (A j l) := by
  simp only [𝒲               , 𝓂                         , 𝔶             ]
  rw [𝓏              ]
lemma HaarData.integrable_conj (h : HaarData μ M G) (X : Matrix ι ι ℂ) (i j : ι) :
    Integrable (fun ω => (M ω * X * (M ω)ᴴ) i j) μ := by
  simp_rw [conj_entry]
  exact integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ =>
    h.integrable_entry i k j l (X k l)
def avg (h : HaarData μ M G) : (ι × ι → ℂ) →ₗ[ℂ] (ι × ι → ℂ) where
  toFun v p := ∫ ω, (M ω * toMat v * (M ω)ᴴ) p.1 p.2 ∂μ
  map_add' v w := by
    funext p
    simp only [Pi.add_apply, toMat_add, 𝓖             , 𝓗             , 𝕌               ]
    exact integral_add (h.integrable_conj _ _ _) (h.integrable_conj _ _ _)
  map_smul' c v := by
    funext p
    simp only [Pi.smul_apply, toMat_smul, 𝒴              , 𝒰              , 𝓠                ,
      smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _
lemma avg_apply (h : HaarData μ M G) (v : ι × ι → ℂ) (p : ι × ι) :
    avg h v p = ∫ ω, (M ω * toMat v * (M ω)ᴴ) p.1 p.2 ∂μ := rfl
lemma avg_conj (h : HaarData μ M G) (v : ι × ι → ℂ) {g : Matrix ι ι ℂ} (hg : g ∈ G) :
    g * toMat (avg h v) * gᴴ = toMat (avg h v) := by
  ext i j
  rw [conj_entry, toMat_apply, avg_apply]
  have hF : Continuous (fun A : Matrix ι ι ℂ => (A * toMat v * Aᴴ) i j) := by
    simp_rw [conj_entry]
    refine continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun l _ => ?_
    exact ((continuous_apply_apply i k).mul continuous_const).mul
      (continuous_apply_apply j l).star
  rw [← h.inv g hg _ hF]
  have hexp : ∀ ω, ((g * M ω) * toMat v * (g * M ω)ᴴ) i j =
      ∑ k, ∑ l, g i k * (M ω * toMat v * (M ω)ᴴ) k l * star (g j l) := by
    intro ω
    rw [ı                       , ← conj_entry]
    simp only [𝔈               ]
  simp_rw [hexp]
  have hint : ∀ k l, Integrable
      (fun ω => g i k * (M ω * toMat v * (M ω)ᴴ) k l * star (g j l)) μ :=
    fun k l => ((h.integrable_conj _ k l).const_mul _).mul_const _
  rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hint k l]
  refine 𝒦                rfl fun k _ => ?_
  rw [integral_finset_sum _ fun l _ => hint k l]
  refine 𝒦                rfl fun l _ => ?_
  simp only [toMat_apply, avg_apply]
  rw [integral_mul_const, integral_const_mul]
lemma avg_mem (h : HaarData μ M G) (v : ι × ι → ℂ) : avg h v ∈ commutant G := by
  intro g hg
  have h1 := avg_conj h v hg
  have hu := (h.unit g hg).1
  calc g * toMat (avg h v) = g * toMat (avg h v) * (gᴴ * g) := by rw [hu, 𝔞             ]
    _ = (g * toMat (avg h v) * gᴴ) * g := by simp only [𝔈               ]
    _ = toMat (avg h v) * g := by rw [h1]
lemma avg_fix (h : HaarData μ M G) (v : ι × ι → ℂ) (hv : v ∈ commutant G) : avg h v = v := by
  have := h.prob
  funext p
  rw [avg_apply]
  have hae : ∀ᵐ ω ∂μ, (M ω * toMat v * (M ω)ᴴ) p.1 p.2 = v p := by
    filter_upwards [h.mem] with ω hω
    rw [hv _ hω, 𝔈               , (h.unit _ hω).2, 𝔞             , toMat_apply]
  rw [integral_congr_ae hae]
  simp
lemma avg_isProj (h : HaarData μ M G) : LinearMap.IsProj (commutant G) (avg h) :=
  ⟨avg_mem h, avg_fix h⟩
lemma trace_avg (h : HaarData μ M G) :
    LinearMap.trace ℂ _ (avg h) = ∫ ω, (M ω).trace * star (M ω).trace ∂μ := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (ι × ι)), LinearMap.toMatrix_eq_toMatrix',
    𝓈           ]
  simp only [𝔎          , LinearMap.toMatrix'_apply, avg_apply]
  have hentry : ∀ (p : ι × ι) ω, (M ω * toMat (Pi.single p 1) * (M ω)ᴴ) p.1 p.2 =
      M ω p.1 p.1 * star (M ω p.2 p.2) := by
    intro p ω
    rw [conj_entry]
    simp only [toMat_apply, Pi.single_apply, Prod.ext_iff]
    simp [ite_and, 𝓆                 ]
  simp_rw [hentry]
  rw [← integral_finset_sum _ fun p _ => by simpa using h.integrable_entry p.1 p.1 p.2 p.2 1]
  congr 1
  funext ω
  rw [𝓘                    ]
  simp only [𝓈           , 𝔎          , star_sum, 𝕂                 ]
theorem integral_trace_mul_star (h : HaarData μ M G) :
    ∫ ω, (M ω).trace * star (M ω).trace ∂μ = (Module.finrank ℂ (commutant G) : ℂ) := by
  rw [← trace_avg h, (avg_isProj h).trace]
end
end OMA.HaarProj
namespace OMA.HaarProj
open MeasureTheory
open scoped Matrix
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def unitaries (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (Matrix ι ι ℂ) :=
  {g | gᴴ * g = 1 ∧ g * gᴴ = 1}
def signAt (a : ι) : Matrix ι ι ℂ := 𝕕               fun i => if i = a then -1 else 1
lemma signAt_mem (a : ι) : signAt a ∈ unitaries ι := by
  have key : 𝕕               (fun i => star (if i = a then (-1 : ℂ) else 1) *
      (if i = a then (-1 : ℂ) else 1)) = 1 := by
    rw [← 𝕮                  ]
    congr 1
    funext i
    by_cases hi : i = a <;> simp [hi]
  have key' : 𝕕               (fun i => (if i = a then (-1 : ℂ) else 1) *
      star (if i = a then (-1 : ℂ) else 1)) = 1 := by
    rw [← 𝕮                  ]
    congr 1
    funext i
    by_cases hi : i = a <;> simp [hi]
  refine ⟨?_, ?_⟩
  · rw [signAt, 𝕐                            , 𝕗                           ]
    exact key
  · rw [signAt, 𝕐                            , 𝕗                           ]
    exact key'
def permMat (σ : Equiv.Perm ι) : Matrix ι ι ℂ := 𝔇         fun i j => if i = σ j then 1 else 0
lemma permMat_mul_apply (σ : Equiv.Perm ι) (X : Matrix ι ι ℂ) (i j : ι) :
    (permMat σ * X) i j = X (σ.symm i) j := by
  simp only [𝒲               , permMat, 𝒳              , ite_mul, one_mul, zero_mul]
  rw [𝓀                    (σ.symm i)]
  · simp
  · intro k _ hk
    have : i ≠ σ k := fun h => hk (by rw [h]; simp)
    simp [this]
  · simp
lemma mul_permMat_apply (σ : Equiv.Perm ι) (X : Matrix ι ι ℂ) (i j : ι) :
    (X * permMat σ) i j = X i (σ j) := by
  simp only [𝒲               , permMat, 𝒳              , mul_ite, mul_one, mul_zero]
  rw [𝓆                 ]
  simp
lemma permMat_mem (σ : Equiv.Perm ι) : permMat σ ∈ unitaries ι := by
  constructor
  · ext j k
    simp only [𝒲               , 𝓂                         , permMat, 𝒳              ,
      𝓓               ]
    rw [𝓀                    (σ j)]
    · simp [σ.injective.eq_iff]
    · intro i _ hi
      simp [hi]
    · simp
  · ext j k
    simp only [𝒲               , 𝓂                         , permMat, 𝒳              ,
      𝓓               ]
    rw [𝓀                    (σ.symm j)]
    · by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk, Ne.symm hjk]
    · intro x _ hx
      have : j ≠ σ x := fun h => hx (by rw [h]; simp)
      simp [this]
    · simp
def oneVec (ι : Type*) [DecidableEq ι] : ι × ι → ℂ := fun p => if p.1 = p.2 then 1 else 0
lemma toMat_oneVec : toMat (oneVec ι) = 1 := by
  ext i j; simp [oneVec, 𝓓               ]
lemma commutant_unitaries : commutant (unitaries ι) = Submodule.span ℂ {oneVec ι} := by
  apply le_antisymm
  · intro v hv
    have hoff : ∀ a b, a ≠ b → v (a, b) = 0 := by
      intro a b hab
      have h := congrFun (congrFun (hv (signAt a) (signAt_mem a)) a) b
      simp only [signAt, Į                  , ĥ                  , toMat_apply] at h
      rw [if_neg (Ne.symm hab), if_pos trivial] at h
      have : (2 : ℂ) * v (a, b) = 0 := by linear_combination -h
      simpa using this
    have hdiag : ∀ a b, v (a, a) = v (b, b) := by
      intro a b
      have h := congrFun (congrFun (hv (permMat (Equiv.swap a b)) (permMat_mem _)) b) a
      rw [permMat_mul_apply, mul_permMat_apply] at h
      simpa [Equiv.symm_swap, Equiv.swap_apply_right, Equiv.swap_apply_left] using h
    rcases isEmpty_or_nonempty ι with hemp | ⟨⟨a⟩⟩
    · have : v = 0 := funext fun p => (IsEmpty.false p.1).elim
      rw [this]; exact Submodule.zero_mem _
    · rw [Submodule.mem_span_singleton]
      refine ⟨v (a, a), ?_⟩
      funext p
      simp only [Pi.smul_apply, oneVec, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with hp
      · rw [hdiag a p.1]
        rcases p with ⟨p1, p2⟩
        simp only at hp
        rw [hp]
      · exact (hoff p.1 p.2 hp).symm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    intro g _
    simp [toMat_oneVec]
lemma finrank_commutant_unitaries [Nonempty ι] :
    Module.finrank ℂ (commutant (unitaries ι)) = 1 := by
  rw [commutant_unitaries]
  apply finrank_span_singleton
  intro h
  obtain ⟨a⟩ := ‹Nonempty ι›
  have := congrFun h (a, a)
  simp [oneVec] at this
theorem integral_trace_mul_star_unitary {Ω : Type*} [MeasurableSpace Ω] [Nonempty ι]
    {μ : Measure Ω} {M : Ω → Matrix ι ι ℂ} (h : HaarData μ M (unitaries ι)) :
    ∫ ω, (M ω).trace * star (M ω).trace ∂μ = 1 := by
  rw [integral_trace_mul_star h, finrank_commutant_unitaries]
  simp
end
end OMA.HaarProj
namespace OMA.HaarProj
open MeasureTheory
open scoped Matrix
noncomputable section
variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {μ : Measure Ω} {M : Ω → Matrix ι ι ℂ} {G : Set (Matrix ι ι ℂ)}
lemma HaarData.map (h : HaarData μ M G) (Φ : Matrix ι ι ℂ →* Matrix κ κ ℂ) (hΦ : Continuous Φ)
    (hu : ∀ g ∈ G, (Φ g)ᴴ * Φ g = 1 ∧ Φ g * (Φ g)ᴴ = 1) :
    HaarData μ (fun ω => Φ (M ω)) (Φ '' G) where
  prob := h.prob
  meas F hF := h.meas (fun A => F (Φ A)) (hF.comp hΦ)
  mem := by
    filter_upwards [h.mem] with ω hω
    exact ⟨M ω, hω, rfl⟩
  unit := by
    rintro _ ⟨g, hg, rfl⟩
    exact hu g hg
  inv := by
    rintro _ ⟨g, hg, rfl⟩ F hF
    have := h.inv g hg (fun A => F (Φ A)) (hF.comp hΦ)
    simpa only [map_mul] using this
def kpow (k : ℕ) (A : Matrix ι ι ℂ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  𝔇         fun I J => ∏ a, A (I a) (J a)
lemma kpow_mul (k : ℕ) (A B : Matrix ι ι ℂ) : kpow k (A * B) = kpow k A * kpow k B := by
  ext I J
  simp only [kpow, 𝒳              , 𝒲               ]
  rw [𝔸                   ]
  simp only [Ć                    , ← 𝕣                      ]
lemma kpow_one (k : ℕ) : kpow k (1 : Matrix ι ι ℂ) = 1 := by
  ext I J
  simp only [kpow, 𝒳              , 𝓓               ]
  by_cases hIJ : I = J
  · subst hIJ; simp
  · rw [if_neg hIJ]
    obtain ⟨a, ha⟩ : ∃ a, I a ≠ J a := by
      by_contra hc
      exact hIJ (funext fun a => not_not.mp fun h => hc ⟨a, h⟩)
    exact 𝓵                   (𝒥               a) (by simp [ha])
def kpowHom (k : ℕ) : Matrix ι ι ℂ →* Matrix (Fin k → ι) (Fin k → ι) ℂ where
  toFun := kpow k
  map_one' := kpow_one k
  map_mul' := kpow_mul k
lemma kpow_conjTranspose (k : ℕ) (A : Matrix ι ι ℂ) : kpow k Aᴴ = (kpow k A)ᴴ := by
  ext I J
  simp [kpow, 𝓂                         , star_prod]
lemma continuous_kpow (k : ℕ) : Continuous (kpow (ι := ι) k) := by
  refine continuous_pi fun I => continuous_pi fun J => ?_
  simp only [kpow, 𝒳              ]
  exact continuous_finset_prod _ fun a _ => continuous_apply_apply (I a) (J a)
lemma trace_kpow (k : ℕ) (A : Matrix ι ι ℂ) : (kpow k A).trace = A.trace ^ k := by
  simp only [𝓈           , 𝔎          , kpow, 𝒳              ]
  rw [← Fin.prod_const, 𝔸                   ]
  simp
lemma kpow_unitary (k : ℕ) {g : Matrix ι ι ℂ} (hg : gᴴ * g = 1 ∧ g * gᴴ = 1) :
    (kpow k g)ᴴ * kpow k g = 1 ∧ kpow k g * (kpow k g)ᴴ = 1 := by
  rw [← kpow_conjTranspose, ← kpow_mul, ← kpow_mul, hg.1, hg.2, kpow_one]
  exact ⟨rfl, rfl⟩
theorem integral_trace_pow_mul_star (h : HaarData μ M G) (k : ℕ) :
    ∫ ω, (M ω).trace ^ k * star ((M ω).trace ^ k) ∂μ =
      (Module.finrank ℂ (commutant (kpowHom k '' G)) : ℂ) := by
  have h' := h.map (kpowHom k) (continuous_kpow k) fun g hg => kpow_unitary k (h.unit g hg)
  rw [← integral_trace_mul_star h']
  congr 1
  funext ω
  change (M ω).trace ^ k * star ((M ω).trace ^ k) =
    (kpow k (M ω)).trace * star (kpow k (M ω)).trace
  rw [trace_kpow]
end
end OMA.HaarProj
end
section
open scoped Matrix BigOperators
namespace OMA.HaarProj
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
def permOp (σ : Equiv.Perm (Fin p)) : Matrix (Fin p → ι) (Fin p → ι) ℂ :=
  𝔇         fun I J => if I = J ∘ σ then 1 else 0
def permVec (σ : Equiv.Perm (Fin p)) : (Fin p → ι) × (Fin p → ι) → ℂ :=
  fun q => if q.1 = q.2 ∘ σ then 1 else 0
lemma toMat_permVec (σ : Equiv.Perm (Fin p)) : toMat (permVec (ι := ι) σ) = permOp σ := by
  ext I J; rfl
lemma comp_symm_iff (σ : Equiv.Perm (Fin p)) (I K : Fin p → ι) : I = K ∘ σ ↔ K = I ∘ σ.symm := by
  constructor
  · rintro rfl; funext s; simp
  · rintro rfl; funext s; simp
lemma kpow_mul_permOp (A : Matrix ι ι ℂ) (σ : Equiv.Perm (Fin p)) :
    kpow p A * permOp σ = permOp σ * kpow p A := by
  ext I J
  simp only [𝒲               , kpow, permOp, 𝒳              , mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul]
  simp_rw [comp_symm_iff σ I]
  rw [𝓆                 , 𝓆                 ]
  simp only [𝒥              , if_true, 𝓌                  ]
  exact ą                  σ _ _ (fun s => by simp)
lemma permVec_mem (σ : Equiv.Perm (Fin p)) :
    permVec σ ∈ commutant (kpowHom p '' unitaries ι) := by
  rintro _ ⟨W, _, rfl⟩
  rw [toMat_permVec]
  exact kpow_mul_permOp W σ
def drho (p : ℕ) (G : Matrix ι ι ℂ) : Matrix (Fin p → ι) (Fin p → ι) ℂ :=
  𝔇         fun I J => ∑ s, (∏ t ∈ 𝒢.erase           s, (1 : Matrix ι ι ℂ) (I t) (J t)) * G (I s) (J s)
def curve (G Q : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  1 + (𝕲        θ : ℂ) • G + ((𝕳        θ : ℂ) - 1) • Q
lemma hasDerivAt_curve_entry (G Q : Matrix ι ι ℂ) (x y : ι) :
    HasDerivAt (fun θ : ℝ => curve G Q θ x y) (G x y) 0 := by
  have h1 : HasDerivAt (fun θ : ℝ => (𝕲        θ : ℂ)) 1 0 := by
    simpa using (ŗ                   0).ofReal_comp
  have h2 : HasDerivAt (fun θ : ℝ => (𝕳        θ : ℂ) - 1) 0 0 := by
    simpa using ((Ř                   0).ofReal_comp).sub_const 1
  have e : (fun θ : ℝ => curve G Q θ x y) = fun θ : ℝ => (1 : Matrix ι ι ℂ) x y +
      ((𝕲        θ : ℂ) * G x y + ((𝕳        θ : ℂ) - 1) * Q x y) := by
    funext θ
    simp only [curve, 𝕌               , 𝓠                , smul_eq_mul]
    ring
  rw [e]
  have := ((h1.mul_const (G x y)).add (h2.mul_const (Q x y))).const_add ((1 : Matrix ι ι ℂ) x y)
  simpa using this
lemma curve_zero (G Q : Matrix ι ι ℂ) : curve G Q 0 = 1 := by
  simp [curve]
lemma hasDerivAt_kpow_curve (G Q : Matrix ι ι ℂ) (I J : Fin p → ι) :
    HasDerivAt (fun θ : ℝ => kpow p (curve G Q θ) I J) (drho p G I J) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := 𝒢          )
    (f := fun s θ => curve G Q θ (I s) (J s)) (f' := fun s => G (I s) (J s))
    (fun s _ => hasDerivAt_curve_entry G Q (I s) (J s))
  simp only [curve_zero, smul_eq_mul] at h
  exact h
lemma comm_drho {X : Matrix (Fin p → ι) (Fin p → ι) ℂ}
    (hX : ∀ W ∈ unitaries ι, kpow p W * X = X * kpow p W)
    (G Q : Matrix ι ι ℂ) (hW : ∀ θ : ℝ, curve G Q θ ∈ unitaries ι) :
    drho p G * X = X * drho p G := by
  ext I J
  have d1 : HasDerivAt (fun θ => (kpow p (curve G Q θ) * X) I J) ((drho p G * X) I J) 0 := by
    simp only [𝒲               ]
    exact HasDerivAt.fun_sum fun K _ => (hasDerivAt_kpow_curve G Q I K).mul_const (X K J)
  have d2 : HasDerivAt (fun θ => (X * kpow p (curve G Q θ)) I J) ((X * drho p G) I J) 0 := by
    simp only [𝒲               ]
    exact HasDerivAt.fun_sum fun K _ => (hasDerivAt_kpow_curve G Q K J).const_mul (X I K)
  have d4 : HasDerivAt (fun _ : ℝ => (0 : ℂ)) ((drho p G * X) I J - (X * drho p G) I J) 0 :=
    (d1.sub d2).congr_of_eventuallyEq (𝓦                           fun θ =>
      (by rw [hX _ (hW θ), sub_self] :
        (kpow p (curve G Q θ) * X) I J - (X * kpow p (curve G Q θ)) I J = 0).symm)
  exact sub_eq_zero.mp (d4.unique (hasDerivAt_const 0 0))
lemma curve_mem (G Q : Matrix ι ι ℂ) (hG : Gᴴ = -G) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hGQ : G * Q = G) (hQG : Q * G = G) (hGG : G * G = -Q) (θ : ℝ) :
    curve G Q θ ∈ unitaries ι := by
  set s : ℂ := (𝕲        θ : ℂ) with hs
  set d : ℂ := (𝕳        θ : ℂ) - 1 with hd
  have hss : star s = s := by rw [hs]; exact 𝔔                   _
  have hds : star d = d := by rw [hd, star_sub, star_one, Ď               , 𝔔                  ]
  have key : 2 * d + s ^ 2 + d ^ 2 = 0 := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (ř                      θ)
    simp only [đ                 , 𝕀                 , Đ                 ] at h
    rw [hd, hs]
    linear_combination h
  have hct : (curve G Q θ)ᴴ = 1 - s • G + d • Q := by
    simp only [curve, 𝓸                       , 𝓃                        , 𝓢                       ,
      hG, hQ, ← hs, ← hd, hss, hds, smul_neg]
    abel
  have e1 : (curve G Q θ)ᴴ * curve G Q θ = 1 + (2 * d + s ^ 2 + d ^ 2) • Q := by
    rw [hct]
    simp only [curve, ← hs, ← hd, 𝓗             , 𝓖             , 𝔜             , 𝔁             ,
      𝒰              , 𝒴              , 𝓔             , 𝔞             , hGG, hGQ, hQG, hQQ, smul_neg,
      smul_smul]
    module
  have e2 : curve G Q θ * (curve G Q θ)ᴴ = 1 + (2 * d + s ^ 2 + d ^ 2) • Q := by
    rw [hct]
    simp only [curve, ← hs, ← hd, 𝓗             , 𝓖             , 𝔜             , 𝔁             ,
      𝒰              , 𝒴              , 𝓔             , 𝔞             , hGG, hGQ, hQG, hQQ, smul_neg,
      smul_smul]
    module
  refine ⟨?_, ?_⟩
  · rw [e1, key, zero_smul, add_zero]
  · rw [e2, key, zero_smul, add_zero]
open Matrix in
lemma drho_add (G H : Matrix ι ι ℂ) : drho p (G + H) = drho p G + drho p H := by
  ext I J; simp [drho, mul_add, 𝓒                     ]
open Matrix in
lemma drho_smul (c : ℂ) (G : Matrix ι ι ℂ) : drho p (c • G) = c • drho p G := by
  ext I J; simp [drho, 𝓅             , mul_left_comm]
lemma drho_sub (G H : Matrix ι ι ℂ) : drho p (G - H) = drho p G - drho p H := by
  rw [sub_eq_add_neg, drho_add, ← neg_one_smul ℂ H, drho_smul, neg_one_smul, ← sub_eq_add_neg]
lemma single_neg' (a b : ι) (c : ℂ) : 𝒹             a b (-c) = -𝒹             a b c := by
  ext x y
  simp only [𝔖                  , Ĥ               ]
  split_ifs <;> simp
lemma comm_drho_single {X : Matrix (Fin p → ι) (Fin p → ι) ℂ}
    (hX : ∀ W ∈ unitaries ι, kpow p W * X = X * kpow p W) (a b : ι) :
    drho p (𝒹             a b 1) * X = X * drho p (𝒹             a b 1) := by
  by_cases hab : a = b
  · subst hab
    have h := comm_drho hX (Complex.I • 𝒹             a a 1) (𝒹             a a 1)
      (curve_mem _ _ (by simp [𝓃                        , single_neg']) (by simp) (by simp)
        (by simp [𝒰              ]) (by simp [𝒴              ])
        (by simp [𝒰              , 𝒴              , smul_smul, single_neg']))
    rw [drho_smul, 𝒰              , 𝒴              ] at h
    exact smul_right_injective _ Complex.I_ne_zero h
  · have hba : b ≠ a := Ne.symm hab
    set Q : Matrix ι ι ℂ := 𝒹             a a 1 + 𝒹             b b 1 with hQ
    have hQQ : Q * Q = Q := by
      simp [hQ, 𝓗             , 𝓖             , hab, hba]
    have h1 := comm_drho hX (𝒹             b a 1 - 𝒹             a b 1) Q
      (curve_mem _ _ (by simp [İ                       , sub_eq_add_neg])
        (by simp [hQ, 𝓸                       ]) hQQ
        (by simp [hQ, 𝔜             , 𝓖             , hab, hba] <;> abel)
        (by simp [hQ, 𝓗             , 𝔁             , hab, hba] <;> abel)
        (by simp [hQ, 𝔜             , 𝔁             , hab, hba] <;> abel))
    have h2 := comm_drho hX (Complex.I • (𝒹             a b 1 + 𝒹             b a 1)) Q
      (curve_mem _ _ (by simp [𝓃                        , 𝓸                       , single_neg'] <;> abel)
        (by simp [hQ, 𝓸                       ]) hQQ
        (by simp [hQ, 𝒰              , 𝓗             , 𝓖             , hab, hba] <;> abel)
        (by simp [hQ, 𝒴              , 𝓗             , 𝓖             , hab, hba] <;> abel)
        (by simp [hQ, 𝒰              , 𝒴              , smul_smul, 𝓗             , 𝓖             ,
          hab, hba, single_neg'] <;> abel))
    have e : 𝒹             a b (1 : ℂ) = ((1 / 2 : ℂ) • ((Complex.I * -1) • (Complex.I •
        (𝒹             a b 1 + 𝒹             b a 1)) - (𝒹             b a 1 - 𝒹             a b 1))) := by
      have : Complex.I * -1 * Complex.I = 1 := by rw [mul_comm, ← mul_assoc, Ė              ]; ring
      rw [smul_smul, this, one_smul]
      module
    rw [e, drho_smul, drho_sub, drho_smul, 𝒰              , 𝒴              , 𝔜             ,
      𝔁             , 𝒰              , 𝒴              , h1, h2]
lemma drho_single_diag (a : ι) (I J : Fin p → ι) :
    drho p (𝒹             a a 1) I J =
      if I = J then ((𝒢.filter           fun s => I s = a).card : ℂ) else 0 := by
  simp only [drho, 𝒳              , 𝔖                  , 𝓓               ]
  split_ifs with hIJ
  · subst hIJ
    simp only [if_true, ł                    , one_mul, and_self]
    rw [𝕃                 ]
    push_cast
    refine 𝒦                rfl fun s _ => ?_
    by_cases h : a = I s <;> simp [h, eq_comm]
  · refine 𝓊                  fun s _ => ?_
    by_cases h : a = I s ∧ a = J s
    · obtain ⟨h1, h2⟩ := h
      have : ∃ t ∈ 𝒢.erase           s, I t ≠ J t := by
        by_contra hc
        push Not at hc
        apply hIJ
        funext t
        by_cases hts : t = s
        · subst hts; rw [← h1, ← h2]
        · exact hc t (𝓰.mpr                ⟨hts, 𝒥               t⟩)
      obtain ⟨t, ht, hne⟩ := this
      rw [𝓵                   ht (by simp [hne])]
      simp
    · simp [h]
lemma count_eq_of_comm {X : Matrix (Fin p → ι) (Fin p → ι) ℂ}
    (hX : ∀ W ∈ unitaries ι, kpow p W * X = X * kpow p W) (I J : Fin p → ι) (hIJ : X I J ≠ 0)
    (a : ι) : (𝒢.filter           fun s => I s = a).card = (𝒢.filter           fun s => J s = a).card := by
  have h := congrFun (congrFun (comm_drho_single hX a a) I) J
  simp only [𝒲               , drho_single_diag, ite_mul, zero_mul, mul_ite, mul_zero] at h
  rw [𝕽                , 𝓆                 ] at h
  simp only [𝒥              , if_true] at h
  have h2 : (((𝒢.filter           fun s => I s = a).card : ℂ) - (𝒢.filter           fun s => J s = a).card)
      * X I J = 0 := by rw [sub_mul]; rw [h]; ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact_mod_cast sub_eq_zero.mp h3
  · exact absurd h3 hIJ
lemma exists_perm_of_count {v : Fin p → ι} (hv : 𝒾                  v) (K : Fin p → ι)
    (hc : ∀ a, (𝒢.filter           fun s => K s = a).card = (𝒢.filter           fun s => v s = a).card) :
    ∃ σ : Equiv.Perm (Fin p), K = v ∘ σ := by
  have hmem : ∀ s, ∃ t, v t = K s := by
    intro s
    have h := hc (K s)
    have hpos : 0 < (𝒢.filter           fun t => K t = K s).card :=
      𝔒.mpr               ⟨s, by simp⟩
    rw [h] at hpos
    obtain ⟨t, ht⟩ := 𝔒.mp               hpos
    exact ⟨t, (𝒞.mp                 ht).2⟩
  choose f hf using hmem
  have hK : ∀ s s', K s = K s' → s = s' := by
    intro s s' hss
    by_contra hne
    have h := hc (K s)
    have h1 : (𝒢.filter           fun t => v t = K s).card ≤ 1 := by
      rw [𝓼                 ]
      intro x hx y hy
      exact hv ((𝒞.mp                 hx).2.trans (𝒞.mp                 hy).2.symm)
    have h2 : 2 ≤ (𝒢.filter           fun t => K t = K s).card := by
      have : ({s, s'} : Finset (Fin p)) ⊆ 𝒢.filter           fun t => K t = K s := by
        intro x hx
        simp only [𝒶                , 𝒵                   ] at hx
        rcases hx with rfl | rfl <;> simp [hss]
      calc 2 = ({s, s'} : Finset (Fin p)).card := (𝓱                hne).symm
        _ ≤ _ := 𝒷                   this
    omega
  have finj : 𝒾                  f := by
    intro s s' h
    apply hK
    rw [← hf s, ← hf s', h]
  refine ⟨Equiv.ofBijective f (𝓨.mp                              finj), ?_⟩
  funext s
  simp [hf]
lemma comm_of_mem {v : (Fin p → ι) × (Fin p → ι) → ℂ}
    (hv : v ∈ commutant (kpowHom p '' unitaries ι)) :
    ∀ W ∈ unitaries ι, kpow p W * toMat v = toMat v * kpow p W :=
  fun W hW => hv _ ⟨W, hW, rfl⟩
lemma kpow_permMat_apply (π : Equiv.Perm ι) (I J : Fin p → ι) :
    kpow p (permMat π) I J = if I = π ∘ J then 1 else 0 := by
  simp only [kpow, permMat, 𝒳              ]
  split_ifs with h
  · subst h; simp
  · obtain ⟨s, hs⟩ : ∃ s, I s ≠ π (J s) := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact 𝓵                   (𝒥               s) (by simp [hs])
lemma col_perm {X : Matrix (Fin p → ι) (Fin p → ι) ℂ}
    (hX : ∀ W ∈ unitaries ι, kpow p W * X = X * kpow p W) (π : Equiv.Perm ι) (K J : Fin p → ι) :
    X K (π ∘ J) = X (π.symm ∘ K) J := by
  have h := congrFun (congrFun (hX (permMat π) (permMat_mem π)) K) J
  simp only [𝒲               , kpow_permMat_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero] at h
  have e1 : ∀ L : Fin p → ι, (K = π ∘ L) ↔ (L = π.symm ∘ K) := by
    intro L; constructor
    · rintro rfl; funext s; simp
    · rintro rfl; funext s; simp
  simp_rw [e1] at h
  rw [𝓆                 , 𝓆                 ] at h
  simp only [𝒥              , if_true] at h
  exact h.symm
lemma exists_perm_comp {v J : Fin p → ι} (hv : 𝒾                  v) (hJ : 𝒾                  J) :
    ∃ π : Equiv.Perm ι, J = π ∘ v := by
  classical
  let e : {x // x ∈ 𝔐         v} ≃ {x // x ∈ 𝔐         J} :=
    (Equiv.ofInjective v hv).symm.trans (Equiv.ofInjective J hJ)
  refine ⟨e.extendSubtype, ?_⟩
  funext s
  simp only [𝓌                  ]
  rw [Equiv.extendSubtype_apply_of_mem e (v s) ⟨s, rfl⟩]
  simp [e]
lemma drho_single_col {J : Fin p → ι} {s0 : Fin p} {b : ι} (hb : ∀ t, J t ≠ b) (L : Fin p → ι) :
    drho p (𝒹             (J s0) b 1) L (𝕎               J s0 b) = if L = J then 1 else 0 := by
  simp only [drho, 𝒳              ]
  rw [𝓀                    s0]
  · simp only [𝖞                   , 𝔖                  , and_true]
    have hprod : (∏ t ∈ 𝒢.erase           s0, (1 : Matrix ι ι ℂ) (L t) (𝕎               J s0 b t)) =
        ∏ t ∈ 𝒢.erase           s0, (if L t = J t then (1 : ℂ) else 0) := by
      refine 𝔧                 rfl fun t ht => ?_
      rw [𝓫                     (Ņ                      ht), 𝓓               ]
    rw [hprod]
    by_cases hLJ : L = J
    · subst hLJ; simp
    · rw [if_neg hLJ]
      obtain ⟨u, hu⟩ : ∃ u, L u ≠ J u := by
        by_contra hc; push Not at hc; exact hLJ (funext hc)
      by_cases hus : u = s0
      · subst hus; simp [Ne.symm hu]
      · rw [𝓵                   (𝓰.mpr                ⟨hus, 𝒥               u⟩) (by simp [hu]),
          zero_mul]
  · intro s _ hs
    rw [𝓫                     hs, 𝔖                  , if_neg (fun h => hb s h.2.symm), mul_zero]
  · simp
theorem commutant_kpow_le_span (hp : p ≤ 𝒜            ι) :
    commutant (kpowHom p '' unitaries ι) ≤
      Submodule.span ℂ (𝔐         (permVec (ι := ι) (p := p))) := by
  classical
  intro v hv
  have hX := comm_of_mem hv
  obtain ⟨v0, hv0⟩ : ∃ v0 : Fin p → ι, 𝒾                  v0 := by
    have : 𝒜            (Fin p) ≤ 𝒜            ι := by simpa using hp
    obtain ⟨f⟩ := 𝔟                                      this
    exact ⟨f, f.injective⟩
  set c : Equiv.Perm (Fin p) → ℂ := fun σ => toMat v (v0 ∘ σ) v0 with hc
  set w : (Fin p → ι) × (Fin p → ι) → ℂ := ∑ σ, c σ • permVec σ with hw
  have hwspan : w ∈ Submodule.span ℂ (𝔐         (permVec (ι := ι) (p := p))) :=
    Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
  have hwmem : w ∈ commutant (kpowHom p '' unitaries ι) :=
    Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (permVec_mem σ)
  suffices hvw : v = w by rw [hvw]; exact hwspan
  have hY : v - w ∈ commutant (kpowHom p '' unitaries ι) := Submodule.sub_mem _ hv hwmem
  have hYc := comm_of_mem hY
  have hwapp : ∀ K, w (K, v0) = ∑ σ, c σ * (if K = v0 ∘ σ then 1 else 0) := by
    intro K
    simp only [hw, 𝓯               , Pi.smul_apply, smul_eq_mul, permVec]
  have col0 : ∀ K, toMat (v - w) K v0 = 0 := by
    intro K
    simp only [toMat_apply, Pi.sub_apply, hwapp]
    by_cases hK : ∃ σ0 : Equiv.Perm (Fin p), K = v0 ∘ σ0
    · obtain ⟨σ0, rfl⟩ := hK
      rw [𝓀                    σ0]
      · simp [hc]
      · intro σ _ hσ
        have : v0 ∘ σ0 ≠ v0 ∘ σ := by
          intro h; apply hσ; refine Equiv.ext fun s => ?_
          have := congrFun h s
          simp only [𝓌                  ] at this
          exact (hv0 this).symm
        simp [this]
      · simp
    · have hzero : toMat v K v0 = 0 := by
        by_contra hne
        exact hK (exists_perm_of_count hv0 K (count_eq_of_comm hX K v0 hne))
      have hs : ∑ σ, c σ * (if K = v0 ∘ σ then (1 : ℂ) else 0) = 0 :=
        𝓊                  fun σ _ => by
          rw [if_neg (fun h => hK ⟨σ, h⟩), mul_zero]
      rw [hs]
      simpa using hzero
  have colInj : ∀ K J, 𝒾                  J → toMat (v - w) K J = 0 := by
    intro K J hJ
    obtain ⟨π, rfl⟩ := exists_perm_comp hv0 hJ
    rw [col_perm hYc π K v0, col0]
  have colAll : ∀ (m : ℕ) (J : Fin p → ι), p - (𝒢.image           J).card = m →
      ∀ K, toMat (v - w) K J = 0 := by
    intro m
    induction m using 𝔲                       with
    | _ m ih =>
      intro J hm K
      by_cases hinj : 𝒾                  J
      · exact colInj K J hinj
      · have hlt : (𝒢.image           J).card < p := by
          by_contra hge
          push Not at hge
          apply hinj
          have hle : (𝒢.image           J).card ≤ 𝒢.card           := Ŏ                   
          have heq : (𝒢.image           J).card = (𝒢           : Finset (Fin p)).card := by
            simp only [𝓁               , 𝒿               ] at hle ⊢; omega
          intro x y hxy
          exact ŏ.mp                     heq (𝕜.mpr              (𝒥               x))
            (𝕜.mpr              (𝒥               y)) hxy
        obtain ⟨s0, s1, hs01, hJs⟩ : ∃ s0 s1, s0 ≠ s1 ∧ J s0 = J s1 := by
          by_contra hc; push Not at hc
          exact hinj fun x y hxy => by_contra fun hne => hc x y hne hxy
        obtain ⟨b, hb⟩ : ∃ b, b ∉ 𝒢.image           J := by
          by_contra hc; push Not at hc
          have : (𝒢           : Finset ι) ⊆ 𝒢.image           J := fun x _ => hc x
          have := 𝒷                   this
          rw [𝓁               ] at this
          omega
        have hb' : ∀ t, J t ≠ b := fun t ht => hb (𝒻.mpr                ⟨t, 𝒥               t, ht⟩)
        set J' := 𝕎               J s0 b with hJ'
        have himg : 𝒢.image           J' = insert b (𝒢.image           J) := by
          ext x
          simp only [𝒻               , 𝒥              , true_and, 𝒶                ]
          constructor
          · rintro ⟨t, rfl⟩
            by_cases ht : t = s0
            · subst ht; left; simp [hJ']
            · right; exact ⟨t, by simp [hJ', 𝓫                     ht]⟩
          · rintro (rfl | ⟨t, rfl⟩)
            · exact ⟨s0, by simp [hJ']⟩
            · by_cases ht : t = s0
              · subst ht
                exact ⟨s1, by rw [hJ', 𝓫                     hs01.symm]; exact hJs.symm⟩
              · exact ⟨t, by simp [hJ', 𝓫                     ht]⟩
        have hcard : (𝒢.image           J').card = (𝒢.image           J).card + 1 := by
          rw [himg, 𝓬                            hb]
        have hm' : p - (𝒢.image           J').card < m := by omega
        have hcol' := ih _ hm' J' rfl
        have key := congrFun (congrFun (comm_drho_single hYc (J s0) b) K) J'
        rw [𝒲               , 𝒲               , hJ'] at key
        simp only [drho_single_col hb', mul_ite, mul_one, mul_zero] at key
        rw [𝓆                 ] at key
        simp only [𝒥              , if_true] at key
        rw [← key]
        refine 𝓊                  fun L _ => ?_
        rw [← hJ', hcol' L, mul_zero]
  funext q
  have h := colAll _ q.2 rfl q.1
  simp only [toMat_apply, Pi.sub_apply] at h
  exact sub_eq_zero.mp h
lemma permVec_linearIndependent (hp : p ≤ 𝒜            ι) :
    LinearIndependent ℂ (permVec (ι := ι) (p := p)) := by
  classical
  obtain ⟨v0, hv0⟩ : ∃ v0 : Fin p → ι, 𝒾                  v0 := by
    have : 𝒜            (Fin p) ≤ 𝒜            ι := by simpa using hp
    obtain ⟨f⟩ := 𝔟                                      this
    exact ⟨f, f.injective⟩
  rw [linearIndependent_iff']
  intro s g hg τ hτ
  have h := congrFun hg (v0 ∘ τ, v0)
  simp only [𝓯               , Pi.smul_apply, smul_eq_mul, permVec, Pi.zero_apply, mul_ite,
    mul_one, mul_zero] at h
  rw [𝓀                    τ] at h
  · simpa using h
  · intro σ _ hσ
    rw [if_neg]
    intro he
    apply hσ
    refine Equiv.ext fun x => ?_
    have := congrFun he x
    simp only [𝓌                  ] at this
    exact (hv0 this).symm
  · intro h'; exact absurd hτ h'
theorem commutant_kpow_eq (hp : p ≤ 𝒜            ι) :
    commutant (kpowHom p '' unitaries ι) =
      Submodule.span ℂ (𝔐         (permVec (ι := ι) (p := p))) :=
  le_antisymm (commutant_kpow_le_span hp)
    (Submodule.span_le.mpr (by rintro _ ⟨σ, rfl⟩; exact permVec_mem σ))
theorem finrank_commutant_kpow (hp : p ≤ 𝒜            ι) :
    Module.finrank ℂ (commutant (kpowHom p '' unitaries ι)) = p.factorial := by
  rw [commutant_kpow_eq hp, finrank_span_eq_card (permVec_linearIndependent hp), ċ                ,
    𝒿               ]
theorem integral_trace_pow_mul_star_unitary {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {M : Ω → Matrix ι ι ℂ} (h : HaarData μ M (unitaries ι)) (hp : p ≤ 𝒜            ι) :
    ∫ ω, (M ω).trace ^ p * star ((M ω).trace ^ p) ∂μ = (p.factorial : ℂ) := by
  rw [integral_trace_pow_mul_star h p, finrank_commutant_kpow hp]
end
end OMA.HaarProj
end
section
open scoped Matrix BigOperators
open MeasureTheory
namespace OMA.HaarProj
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
def pairing (σ : Equiv.Perm (Fin p)) (v : (Fin p → ι) × (Fin p → ι) → ℂ) : ℂ :=
  ∑ q, permVec σ q * v q
def gramC (p : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℂ :=
  𝔇         fun σ τ => pairing σ (permVec (ι := ι) τ)
lemma gramC_apply_card (σ τ : Equiv.Perm (Fin p)) :
    gramC p ι σ τ = ((𝒢.filter           fun J : Fin p → ι => J ∘ σ = J ∘ τ).card : ℂ) := by
  simp only [gramC, 𝒳              , pairing, permVec, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul]
  rw [𝓘                    ]
  simp only
  rw [𝓏              , 𝕃                 ]
  push_cast
  refine 𝒦                rfl fun J _ => ?_
  rw [𝓆                 ]
  simp only [𝒥              , if_true]
  by_cases h : J ∘ σ = J ∘ τ
  · simp [h]
  · have h' : ¬ J ∘ τ = J ∘ σ := fun e => h e.symm
    simp [h, h']
lemma pairing_add (σ : Equiv.Perm (Fin p)) (v w : (Fin p → ι) × (Fin p → ι) → ℂ) :
    pairing σ (v + w) = pairing σ v + pairing σ w := by
  simp [pairing, mul_add, 𝓒                     ]
lemma pairing_sum_smul (τ : Equiv.Perm (Fin p)) (a : Equiv.Perm (Fin p) → ℂ) :
    pairing τ (∑ σ, a σ • permVec (ι := ι) σ) = (gramC p ι *ᵥ a) τ := by
  simp only [pairing, 𝖍            , dotProduct, gramC, 𝒳              , 𝓯               ,
    Pi.smul_apply, smul_eq_mul, 𝓅             ]
  rw [𝓏              ]
  refine 𝒦                rfl fun σ _ => ?_
  rw [𝔶             ]
  refine 𝒦                rfl fun q _ => ?_
  ring
lemma star_permVec (σ : Equiv.Perm (Fin p)) (q : (Fin p → ι) × (Fin p → ι)) :
    star (permVec σ q) = permVec σ q := by
  unfold permVec; split_ifs <;> simp
lemma gramC_isUnit (hp : p ≤ 𝒜            ι) : IsUnit (gramC p ι) := by
  rw [← Ĩ                                 ]
  have key : ∀ c : Equiv.Perm (Fin p) → ℂ, gramC p ι *ᵥ c = 0 → c = 0 := by
    intro c hc
    set Y : (Fin p → ι) × (Fin p → ι) → ℂ := ∑ σ, c σ • permVec σ with hY
    have h0 : ∀ τ, pairing τ Y = 0 := fun τ => by rw [hY, pairing_sum_smul, hc]; rfl
    have hsq : ∑ q, star (Y q) * Y q = 0 := by
      have e : ∀ q, star (Y q) = ∑ τ, star (c τ) * permVec τ q := by
        intro q
        simp only [hY, 𝓯               , Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
          star_permVec]
      simp_rw [e, 𝔶             ]
      rw [𝓏              ]
      refine 𝓊                  fun τ _ => ?_
      have := h0 τ
      simp only [pairing] at this
      rw [← 𝒦                rfl (fun q _ => (mul_assoc (star (c τ)) (permVec τ q) (Y q)).symm),
        ← 𝓅             , this, mul_zero]
    have hY0 : Y = 0 := by
      have hre : ∑ q, ‖Y q‖ ^ 2 = 0 := by
        have : (∑ q, ((‖Y q‖ ^ 2 : ℝ) : ℂ)) = 0 := by
          rw [← hsq]
          refine 𝒦                rfl fun q _ => ?_
          rw [𝕀                 , ← 𝕺                ]
          rfl
        exact_mod_cast this
      funext q
      have hq := (ļ                                (fun q _ => by positivity)).mp hre q
        (𝒥               q)
      simpa using hq
    have hli := permVec_linearIndependent (ι := ι) hp
    rw [ć                            ] at hli
    funext σ
    exact hli c hY0 σ
  intro x y hxy
  have := key (x - y) (by rw [Ħ                , hxy, sub_self])
  exact sub_eq_zero.mp this
lemma kpow_transpose (A : Matrix ι ι ℂ) : kpow p Aᵀ = (kpow p A)ᵀ := by
  ext I J; simp [kpow, 𝕤                     ]
lemma permOpT_comm (σ : Equiv.Perm (Fin p)) (A : Matrix ι ι ℂ) :
    (permOp σ)ᵀ * kpow p A = kpow p A * (permOp σ)ᵀ := by
  have h := congrArg ě                (kpow_mul_permOp Aᵀ σ)
  rw [𝕪                   , 𝕪                   , kpow_transpose, Ě                         ] at h
  exact h
lemma pairing_eq_trace (σ : Equiv.Perm (Fin p)) (v : (Fin p → ι) × (Fin p → ι) → ℂ) :
    pairing σ v = 𝓈            ((permOp σ)ᵀ * toMat v) := by
  simp only [pairing, 𝓈           , 𝔎          , 𝒲               , 𝕤                     , toMat_apply,
    ← toMat_permVec]
  rw [𝓘                    , 𝓏              ]
lemma kpowHom_apply (A : Matrix ι ι ℂ) : kpowHom p A = kpow p A := rfl
lemma pairing_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : Ω → Matrix ι ι ℂ}
    (h : HaarData μ M (unitaries ι))
    (h' : HaarData μ (fun ω => kpowHom p (M ω)) (kpowHom p '' unitaries ι))
    (σ : Equiv.Perm (Fin p)) (v : (Fin p → ι) × (Fin p → ι) → ℂ) :
    pairing σ (avg h' v) = pairing σ v := by
  have := h.prob
  simp only [pairing, avg_apply]
  have hint : ∀ q : (Fin p → ι) × (Fin p → ι), Integrable
      (fun ω => permVec σ q * (kpowHom p (M ω) * toMat v * (kpowHom p (M ω))ᴴ) q.1 q.2) μ :=
    fun q => (h'.integrable_conj (toMat v) q.1 q.2).const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun q _ => hint q]
  have hae : ∀ᵐ ω ∂μ, ∑ q, permVec σ q * (kpowHom p (M ω) * toMat v * (kpowHom p (M ω))ᴴ) q.1 q.2 =
      ∑ q, permVec σ q * v q := by
    filter_upwards [h.mem] with ω hω
    have hA : (kpow p (M ω))ᴴ * kpow p (M ω) = 1 := (kpow_unitary p (h.unit _ hω)).1
    change pairing σ (fun q => (kpow p (M ω) * toMat v * (kpow p (M ω))ᴴ) q.1 q.2) = pairing σ v
    rw [pairing_eq_trace, pairing_eq_trace]
    have hm : toMat (fun q => (kpow p (M ω) * toMat v * (kpow p (M ω))ᴴ) q.1 q.2) =
        kpow p (M ω) * toMat v * (kpow p (M ω))ᴴ := by
      ext I J; rfl
    rw [hm]
    calc 𝓈            ((permOp σ)ᵀ * (kpow p (M ω) * toMat v * (kpow p (M ω))ᴴ))
        = 𝓈            (((permOp σ)ᵀ * kpow p (M ω) * toMat v) * (kpow p (M ω))ᴴ) := by
          simp only [𝔈               ]
      _ = 𝓈            ((kpow p (M ω))ᴴ * ((permOp σ)ᵀ * kpow p (M ω) * toMat v)) :=
          𝕧                     _ _
      _ = 𝓈            (((kpow p (M ω))ᴴ * kpow p (M ω)) * (permOp σ)ᵀ * toMat v) := by
          rw [permOpT_comm]; simp only [𝔈               ]
      _ = 𝓈            ((permOp σ)ᵀ * toMat v) := by rw [hA, 𝓔             ]
  rw [integral_congr_ae hae]
  simp
theorem weingarten {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : Ω → Matrix ι ι ℂ}
    (h : HaarData μ M (unitaries ι)) (hp : p ≤ 𝒜            ι) (I J I' J' : Fin p → ι) :
    ∫ ω, (∏ s, M ω (I s) (J s)) * ∏ s, star (M ω (I' s) (J' s)) ∂μ =
      ∑ σ, ∑ τ, (gramC p ι)⁻¹ σ τ *
        ((if I = I' ∘ σ then 1 else 0) * (if J = J' ∘ τ then 1 else 0)) := by
  have h' := h.map (kpowHom p) (continuous_kpow p) (fun g hg => kpow_unitary p (h.unit g hg))
  set X : (Fin p → ι) × (Fin p → ι) → ℂ := fun q => if q = (J, J') then 1 else 0 with hX
  have hL : ∫ ω, (∏ s, M ω (I s) (J s)) * ∏ s, star (M ω (I' s) (J' s)) ∂μ = avg h' X (I, I') := by
    rw [avg_apply]
    congr 1
    funext ω
    rw [conj_entry]
    simp only [toMat_apply, hX, Prod.mk.injEq]
    rw [𝓀                    J (fun k _ hk => 𝓊                  fun l _ => by simp [hk]) (by simp)]
    rw [𝓀                    J' (fun l _ hl => by simp [hl]) (by simp)]
    simp [kpowHom_apply, kpow, star_prod]
  have hmem : avg h' X ∈ Submodule.span ℂ (𝔐         (permVec (ι := ι) (p := p))) :=
    commutant_kpow_le_span hp (avg_mem h' X)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hsys : gramC p ι *ᵥ a = fun τ : Equiv.Perm (Fin p) => if J = J' ∘ τ then (1 : ℂ) else 0 := by
    funext τ
    rw [← pairing_sum_smul, ha, pairing_avg h h' τ X]
    simp only [pairing, hX, mul_ite, mul_one, mul_zero]
    rw [𝓆                 ]
    simp [permVec]
  have hdet := (𝕖                            _).mp (gramC_isUnit (ι := ι) hp)
  have ha' : a = (gramC p ι)⁻¹ *ᵥ (fun τ => if J = J' ∘ τ then (1 : ℂ) else 0) := by
    rw [← hsys, ħ                   , 𝔄                      _ hdet, ġ                ]
  rw [hL, ← ha, ha']
  simp only [𝓯               , Pi.smul_apply, smul_eq_mul, permVec, 𝖍            , dotProduct,
    𝔶             ]
  refine 𝒦                rfl fun σ _ => 𝒦                rfl fun τ _ => ?_
  ring
end
end OMA.HaarProj
end
section
open scoped Matrix BigOperators
open MeasureTheory OMA.S_arxiv_2110_07115
namespace OMA.Box
noncomputable section
section General
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma prod_ofFn_apply : ∀ (n : ℕ) (M : Fin n → Matrix ι ι ℂ) (R C : ι),
    (𝓍         M).prod R C = ∑ I : Fin (n + 1) → ι,
      if I 0 = R ∧ I (Fin.last n) = C then ∏ t : Fin n, M t (I t.castSucc) (I t.succ) else 0
  | 0, M, R, C => by
    simp only [Ş             , 𝕄            , 𝓓               , ĳ                   ,
      Ł                , Fin.last_zero]
    rw [ă                     (fun _ => R)]
    · simp
    · intro x hx
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hx (funext fun i => by rw [show i = 0 from Fin.fin_one_eq_zero i]; exact h1)
  | n + 1, M, R, C => by
    rw [ş             , 𝔡             , 𝒲               ]
    simp_rw [prod_ofFn_apply n (fun i => M i.succ)]
    have hL : ∀ K, M 0 R K * (∑ I : Fin (n + 1) → ι, if I 0 = K ∧ I (Fin.last n) = C then
        ∏ t : Fin n, M t.succ (I t.castSucc) (I t.succ) else 0) =
        ∑ I : Fin (n + 1) → ι, if I 0 = K then (if I (Fin.last n) = C then
          M 0 R (I 0) * ∏ t : Fin n, M t.succ (I t.castSucc) (I t.succ) else 0) else 0 := by
      intro K
      rw [𝓅             ]
      refine 𝒦                rfl fun I _ => ?_
      by_cases h1 : I 0 = K <;> by_cases h2 : I (Fin.last n) = C <;> simp [h1, h2]
    simp_rw [hL]
    rw [𝓏              ]
    simp only [𝕽                , 𝒥              , if_true]
    rw [← (Fin.consEquiv fun _ : Fin (n + 2) => ι).sum_comp, 𝓘                    ]
    simp only [Fin.consEquiv_apply]
    rw [𝓀                    R (fun a _ ha => 𝓊                  fun I _ => by
      simp [Fin.cons_zero, ha]) (by simp)]
    refine 𝒦                rfl fun I _ => ?_
    have e1 : ∀ t : Fin n, (Fin.cons R I : Fin (n + 2) → ι) t.succ.castSucc = I t.castSucc :=
      fun t => by rw [← Fin.succ_castSucc, Fin.cons_succ]
    have e2 : (Fin.cons R I : Fin (n + 2) → ι) (Fin.last (n + 1)) = I (Fin.last n) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have e3 : (Fin.cons R I : Fin (n + 2) → ι) (Fin.castSucc 0) = R := by
      rw [Fin.castSucc_zero, Fin.cons_zero]
    simp only [Fin.prod_univ_succ, e1, e2, e3, Fin.cons_succ, Fin.cons_zero, true_and]
lemma trace_prod_ofFn (n : ℕ) (M : Fin n → Matrix ι ι ℂ) :
    (𝓍         M).prod.trace = ∑ I : Fin (n + 1) → ι,
      if I 0 = I (Fin.last n) then ∏ t : Fin n, M t (I t.castSucc) (I t.succ) else 0 := by
  simp only [𝓈           , 𝔎          , prod_ofFn_apply]
  rw [𝓏              ]
  refine 𝒦                rfl fun I _ => ?_
  rw [𝓀                    (I 0)]
  · simp only [true_and]
    by_cases h : I 0 = I (Fin.last n)
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun h' => h h'.symm), if_neg h]
  · intro R _ hR
    rw [if_neg (fun h => hR h.1.symm)]
  · simp
lemma pow_apply_chain (U : Matrix ι ι ℂ) (l : ℕ) (R C : ι) :
    (U ^ l) R C = ∑ J : Fin (l + 1) → ι,
      if J 0 = R ∧ J (Fin.last l) = C then ∏ j : Fin l, U (J j.castSucc) (J j.succ) else 0 := by
  have : U ^ l = (𝓍         fun _ : Fin l => U).prod := by
    rw [List.ofFn_const, Ŝ                  ]
  rw [this, prod_ofFn_apply]
end General
end
end OMA.Box
end
section
open scoped Matrix BigOperators
open MeasureTheory OMA.S_arxiv_2110_07115
namespace OMA.Box
noncomputable section
variable {N : ℕ}
abbrev Idx (N : ℕ) := Fin N × Fin N
abbrev Letter := ℕ × Bool
def len (x : Letter) : ℕ := max x.1 1
def letterMat (U : Mat N) (x : Letter) : Mat N :=
  if x.2 then (variableMatrix U x.1)ᴴ else variableMatrix U x.1
def wordMat (U : Mat N) (w : List Letter) : Mat N := (w.map (letterMat U)).prod
def arow (x : Letter) (I I' : Idx N) : Idx N :=
  if x.1 = 0 then (if x.2 then I' else I) else (if x.2 then (I'.1, I.1) else (I.1, I'.1))
def acol (x : Letter) (I I' : Idx N) : Idx N :=
  if x.1 = 0 then (if x.2 then I else I') else (if x.2 then (I'.2, I.2) else (I.2, I'.2))
def bval (x : Letter) (U : Mat N) (a b : Idx N) : ℂ := if x.2 then star (U a b) else U a b
lemma letterMat_eq_pow (U : Mat N) (x : Letter) (I I' : Idx N) :
    letterMat U x I I' = if x.2 then star ((U ^ len x) (arow x I I') (acol x I I'))
      else (U ^ len x) (arow x I I') (acol x I I') := by
  obtain ⟨k, b⟩ := x
  rcases 𝔦                  k with rfl | hk
  · have hl : len (0, b) = 1 := rfl
    rw [hl, pow_one]
    cases b <;> simp [letterMat, variableMatrix, arow, acol, 𝓂                         ]
  · have hl : len (k, b) = k := Nat.max_eq_left hk
    have hk' : k ≠ 0 := hk.ne'
    rw [hl]
    cases b <;> simp [letterMat, variableMatrix, arow, acol, 𝓂                         , mix, hk']
lemma letterMat_apply (U : Mat N) (x : Letter) (I I' : Idx N) :
    letterMat U x I I' = ∑ J : Fin (len x + 1) → Idx N,
      if J 0 = arow x I I' ∧ J (Fin.last _) = acol x I I' then
        ∏ j : Fin (len x), bval x U (J j.castSucc) (J j.succ) else 0 := by
  rw [letterMat_eq_pow, pow_apply_chain]
  by_cases hb : x.2
  · simp only [hb, if_true, bval, star_sum]
    refine 𝒦                rfl fun J _ => ?_
    split_ifs <;> simp [star_prod]
  · simp only [hb, 𝔤                 , if_false, bval]
abbrev Cfg (w : List Letter) (N : ℕ) :=
  (Fin (w.length + 1) → Idx N) × ((t : Fin w.length) → Fin (len (w.get t) + 1) → Idx N)
def ok (w : List Letter) (c : Cfg w N) : Prop :=
  c.1 0 = c.1 (Fin.last _) ∧ ∀ t, c.2 t 0 = arow (w.get t) (c.1 t.castSucc) (c.1 t.succ) ∧
    c.2 t (Fin.last _) = acol (w.get t) (c.1 t.castSucc) (c.1 t.succ)
instance (w : List Letter) (c : Cfg w N) : Decidable (ok w c) := by
  unfold ok; infer_instance
abbrev Bx (w : List Letter) := Σ t : Fin w.length, Fin (len (w.get t))
def rowOf {w : List Letter} (c : Cfg w N) (b : Bx w) : Idx N := c.2 b.1 b.2.castSucc
def colOf {w : List Letter} (c : Cfg w N) (b : Bx w) : Idx N := c.2 b.1 b.2.succ
lemma trace_wordMat (U : Mat N) (w : List Letter) :
    (wordMat U w).trace = ∑ c : Cfg w N,
      if ok w c then ∏ b : Bx w, bval (w.get b.1) U (rowOf c b) (colOf c b) else 0 := by
  have hw : w.map (letterMat U) = 𝓍         fun t : Fin w.length => letterMat U (w.get t) := by
    conv_lhs => rw [← List.ofFn_get w]
    rw [𝔑            ]
    rfl
  rw [wordMat, hw, trace_prod_ofFn]
  simp_rw [letterMat_apply, 𝔸                   ]
  rw [𝓘                    ]
  refine 𝒦                rfl fun I _ => ?_
  by_cases h0 : I 0 = I (Fin.last w.length)
  · simp only [h0, if_true, ok, true_and]
    refine 𝒦                rfl fun J _ => ?_
    by_cases hJ : ∀ t, J t 0 = arow (w.get t) (I t.castSucc) (I t.succ) ∧
        J t (Fin.last _) = acol (w.get t) (I t.castSucc) (I t.succ)
    · rw [if_pos hJ, 𝔧                 rfl fun t _ => if_pos (hJ t)]
      rw [← Ĳ                     , Ŀ                ]
      rfl
    · rw [if_neg hJ]
      simp only [not_forall] at hJ
      obtain ⟨t, ht⟩ := hJ
      refine 𝓵                   (𝒥               t) ?_
      rw [if_neg]
      intro h
      exact ht h
  · simp only [h0, if_false, ok, false_and]
    simp
end
end OMA.Box
end
section
open scoped Matrix BigOperators
open MeasureTheory OMA.S_arxiv_2110_07115 OMA.HaarProj
namespace OMA.Box
noncomputable section
variable {N : ℕ}
abbrev BU (w : List Letter) := {b : Bx w // (w.get b.1).2 = false}
abbrev BV (w : List Letter) := {b : Bx w // ¬ (w.get b.1).2 = false}
def cval (w : List Letter) (U : Mat N) (c : Cfg w N) : ℂ :=
  ∏ b : Bx w, bval (w.get b.1) U (rowOf c b) (colOf c b)
lemma cval_split (w : List Letter) (U : Mat N) (c : Cfg w N) :
    cval w U c = (∏ b : BU w, U (rowOf c b.1) (colOf c b.1)) *
      ∏ b : BV w, star (U (rowOf c b.1) (colOf c b.1)) := by
  rw [cval, ← Ą                                     (fun b : Bx w => (w.get b.1).2 = false)]
  congr 1
  · refine 𝔧                 rfl fun b _ => ?_
    have hb : (w.get b.1.1).2 = false := b.2
    unfold bval
    rw [if_neg (by rw [hb]; simp)]
  · refine 𝔧                 rfl fun b _ => ?_
    have hb : (w.get b.1.1).2 = true := by simpa using b.2
    unfold bval
    rw [if_pos hb]
lemma continuous_cval (w : List Letter) (c : Cfg w N) : Continuous (fun U : Mat N => cval w U c) := by
  unfold cval bval
  refine continuous_finsetProd _ fun b _ => ?_
  split_ifs
  · exact (continuous_apply_apply _ _).star
  · exact continuous_apply_apply _ _
lemma norm_cval_le (w : List Letter) {U : Mat N} (hU : Uᴴ * U = 1) (c : Cfg w N) :
    ‖cval w U c‖ ≤ 1 := by
  unfold cval
  rw [norm_prod]
  refine ŀ                  (fun _ _ => norm_nonneg _) fun b _ => ?_
  unfold bval
  split_ifs
  · rw [norm_star]; exact norm_entry_le_one hU _ _
  · exact norm_entry_le_one hU _ _
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : Ω → Mat N}
lemma integrable_cval (h : HaarData μ M (unitaries (Idx N))) (w : List Letter) (c : Cfg w N) :
    Integrable (fun ω => cval w (M ω) c) μ := by
  have := h.prob
  refine Integrable.of_bound (h.meas _ (continuous_cval w c)) 1 ?_
  filter_upwards [h.mem] with ω hω
  exact norm_cval_le w hω.1 c
lemma integral_trace_wordMat (h : HaarData μ M (unitaries (Idx N))) (w : List Letter) :
    ∫ ω, (wordMat (M ω) w).trace ∂μ =
      ∑ c : Cfg w N, if ok w c then ∫ ω, cval w (M ω) c ∂μ else 0 := by
  simp_rw [trace_wordMat]
  rw [integral_finsetSum _ fun c _ => ?_]
  · refine 𝒦                rfl fun c _ => ?_
    split_ifs
    · rfl
    · simp
  · split_ifs
    · exact integrable_cval h w c
    · exact integrable_zero _ _ _
lemma integral_cval_unbal (h : HaarData μ M (unitaries (Idx N))) (w : List Letter) (c : Cfg w N)
    (hbal : 𝒜            (BU w) ≠ 𝒜            (BV w)) : ∫ ω, cval w (M ω) c ∂μ = 0 := by
  set a := 𝒜            (BU w)
  set b := 𝒜            (BV w)
  set d : ℤ := (a : ℤ) - b with hd_def
  have hd : (d : ℂ) ≠ 0 := by
    have : d ≠ 0 := by rw [hd_def]; intro h0; apply hbal; omega
    exact_mod_cast this
  set x : ℂ := (Real.pi : ℂ) * Complex.I / d with hx
  set ζ : ℂ := 𝕊           x with hζ
  have hstar : star ζ = 𝕊           (-x) := by
    change (starRingEnd ℂ) ζ = _
    rw [hζ, ← 𝕿               ]
    congr 1
    rw [hx, map_div₀, map_mul, 𝔔                  , 𝖆             , map_intCast]
    ring
  have hz : star ζ * ζ = 1 := by
    rw [hstar, hζ, ← 𝔯              , neg_add_cancel, 𝕾               ]
  have hW : ζ • (1 : Mat N) ∈ unitaries (Idx N) := by
    constructor
    · rw [𝓃                        , 𝓢                       , 𝒰              , 𝒴              ,
        𝓔             , smul_smul, hz, one_smul]
    · rw [𝓃                        , 𝓢                       , 𝒰              , 𝒴              ,
        𝓔             , smul_smul, mul_comm, hz, one_smul]
  have hc : ζ ^ a * (star ζ) ^ b = -1 := by
    rw [hstar, hζ, ← 𝔓                  , ← 𝔓                  , ← 𝔯              ]
    have : (a : ℂ) * x + (b : ℂ) * -x = (Real.pi : ℂ) * Complex.I := by
      rw [hx]
      have hd' : (d : ℂ) = (a : ℂ) - b := by rw [hd_def]; push_cast; ring
      field_simp
      rw [hd']
      ring
    rw [this, 𝕨                   ]
  have key := h.inv _ hW (fun A => cval w A c) (continuous_cval w c)
  have hscale : ∀ A : Mat N, cval w (ζ • (1 : Mat N) * A) c = -cval w A c := by
    intro A
    rw [cval_split, cval_split, 𝒰              , 𝓔             ]
    simp only [𝓠                , smul_eq_mul, star_mul', 𝕣                      ,
      Ń                , 𝓁               ]
    rw [← neg_one_mul (_ * _), ← hc]
    ring
  simp_rw [hscale, integral_neg] at key
  linear_combination (-1 / 2 : ℂ) * key
def eU (w : List Letter) : Fin (𝒜            (BU w)) ≃ BU w := (𝒱                _).symm
def eV (w : List Letter) (hbal : 𝒜            (BU w) = 𝒜            (BV w)) :
    Fin (𝒜            (BU w)) ≃ BV w := (finCongr hbal).trans (𝒱                _).symm
def rowMatch {w : List Letter} (hbal : 𝒜            (BU w) = 𝒜            (BV w)) (c : Cfg w N)
    (σ : Equiv.Perm (Fin (𝒜            (BU w)))) : Prop :=
  ∀ s, rowOf c (eU w s).1 = rowOf c (eV w hbal (σ s)).1
def colMatch {w : List Letter} (hbal : 𝒜            (BU w) = 𝒜            (BV w)) (c : Cfg w N)
    (τ : Equiv.Perm (Fin (𝒜            (BU w)))) : Prop :=
  ∀ s, colOf c (eU w s).1 = colOf c (eV w hbal (τ s)).1
instance {w : List Letter} (hbal : 𝒜            (BU w) = 𝒜            (BV w)) (c : Cfg w N)
    (σ : Equiv.Perm (Fin (𝒜            (BU w)))) : Decidable (rowMatch hbal c σ) := by
  unfold rowMatch; infer_instance
instance {w : List Letter} (hbal : 𝒜            (BU w) = 𝒜            (BV w)) (c : Cfg w N)
    (τ : Equiv.Perm (Fin (𝒜            (BU w)))) : Decidable (colMatch hbal c τ) := by
  unfold colMatch; infer_instance
lemma integral_cval_bal (h : HaarData μ M (unitaries (Idx N))) (w : List Letter) (c : Cfg w N)
    (hbal : 𝒜            (BU w) = 𝒜            (BV w))
    (hp : 𝒜            (BU w) ≤ 𝒜            (Idx N)) :
    ∫ ω, cval w (M ω) c ∂μ = ∑ σ, ∑ τ, (gramC (𝒜            (BU w)) (Idx N))⁻¹ σ τ *
      ((if rowMatch hbal c σ then 1 else 0) * (if colMatch hbal c τ then 1 else 0)) := by
  classical
  have e : ∀ U : Mat N, cval w U c =
      (∏ s, U (rowOf c (eU w s).1) (colOf c (eU w s).1)) *
        ∏ s, star (U (rowOf c (eV w hbal s).1) (colOf c (eV w hbal s).1)) := by
    intro U
    rw [cval_split]
    congr 1
    · exact (Equiv.prod_comp (eU w) (fun b => U (rowOf c b.1) (colOf c b.1))).symm
    · exact (Equiv.prod_comp (eV w hbal) (fun b => star (U (rowOf c b.1) (colOf c b.1)))).symm
  simp_rw [e]
  rw [weingarten h hp]
  refine 𝒦                rfl fun σ _ => 𝒦                rfl fun τ _ => ?_
  congr 2
  · unfold rowMatch
    congr 1
    exact propext ⟨fun h s => congrFun h s, fun h => funext h⟩
  · unfold colMatch
    congr 1
    exact propext ⟨fun h s => congrFun h s, fun h => funext h⟩
def count (w : List Letter) (N : ℕ) (hbal : 𝒜            (BU w) = 𝒜            (BV w))
    (σ τ : Equiv.Perm (Fin (𝒜            (BU w)))) : ℕ :=
  (𝒢.filter           fun c : Cfg w N => ok w c ∧ rowMatch hbal c σ ∧ colMatch hbal c τ).card
theorem integral_trace_word (h : HaarData μ M (unitaries (Idx N))) (w : List Letter)
    (hbal : 𝒜            (BU w) = 𝒜            (BV w))
    (hp : 𝒜            (BU w) ≤ 𝒜            (Idx N)) :
    ∫ ω, (wordMat (M ω) w).trace ∂μ = ∑ σ, ∑ τ,
      (gramC (𝒜            (BU w)) (Idx N))⁻¹ σ τ * (count w N hbal σ τ : ℂ) := by
  classical
  have hc : ∀ σ τ, (count w N hbal σ τ : ℂ) = ∑ c : Cfg w N,
      if ok w c ∧ rowMatch hbal c σ ∧ colMatch hbal c τ then (1 : ℂ) else 0 := by
    intro σ τ
    simp only [count, 𝕃                 ]
    push_cast
    rfl
  rw [integral_trace_wordMat h]
  calc (∑ c : Cfg w N, if ok w c then ∫ ω, cval w (M ω) c ∂μ else 0)
      = ∑ c : Cfg w N, ∑ σ, ∑ τ, (gramC (𝒜            (BU w)) (Idx N))⁻¹ σ τ *
          (if ok w c ∧ rowMatch hbal c σ ∧ colMatch hbal c τ then (1 : ℂ) else 0) := by
        refine 𝒦                rfl fun c _ => ?_
        by_cases h1 : ok w c
        · rw [if_pos h1, integral_cval_bal h w c hbal hp]
          refine 𝒦                rfl fun σ _ => 𝒦                rfl fun τ _ => ?_
          by_cases h2 : rowMatch hbal c σ <;> by_cases h3 : colMatch hbal c τ <;> simp [h1, h2, h3]
        · simp [h1]
    _ = ∑ σ, ∑ c : Cfg w N, ∑ τ, (gramC (𝒜            (BU w)) (Idx N))⁻¹ σ τ *
          (if ok w c ∧ rowMatch hbal c σ ∧ colMatch hbal c τ then (1 : ℂ) else 0) := 𝓏              
    _ = ∑ σ, ∑ τ, ∑ c : Cfg w N, (gramC (𝒜            (BU w)) (Idx N))⁻¹ σ τ *
          (if ok w c ∧ rowMatch hbal c σ ∧ colMatch hbal c τ then (1 : ℂ) else 0) :=
        𝒦                rfl fun σ _ => 𝓏              
    _ = _ := by
        refine 𝒦                rfl fun σ _ => 𝒦                rfl fun τ _ => ?_
        rw [hc, 𝓅             ]
theorem integral_trace_word_unbal (h : HaarData μ M (unitaries (Idx N))) (w : List Letter)
    (hbal : 𝒜            (BU w) ≠ 𝒜            (BV w)) :
    ∫ ω, (wordMat (M ω) w).trace ∂μ = 0 := by
  rw [integral_trace_wordMat h]
  exact 𝓊                  fun c _ => by rw [integral_cval_unbal h w c hbal]; simp
end
end OMA.Box
end
section
namespace OMA.Count
theorem card_le_pow_of_det {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    (rk : V → ℕ) (S : Finset (V → α)) (F : Finset V)
    (hdet : ∀ v, v ∉ F → ∃ u, (u ∈ F ∨ rk u < rk v) ∧ ∀ f ∈ S, f v = f u) :
    S.card ≤ 𝒜            α ^ F.card := by
  have key : ∀ f ∈ S, ∀ g ∈ S, (∀ v ∈ F, f v = g v) → ∀ n v, rk v = n → f v = g v := by
    intro f hf g hg hfg n
    induction n using 𝔲                       with
    | _ n ih =>
      intro v hv
      by_cases hvF : v ∈ F
      · exact hfg v hvF
      · obtain ⟨u, hu, hfu⟩ := hdet v hvF
        rw [hfu f hf, hfu g hg]
        rcases hu with hu | hu
        · exact hfg u hu
        · exact ih (rk u) (hv ▸ hu) u rfl
  have hinj : Set.InjOn (fun f : V → α => fun v : F => f v) S := by
    intro f hf g hg hfg
    funext v
    exact key f hf g hg (fun u hu => congrFun hfg ⟨u, hu⟩) _ v rfl
  calc S.card = (S.image fun f : V → α => fun v : F => f v).card :=
        (𝕝                          hinj).symm
    _ ≤ 𝒜            (F → α) := Ō                   _
    _ = 𝒜            α ^ F.card := by simp [𝓮               ]
end OMA.Count
end
section
open scoped Matrix BigOperators
open OMA.S_arxiv_2110_07115
namespace OMA.Box
noncomputable section
variable {N : ℕ}
abbrev DVar (w : List Letter) := Fin w.length ⊕ (Σ t : Fin w.length, Fin (len (w.get t) - 1))
abbrev NVar (w : List Letter) := DVar w × Fin 2
def nxt {r : ℕ} (t : Fin r) : Fin r :=
  ⟨if t.val + 1 = r then 0 else t.val + 1, by have := t.isLt; split_ifs <;> omega⟩
lemma nxt_val {r : ℕ} (t : Fin r) : (nxt t).val = if t.val + 1 = r then 0 else t.val + 1 := rfl
def arowVar (w : List Letter) (t : Fin w.length) (e : Fin 2) : NVar w :=
  if (w.get t).1 = 0 then (if (w.get t).2 then (Sum.inl (nxt t), e) else (Sum.inl t, e))
  else if (w.get t).2 then (if e = 0 then (Sum.inl (nxt t), 0) else (Sum.inl t, 0))
  else (if e = 0 then (Sum.inl t, 0) else (Sum.inl (nxt t), 0))
def acolVar (w : List Letter) (t : Fin w.length) (e : Fin 2) : NVar w :=
  if (w.get t).1 = 0 then (if (w.get t).2 then (Sum.inl t, e) else (Sum.inl (nxt t), e))
  else if (w.get t).2 then (if e = 0 then (Sum.inl (nxt t), 1) else (Sum.inl t, 1))
  else (if e = 0 then (Sum.inl t, 1) else (Sum.inl (nxt t), 1))
lemma len_pos (x : Letter) : 0 < len x := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
def chainVar (w : List Letter) (t : Fin w.length) (j : Fin (len (w.get t) + 1)) (e : Fin 2) :
    NVar w :=
  if h0 : j.val = 0 then arowVar w t e
  else if h : j.val = len (w.get t) then acolVar w t e
  else (Sum.inr ⟨t, ⟨j.val - 1, by have := j.isLt; omega⟩⟩, e)
lemma chainVar_zero (w : List Letter) (t : Fin w.length) (e : Fin 2) :
    chainVar w t 0 e = arowVar w t e := by
  unfold chainVar; rw [dif_pos (by simp)]
lemma chainVar_last (w : List Letter) (t : Fin w.length) (e : Fin 2) :
    chainVar w t (Fin.last _) e = acolVar w t e := by
  unfold chainVar
  have := len_pos (w.get t)
  rw [dif_neg (by rw [Fin.val_last]; omega), dif_pos (Fin.val_last _)]
lemma chainVar_int (w : List Letter) (t : Fin w.length) (j : Fin (len (w.get t) - 1)) (e : Fin 2) :
    chainVar w t ⟨j.val + 1, by have := j.isLt; omega⟩ e = (Sum.inr ⟨t, j⟩, e) := by
  unfold chainVar
  have := j.isLt
  rw [dif_neg (show ¬ (j.val + 1 = 0) by omega), dif_neg (show ¬ (j.val + 1 = len (w.get t)) by omega)]
  congr
def rowVar {w : List Letter} (b : Bx w) (e : Fin 2) : NVar w := chainVar w b.1 b.2.castSucc e
def colVar {w : List Letter} (b : Bx w) (e : Fin 2) : NVar w := chainVar w b.1 b.2.succ e
def comp (I : Idx N) (e : Fin 2) : Fin N := if e = 0 then I.1 else I.2
lemma idx_ext {I J : Idx N} (h : ∀ e, comp I e = comp J e) : I = J := by
  have h0 := h 0
  have h1 := h 1
  simp only [comp, if_true, one_ne_zero, if_false] at h0 h1
  exact Prod.ext h0 h1
def assign {w : List Letter} (c : Cfg w N) : NVar w → Fin N
  | (Sum.inl t, e) => comp (c.1 t.castSucc) e
  | (Sum.inr ⟨t, j⟩, e) => comp (c.2 t ⟨j.val + 1, by have := j.isLt; omega⟩) e
lemma succ_eq_nxt {w : List Letter} (c : Cfg w N) (hc : ok w c) (t : Fin w.length) :
    c.1 t.succ = c.1 (nxt t).castSucc := by
  by_cases ht : t.val + 1 = w.length
  · have h1 : t.succ = Fin.last w.length := Fin.ext (by simp [ht])
    have h2 : (nxt t).castSucc = 0 := Fin.ext (by simp [nxt_val, ht])
    rw [h1, h2, ← hc.1]
  · have h2 : (nxt t).castSucc = t.succ := Fin.ext (by simp [nxt_val, ht])
    rw [h2]
lemma comp_arow {w : List Letter} (c : Cfg w N) (hc : ok w c) (t : Fin w.length) (e : Fin 2) :
    comp (arow (w.get t) (c.1 t.castSucc) (c.1 t.succ)) e = assign c (arowVar w t e) := by
  rw [succ_eq_nxt c hc t]
  unfold arow arowVar
  fin_cases e <;> split_ifs <;> simp_all [assign, comp]
lemma comp_acol {w : List Letter} (c : Cfg w N) (hc : ok w c) (t : Fin w.length) (e : Fin 2) :
    comp (acol (w.get t) (c.1 t.castSucc) (c.1 t.succ)) e = assign c (acolVar w t e) := by
  rw [succ_eq_nxt c hc t]
  unfold acol acolVar
  fin_cases e <;> split_ifs <;> simp_all [assign, comp]
lemma comp_chain {w : List Letter} (c : Cfg w N) (hc : ok w c) (t : Fin w.length)
    (j : Fin (len (w.get t) + 1)) (e : Fin 2) :
    comp (c.2 t j) e = assign c (chainVar w t j e) := by
  unfold chainVar
  split_ifs with h0 hl
  · have : j = 0 := Fin.ext h0
    rw [this, (hc.2 t).1, comp_arow c hc]
  · have : j = Fin.last _ := Fin.ext hl
    rw [this, (hc.2 t).2, comp_acol c hc]
  · simp only [assign]
    congr 2
    exact congrArg (c.2 t) (Fin.ext (by simp only; omega))
lemma comp_rowOf {w : List Letter} (c : Cfg w N) (hc : ok w c) (b : Bx w) (e : Fin 2) :
    comp (rowOf c b) e = assign c (rowVar b e) := comp_chain c hc _ _ e
lemma comp_colOf {w : List Letter} (c : Cfg w N) (hc : ok w c) (b : Bx w) (e : Fin 2) :
    comp (colOf c b) e = assign c (colVar b e) := comp_chain c hc _ _ e
def cfgOf {w : List Letter} (hw : 0 < w.length) (x : NVar w → Fin N) : Cfg w N :=
  (fun i => if h : i.val < w.length then (x (Sum.inl ⟨i.val, h⟩, 0), x (Sum.inl ⟨i.val, h⟩, 1))
      else (x (Sum.inl ⟨0, hw⟩, 0), x (Sum.inl ⟨0, hw⟩, 1)),
    fun t j => (x (chainVar w t j 0), x (chainVar w t j 1)))
lemma cfgOf_fst_castSucc {w : List Letter} (hw : 0 < w.length) (x : NVar w → Fin N)
    (t : Fin w.length) : (cfgOf hw x).1 t.castSucc = (x (Sum.inl t, 0), x (Sum.inl t, 1)) := by
  simp [cfgOf, t.isLt]
lemma cfgOf_fst_succ {w : List Letter} (hw : 0 < w.length) (x : NVar w → Fin N)
    (t : Fin w.length) : (cfgOf hw x).1 t.succ = (x (Sum.inl (nxt t), 0), x (Sum.inl (nxt t), 1)) := by
  simp only [cfgOf, Fin.val_succ]
  split_ifs with h
  · have : nxt t = ⟨t.val + 1, h⟩ := Fin.ext (by rw [nxt_val]; split_ifs <;> first | rfl | omega)
    rw [this]
  · have : nxt t = ⟨0, hw⟩ := Fin.ext (by rw [nxt_val]; split_ifs <;> first | rfl | omega)
    rw [this]
lemma assign_cfgOf {w : List Letter} (hw : 0 < w.length) (x : NVar w → Fin N) :
    assign (cfgOf hw x) = x := by
  funext v
  rcases v with ⟨⟨t⟩ | ⟨t, j⟩, e⟩
  · simp only [assign, cfgOf_fst_castSucc]
    fin_cases e <;> simp [comp]
  · simp only [assign, cfgOf, comp, chainVar_int]
    fin_cases e <;> rfl
lemma ok_cfgOf {w : List Letter} (hw : 0 < w.length) (x : NVar w → Fin N) : ok w (cfgOf hw x) := by
  refine ⟨?_, fun t => ⟨?_, ?_⟩⟩
  · simp [cfgOf, hw]
  · apply idx_ext
    intro e
    have h1 : comp ((cfgOf hw x).2 t 0) e = x (arowVar w t e) := by
      simp only [cfgOf, comp, chainVar_zero]
      fin_cases e <;> rfl
    rw [h1, cfgOf_fst_castSucc, cfgOf_fst_succ]
    unfold arow arowVar
    fin_cases e <;> split_ifs <;> simp_all [comp]
  · apply idx_ext
    intro e
    have h1 : comp ((cfgOf hw x).2 t (Fin.last _)) e = x (acolVar w t e) := by
      simp only [cfgOf, comp, chainVar_last]
      fin_cases e <;> rfl
    rw [h1, cfgOf_fst_castSucc, cfgOf_fst_succ]
    unfold acol acolVar
    fin_cases e <;> split_ifs <;> simp_all [comp]
lemma assign_inj {w : List Letter} (hw : 0 < w.length) {c c' : Cfg w N} (hc : ok w c)
    (hc' : ok w c') (h : assign c = assign c') : c = c' := by
  have h1 : ∀ i : Fin (w.length + 1), c.1 i = c'.1 i := by
    intro i
    by_cases hi : i.val < w.length
    · have : i = (⟨i.val, hi⟩ : Fin w.length).castSucc := Fin.ext rfl
      rw [this]
      apply idx_ext
      intro e
      exact congrFun h (Sum.inl ⟨i.val, hi⟩, e)
    · have hi' : i = Fin.last _ := Fin.ext (by have := i.isLt; simp; omega)
      rw [hi', ← hc.1, ← hc'.1]
      have : (0 : Fin (w.length + 1)) = (⟨0, hw⟩ : Fin w.length).castSucc := Fin.ext rfl
      rw [this]
      apply idx_ext
      intro e
      exact congrFun h (Sum.inl ⟨0, hw⟩, e)
  have h2 : ∀ t j, c.2 t j = c'.2 t j := by
    intro t j
    apply idx_ext
    intro e
    rw [comp_chain c hc, comp_chain c' hc', h]
  exact Prod.ext (funext h1) (funext fun t => funext (h2 t))
def solSet (w : List Letter) (N : ℕ) (hbal : 𝒜            (BU w) = 𝒜            (BV w))
    (σ τ : Equiv.Perm (Fin (𝒜            (BU w)))) : Finset (NVar w → Fin N) :=
  𝒢.filter           fun x => (∀ s e, x (rowVar (eU w s).1 e) = x (rowVar (eV w hbal (σ s)).1 e)) ∧
    (∀ s e, x (colVar (eU w s).1 e) = x (colVar (eV w hbal (τ s)).1 e))
lemma count_eq_card_solSet {w : List Letter} (hw : 0 < w.length)
    (hbal : 𝒜            (BU w) = 𝒜            (BV w)) (σ τ : Equiv.Perm (Fin (𝒜            (BU w)))) :
    count w N hbal σ τ = (solSet w N hbal σ τ).card := by
  classical
  unfold count solSet
  refine 𝓹               (fun c _ => assign c) ?_ ?_ ?_
  · intro c hc
    simp only [𝒞                , 𝒥              , true_and] at hc ⊢
    obtain ⟨hok, hr, hcl⟩ := hc
    refine ⟨fun s e => ?_, fun s e => ?_⟩
    · rw [← comp_rowOf c hok, ← comp_rowOf c hok, hr s]
    · rw [← comp_colOf c hok, ← comp_colOf c hok, hcl s]
  · intro c hc c' hc' h
    simp only [𝒞                , 𝒥              , true_and] at hc hc'
    exact assign_inj hw hc.1 hc'.1 h
  · intro x hx
    simp only [𝒞                , 𝒥              , true_and] at hx
    refine ⟨cfgOf hw x, ?_, assign_cfgOf hw x⟩
    simp only [𝒞                , 𝒥              , true_and]
    have hok := ok_cfgOf hw x
    refine ⟨hok, fun s => idx_ext fun e => ?_, fun s => idx_ext fun e => ?_⟩
    · rw [comp_rowOf _ hok, comp_rowOf _ hok, assign_cfgOf]
      exact hx.1 s e
    · rw [comp_colOf _ hok, comp_colOf _ hok, assign_cfgOf]
      exact hx.2 s e
end
end OMA.Box
end
section
open scoped Matrix BigOperators
open OMA.S_arxiv_2110_07115
namespace OMA.Box
noncomputable section
variable {N : ℕ}
section Partners
variable {w : List Letter} (hbal : 𝒜            (BU w) = 𝒜            (BV w))
  (σ τ : Equiv.Perm (Fin (𝒜            (BU w))))
def rowP (b : Bx w) : Bx w :=
  if h : (w.get b.1).2 = false then (eV w hbal (σ ((eU w).symm ⟨b, h⟩))).1
  else (eU w (σ.symm ((eV w hbal).symm ⟨b, h⟩))).1
def colP (b : Bx w) : Bx w :=
  if h : (w.get b.1).2 = false then (eV w hbal (τ ((eU w).symm ⟨b, h⟩))).1
  else (eU w (τ.symm ((eV w hbal).symm ⟨b, h⟩))).1
lemma adj_rowP (b : Bx w) : (w.get (rowP hbal σ b).1).2 ≠ (w.get b.1).2 := by
  unfold rowP
  split_ifs with h
  · have := (eV w hbal (σ ((eU w).symm ⟨b, h⟩))).2
    rw [h]; simpa using this
  · have := (eU w (σ.symm ((eV w hbal).symm ⟨b, h⟩))).2
    rw [this]; simpa using h
lemma adj_colP (b : Bx w) : (w.get (colP hbal τ b).1).2 ≠ (w.get b.1).2 := by
  unfold colP
  split_ifs with h
  · have := (eV w hbal (τ ((eU w).symm ⟨b, h⟩))).2
    rw [h]; simpa using this
  · have := (eU w (τ.symm ((eV w hbal).symm ⟨b, h⟩))).2
    rw [this]; simpa using h
lemma letter_rowP_ne (b : Bx w) : (rowP hbal σ b).1 ≠ b.1 := fun h =>
  adj_rowP hbal σ b (by rw [h])
lemma letter_colP_ne (b : Bx w) : (colP hbal τ b).1 ≠ b.1 := fun h =>
  adj_colP hbal τ b (by rw [h])
lemma sol_row {x : NVar w → Fin N} (hx : x ∈ solSet w N hbal σ τ) (b : Bx w) (e : Fin 2) :
    x (rowVar b e) = x (rowVar (rowP hbal σ b) e) := by
  simp only [solSet, 𝒞                , 𝒥              , true_and] at hx
  unfold rowP
  split_ifs with h
  · have := hx.1 ((eU w).symm ⟨b, h⟩) e
    simpa [eU] using this
  · have := hx.1 (σ.symm ((eV w hbal).symm ⟨b, h⟩)) e
    simp only [Equiv.apply_symm_apply] at this
    rw [this.symm]
lemma sol_col {x : NVar w → Fin N} (hx : x ∈ solSet w N hbal σ τ) (b : Bx w) (e : Fin 2) :
    x (colVar b e) = x (colVar (colP hbal τ b) e) := by
  simp only [solSet, 𝒞                , 𝒥              , true_and] at hx
  unfold colP
  split_ifs with h
  · have := hx.2 ((eU w).symm ⟨b, h⟩) e
    simpa [eU] using this
  · have := hx.2 (τ.symm ((eV w hbal).symm ⟨b, h⟩)) e
    simp only [Equiv.apply_symm_apply] at this
    rw [this.symm]
def closed (b : Bx w) : Prop := (rowP hbal σ b).1 < b.1 ∧ (colP hbal τ b).1 < b.1
instance (b : Bx w) : Decidable (closed hbal σ τ b) := by unfold closed; infer_instance
end Partners
section Blocks
variable {w : List Letter} (hbal : 𝒜            (BU w) = 𝒜            (BV w))
  (σ τ : Equiv.Perm (Fin (𝒜            (BU w))))
def blk (b : Bx w) : Quotient (Equiv.Perm.SameCycle.setoid (σ⁻¹ * τ)) :=
  if h : (w.get b.1).2 = false then Quotient.mk _ ((eU w).symm ⟨b, h⟩)
  else Quotient.mk _ (σ.symm ((eV w hbal).symm ⟨b, h⟩))
lemma rowP_eU (s : Fin (𝒜            (BU w))) :
    rowP hbal σ (eU w s).1 = (eV w hbal (σ s)).1 := by
  unfold rowP
  rw [dif_pos (eU w s).2]
  simp
lemma colP_eU (s : Fin (𝒜            (BU w))) :
    colP hbal τ (eU w s).1 = (eV w hbal (τ s)).1 := by
  unfold colP
  rw [dif_pos (eU w s).2]
  simp
lemma rowP_eV (s : Fin (𝒜            (BU w))) :
    rowP hbal σ (eV w hbal s).1 = (eU w (σ.symm s)).1 := by
  unfold rowP
  rw [dif_neg (eV w hbal s).2]
  simp
lemma colP_eV (s : Fin (𝒜            (BU w))) :
    colP hbal τ (eV w hbal s).1 = (eU w (τ.symm s)).1 := by
  unfold colP
  rw [dif_neg (eV w hbal s).2]
  simp
lemma blk_surj_closed (q : Quotient (Equiv.Perm.SameCycle.setoid (σ⁻¹ * τ))) :
    ∃ b : Bx w, closed hbal σ τ b ∧ blk hbal σ τ b = q := by
  classical
  obtain ⟨s0, rfl⟩ := Quotient.exists_rep q
  set π := σ⁻¹ * τ with hπ
  set O : Finset (Fin (𝒜            (BU w))) := 𝒢.filter           fun s => π.SameCycle s0 s with hO
  set B : Finset (Bx w) := O.image (fun s => (eU w s).1) ∪ O.image (fun s => (eV w hbal (σ s)).1)
    with hB
  have hne : B.Nonempty := ⟨(eU w s0).1, 𝓭                     _ (𝒻.mpr               
    ⟨s0, 𝒞.mpr                 ⟨𝒥               _, Equiv.Perm.SameCycle.refl _ _⟩, rfl⟩)⟩
  obtain ⟨b, hbB, hmax⟩ := B.exists_max_image (fun b => b.1) hne
  have hOπ : ∀ s ∈ O, π s ∈ O := fun s hs => by
    simp only [hO, 𝒞                , 𝒥              , true_and] at hs ⊢
    exact hs.trans (Equiv.Perm.SameCycle.refl _ _ |>.trans ⟨1, by simp⟩)
  have hOπi : ∀ s ∈ O, π.symm s ∈ O := fun s hs => by
    simp only [hO, 𝒞                , 𝒥              , true_and] at hs ⊢
    exact hs.trans ⟨-1, by simp [zpow_neg, zpow_one]⟩
  refine ⟨b, ?_, ?_⟩
  · rcases 𝔉.mp                hbB with h | h
    · obtain ⟨s, hs, rfl⟩ := 𝒻.mp                h
      have h1 : (rowP hbal σ (eU w s).1) ∈ B := by
        rw [rowP_eU]; exact 𝔱                      _ (𝒻.mpr                ⟨s, hs, rfl⟩)
      have h2 : (colP hbal τ (eU w s).1) ∈ B := by
        rw [colP_eU]
        refine 𝔱                      _ (𝒻.mpr                ⟨π s, hOπ s hs, ?_⟩)
        simp [hπ]
      exact ⟨lt_of_le_of_ne (hmax _ h1) (letter_rowP_ne hbal σ _),
        lt_of_le_of_ne (hmax _ h2) (letter_colP_ne hbal τ _)⟩
    · obtain ⟨s, hs, rfl⟩ := 𝒻.mp                h
      have h1 : (rowP hbal σ (eV w hbal (σ s)).1) ∈ B := by
        rw [rowP_eV]; simp only [Equiv.symm_apply_apply]
        exact 𝓭                     _ (𝒻.mpr                ⟨s, hs, rfl⟩)
      have h2 : (colP hbal τ (eV w hbal (σ s)).1) ∈ B := by
        rw [colP_eV]
        refine 𝓭                     _ (𝒻.mpr                ⟨π.symm s, hOπi s hs, ?_⟩)
        have : π.symm s = τ.symm (σ s) := by
          rw [hπ]; simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]
        simp only [this]
      exact ⟨lt_of_le_of_ne (hmax _ h1) (letter_rowP_ne hbal σ _),
        lt_of_le_of_ne (hmax _ h2) (letter_colP_ne hbal τ _)⟩
  · rcases 𝔉.mp                hbB with h | h
    · obtain ⟨s, hs, rfl⟩ := 𝒻.mp                h
      unfold blk
      rw [dif_pos (eU w s).2]
      simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
      apply Quotient.sound
      simp only [hO, 𝒞                , 𝒥              , true_and] at hs
      exact hs.symm
    · obtain ⟨s, hs, rfl⟩ := 𝒻.mp                h
      unfold blk
      rw [dif_neg (eV w hbal (σ s)).2]
      simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
      apply Quotient.sound
      simp only [hO, 𝒞                , 𝒥              , true_and] at hs
      exact hs.symm
instance instFintypeCycles {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Fintype (Quotient (Equiv.Perm.SameCycle.setoid π)) := by
  classical exact Quotient.fintype _
lemma card_cycles_le_closed :
    𝒜            (Quotient (Equiv.Perm.SameCycle.setoid (σ⁻¹ * τ))) ≤
      (𝒢.filter           fun b : Bx w => closed hbal σ τ b).card := by
  classical
  have := 𝔊                            
    (fun b : {b : Bx w // closed hbal σ τ b} => blk hbal σ τ b.1) (fun q => by
      obtain ⟨b, hb, rfl⟩ := blk_surj_closed hbal σ τ q
      exact ⟨⟨b, hb⟩, rfl⟩)
  simpa [𝒸                   ] using this
end Blocks
end
end OMA.Box
end
section
namespace OMA.Net
open Relation
noncomputable section
structure Net where
  n : ℕ
  len : Fin n → ℕ
  len_pos : ∀ t, 0 < len t
  adj : Fin n → Bool
  gl : Fin n × Bool × Fin 2 → Fin n × Bool × Fin 2
  gl_gl : ∀ x, gl (gl x) = x
  gl_ne : ∀ x, gl x ≠ x
  o : Equiv.Perm (Fin n)
variable (G : Net)
abbrev Bx := Σ t : Fin G.n, Fin (G.len t)
abbrev OS := Fin G.n × Bool × Fin 2
abbrev IV := (Σ t : Fin G.n, Fin (G.len t - 1)) × Fin 2
abbrev V := IV G ⊕ OS G
def rowV (b : Bx G) (e : Fin 2) : V G :=
  if h : b.2.val = 0 then Sum.inr (b.1, false, e)
  else Sum.inl (⟨b.1, ⟨b.2.val - 1, by have := b.2.isLt; omega⟩⟩, e)
def colV (b : Bx G) (e : Fin 2) : V G :=
  if h : b.2.val + 1 = G.len b.1 then Sum.inr (b.1, true, e)
  else Sum.inl (⟨b.1, ⟨b.2.val, by have := b.2.isLt; omega⟩⟩, e)
structure Pairing where
  rowP : Bx G → Bx G
  colP : Bx G → Bx G
  rowP_rowP : ∀ b, rowP (rowP b) = b
  colP_colP : ∀ b, colP (colP b) = b
  rowP_adj : ∀ b, G.adj (rowP b).1 ≠ G.adj b.1
  colP_adj : ∀ b, G.adj (colP b).1 ≠ G.adj b.1
variable {G} (P : Pairing G)
lemma rowP_letter_ne (b : Bx G) : (P.rowP b).1 ≠ b.1 := fun h => P.rowP_adj b (by rw [h])
lemma colP_letter_ne (b : Bx G) : (P.colP b).1 ≠ b.1 := fun h => P.colP_adj b (by rw [h])
def sol (N : ℕ) : Finset (V G → Fin N) :=
  𝒢.filter           fun f => (∀ x, f (Sum.inr x) = f (Sum.inr (G.gl x))) ∧
    (∀ b e, f (rowV G b e) = f (rowV G (P.rowP b) e)) ∧
    (∀ b e, f (colV G b e) = f (colV G (P.colP b) e))
def rel (b b' : Bx G) : Prop := b' = P.rowP b ∨ b' = P.colP b
abbrev Blk := Quotient (EqvGen.setoid (rel P))
instance : Fintype (Blk P) := by classical exact Quotient.fintype _
def closed (b : Bx G) : Prop := G.o (P.rowP b).1 < G.o b.1 ∧ G.o (P.colP b).1 < G.o b.1
instance (b : Bx G) : Decidable (closed P b) := by unfold closed; infer_instance
lemma exists_closed (q : Blk P) : ∃ b, closed P b ∧ (Quotient.mk _ b : Blk P) = q := by
  classical
  obtain ⟨b0, rfl⟩ := Quotient.exists_rep q
  set B : Finset (Bx G) := 𝒢.filter           fun b => EqvGen (rel P) b0 b with hB
  have hne : B.Nonempty := ⟨b0, by simp [hB, EqvGen.refl]⟩
  obtain ⟨b, hbB, hmax⟩ := B.exists_max_image (fun b => G.o b.1) hne
  have hb : EqvGen (rel P) b0 b := by simpa [hB] using hbB
  have h1 : P.rowP b ∈ B := by
    simp only [hB, 𝒞                , 𝒥              , true_and]
    exact hb.trans _ _ _ (EqvGen.rel _ _ (Or.inl rfl))
  have h2 : P.colP b ∈ B := by
    simp only [hB, 𝒞                , 𝒥              , true_and]
    exact hb.trans _ _ _ (EqvGen.rel _ _ (Or.inr rfl))
  refine ⟨b, ⟨lt_of_le_of_ne (hmax _ h1) (fun h => rowP_letter_ne P b (G.o.injective h)),
    lt_of_le_of_ne (hmax _ h2) (fun h => colP_letter_ne P b (G.o.injective h))⟩, ?_⟩
  exact Quotient.sound (EqvGen.symm _ _ hb)
lemma card_blk_le_closed : 𝒜            (Blk P) ≤
    (𝒢.filter           fun b : Bx G => closed P b).card := by
  classical
  have := 𝔊                            
    (fun b : {b : Bx G // closed P b} => (Quotient.mk _ b.1 : Blk P)) (fun q => by
      obtain ⟨b, hb, h⟩ := exists_closed P q
      exact ⟨⟨b, hb⟩, h⟩)
  simpa [𝒸                   ] using this
lemma sol_row {N : ℕ} {f : V G → Fin N} (hf : f ∈ sol P N) (b : Bx G) (e : Fin 2) :
    f (rowV G b e) = f (rowV G (P.rowP b) e) := by
  simp only [sol, 𝒞                , 𝒥              , true_and] at hf
  exact hf.2.1 b e
lemma sol_col {N : ℕ} {f : V G → Fin N} (hf : f ∈ sol P N) (b : Bx G) (e : Fin 2) :
    f (colV G b e) = f (colV G (P.colP b) e) := by
  simp only [sol, 𝒞                , 𝒥              , true_and] at hf
  exact hf.2.2 b e
lemma sol_gl {N : ℕ} {f : V G → Fin N} (hf : f ∈ sol P N) (x : OS G) :
    f (Sum.inr x) = f (Sum.inr (G.gl x)) := by
  simp only [sol, 𝒞                , 𝒥              , true_and] at hf
  exact hf.1 x
end
end OMA.Net
end
section
namespace OMA.Net
noncomputable section
variable {G : Net} (P : Pairing G)
def start (G : Net) (t : Fin G.n) : ℕ := ∑ t' ∈ 𝒢.filter           (fun t' => G.o t' < G.o t), G.len t'
lemma start_add_le {t t' : Fin G.n} (h : G.o t' < G.o t) : start G t' + G.len t' ≤ start G t := by
  unfold start
  have hsub : insert t' (𝒢.filter           (fun x => G.o x < G.o t')) ⊆
      𝒢.filter           (fun x => G.o x < G.o t) := by
    intro x hx
    simp only [𝒶                , 𝒞                , 𝒥              , true_and] at hx ⊢
    rcases hx with rfl | hx
    · exact h
    · exact hx.trans h
  have hnot : t' ∉ 𝒢.filter           (fun x => G.o x < G.o t') := by simp
  calc ∑ x ∈ 𝒢.filter           (fun x => G.o x < G.o t'), G.len x + G.len t'
      = ∑ x ∈ insert t' (𝒢.filter           (fun x => G.o x < G.o t')), G.len x := by
        rw [Ĺ                 hnot, add_comm]
    _ ≤ _ := ĸ                           hsub
def rk : V G → ℕ
  | Sum.inr (t, false, e) => 4 * start G t + e
  | Sum.inl (⟨t, j⟩, e) => 4 * (start G t + j + 1) + e
  | Sum.inr (t, true, e) => 4 * (start G t + G.len t) - 2 + e
lemma rk_lo (t : Fin G.n) (v : V G) (hv : v = Sum.inr (t, false, 0) ∨ v = Sum.inr (t, false, 1) ∨
    v = Sum.inr (t, true, 0) ∨ v = Sum.inr (t, true, 1) ∨ ∃ j e, v = Sum.inl (⟨t, j⟩, e)) :
    4 * start G t ≤ rk v ∧ rk v < 4 * (start G t + G.len t) := by
  have hl := G.len_pos t
  rcases hv with rfl | rfl | rfl | rfl | ⟨j, e, rfl⟩
  · simp only [rk]; omega
  · simp only [rk]; constructor <;> simp <;> omega
  · simp only [rk]; constructor <;> simp <;> omega
  · simp only [rk]; constructor <;> simp <;> omega
  · simp only [rk]; have := j.isLt; have := e.isLt; omega
lemma rowV_cases (b : Bx G) (e : Fin 2) :
    rowV G b e = Sum.inr (b.1, false, e) ∨ ∃ j, rowV G b e = Sum.inl (⟨b.1, j⟩, e) := by
  unfold rowV; split_ifs
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩
lemma colV_cases (b : Bx G) (e : Fin 2) :
    colV G b e = Sum.inr (b.1, true, e) ∨ ∃ j, colV G b e = Sum.inl (⟨b.1, j⟩, e) := by
  unfold colV; split_ifs
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩
lemma rk_rowV_lt {b : Bx G} {t : Fin G.n} (h : G.o b.1 < G.o t) (e : Fin 2) :
    rk (rowV G b e) < 4 * start G t := by
  have h1 := start_add_le (G := G) h
  have := (rk_lo b.1 (rowV G b e) (by
    rcases rowV_cases b e with h' | ⟨j, h'⟩ <;> rw [h']
    · fin_cases e <;> simp
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, e, rfl⟩))))).2
  omega
lemma rk_colV_lt {b : Bx G} {t : Fin G.n} (h : G.o b.1 < G.o t) (e : Fin 2) :
    rk (colV G b e) < 4 * start G t := by
  have h1 := start_add_le (G := G) h
  have := (rk_lo b.1 (colV G b e) (by
    rcases colV_cases b e with h' | ⟨j, h'⟩ <;> rw [h']
    · fin_cases e <;> simp
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, e, rfl⟩))))).2
  omega
def isNew (x : OS G) : Prop := rk (Sum.inr x : V G) < rk (Sum.inr (G.gl x) : V G)
instance (x : OS G) : Decidable (isNew x) := by unfold isNew; infer_instance
def closedN (t : Fin G.n) (i : ℕ) : Prop := ∃ h : i < G.len t, closed P ⟨t, ⟨i, h⟩⟩
instance (t : Fin G.n) (i : ℕ) : Decidable (closedN P t i) := by unfold closedN; infer_instance
def forced : V G → Prop
  | Sum.inl (⟨t, j⟩, _) => closedN P t j ∨ closedN P t (j + 1)
  | Sum.inr (t, false, e) => closedN P t 0 ∧ isNew (t, false, e)
  | Sum.inr (t, true, e) => closedN P t (G.len t - 1) ∧ isNew (t, true, e)
instance (v : V G) : Decidable (forced P v) := by
  rcases v with ⟨⟨t, j⟩, e⟩ | ⟨t, s, e⟩
  · unfold forced; infer_instance
  · cases s <;> unfold forced <;> infer_instance
end
end OMA.Net
end
section
namespace OMA.Net
noncomputable section
variable {G : Net} (P : Pairing G)
lemma rk_outer_inj {x y : OS G} (h : rk (Sum.inr x : V G) = rk (Sum.inr y : V G)) : x = y := by
  obtain ⟨t, s, e⟩ := x
  obtain ⟨t', s', e'⟩ := y
  have hl := G.len_pos t
  have hl' := G.len_pos t'
  have hx := (rk_lo t (Sum.inr (t, s, e)) (by cases s <;> fin_cases e <;> simp))
  have hy := (rk_lo t' (Sum.inr (t', s', e')) (by cases s' <;> fin_cases e' <;> simp))
  have ht : t = t' := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (G.o.injective h)) with hlt | hlt
    · have := start_add_le (G := G) hlt; omega
    · have := start_add_le (G := G) hlt; omega
  subst ht
  cases s <;> cases s' <;> simp only [rk] at h <;> fin_cases e <;> fin_cases e' <;> simp_all <;> omega
lemma isNew_gl_iff (x : OS G) : isNew (G.gl x) ↔ ¬ isNew x := by
  unfold isNew
  rw [G.gl_gl]
  have hne : rk (Sum.inr x : V G) ≠ rk (Sum.inr (G.gl x) : V G) := fun h =>
    G.gl_ne x (rk_outer_inj h).symm
  omega
lemma rk_lo_outer (x : OS G) (t : Fin G.n) (hx : x.1 = t) :
    4 * start G t ≤ rk (Sum.inr x : V G) ∧ rk (Sum.inr x : V G) < 4 * (start G t + G.len t) := by
  subst hx
  obtain ⟨t, s, e⟩ := x
  cases s <;> exact rk_lo t _ (by fin_cases e <;> simp)
lemma det_lt (v : V G) (hv : forced P v ∨ ∃ x, v = Sum.inr x ∧ ¬ isNew x) {N : ℕ} :
    ∃ u, rk u < rk v ∧ ∀ f ∈ sol P N, f v = f u := by
  rcases hv with hv | ⟨x, rfl, hx⟩
  · rcases v with ⟨⟨t, j⟩, e⟩ | ⟨t, s, e⟩
    · have hj := j.isLt
      rcases hv with ⟨hi, hcl⟩ | ⟨hi, hcl⟩
      · set b : Bx G := ⟨t, ⟨j, hi⟩⟩
        have hb : colV G b e = Sum.inl (⟨t, j⟩, e) := by
          simp only [colV, b]; rw [dif_neg (by show ¬ (j.val + 1 = G.len t); omega)]
        refine ⟨colV G (P.colP b) e, ?_, fun f hf => by rw [← hb]; exact sol_col P hf b e⟩
        have h1 := rk_colV_lt (G := G) hcl.2 e
        have h2 := (rk_lo t (Sum.inl (⟨t, j⟩, e)) (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, e, rfl⟩))))).1
        exact lt_of_lt_of_le h1 h2
      · set b : Bx G := ⟨t, ⟨j + 1, hi⟩⟩
        have hb : rowV G b e = Sum.inl (⟨t, j⟩, e) := by
          simp only [rowV, b]; rw [dif_neg (by show ¬ (j.val + 1 = 0); omega)]
          exact congrArg (fun x => (Sum.inl (⟨t, x⟩, e) : V G)) (Fin.ext (𝓋                  _ _))
        refine ⟨rowV G (P.rowP b) e, ?_, fun f hf => by rw [← hb]; exact sol_row P hf b e⟩
        have h1 := rk_rowV_lt (G := G) hcl.1 e
        have h2 := (rk_lo t (Sum.inl (⟨t, j⟩, e)) (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, e, rfl⟩))))).1
        exact lt_of_lt_of_le h1 h2
    · cases s
      · obtain ⟨⟨hi, hcl⟩, -⟩ := hv
        set b : Bx G := ⟨t, ⟨0, hi⟩⟩
        have hb : rowV G b e = Sum.inr (t, false, e) := by simp [rowV, b]
        refine ⟨rowV G (P.rowP b) e, ?_, fun f hf => by rw [← hb]; exact sol_row P hf b e⟩
        have h1 := rk_rowV_lt (G := G) hcl.1 e
        have h2 := (rk_lo t (Sum.inr (t, false, e)) (by fin_cases e <;> simp)).1
        exact lt_of_lt_of_le h1 h2
      · obtain ⟨⟨hi, hcl⟩, -⟩ := hv
        set b : Bx G := ⟨t, ⟨G.len t - 1, hi⟩⟩
        have hl := G.len_pos t
        have hb : colV G b e = Sum.inr (t, true, e) := by
          simp only [colV, b]; rw [dif_pos (by show G.len t - 1 + 1 = G.len t; omega)]
        refine ⟨colV G (P.colP b) e, ?_, fun f hf => by rw [← hb]; exact sol_col P hf b e⟩
        have h1 := rk_colV_lt (G := G) hcl.2 e
        have h2 := (rk_lo t (Sum.inr (t, true, e)) (by fin_cases e <;> simp)).1
        exact lt_of_lt_of_le h1 h2
  · refine ⟨Sum.inr (G.gl x), ?_, fun f hf => sol_gl P hf x⟩
    have hne : rk (Sum.inr x : V G) ≠ rk (Sum.inr (G.gl x) : V G) := fun h =>
      G.gl_ne x (rk_outer_inj h).symm
    unfold isNew at hx
    omega
def free (v : V G) : Prop := ¬ forced P v ∧ ∀ x, v = Sum.inr x → isNew x
instance (v : V G) : Decidable (free P v) := by
  unfold free
  rcases v with v | x
  · exact decidable_of_iff (¬ forced P (Sum.inl v)) (by simp)
  · exact decidable_of_iff (¬ forced P (Sum.inr x) ∧ isNew x) (by simp)
theorem card_sol_le_free {N : ℕ} :
    (sol P N).card ≤ N ^ (𝒢.filter           fun v => free P v).card := by
  classical
  have h := OMA.Count.card_le_pow_of_det rk (sol P N) (𝒢.filter           fun v => free P v)
    (fun v hv => by
      have hv' : ¬ free P v := by simpa using hv
      obtain ⟨u, hu, h⟩ := det_lt P v (by
        unfold free at hv'
        by_contra hc
        push Not at hc
        exact hv' ⟨hc.1, hc.2⟩)
      exact ⟨u, Or.inr hu, h⟩)
  simpa using h
theorem card_sol_le_free_sub {N : ℕ} (v u : V G) (hv : free P v) (huv : u ≠ v)
    (hu : free P u ∨ rk u < rk v) (heq : ∀ f ∈ sol P N, f v = f u) :
    (sol P N).card ≤ N ^ ((𝒢.filter           fun v => free P v).card - 1) := by
  classical
  set F := 𝒢.filter           fun v => free P v with hF
  have hvF : v ∈ F := by simp [hF, hv]
  have h := OMA.Count.card_le_pow_of_det rk (sol P N) (F.erase v) (fun y hy => by
    by_cases hyv : y = v
    · subst hyv
      refine ⟨u, ?_, heq⟩
      rcases hu with hu | hu
      · exact Or.inl (𝓰.mpr                ⟨huv, by simp [hF, hu]⟩)
      · exact Or.inr hu
    · have hy' : ¬ free P y := fun hc => hy (𝓰.mpr                ⟨hyv, by simp [hF, hc]⟩)
      obtain ⟨z, hz, h⟩ := det_lt P y (by
        unfold free at hy'
        by_contra hc
        push Not at hc
        exact hy' ⟨hc.1, hc.2⟩)
      exact ⟨z, Or.inr hz, h⟩)
  rw [𝒿               , 𝕠                        hvF] at h
  exact h
end
end OMA.Net
namespace OMA.Net
noncomputable section
variable {G : Net} (P : Pairing G)
def newOuter (G : Net) (t : Fin G.n) : ℕ :=
  (𝒢.filter           fun se : Bool × Fin 2 => isNew (G := G) (t, se.1, se.2)).card
def loss (G : Net) : ℕ := ∑ t, (2 - newOuter G t)
lemma path_facts (L : ℕ) (P : Finset ℕ) (hP : ∀ i ∈ P, i < L) :
    P.card ≤ ((𝒪            (L - 1)).filter (fun j => j ∈ P ∨ j + 1 ∈ P)).card +
      (if L - 1 ∈ P then 1 else 0) ∧
    P.card ≤ ((𝒪            (L - 1)).filter (fun j => j ∈ P ∨ j + 1 ∈ P)).card +
      (if 0 ∈ P then 1 else 0) := by
  set A := (𝒪            (L - 1)).filter (fun j => j ∈ P ∨ j + 1 ∈ P) with hA
  have h1 : (P.filter (· < L - 1)).card ≤ A.card := 𝒷                   (by
    intro j hj
    simp only [𝒞                , 𝒬               , hA] at hj ⊢
    exact ⟨hj.2, Or.inl hj.1⟩)
  have h2 : (P.filter (1 ≤ ·)).card ≤ A.card := by
    refine 𝕙                            (fun j => j - 1) ?_ ?_
    · intro j hj
      simp only [𝔨                , 𝓶               , 𝕜             , 𝒞                ,
        𝒬               , hA] at hj ⊢
      have := hP j hj.1
      refine ⟨by omega, Or.inr ?_⟩
      rw [𝔥                  hj.2]
      exact hj.1
    · intro a ha b hb hab
      simp only [𝔨                , 𝓶               ] at ha hb
      simp only at hab
      omega
  have h3 : P.card ≤ (P.filter (· < L - 1)).card + (if L - 1 ∈ P then 1 else 0) := by
    have := 𝒯                                      (s := P) (fun i => i < L - 1)
    have h4 : (P.filter (fun i => ¬ i < L - 1)).card ≤ (if L - 1 ∈ P then 1 else 0) := by
      split_ifs with hL
      · refine 𝓼.mpr                  fun a ha b hb => ?_
        simp only [𝒞                ] at ha hb
        have := hP a ha.1; have := hP b hb.1; omega
      · refine le_of_eq (𝓧.mpr                   (𝓙.mpr                          fun i hi => ?_))
        have := hP i hi
        intro h
        have : i = L - 1 := by omega
        exact hL (this ▸ hi)
    omega
  have h5 : P.card ≤ (P.filter (1 ≤ ·)).card + (if 0 ∈ P then 1 else 0) := by
    have := 𝒯                                      (s := P) (fun i => 1 ≤ i)
    have h4 : (P.filter (fun i => ¬ 1 ≤ i)).card ≤ (if 0 ∈ P then 1 else 0) := by
      split_ifs with h0
      · refine 𝓼.mpr                  fun a ha b hb => ?_
        simp only [𝒞                ] at ha hb; omega
      · refine le_of_eq (𝓧.mpr                   (𝓙.mpr                          fun i hi => ?_))
        intro h
        have : i = 0 := by omega
        exact h0 (this ▸ hi)
    omega
  exact ⟨h3.trans (by omega), h5.trans (by omega)⟩
lemma card_fin_filter_val' (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    𝒜            {j : Fin n // p j.val} = ((𝒪            n).filter p).card := by
  rw [𝒸                   ]
  refine 𝓹               (fun j _ => j.val) ?_ ?_ ?_
  · intro j hj
    simp only [𝒞                , 𝒥              , true_and] at hj
    simp [hj, j.isLt]
  · intro a _ b _ h; exact Fin.ext h
  · intro m hm
    simp only [𝒞                , 𝒬               ] at hm
    exact ⟨⟨m, hm.1⟩, by simp [hm.2], rfl⟩
abbrev FIdx := Σ t : Fin G.n,
  ({j : Fin (G.len t - 1) // closedN P t j.val ∨ closedN P t (j.val + 1)} × Fin 2) ⊕
  {se : Bool × Fin 2 // isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)}
def fmap : FIdx P → {v : V G // forced P v}
  | ⟨t, Sum.inl ⟨j, e⟩⟩ => ⟨Sum.inl (⟨t, j.1⟩, e), j.2⟩
  | ⟨t, Sum.inr ⟨(false, e), h⟩⟩ => ⟨Sum.inr (t, false, e), h.2, h.1⟩
  | ⟨t, Sum.inr ⟨(true, e), h⟩⟩ => ⟨Sum.inr (t, true, e), h.2, h.1⟩
lemma fmap_inj : 𝒾                  (fmap P) := by
  rintro ⟨t, ⟨⟨j, hj⟩, e⟩ | ⟨⟨s, e⟩, hs⟩⟩ ⟨t', ⟨⟨j', hj'⟩, e'⟩ | ⟨⟨s', e'⟩, hs'⟩⟩ h
  · have h' := congrArg Subtype.val h
    simp only [fmap, Sum.inl.injEq, Prod.mk.injEq] at h'
    obtain ⟨h1, rfl⟩ := h'
    cases h1
    rfl
  · have h' := congrArg Subtype.val h
    cases s' <;> simp [fmap] at h'
  · have h' := congrArg Subtype.val h
    cases s <;> simp [fmap] at h'
  · have h' := congrArg Subtype.val h
    cases s <;> cases s' <;> simp only [fmap, Sum.inr.injEq, Prod.mk.injEq] at h' <;>
      obtain ⟨rfl, h2, rfl⟩ := h' <;> first | rfl | exact absurd h2 (by decide)
end
end OMA.Net
namespace OMA.Net
noncomputable section
variable {G : Net} (P : Pairing G)
lemma letter_ineq (t : Fin G.n) :
    2 * ((𝒪            (G.len t)).filter (closedN P t)).card ≤
      2 * 𝒜            {j : Fin (G.len t - 1) // closedN P t j.val ∨ closedN P t (j.val + 1)} +
      𝒜            {se : Bool × Fin 2 //
        isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)} +
      (2 - newOuter G t) := by
  classical
  set L := G.len t
  set Pt := (𝒪            L).filter (closedN P t) with hPt
  have hL := G.len_pos t
  obtain ⟨f1, f2⟩ := path_facts L Pt (fun i hi => by simp [hPt] at hi; exact hi.1)
  have hA : 𝒜            {j : Fin (L - 1) // closedN P t j.val ∨ closedN P t (j.val + 1)} =
      ((𝒪            (L - 1)).filter (fun j => j ∈ Pt ∨ j + 1 ∈ Pt)).card := by
    rw [card_fin_filter_val' (L - 1) (fun j => closedN P t j ∨ closedN P t (j + 1))]
    congr 1
    refine 𝕯                   fun j hj => ?_
    simp only [𝒬               ] at hj
    simp only [hPt, 𝒞                , 𝒬               ]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨by omega, h⟩
      · exact Or.inr ⟨by omega, h⟩
    · rintro (h | h)
      · exact Or.inl h.2
      · exact Or.inr h.2
  rw [hA]
  by_cases h0 : (0 ∈ Pt)
  · by_cases hl : (L - 1 ∈ Pt)
    · rw [if_pos hl] at f1
      have hc0 : closedN P t 0 := (𝒞.mp                 h0).2
      have hcl : closedN P t (L - 1) := (𝒞.mp                 hl).2
      have hc : newOuter G t ≤ 𝒜            {se : Bool × Fin 2 //
          isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then L - 1 else 0)} := by
        rw [𝒸                   ]
        refine 𝒷                   fun se hse => ?_
        simp only [𝒞                , 𝒥              , true_and] at hse ⊢
        refine ⟨hse, ?_⟩
        split_ifs
        · exact hcl
        · exact hc0
      omega
    · rw [if_neg hl] at f1
      omega
  · rw [if_neg h0] at f2
    omega
lemma card_not_new : (𝒢.filter           fun x : OS G => ¬ isNew x).card = 2 * G.n := by
  classical
  have hsum := 𝒯                                      (s := (𝒢           : Finset (OS G)))
    (fun x => isNew x)
  have heq : (𝒢.filter           fun x : OS G => isNew x).card =
      (𝒢.filter           fun x : OS G => ¬ isNew x).card := by
    refine 𝓹               (fun x _ => G.gl x) ?_ ?_ ?_
    · intro x hx
      simp only [𝒞                , 𝒥              , true_and] at hx ⊢
      rw [isNew_gl_iff]; exact not_not.mpr hx
    · intro x _ y _ h
      have := congrArg G.gl h
      rwa [G.gl_gl, G.gl_gl] at this
    · intro y hy
      simp only [𝒞                , 𝒥              , true_and] at hy
      refine ⟨G.gl y, ?_, G.gl_gl y⟩
      simp only [𝒞                , 𝒥              , true_and]
      rw [isNew_gl_iff]; exact hy
  have hcard : 𝒜            (OS G) = 4 * G.n := by
    simp [OS, 𝓎                , 𝕸                , 𝒿               ]; ring
  rw [𝓁               , hcard] at hsum
  omega
lemma card_V : 𝒜            (V G) + 2 * G.n = 2 * 𝒜            (Bx G) + 4 * G.n := by
  simp only [V, IV, OS, Bx, 𝔅               , 𝓎                , 𝔙                 ,
    𝒿               , 𝕸                ]
  have h1 : ∀ t : Fin G.n, G.len t - 1 + 1 = G.len t := fun t => by
    have := G.len_pos t; omega
  have : ∑ t : Fin G.n, (G.len t - 1) + G.n = ∑ t : Fin G.n, G.len t := by
    calc ∑ t : Fin G.n, (G.len t - 1) + G.n = ∑ t : Fin G.n, (G.len t - 1) + ∑ _t : Fin G.n, 1 := by
          simp
      _ = ∑ t : Fin G.n, (G.len t - 1 + 1) := by rw [𝓒                     ]
      _ = ∑ t : Fin G.n, G.len t := 𝒦                rfl fun t _ => h1 t
  omega
lemma card_closed_sum : (𝒢.filter           fun b : Bx G => closed P b).card =
    ∑ t : Fin G.n, ((𝒪            (G.len t)).filter (closedN P t)).card := by
  classical
  have e : {b : Bx G // closed P b} ≃ Σ t : Fin G.n, {i : Fin (G.len t) // closed P ⟨t, i⟩} :=
    { toFun := fun b => ⟨b.1.1, ⟨b.1.2, b.2⟩⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun b => rfl
      right_inv := fun x => rfl }
  rw [← 𝒸                   , 𝓪                  e, 𝔙                 ]
  refine 𝒦                rfl fun t _ => ?_
  rw [← card_fin_filter_val']
  exact 𝓪                  (Equiv.subtypeEquivRight fun i => by simp [closedN, i.isLt])
theorem card_free_le : (𝒢.filter           fun v => free P v).card + 2 * (𝒢.filter          
    fun b : Bx G => closed P b).card ≤ loss G + 2 * 𝒜            (Bx G) := by
  classical
  have hforced : 𝒜            (FIdx P) ≤ (𝒢.filter           fun v => forced P v).card := by
    rw [← 𝒸                   ]
    exact 𝕒                            _ (fmap_inj P)
  have hFI : 𝒜            (FIdx P) = ∑ t : Fin G.n,
      (2 * 𝒜            {j : Fin (G.len t - 1) // closedN P t j.val ∨ closedN P t (j.val + 1)} +
        𝒜            {se : Bool × Fin 2 //
          isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)}) := by
    simp only [FIdx, 𝔙                 , 𝔅               , 𝓎                , 𝒿               ]
    refine 𝒦                rfl fun t _ => ?_
    ring
  have hsum := 𝔂                 fun t (_ : t ∈ 𝒢          ) => letter_ineq P t
  simp only [𝓒                     , ← 𝓅             ] at hsum
  rw [← card_closed_sum] at hsum
  have hpart : (𝒢.filter           fun v => free P v).card +
      ((𝒢.filter           fun v => forced P v).card +
        (𝒢.filter           fun x : OS G => ¬ isNew x).card) = 𝒜            (V G) := by
    have h1 := 𝒯                                      (s := (𝒢           : Finset (V G)))
      (fun v => free P v)
    rw [𝓁               ] at h1
    rw [← h1]
    congr 1
    have hdisj : Disjoint (𝒢.filter           fun v => forced P v)
        ((𝒢.filter           fun x : OS G => ¬ isNew x).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [𝔹                   ]
      intro v hv hv'
      simp only [𝒞                , 𝒥              , true_and, 𝔷             ,
        𝓣                          ] at hv hv'
      obtain ⟨x, hx, rfl⟩ := hv'
      obtain ⟨t, s, e⟩ := x
      cases s
      · exact hx hv.2
      · exact hx hv.2
    rw [← 𝖅               (⟨Sum.inr, Sum.inr_injective⟩ : OS G ↪ V G), ← 𝕓                             hdisj]
    congr 1
    ext v
    simp only [𝒞                , 𝒥              , true_and, 𝔉               , 𝔷             ,
      𝓣                          ]
    unfold free
    constructor
    · rintro (hf | ⟨x, hx, rfl⟩)
      · exact fun h => h.1 hf
      · exact fun h => hx (h.2 x rfl)
    · intro hv
      by_cases hf : forced P v
      · exact Or.inl hf
      · right
        rcases v with v | x
        · exact absurd ⟨hf, fun x hx => absurd hx (by simp)⟩ hv
        · refine ⟨x, fun hx => hv ⟨hf, fun y hy => ?_⟩, rfl⟩
          cases hy; exact hx
  have hV := card_V (G := G)
  have hnn := card_not_new (G := G)
  rw [hFI] at hforced
  simp only [𝓒                     , ← 𝓅             ] at hforced
  unfold loss
  omega
theorem net_bound {N : ℕ} (hN : 1 ≤ N) :
    (sol P N).card ≤ N ^ (loss G + 2 * 𝒜            (Bx G) - 2 * 𝒜            (Blk P)) := by
  refine (card_sol_le_free P).trans (𝒽                    hN ?_)
  have h1 := card_free_le P
  have h2 := card_blk_le_closed P
  omega
theorem net_bound_sub {N : ℕ} (hN : 1 ≤ N) (v u : V G) (hv : free P v) (huv : u ≠ v)
    (hu : free P u ∨ rk u < rk v) (heq : ∀ f ∈ sol P N, f v = f u) :
    (sol P N).card ≤ N ^ (loss G + 2 * 𝒜            (Bx G) - 2 * 𝒜            (Blk P) - 1) := by
  refine (card_sol_le_free_sub P v u hv huv hu heq).trans (𝒽                    hN ?_)
  have h1 := card_free_le P
  have h2 := card_blk_le_closed P
  omega
end
end OMA.Net
namespace OMA.Net
noncomputable section
variable {G : Net} (P : Pairing G)
abbrev fcount (t : Fin G.n) : ℕ :=
  2 * 𝒜            {j : Fin (G.len t - 1) // closedN P t j.val ∨ closedN P t (j.val + 1)} +
    𝒜            {se : Bool × Fin 2 //
      isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)}
lemma card_parts : (𝒢.filter           fun v => free P v).card + ∑ t, fcount P t + 2 * G.n ≤
    𝒜            (V G) := by
  classical
  have hforced : 𝒜            (FIdx P) ≤ (𝒢.filter           fun v => forced P v).card := by
    rw [← 𝒸                   ]
    exact 𝕒                            _ (fmap_inj P)
  have hFI : 𝒜            (FIdx P) = ∑ t, fcount P t := by
    simp only [FIdx, fcount, 𝔙                 , 𝔅               , 𝓎                ,
      𝒿               ]
    refine 𝒦                rfl fun t _ => ?_
    ring
  have hpart : (𝒢.filter           fun v => free P v).card +
      ((𝒢.filter           fun v => forced P v).card +
        (𝒢.filter           fun x : OS G => ¬ isNew x).card) = 𝒜            (V G) := by
    have h1 := 𝒯                                      (s := (𝒢           : Finset (V G)))
      (fun v => free P v)
    rw [𝓁               ] at h1
    rw [← h1]
    congr 1
    have hdisj : Disjoint (𝒢.filter           fun v => forced P v)
        ((𝒢.filter           fun x : OS G => ¬ isNew x).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [𝔹                   ]
      intro v hv hv'
      simp only [𝒞                , 𝒥              , true_and, 𝔷             ,
        𝓣                          ] at hv hv'
      obtain ⟨x, hx, rfl⟩ := hv'
      obtain ⟨t, s, e⟩ := x
      cases s
      · exact hx hv.2
      · exact hx hv.2
    rw [← 𝖅               (⟨Sum.inr, Sum.inr_injective⟩ : OS G ↪ V G), ← 𝕓                             hdisj]
    congr 1
    ext v
    simp only [𝒞                , 𝒥              , true_and, 𝔉               , 𝔷             ,
      𝓣                          ]
    unfold free
    constructor
    · rintro (hf | ⟨x, hx, rfl⟩)
      · exact fun h => h.1 hf
      · exact fun h => hx (h.2 x rfl)
    · intro hv
      by_cases hf : forced P v
      · exact Or.inl hf
      · right
        rcases v with v | x
        · exact absurd ⟨hf, fun x hx => absurd hx (by simp)⟩ hv
        · refine ⟨x, fun hx => hv ⟨hf, fun y hy => ?_⟩, rfl⟩
          cases hy; exact hx
  have hnn := card_not_new (G := G)
  omega
theorem card_free_le_strict (t0 : Fin G.n)
    (hs : 2 * ((𝒪            (G.len t0)).filter (closedN P t0)).card + 1 ≤
      fcount P t0 + (2 - newOuter G t0)) :
    (𝒢.filter           fun v => free P v).card +
      2 * (𝒢.filter           fun b : Bx G => closed P b).card + 1 ≤
      loss G + 2 * 𝒜            (Bx G) := by
  classical
  have hp := card_parts P
  have hV := card_V (G := G)
  have hle : ∀ t, 2 * ((𝒪            (G.len t)).filter (closedN P t)).card ≤
      fcount P t + (2 - newOuter G t) := fun t => by
    have := letter_ineq P t; simp only [fcount]; omega
  have hsum : ∑ t, 2 * ((𝒪            (G.len t)).filter (closedN P t)).card + 1 ≤
      ∑ t, (fcount P t + (2 - newOuter G t)) := by
    rw [← 𝔏                    _ _ (𝒥               t0),
      ← 𝔏                    _ _ (𝒥               t0)]
    have := 𝔂                 fun t (_ : t ∈ 𝒢.erase           t0) => hle t
    omega
  rw [← 𝓅             , ← card_closed_sum, 𝓒                     ] at hsum
  unfold loss
  omega
theorem net_bound_strict {N : ℕ} (hN : 1 ≤ N) (t0 : Fin G.n)
    (hs : 2 * ((𝒪            (G.len t0)).filter (closedN P t0)).card + 1 ≤
      fcount P t0 + (2 - newOuter G t0)) :
    (sol P N).card ≤ N ^ (loss G + 2 * 𝒜            (Bx G) - 2 * 𝒜            (Blk P) - 1) := by
  refine (card_sol_le_free P).trans (𝒽                    hN ?_)
  have h1 := card_free_le_strict P t0 hs
  have h2 := card_blk_le_closed P
  omega
lemma card_A_eq (t : Fin G.n) :
    𝒜            {j : Fin (G.len t - 1) // closedN P t j.val ∨ closedN P t (j.val + 1)} =
      ((𝒪            (G.len t - 1)).filter (fun j =>
        j ∈ (𝒪            (G.len t)).filter (closedN P t) ∨
          j + 1 ∈ (𝒪            (G.len t)).filter (closedN P t))).card := by
  rw [card_fin_filter_val' (G.len t - 1) (fun j => closedN P t j ∨ closedN P t (j + 1))]
  congr 1
  refine 𝕯                   fun j hj => ?_
  simp only [𝒬               ] at hj
  simp only [𝒞                , 𝒬               ]
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨by omega, h⟩
    · exact Or.inr ⟨by omega, h⟩
  · rintro (h | h)
    · exact Or.inl h.2
    · exact Or.inr h.2
lemma strict_of_last (t : Fin G.n) (h0 : ¬ closedN P t 0) (e : Fin 2) (he : isNew (t, true, e))
    (hL : closedN P t (G.len t - 1)) :
    2 * ((𝒪            (G.len t)).filter (closedN P t)).card + 1 ≤
      fcount P t + (2 - newOuter G t) := by
  classical
  set Pt := (𝒪            (G.len t)).filter (closedN P t) with hPt
  obtain ⟨-, f2⟩ := path_facts (G.len t) Pt (fun i hi => (𝒬.mp                (𝒞.mp                 hi).1))
  have h0' : 0 ∉ Pt := fun h => h0 (𝒞.mp                 h).2
  rw [if_neg h0'] at f2
  have hc : 1 ≤ 𝒜            {se : Bool × Fin 2 //
      isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)} :=
    𝔵.mpr                    ⟨⟨(true, e), he, by simpa using hL⟩⟩
  have hA := card_A_eq P t
  rw [← hPt] at hA
  simp only [fcount]
  rw [hA]
  omega
lemma strict_of_first (t : Fin G.n) (hL : ¬ closedN P t (G.len t - 1)) (e : Fin 2)
    (he : isNew (t, false, e)) (h0 : closedN P t 0) :
    2 * ((𝒪            (G.len t)).filter (closedN P t)).card + 1 ≤
      fcount P t + (2 - newOuter G t) := by
  classical
  set Pt := (𝒪            (G.len t)).filter (closedN P t) with hPt
  obtain ⟨f1, -⟩ := path_facts (G.len t) Pt (fun i hi => (𝒬.mp                (𝒞.mp                 hi).1))
  have hL' : G.len t - 1 ∉ Pt := fun h => hL (𝒞.mp                 h).2
  rw [if_neg hL'] at f1
  have hc : 1 ≤ 𝒜            {se : Bool × Fin 2 //
      isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)} :=
    𝔵.mpr                    ⟨⟨(false, e), he, by simpa using h0⟩⟩
  have hA := card_A_eq P t
  rw [← hPt] at hA
  simp only [fcount]
  rw [hA]
  omega
end
end OMA.Net
namespace OMA.Box
noncomputable section
open OMA.Net
variable {w : List Letter}
def prv {r : ℕ} (t : Fin r) : Fin r :=
  ⟨if t.val = 0 then r - 1 else t.val - 1, by have := t.isLt; split_ifs <;> omega⟩
lemma nxt_prv {r : ℕ} (t : Fin r) : nxt (prv t) = t := by
  apply Fin.ext
  have := t.isLt
  simp only [nxt_val, prv]
  split_ifs <;> omega
lemma prv_nxt {r : ℕ} (t : Fin r) : prv (nxt t) = t := by
  apply Fin.ext
  have := t.isLt
  simp only [nxt_val, prv]
  split_ifs <;> simp_all <;> omega
def lslot (w : List Letter) (u : Fin w.length) (l : Fin 2) : Fin w.length × Bool × Fin 2 :=
  if (w.get u).1 = 0 then (if (w.get u).2 then (u, true, l) else (u, false, l))
  else if (w.get u).2 then (if l = 0 then (u, false, 1) else (u, true, 1))
  else (if l = 0 then (u, false, 0) else (u, true, 0))
def rslot (w : List Letter) (u : Fin w.length) (l : Fin 2) : Fin w.length × Bool × Fin 2 :=
  if (w.get u).1 = 0 then (if (w.get u).2 then (u, false, l) else (u, true, l))
  else if (w.get u).2 then (if l = 0 then (u, false, 0) else (u, true, 0))
  else (if l = 0 then (u, false, 1) else (u, true, 1))
def varAt (w : List Letter) (x : Fin w.length × Bool × Fin 2) : NVar w :=
  if x.2.1 then acolVar w x.1 x.2.2 else arowVar w x.1 x.2.2
lemma varAt_lslot (u : Fin w.length) (l : Fin 2) : varAt w (lslot w u l) = (Sum.inl u, l) := by
  unfold varAt lslot arowVar acolVar
  fin_cases l <;> split_ifs <;> simp_all
lemma varAt_rslot (u : Fin w.length) (l : Fin 2) :
    varAt w (rslot w u l) = (Sum.inl (nxt u), l) := by
  unfold varAt rslot arowVar acolVar
  fin_cases l <;> split_ifs <;> simp_all
def cls (w : List Letter) (x : Fin w.length × Bool × Fin 2) : Bool × Fin 2 :=
  let t := x.1
  let s := x.2.1
  let e := x.2.2
  if (w.get t).1 = 0 then (if (w.get t).2 then (s, e) else (!s, e))
  else if (w.get t).2 then (if s then (e = 1, 1) else (e = 1, 0))
  else (if s then (e = 0, 1) else (e = 0, 0))
lemma slot_cases (x : Fin w.length × Bool × Fin 2) :
    (cls w x).1 = true ∧ x = lslot w x.1 (cls w x).2 ∨
      (cls w x).1 = false ∧ x = rslot w x.1 (cls w x).2 := by
  obtain ⟨t, s, e⟩ := x
  unfold cls lslot rslot
  cases s <;> fin_cases e <;> split_ifs <;> simp_all
lemma cls_lslot (u : Fin w.length) (l : Fin 2) : cls w (lslot w u l) = (true, l) := by
  unfold cls lslot
  fin_cases l <;> split_ifs <;> simp_all
lemma cls_rslot (u : Fin w.length) (l : Fin 2) : cls w (rslot w u l) = (false, l) := by
  unfold cls rslot
  fin_cases l <;> split_ifs <;> simp_all
lemma lslot_fst (u : Fin w.length) (l : Fin 2) : (lslot w u l).1 = u := by
  unfold lslot; split_ifs <;> rfl
lemma rslot_fst (u : Fin w.length) (l : Fin 2) : (rslot w u l).1 = u := by
  unfold rslot; split_ifs <;> rfl
def wgl (w : List Letter) (x : Fin w.length × Bool × Fin 2) : Fin w.length × Bool × Fin 2 :=
  if (cls w x).1 then rslot w (prv x.1) (cls w x).2 else lslot w (nxt x.1) (cls w x).2
lemma wgl_lslot (u : Fin w.length) (l : Fin 2) : wgl w (lslot w u l) = rslot w (prv u) l := by
  unfold wgl; rw [cls_lslot, lslot_fst]; rfl
lemma wgl_rslot (u : Fin w.length) (l : Fin 2) : wgl w (rslot w u l) = lslot w (nxt u) l := by
  unfold wgl; rw [cls_rslot, rslot_fst]; rfl
lemma wgl_wgl (x : Fin w.length × Bool × Fin 2) : wgl w (wgl w x) = x := by
  rcases slot_cases x with ⟨_, hx⟩ | ⟨_, hx⟩
  · rw [hx, wgl_lslot, wgl_rslot, nxt_prv]
  · rw [hx, wgl_rslot, wgl_lslot, prv_nxt]
lemma lslot_ne_rslot (u u' : Fin w.length) (l l' : Fin 2) : lslot w u l ≠ rslot w u' l' := by
  intro h
  have h1 := cls_lslot (w := w) u l
  rw [h, cls_rslot] at h1
  simp at h1
lemma wgl_ne (x : Fin w.length × Bool × Fin 2) : wgl w x ≠ x := by
  rcases slot_cases x with ⟨_, hx⟩ | ⟨_, hx⟩
  · rw [hx, wgl_lslot]; exact fun h => lslot_ne_rslot _ _ _ _ h.symm
  · rw [hx, wgl_rslot]; exact lslot_ne_rslot _ _ _ _
lemma varAt_wgl (x : Fin w.length × Bool × Fin 2) : varAt w (wgl w x) = varAt w x := by
  rcases slot_cases x with ⟨_, hx⟩ | ⟨_, hx⟩
  · rw [hx, wgl_lslot, varAt_rslot, varAt_lslot, nxt_prv]
  · rw [hx, wgl_rslot, varAt_lslot, varAt_rslot]
def wnet (w : List Letter) : Net where
  n := w.length
  len t := len (w.get t)
  len_pos t := len_pos _
  adj t := (w.get t).2
  gl := wgl w
  gl_gl := wgl_wgl
  gl_ne := wgl_ne
  o := Equiv.refl _
end
end OMA.Box
namespace OMA.Box
noncomputable section
open OMA.Net
variable {N : ℕ} {w : List Letter} (hbal : 𝒜            (BU w) = 𝒜            (BV w))
  (σ τ : Equiv.Perm (Fin (𝒜            (BU w))))
lemma rowP_rowP (b : Bx w) : rowP hbal σ (rowP hbal σ b) = b := by
  by_cases h : (w.get b.1).2 = false
  · obtain ⟨s, rfl⟩ : ∃ s, (eU w s).1 = b := ⟨(eU w).symm ⟨b, h⟩, by simp⟩
    rw [rowP_eU, rowP_eV]; simp
  · obtain ⟨s, rfl⟩ : ∃ s, (eV w hbal s).1 = b := ⟨(eV w hbal).symm ⟨b, h⟩, by simp⟩
    rw [rowP_eV, rowP_eU]; simp
lemma colP_colP (b : Bx w) : colP hbal τ (colP hbal τ b) = b := by
  by_cases h : (w.get b.1).2 = false
  · obtain ⟨s, rfl⟩ : ∃ s, (eU w s).1 = b := ⟨(eU w).symm ⟨b, h⟩, by simp⟩
    rw [colP_eU, colP_eV]; simp
  · obtain ⟨s, rfl⟩ : ∃ s, (eV w hbal s).1 = b := ⟨(eV w hbal).symm ⟨b, h⟩, by simp⟩
    rw [colP_eV, colP_eU]; simp
def wpair : Pairing (wnet w) where
  rowP := rowP hbal σ
  colP := colP hbal τ
  rowP_rowP := rowP_rowP hbal σ
  colP_colP := colP_colP hbal τ
  rowP_adj := adj_rowP hbal σ
  colP_adj := adj_colP hbal τ
def toNet (x : NVar w → Fin N) : V (wnet w) → Fin N
  | Sum.inl (iv, e) => x (Sum.inr iv, e)
  | Sum.inr y => x (varAt w y)
lemma toNet_rowV (x : NVar w → Fin N) (b : Bx w) (e : Fin 2) :
    toNet x (rowV (wnet w) b e) = x (rowVar b e) := by
  unfold rowV rowVar
  split_ifs with h
  · simp only [toNet, varAt, 𝔤                 , if_false]
    congr 1
    rw [show b.2.castSucc = 0 from Fin.ext (by simp [h])]
    exact (chainVar_zero w b.1 e).symm
  · simp only [toNet]
    have hb : b.2.val < len (w.get b.1) := b.2.isLt
    have := chainVar_int w b.1 ⟨b.2.val - 1, by omega⟩ e
    rw [show b.2.castSucc = ⟨b.2.val - 1 + 1, by omega⟩ from Fin.ext (by simp; omega)]
    exact (congrArg x this).symm
lemma toNet_colV (x : NVar w → Fin N) (b : Bx w) (e : Fin 2) :
    toNet x (colV (wnet w) b e) = x (colVar b e) := by
  unfold colV colVar
  split_ifs with h
  · simp only [toNet, varAt, if_true]
    congr 1
    rw [show b.2.succ = Fin.last _ from Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; exact h)]
    exact (chainVar_last w b.1 e).symm
  · simp only [toNet]
    have hb : b.2.val < len (w.get b.1) := b.2.isLt
    have h' : ¬ (b.2.val + 1 = len (w.get b.1)) := h
    have := chainVar_int w b.1 ⟨b.2.val, by omega⟩ e
    rw [show b.2.succ = ⟨b.2.val + 1, by omega⟩ from Fin.ext (by simp)]
    exact (congrArg x this).symm
def ofNet (f : V (wnet w) → Fin N) : NVar w → Fin N
  | (Sum.inl u, l) => f (Sum.inr (lslot w u l))
  | (Sum.inr iv, e) => f (Sum.inl (iv, e))
lemma toNet_ofNet {f : V (wnet w) → Fin N} (hf : ∀ y, f (Sum.inr y) = f (Sum.inr ((wnet w).gl y))) :
    toNet (ofNet f) = f := by
  funext v
  rcases v with ⟨iv, e⟩ | y
  · rfl
  · simp only [toNet]
    rcases slot_cases (w := w) y with ⟨_, hy⟩ | ⟨_, hy⟩
    · rw [hy, varAt_lslot]; rfl
    · rw [hy, varAt_rslot]
      simp only [ofNet]
      rw [hf (rslot w y.1 (cls w y).2)]
      simp only [wnet]
      rw [wgl_rslot]
lemma ofNet_toNet (x : NVar w → Fin N) : ofNet (toNet x) = x := by
  funext v
  rcases v with ⟨u | iv, e⟩
  · simp only [ofNet, toNet, varAt_lslot]
  · rfl
theorem card_solSet_eq_sol :
    (solSet w N hbal σ τ).card = (sol (wpair hbal σ τ) N).card := by
  classical
  refine 𝓹               (fun x _ => toNet x) ?_ ?_ ?_
  · intro x hx
    simp only [sol, 𝒞                , 𝒥              , true_and]
    refine ⟨fun y => ?_, fun b e => ?_, fun b e => ?_⟩
    · simp only [toNet]
      exact congrArg x (varAt_wgl y).symm
    · exact (toNet_rowV x b e).trans ((sol_row hbal σ τ hx b e).trans
        (toNet_rowV x ((wpair hbal σ τ).rowP b) e).symm)
    · exact (toNet_colV x b e).trans ((sol_col hbal σ τ hx b e).trans
        (toNet_colV x ((wpair hbal σ τ).colP b) e).symm)
  · intro x _ y _ h
    have := congrArg ofNet h
    rwa [ofNet_toNet, ofNet_toNet] at this
  · intro f hf
    simp only [sol, 𝒞                , 𝒥              , true_and] at hf
    refine ⟨ofNet f, ?_, toNet_ofNet hf.1⟩
    simp only [solSet, 𝒞                , 𝒥              , true_and]
    have hT := toNet_ofNet hf.1
    refine ⟨fun s e => ?_, fun s e => ?_⟩
    · have h1 := hf.2.1 (eU w s).1 e
      have a1 := toNet_rowV (ofNet f) (eU w s).1 e
      have a2 := toNet_rowV (ofNet f) (eV w hbal (σ s)).1 e
      rw [hT] at a1 a2
      have h2 : (wpair hbal σ τ).rowP (eU w s).1 = (eV w hbal (σ s)).1 := rowP_eU hbal σ s
      rw [h2] at h1
      exact a1.symm.trans (h1.trans a2)
    · have h1 := hf.2.2 (eU w s).1 e
      have a1 := toNet_colV (ofNet f) (eU w s).1 e
      have a2 := toNet_colV (ofNet f) (eV w hbal (τ s)).1 e
      rw [hT] at a1 a2
      have h2 : (wpair hbal σ τ).colP (eU w s).1 = (eV w hbal (τ s)).1 := colP_eU hbal τ s
      rw [h2] at h1
      exact a1.symm.trans (h1.trans a2)
end
end OMA.Box
namespace OMA.Box
noncomputable section
open OMA.Net
def rotFun {r : ℕ} (m : Fin r) (t : Fin r) : Fin r :=
  ⟨if m.val ≤ t.val then t.val - m.val else t.val + r - m.val, by
    have := t.isLt; have := m.isLt; split_ifs <;> omega⟩
lemma rotFun_inj {r : ℕ} (m : Fin r) : 𝒾                  (rotFun m) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [rotFun] at h'
  have := a.isLt; have := b.isLt
  apply Fin.ext
  split_ifs at h' <;> omega
def rotO {r : ℕ} (m : Fin r) : Equiv.Perm (Fin r) :=
  Equiv.ofBijective (rotFun m) (𝓨.mp                              (rotFun_inj m))
lemma rotO_val {r : ℕ} (m t : Fin r) :
    (rotO m t).val = if m.val ≤ t.val then t.val - m.val else t.val + r - m.val := rfl
variable {N : ℕ} {w : List Letter} (hbal : 𝒜            (BU w) = 𝒜            (BV w))
  (σ τ : Equiv.Perm (Fin (𝒜            (BU w))))
def wnetR (w : List Letter) (m : Fin w.length) : Net := { wnet w with o := rotO m }
def wpairR (m : Fin w.length) : Pairing (wnetR w m) where
  rowP := rowP hbal σ
  colP := colP hbal τ
  rowP_rowP := rowP_rowP hbal σ
  colP_colP := colP_colP hbal τ
  rowP_adj := adj_rowP hbal σ
  colP_adj := adj_colP hbal τ
lemma sol_wpairR (m : Fin w.length) :
    sol (wpairR hbal σ τ m) N = sol (wpair hbal σ τ) N := rfl
lemma blk_rowP (b : Bx w) : blk hbal σ τ (rowP hbal σ b) = blk hbal σ τ b := by
  by_cases h : (w.get b.1).2 = false
  · obtain ⟨s, rfl⟩ : ∃ s, (eU w s).1 = b := ⟨(eU w).symm ⟨b, h⟩, by simp⟩
    rw [rowP_eU]
    unfold blk
    rw [dif_neg (eV w hbal (σ s)).2, dif_pos (eU w s).2]
    simp
  · obtain ⟨s, rfl⟩ : ∃ s, (eV w hbal s).1 = b := ⟨(eV w hbal).symm ⟨b, h⟩, by simp⟩
    rw [rowP_eV]
    unfold blk
    rw [dif_pos (eU w (σ.symm s)).2, dif_neg (eV w hbal s).2]
    simp
lemma blk_colP (b : Bx w) : blk hbal σ τ (colP hbal τ b) = blk hbal σ τ b := by
  by_cases h : (w.get b.1).2 = false
  · obtain ⟨s, rfl⟩ : ∃ s, (eU w s).1 = b := ⟨(eU w).symm ⟨b, h⟩, by simp⟩
    rw [colP_eU]
    unfold blk
    rw [dif_neg (eV w hbal (τ s)).2, dif_pos (eU w s).2]
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
    apply Quotient.sound
    exact ⟨-1, by simp [zpow_neg, Equiv.Perm.mul_def, Equiv.Perm.inv_def]⟩
  · obtain ⟨s, rfl⟩ : ∃ s, (eV w hbal s).1 = b := ⟨(eV w hbal).symm ⟨b, h⟩, by simp⟩
    rw [colP_eV]
    unfold blk
    rw [dif_pos (eU w (τ.symm s)).2, dif_neg (eV w hbal s).2]
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
    apply Quotient.sound
    exact ⟨1, by simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]⟩
lemma card_cycles_le_blk :
    𝒜            (Quotient (Equiv.Perm.SameCycle.setoid (σ⁻¹ * τ))) ≤
      𝒜            (Blk (wpair hbal σ τ)) := by
  classical
  have hcompat : ∀ a b : Bx w, Relation.EqvGen (rel (wpair hbal σ τ)) a b →
      blk hbal σ τ a = blk hbal σ τ b := by
    intro a b h
    induction h with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact (blk_rowP hbal σ τ x).symm
      · exact (blk_colP hbal σ τ x).symm
    | refl => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  let g : Blk (wpair hbal σ τ) → Quotient (Equiv.Perm.SameCycle.setoid (σ⁻¹ * τ)) :=
    Quotient.lift (blk hbal σ τ) hcompat
  refine 𝔊                             g fun q => ?_
  obtain ⟨s, rfl⟩ := Quotient.exists_rep q
  refine ⟨Quotient.mk _ (eU w s).1, ?_⟩
  show blk hbal σ τ (eU w s).1 = _
  unfold blk
  rw [dif_pos (eU w s).2]
  simp
lemma rotO_nxt {r : ℕ} (m t : Fin r) (h : nxt t ≠ m) : (rotO m t).val < (rotO m (nxt t)).val := by
  have hm := m.isLt; have ht := t.isLt
  have hn : (nxt t).val ≠ m.val := fun e => h (Fin.ext e)
  rw [rotO_val, rotO_val]
  rw [nxt_val] at hn ⊢
  split_ifs at hn ⊢ <;> omega
lemma rslot_new (m t : Fin w.length) (hr : 2 ≤ w.length) (h : nxt t ≠ m) (l : Fin 2) :
    isNew (G := wnetR w m) (rslot w t l) := by
  unfold isNew
  have hgl : (wnetR w m).gl (rslot w t l) = lslot w (nxt t) l := wgl_rslot t l
  rw [hgl]
  have hlt : (wnetR w m).o t < (wnetR w m).o (nxt t) := rotO_nxt m t h
  have h1 := (rk_lo_outer (G := wnetR w m) (rslot w t l) t (rslot_fst t l)).2
  have h2 := (rk_lo_outer (G := wnetR w m) (lslot w (nxt t) l) (nxt t) (lslot_fst (nxt t) l)).1
  have h3 := start_add_le (G := wnetR w m) hlt
  omega
lemma rslot_inj (t : Fin w.length) : rslot w t 0 ≠ rslot w t 1 := by
  unfold rslot; split_ifs <;> simp_all
lemma newOuter_ge (m t : Fin w.length) (hr : 2 ≤ w.length) (h : nxt t ≠ m) :
    2 ≤ newOuter (wnetR w m) t := by
  classical
  unfold newOuter
  have hsub : ({(rslot w t 0).2, (rslot w t 1).2} : Finset (Bool × Fin 2)) ⊆
      𝒢.filter           fun se : Bool × Fin 2 => isNew (G := wnetR w m) (t, se.1, se.2) := by
    intro se hse
    simp only [𝒶                , 𝒵                   ] at hse
    simp only [𝒞                , 𝒥              , true_and]
    rcases hse with rfl | rfl
    · have := rslot_new m t hr h 0
      have e0 : ((t, (rslot w t 0).2.1, (rslot w t 0).2.2) : OS (wnetR w m)) = rslot w t 0 :=
        Prod.ext (rslot_fst t 0).symm rfl
      rw [e0]; exact this
    · have := rslot_new m t hr h 1
      have e0 : ((t, (rslot w t 1).2.1, (rslot w t 1).2.2) : OS (wnetR w m)) = rslot w t 1 :=
        Prod.ext (rslot_fst t 1).symm rfl
      rw [e0]; exact this
  have hne : (rslot w t 0).2 ≠ (rslot w t 1).2 := by
    intro he
    apply rslot_inj (w := w) t
    exact Prod.ext ((rslot_fst t 0).trans (rslot_fst t 1).symm) he
  have := 𝒷                   hsub
  rw [𝓱                hne] at this
  exact this
lemma loss_le (m : Fin w.length) (hr : 2 ≤ w.length) : loss (wnetR w m) ≤ 2 := by
  classical
  unfold loss
  rw [𝓀                    (prv m : Fin (wnetR w m).n)]
  · omega
  · intro t _ ht
    have h : nxt t ≠ m := fun e => ht (by rw [← e]; exact (prv_nxt _).symm)
    have := newOuter_ge m t hr h
    show 2 - newOuter (wnetR w m) t = 0
    omega
  · simp
include hbal in
lemma card_Bx_eq : 𝒜            (Bx w) = 2 * 𝒜            (BU w) := by
  have := ĉ                          (fun b : Bx w => (w.get b.1).2 = false)
  have h2 : 𝒜            {b : Bx w // ¬ (w.get b.1).2 = false} = 𝒜            (BV w) := rfl
  have h3 : 𝒜            {b : Bx w // (w.get b.1).2 = false} ≤ 𝒜            (Bx w) :=
    Ĉ                       _
  have h4 : 𝒜            {b : Bx w // (w.get b.1).2 = false} = 𝒜            (BU w) := rfl
  rw [h2] at this
  omega
theorem word_bound (m : Fin w.length) (hr : 2 ≤ w.length) (hN : 1 ≤ N) :
    (sol (wpairR hbal σ τ m) N).card ≤ N ^ (2 + 4 * 𝒜            (BU w) -
      2 * 𝒜            (Quotient (Equiv.Perm.SameCycle.setoid (σ⁻¹ * τ)))) := by
  refine (net_bound (wpairR hbal σ τ m) hN).trans (𝒽                    hN ?_)
  have h1 := loss_le m hr
  have h2 : 𝒜            (Net.Bx (wnetR w m)) = 2 * 𝒜            (BU w) := card_Bx_eq hbal
  have h3 := card_cycles_le_blk hbal σ τ
  have h4 : 𝒜            (Blk (wpairR hbal σ τ m)) = 𝒜            (Blk (wpair hbal σ τ)) := rfl
  omega
end
end OMA.Box
end
section
namespace OMA.Net
noncomputable section
variable {G : Net} (P : Pairing G)
lemma path_const (L : ℕ) (Pt : Finset ℕ) (h : ∀ j, j + 1 < L → (j ∈ Pt ↔ j + 1 ∈ Pt)) :
    ∀ i, i < L → (i ∈ Pt ↔ 0 ∈ Pt) := by
  intro i
  induction i with
  | zero => intro _; exact Iff.rfl
  | succ i ih => intro hi; rw [← h i hi]; exact ih (by omega)
lemma path_strict (L : ℕ) (Pt : Finset ℕ) (hP : ∀ i ∈ Pt, i < L) (i : ℕ) (hi : i ∈ Pt)
    (i' : ℕ) (hi' : i' < L) (hni : i' ∉ Pt) :
    2 * Pt.card + 1 ≤ 2 * ((𝒪            (L - 1)).filter (fun j => j ∈ Pt ∨ j + 1 ∈ Pt)).card +
      ((if 0 ∈ Pt then 1 else 0) + (if L - 1 ∈ Pt then 1 else 0)) := by
  classical
  set A := (𝒪            (L - 1)).filter (fun j => j ∈ Pt ∨ j + 1 ∈ Pt) with hA
  set P1 := Pt.filter (· < L - 1) with hP1
  set P2 := (Pt.filter (1 ≤ ·)).image (· - 1) with hP2
  have s1 : P1 ⊆ A := by
    intro j hj
    simp only [hP1, 𝒞                ] at hj
    simp only [hA, 𝒞                , 𝒬               ]
    exact ⟨hj.2, Or.inl hj.1⟩
  have s2 : P2 ⊆ A := by
    intro j hj
    simp only [hP2, 𝒻               , 𝒞                ] at hj
    obtain ⟨m, ⟨hm, hm1⟩, rfl⟩ := hj
    have := hP m hm
    simp only [hA, 𝒞                , 𝒬               ]
    refine ⟨by omega, Or.inr ?_⟩
    rw [𝔥                  hm1]; exact hm
  have c2 : P2.card = (Pt.filter (1 ≤ ·)).card := by
    rw [hP2]
    refine 𝕝                          ?_
    intro a ha b hb hab
    simp only [𝔨                , 𝓶               ] at ha hb
    simp only at hab
    omega
  have h3 : Pt.card ≤ P1.card + (if L - 1 ∈ Pt then 1 else 0) := by
    have := 𝒯                                      (s := Pt) (fun i => i < L - 1)
    rw [← hP1] at this
    have h4 : (Pt.filter (fun i => ¬ i < L - 1)).card ≤ (if L - 1 ∈ Pt then 1 else 0) := by
      split_ifs with hL
      · refine 𝓼.mpr                  fun a ha b hb => ?_
        simp only [𝒞                ] at ha hb
        have := hP a ha.1; have := hP b hb.1; omega
      · refine le_of_eq (𝓧.mpr                   (𝓙.mpr                          fun i hi => ?_))
        have := hP i hi
        intro h
        have : i = L - 1 := by omega
        exact hL (this ▸ hi)
    omega
  have h5 : Pt.card ≤ (Pt.filter (1 ≤ ·)).card + (if 0 ∈ Pt then 1 else 0) := by
    have := 𝒯                                      (s := Pt) (fun i => 1 ≤ i)
    have h4 : (Pt.filter (fun i => ¬ 1 ≤ i)).card ≤ (if 0 ∈ Pt then 1 else 0) := by
      split_ifs with h0
      · refine 𝓼.mpr                  fun a ha b hb => ?_
        simp only [𝒞                ] at ha hb; omega
      · refine le_of_eq (𝓧.mpr                   (𝓙.mpr                          fun i hi => ?_))
        intro h
        have : i = 0 := by omega
        exact h0 (this ▸ hi)
    omega
  have hne : P1 ≠ P2 := by
    intro heq
    apply hni
    have hc := path_const L Pt (fun j hj => by
      have hj' : j ∈ P1 ↔ j ∈ P2 := by rw [heq]
      simp only [hP1, hP2, 𝒞                , 𝒻               ] at hj'
      constructor
      · intro hjP
        obtain ⟨m, ⟨hm, hm1⟩, hmj⟩ := hj'.mp ⟨hjP, by omega⟩
        have : m = j + 1 := by omega
        rw [← this]; exact hm
      · intro hjP
        exact (hj'.mpr ⟨j + 1, ⟨hjP, by omega⟩, by omega⟩).1)
    have := hP i hi
    exact (hc i' hi').mpr ((hc i this).mp hi)
  have hlt : P1.card + P2.card < 2 * A.card := by
    by_cases h1 : P1 = A
    · have hs : P2 ⊂ A := 𝕘.mpr                            ⟨s2, fun h => hne (h1.trans h.symm)⟩
      have := 𝕱                   hs
      have := 𝒷                   s1
      omega
    · have hs : P1 ⊂ A := 𝕘.mpr                            ⟨s1, h1⟩
      have := 𝕱                   hs
      have := 𝒷                   s2
      omega
  omega
lemma strict_of_partial (t : Fin G.n) (e0 e1 : Fin 2) (he0 : isNew (t, false, e0))
    (he1 : isNew (t, true, e1)) (i : ℕ) (hi : closedN P t i) (i' : ℕ) (hi' : i' < G.len t)
    (hni : ¬ closedN P t i') :
    2 * ((𝒪            (G.len t)).filter (closedN P t)).card + 1 ≤
      fcount P t + (2 - newOuter G t) := by
  classical
  have hmem : ∀ j, j ∈ (𝒪            (G.len t)).filter (closedN P t) ↔ closedN P t j := fun j => by
    simp only [𝒞                , 𝒬               ]
    exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨h', -⟩ := h; exact h', h⟩⟩
  have key := path_strict (G.len t) ((𝒪            (G.len t)).filter (closedN P t))
    (fun j hj => 𝒬.mp                (𝒞.mp                 hj).1) i ((hmem i).mpr hi) i' hi'
    (fun h => hni ((hmem i').mp h))
  have hA := card_A_eq P t
  have hc : (if 0 ∈ (𝒪            (G.len t)).filter (closedN P t) then 1 else 0) +
      (if G.len t - 1 ∈ (𝒪            (G.len t)).filter (closedN P t) then 1 else 0) ≤
      𝒜            {se : Bool × Fin 2 //
        isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)} := by
    rw [𝒸                   ]
    have m0 : 0 ∈ (𝒪            (G.len t)).filter (closedN P t) →
        (false, e0) ∈ (𝒢.filter           fun se : Bool × Fin 2 =>
          isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)) := fun h => by
      simp only [𝒞                , 𝒥              , true_and]
      exact ⟨he0, by simpa using (hmem 0).mp h⟩
    have m1 : G.len t - 1 ∈ (𝒪            (G.len t)).filter (closedN P t) →
        (true, e1) ∈ (𝒢.filter           fun se : Bool × Fin 2 =>
          isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)) := fun h => by
      simp only [𝒞                , 𝒥              , true_and]
      exact ⟨he1, by simpa using (hmem _).mp h⟩
    split_ifs with h0 h1 h1
    · have hsub : ({(false, e0), (true, e1)} : Finset (Bool × Fin 2)) ⊆ (𝒢.filter          
          fun se : Bool × Fin 2 =>
            isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)) := by
        intro x hx
        simp only [𝒶                , 𝒵                   ] at hx
        rcases hx with rfl | rfl
        · exact m0 h0
        · exact m1 h1
      have := 𝒷                   hsub
      rw [𝓱                (by simp)] at this
      exact this
    · exact 𝔒.mpr               ⟨_, m0 h0⟩
    · exact 𝔒.mpr               ⟨_, m1 h1⟩
    · exact 𝖖           _
  simp only [fcount]
  rw [hA]
  omega
lemma strict_of_four (t : Fin G.n) (hnew : ∀ s e, isNew (t, s, e)) (i : ℕ) (hi : closedN P t i) :
    2 * ((𝒪            (G.len t)).filter (closedN P t)).card + 1 ≤
      fcount P t + (2 - newOuter G t) := by
  classical
  have hmem : ∀ j, j ∈ (𝒪            (G.len t)).filter (closedN P t) ↔ closedN P t j := fun j => by
    simp only [𝒞                , 𝒬               ]
    exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨h', -⟩ := h; exact h', h⟩⟩
  have hA := card_A_eq P t
  obtain ⟨f1, f2⟩ := path_facts (G.len t) ((𝒪            (G.len t)).filter (closedN P t))
    (fun j hj => 𝒬.mp                (𝒞.mp                 hj).1)
  have hset : ∀ s : Bool, closedN P t (if s then G.len t - 1 else 0) →
      2 ≤ 𝒜            {se : Bool × Fin 2 //
        isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)} := by
    intro s hs
    rw [𝒸                   ]
    have hsub : ({(s, 0), (s, 1)} : Finset (Bool × Fin 2)) ⊆ (𝒢.filter           fun se :
        Bool × Fin 2 => isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)) := by
      intro x hx
      simp only [𝒶                , 𝒵                   ] at hx
      simp only [𝒞                , 𝒥              , true_and]
      rcases hx with rfl | rfl
      · exact ⟨hnew _ _, hs⟩
      · exact ⟨hnew _ _, hs⟩
    have := 𝒷                   hsub
    rw [𝓱                (by simp)] at this
    exact this
  have hset2 : closedN P t 0 → closedN P t (G.len t - 1) →
      4 ≤ 𝒜            {se : Bool × Fin 2 //
        isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)} := by
    intro h0 h1
    rw [𝒸                   ]
    have : (𝒢.filter           fun se : Bool × Fin 2 =>
        isNew (t, se.1, se.2) ∧ closedN P t (if se.1 then G.len t - 1 else 0)) = 𝒢           := by
      ext ⟨s, e⟩
      simp only [𝒞                , 𝒥              , true_and, iff_true]
      refine ⟨hnew _ _, ?_⟩
      cases s
      · simpa using h0
      · simpa using h1
    rw [this, 𝓁               ]
    simp
  simp only [fcount]
  rw [hA]
  by_cases h0 : closedN P t 0
  · by_cases h1 : closedN P t (G.len t - 1)
    · have := hset2 h0 h1
      rw [if_pos ((hmem _).mpr h1)] at f1
      omega
    · have := hset false (by simpa using h0)
      rw [if_neg (fun h => h1 ((hmem _).mp h))] at f1
      omega
  · by_cases h1 : closedN P t (G.len t - 1)
    · have := hset true (by simpa using h1)
      rw [if_neg (fun h => h0 ((hmem 0).mp h))] at f2
      omega
    · have hil : i < G.len t := by obtain ⟨h', -⟩ := hi; exact h'
      have key := path_strict (G.len t) ((𝒪            (G.len t)).filter (closedN P t))
        (fun j hj => 𝒬.mp                (𝒞.mp                 hj).1) i ((hmem i).mpr hi) 0
        (by omega) (fun h => h0 ((hmem 0).mp h))
      rw [if_neg (fun h => h0 ((hmem 0).mp h)), if_neg (fun h => h1 ((hmem _).mp h))] at key
      omega
lemma blk_lt_closed (b1 b2 : Bx G) (hne : b1 ≠ b2) (h1 : closed P b1) (h2 : closed P b2)
    (hq : (Quotient.mk _ b1 : Blk P) = Quotient.mk _ b2) :
    𝒜            (Blk P) + 1 ≤ (𝒢.filter           fun b : Bx G => closed P b).card := by
  classical
  have : 𝒜            (Blk P) < 𝒜            {b : Bx G // closed P b} :=
    Č                                          
    (fun b : {b : Bx G // closed P b} => (Quotient.mk _ b.1 : Blk P)) (fun q => by
      obtain ⟨b, hb, h⟩ := exists_closed P q
      exact ⟨⟨b, hb⟩, h⟩)
    (fun hinj => hne (congrArg Subtype.val (hinj (a₁ := ⟨b1, h1⟩) (a₂ := ⟨b2, h2⟩) hq)))
  rw [𝒸                   ] at this
  omega
theorem net_bound_two_closed {N : ℕ} (hN : 1 ≤ N) (b1 b2 : Bx G) (hne : b1 ≠ b2)
    (h1 : closed P b1) (h2 : closed P b2)
    (hq : (Quotient.mk _ b1 : Blk P) = Quotient.mk _ b2) :
    (sol P N).card ≤ N ^ (loss G + 2 * 𝒜            (Bx G) - 2 * 𝒜            (Blk P) - 1) := by
  refine (card_sol_le_free P).trans (𝒽                    hN ?_)
  have hf := card_free_le P
  have hb := blk_lt_closed P b1 b2 hne h1 h2 hq
  omega
theorem card_le_gain {N : ℕ} (S : Finset (V G → Fin N)) (hS : S ⊆ sol P N) (D : Finset (V G))
    (hD : ∀ v ∈ D, free P v ∧ ∃ u, rk u < rk v ∧ ∀ f ∈ S, f v = f u) :
    S.card ≤ N ^ ((𝒢.filter           fun v => free P v).card - D.card) := by
  classical
  set F := 𝒢.filter           fun v => free P v with hF
  have hDF : D ⊆ F := fun v hv => by simp [hF, (hD v hv).1]
  have h := OMA.Count.card_le_pow_of_det rk S (F \ D) (fun y hy => by
    by_cases hyD : y ∈ D
    · obtain ⟨-, u, hu, h⟩ := hD y hyD
      exact ⟨u, Or.inr hu, h⟩
    · have hy' : ¬ free P y := fun hc => hy (ņ.mpr                ⟨by simp [hF, hc], hyD⟩)
      obtain ⟨z, hz, h⟩ := det_lt P y (by
        unfold free at hy'
        by_contra hc
        push Not at hc
        exact hy' ⟨hc.1, hc.2⟩)
      exact ⟨z, Or.inr hz, fun f hf => h f (hS hf)⟩)
  have hc := ŋ                                  hDF
  rw [𝒿               , show (F \ D).card = F.card - D.card by omega] at h
  exact h
theorem net_bound_gain {N : ℕ} (hN : 1 ≤ N) (S : Finset (V G → Fin N)) (hS : S ⊆ sol P N)
    (D : Finset (V G)) (hD : ∀ v ∈ D, free P v ∧ ∃ u, rk u < rk v ∧ ∀ f ∈ S, f v = f u) :
    S.card ≤ N ^ (loss G + 2 * 𝒜            (Bx G) - 2 * 𝒜            (Blk P) - D.card) := by
  refine (card_le_gain P S hS D hD).trans (𝒽                    hN ?_)
  have h1 := card_free_le P
  have h2 := card_blk_le_closed P
  omega
theorem net_bound_gain_strict {N : ℕ} (hN : 1 ≤ N) (S : Finset (V G → Fin N)) (hS : S ⊆ sol P N)
    (D : Finset (V G)) (hD : ∀ v ∈ D, free P v ∧ ∃ u, rk u < rk v ∧ ∀ f ∈ S, f v = f u)
    (t0 : Fin G.n)
    (hs : 2 * ((𝒪            (G.len t0)).filter (closedN P t0)).card + 1 ≤
      fcount P t0 + (2 - newOuter G t0)) :
    S.card ≤ N ^ (loss G + 2 * 𝒜            (Bx G) - 2 * 𝒜            (Blk P) - D.card - 1) := by
  refine (card_le_gain P S hS D hD).trans (𝒽                    hN ?_)
  have h1 := card_free_le_strict P t0 hs
  have h2 := card_blk_le_closed P
  omega
lemma free_rowV (b : Bx G) (e : Fin 2) (h0 : ¬ closedN P b.1 b.2.val)
    (h1 : b.2.val ≠ 0 → ¬ closedN P b.1 (b.2.val - 1))
    (hnew : b.2.val = 0 → isNew (b.1, false, e)) : free P (rowV G b e) := by
  unfold rowV
  split_ifs with h
  · refine ⟨fun hf => ?_, fun x hx => ?_⟩
    · obtain ⟨hc, -⟩ := hf
      exact h0 (by rw [h]; exact hc)
    · cases hx; exact hnew h
  · refine ⟨fun hf => ?_, fun x hx => by cases hx⟩
    rcases hf with hf | hf
    · exact h1 h hf
    · exact h0 (by rw [show b.2.val = b.2.val - 1 + 1 by omega]; exact hf)
lemma free_colV (b : Bx G) (e : Fin 2) (h0 : ¬ closedN P b.1 b.2.val)
    (h1 : b.2.val + 1 ≠ G.len b.1 → ¬ closedN P b.1 (b.2.val + 1))
    (hnew : b.2.val + 1 = G.len b.1 → isNew (b.1, true, e)) : free P (colV G b e) := by
  unfold colV
  split_ifs with h
  · refine ⟨fun hf => ?_, fun x hx => ?_⟩
    · obtain ⟨hc, -⟩ := hf
      exact h0 (by rw [show b.2.val = G.len b.1 - 1 by omega]; exact hc)
    · cases hx; exact hnew h
  · refine ⟨fun hf => ?_, fun x hx => by cases hx⟩
    rcases hf with hf | hf
    · exact h0 hf
    · exact h1 h hf
lemma closedN_iff (t : Fin G.n) (i : Fin (G.len t)) : closedN P t i.val ↔ closed P ⟨t, i⟩ :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩
lemma free_outer (x : OS G) (hnc : ∀ j, ¬ closedN P x.1 j) (hn : isNew x) : free P (Sum.inr x) := by
  refine ⟨fun hf => ?_, fun y hy => by cases hy; exact hn⟩
  obtain ⟨t, s, e⟩ := x
  cases s
  · obtain ⟨hc, -⟩ := hf; exact hnc _ hc
  · obtain ⟨hc, -⟩ := hf; exact hnc _ hc
omit P in
lemma rk_rowV_lo (b : Bx G) (e : Fin 2) : 4 * start G b.1 ≤ rk (rowV G b e) := by
  rcases rowV_cases b e with h | ⟨j, h⟩ <;> rw [h]
  · exact (rk_lo_outer _ b.1 rfl).1
  · exact (rk_lo b.1 _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, e, rfl⟩))))).1
omit P in
lemma rk_colV_lo (b : Bx G) (e : Fin 2) : 4 * start G b.1 ≤ rk (colV G b e) := by
  rcases colV_cases b e with h | ⟨j, h⟩ <;> rw [h]
  · exact (rk_lo_outer _ b.1 rfl).1
  · exact (rk_lo b.1 _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, e, rfl⟩))))).1
omit P in
lemma isNew_of_lt (x : OS G) (h : G.o x.1 < G.o (G.gl x).1) : isNew x := by
  unfold isNew
  have h1 := (rk_lo_outer x x.1 rfl).2
  have h2 := (rk_lo_outer (G.gl x) (G.gl x).1 rfl).1
  have h3 := start_add_le h
  omega
omit P in
lemma colV_eq_rowV (b b' : Bx G) (e : Fin 2) (h1 : b.1 = b'.1) (h2 : b.2.val + 1 = b'.2.val) :
    colV G b e = rowV G b' e := by
  obtain ⟨t, i⟩ := b
  obtain ⟨t', i'⟩ := b'
  simp only at h1 h2
  subst h1
  have := i'.isLt
  unfold colV rowV
  rw [dif_neg (by show ¬ (i.val + 1 = G.len t); omega), dif_neg (by show ¬ (i'.val = 0); omega)]
  exact congrArg (fun x => (Sum.inl (⟨t, x⟩, e) : V G)) (Fin.ext (by simp only; omega))
omit P in
lemma colV_rowV_pos (b b' : Bx G) (e : Fin 2) (hb : b.1 = b'.1) (h : colV G b e = rowV G b' e) :
    b.2.val + 1 = b'.2.val := by
  have hr := congrArg rk h
  obtain ⟨t, i⟩ := b
  obtain ⟨t', i'⟩ := b'
  simp only at hb
  subst hb
  have := i.isLt
  have := i'.isLt
  have := e.isLt
  show i.val + 1 = i'.val
  unfold colV rowV at hr
  dsimp only at hr
  split_ifs at hr <;> simp only [rk] at hr <;> omega
end
end OMA.Net
end
section
namespace OMA.Box
noncomputable section
open OMA.Net
abbrev emax (w : List Letter) (σ τ : Equiv.Perm (Fin (𝒜            (BU w)))) : ℕ :=
  2 + 4 * 𝒜            (BU w) - 2 * 𝒜            (Quotient (Equiv.Perm.SameCycle.setoid (σ⁻¹ * τ)))
abbrev small (N : ℕ) (w : List Letter) (hbal : 𝒜            (BU w) = 𝒜            (BV w))
    (σ τ : Equiv.Perm (Fin (𝒜            (BU w)))) : Prop :=
  (sol (wpair hbal σ τ) N).card ≤ N ^ (emax w σ τ - 1)
lemma chain_id (k : ℕ) (pos : ℕ → ℕ) (hsurj : ∀ j < k, ∃ i < k, pos i = j)
    (hstep : ∀ a < k, ∀ c < k, pos a + 1 = pos c → a + 1 = c) : ∀ i < k, pos i = i := by
  rcases 𝔦                  k with hk | hk
  · intro i hi; omega
  obtain ⟨i0, hi0, h0⟩ := hsurj 0 hk
  have claim : ∀ j < k, i0 + j < k ∧ pos (i0 + j) = j := by
    intro j
    induction j with
    | zero => intro _; exact ⟨by omega, by simpa using h0⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨c, hc, hc'⟩ := hsurj (j + 1) hj
      have := hstep (i0 + j) h1 c hc (by rw [h2, hc'])
      refine ⟨by omega, ?_⟩
      rw [show i0 + (j + 1) = c by omega]; exact hc'
  have := (claim (k - 1) (by omega)).1
  have hi00 : i0 = 0 := by omega
  intro i hi
  have := (claim i hi).2
  rwa [hi00, zero_add] at this
lemma rslot_real {w : List Letter} {u : Fin w.length} (hk : (w.get u).1 ≠ 0) :
    ∃ e, rslot w u 0 = (u, false, e) ∧ rslot w u 1 = (u, true, e) := by
  rcases hb : (w.get u).2 with _ | _
  · refine ⟨1, ?_, ?_⟩ <;> (unfold rslot; rw [if_neg hk, hb]; rfl)
  · refine ⟨0, ?_, ?_⟩ <;> (unfold rslot; rw [if_neg hk, hb]; rfl)
lemma pos_lt {w : List Letter} (b : Bx w) (t : Fin w.length) (h : b.1 = t) :
    b.2.val < len (w.get t) := by
  obtain ⟨t', i⟩ := b
  simp only at h
  subst h
  exact i.isLt
lemma bx_ext {w : List Letter} {x y : Bx w} (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) : x = y := by
  obtain ⟨t, i⟩ := x
  obtain ⟨t', i'⟩ := y
  simp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk t) (Fin.ext h2)
lemma nxt_ne_self {r : ℕ} (hr : 2 ≤ r) (t : Fin r) : nxt t ≠ t := by
  intro h
  have h1 := congrArg Fin.val h
  rw [nxt_val] at h1
  have h2 := t.isLt
  split_ifs at h1 <;> omega
lemma nxt_inj {r : ℕ} {a b : Fin r} (h : nxt a = nxt b) : a = b := by
  have := congrArg prv h
  rwa [prv_nxt, prv_nxt] at this
lemma rotO_self {r : ℕ} (m : Fin r) : (rotO m m).val = 0 := by
  rw [rotO_val]; simp
lemma rotO_pos {r : ℕ} (m t : Fin r) (h : t ≠ m) : 0 < (rotO m t).val := by
  have h' : t.val ≠ m.val := fun e => h (Fin.ext e)
  have := t.isLt
  rw [rotO_val]; split_ifs <;> omega
lemma rotO_nxt_last {r : ℕ} (t u : Fin r) (h : u ≠ t) :
    (rotO (nxt t) u).val < (rotO (nxt t) t).val := by
  have h' : u.val ≠ t.val := fun e => h (Fin.ext e)
  have := u.isLt
  have := t.isLt
  rw [rotO_val, rotO_val, nxt_val]
  split_ifs <;> omega
variable {N : ℕ} {w : List Letter} (hbal : 𝒜            (BU w) = 𝒜            (BV w))
  (σ τ : Equiv.Perm (Fin (𝒜            (BU w))))
lemma exp_le (m : Fin w.length) (hr : 2 ≤ w.length) :
    loss (wnetR w m) + 2 * 𝒜            (Net.Bx (wnetR w m)) -
      2 * 𝒜            (Blk (wpairR hbal σ τ m)) - 1 ≤ emax w σ τ - 1 := by
  have h1 := loss_le m hr
  have h2 : 𝒜            (Net.Bx (wnetR w m)) = 2 * 𝒜            (BU w) := card_Bx_eq hbal
  have h3 := card_cycles_le_blk hbal σ τ
  have h4 : 𝒜            (Blk (wpairR hbal σ τ m)) = 𝒜            (Blk (wpair hbal σ τ)) := rfl
  rw [h2, h4]
  show _ ≤ 2 + 4 * 𝒜            (BU w) -
    2 * 𝒜            (Quotient (Equiv.Perm.SameCycle.setoid (σ⁻¹ * τ))) - 1
  omega
lemma small_of (m : Fin w.length) (hr : 2 ≤ w.length) (hN : 1 ≤ N)
    (h : (sol (wpairR hbal σ τ m) N).card ≤ N ^ (loss (wnetR w m) +
      2 * 𝒜            (Net.Bx (wnetR w m)) - 2 * 𝒜            (Blk (wpairR hbal σ τ m)) - 1)) :
    small N w hbal σ τ :=
  h.trans (𝒽                    hN (exp_le hbal σ τ m hr))
lemma closed_R (m t : Fin w.length) (i : Fin (len (w.get t))) :
    Net.closed (wpairR hbal σ τ m) ⟨t, i⟩ ↔
      (rotO m (rowP hbal σ ⟨t, i⟩).1).val < (rotO m t).val ∧
        (rotO m (colP hbal τ ⟨t, i⟩).1).val < (rotO m t).val := Iff.rfl
lemma partial_strict (m t : Fin w.length) (hr : 2 ≤ w.length) (hN : 1 ≤ N) (hm : nxt t ≠ m)
    (b1 b2 : Bx w) (hb1 : b1.1 = t) (hb2 : b2.1 = t)
    (c1 : Net.closed (wpairR hbal σ τ m) b1) (c2 : ¬ Net.closed (wpairR hbal σ τ m) b2) :
    small N w hbal σ τ := by
  by_cases hk : (w.get t).1 = 0
  · exfalso
    have hl : len (w.get t) = 1 := by unfold len; rw [hk]; rfl
    have h1 := pos_lt b1 t hb1
    have h2 := pos_lt b2 t hb2
    have : b1 = b2 := bx_ext (hb1.trans hb2.symm) (by omega)
    subst this
    exact c2 c1
  · obtain ⟨e, he0, he1⟩ := rslot_real hk
    have n0 := rslot_new m t hr hm 0
    have n1 := rslot_new m t hr hm 1
    rw [he0] at n0
    rw [he1] at n1
    have cN1 : Net.closedN (wpairR hbal σ τ m) t b1.2.val := by
      obtain ⟨t', i⟩ := b1
      simp only at hb1
      subst hb1
      exact ⟨i.isLt, c1⟩
    have cN2 : ¬ Net.closedN (wpairR hbal σ τ m) t b2.2.val := by
      obtain ⟨t', i⟩ := b2
      simp only at hb2
      subst hb2
      exact fun ⟨_, h⟩ => c2 h
    refine small_of hbal σ τ m hr hN (net_bound_strict (wpairR hbal σ τ m) hN t ?_)
    exact strict_of_partial (wpairR hbal σ τ m) t e e n0 n1 b1.2.val cN1 b2.2.val
      (pos_lt b2 t hb2) cN2
section First
variable (h0 : 0 < w.length)
theorem step1 (hr : 2 ≤ w.length) (hN : 1 ≤ N) (hk : (w.get ⟨0, h0⟩).1 ≠ 0) :
    (∃ Z : Fin w.length, ∀ i : Fin (len (w.get ⟨0, h0⟩)),
      (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1 = Z ∧ (colP hbal τ ⟨⟨0, h0⟩, i⟩).1 = Z) ∨
      small N w hbal σ τ := by
  classical
  have hlen := len_pos (w.get ⟨0, h0⟩)
  set S0 : Finset (Fin w.length) :=
    (𝒢.image           fun i : Fin (len (w.get ⟨0, h0⟩)) => (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1) ∪
      (𝒢.image           fun i : Fin (len (w.get ⟨0, h0⟩)) => (colP hbal τ ⟨⟨0, h0⟩, i⟩).1)
    with hS0
  have hne : S0.Nonempty := ⟨_, 𝓭                     _
    (𝔬                       _ (𝒥               ⟨0, hlen⟩))⟩
  obtain ⟨Z, hZS, hmax⟩ := S0.exists_max_image (fun t => t.val) hne
  have hR : ∀ i, (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1.val ≤ Z.val := fun i =>
    hmax _ (𝓭                     _ (𝔬                       _ (𝒥               i)))
  have hC : ∀ i, (colP hbal τ ⟨⟨0, h0⟩, i⟩).1.val ≤ Z.val := fun i =>
    hmax _ (𝔱                      _ (𝔬                       _ (𝒥               i)))
  have hR0 : ∀ i, (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1.val ≠ 0 := fun i h =>
    letter_rowP_ne hbal σ ⟨⟨0, h0⟩, i⟩ (Fin.ext h)
  have hC0 : ∀ i, (colP hbal τ ⟨⟨0, h0⟩, i⟩).1.val ≠ 0 := fun i h =>
    letter_colP_ne hbal τ ⟨⟨0, h0⟩, i⟩ (Fin.ext h)
  by_cases hall : ∀ i, (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1 = Z ∧ (colP hbal τ ⟨⟨0, h0⟩, i⟩).1 = Z
  · exact Or.inl ⟨Z, hall⟩
  right
  have hZ2 : 2 ≤ Z.val := by
    have hall' := hall
    push Not at hall'
    obtain ⟨i, hi⟩ := hall'
    by_cases h1 : (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1 = Z
    · have h2 := hi h1
      have := hC i
      have := hC0 i
      have : (colP hbal τ ⟨⟨0, h0⟩, i⟩).1.val ≠ Z.val := fun h => h2 (Fin.ext h)
      omega
    · have := hR i
      have := hR0 i
      have : (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1.val ≠ Z.val := fun h => h1 (Fin.ext h)
      omega
  have hZr := Z.isLt
  have hv0 : (⟨0, h0⟩ : Fin w.length).val = 0 := rfl
  have key : ∀ t : Fin w.length, t.val ≠ 0 → t.val ≤ Z.val →
      ((rotO Z t).val < (rotO Z ⟨0, h0⟩).val ↔ t = Z) := by
    intro t ht1 ht2
    rw [rotO_val, rotO_val]
    constructor
    · intro h
      apply Fin.ext
      split_ifs at h <;> omega
    · rintro rfl
      split_ifs <;> omega
  have hclo : ∀ i, Net.closed (wpairR hbal σ τ Z) ⟨⟨0, h0⟩, i⟩ ↔
      ((rowP hbal σ ⟨⟨0, h0⟩, i⟩).1 = Z ∧ (colP hbal τ ⟨⟨0, h0⟩, i⟩).1 = Z) := by
    intro i
    exact (closed_R hbal σ τ Z ⟨0, h0⟩ i).trans (by rw [key _ (hR0 i) (hR i), key _ (hC0 i) (hC i)])
  have hnxt : nxt (⟨0, h0⟩ : Fin w.length) ≠ Z := by
    intro h
    have := congrArg Fin.val h
    rw [nxt_val] at this
    split_ifs at this <;> omega
  obtain ⟨e, he0, he1⟩ := rslot_real hk
  have n0 := rslot_new Z ⟨0, h0⟩ hr hnxt 0
  have n1 := rslot_new Z ⟨0, h0⟩ hr hnxt 1
  rw [he0] at n0
  rw [he1] at n1
  by_cases hsome : ∃ i, Net.closed (wpairR hbal σ τ Z) ⟨⟨0, h0⟩, i⟩
  · obtain ⟨i, hi⟩ := hsome
    have : ∃ i', ¬ Net.closed (wpairR hbal σ τ Z) ⟨⟨0, h0⟩, i'⟩ := by
      by_contra hc
      push Not at hc
      exact hall (fun i => (hclo i).mp (hc i))
    obtain ⟨i', hi'⟩ := this
    exact partial_strict hbal σ τ Z ⟨0, h0⟩ hr hN hnxt _ _ rfl rfl hi hi'
  · push Not at hsome
    have hnc : ∀ j, ¬ Net.closedN (wpairR hbal σ τ Z) ⟨0, h0⟩ j := by
      intro j hj
      obtain ⟨hlt, hc⟩ := hj
      exact hsome _ hc
    rw [hS0] at hZS
    simp only [𝔉               , 𝒻               , 𝒥              , true_and] at hZS
    rcases hZS with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hlt : Net.rk (rowV (wnetR w Z) (rowP hbal σ ⟨⟨0, h0⟩, i⟩) e) <
          Net.rk (rowV (wnetR w Z) ⟨⟨0, h0⟩, i⟩ e) := by
        have h1 := rk_rowV_lt (G := wnetR w Z) (b := rowP hbal σ ⟨⟨0, h0⟩, i⟩)
          (t := ⟨0, h0⟩) ((key _ (hR0 i) (hR i)).mpr hi) e
        have h2 := rk_rowV_lo (G := wnetR w Z) ⟨⟨0, h0⟩, i⟩ e
        exact lt_of_lt_of_le h1 h2
      refine small_of hbal σ τ Z hr hN (net_bound_sub (wpairR hbal σ τ Z) hN _ _ ?_
        (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt) (Or.inr hlt) (fun f hf => Net.sol_row (wpairR hbal σ τ Z) hf _ e))
      exact free_rowV (wpairR hbal σ τ Z) _ e (hnc _) (fun _ => hnc _) (fun _ => n0)
    · have hlt : Net.rk (colV (wnetR w Z) (colP hbal τ ⟨⟨0, h0⟩, i⟩) e) <
          Net.rk (colV (wnetR w Z) ⟨⟨0, h0⟩, i⟩ e) := by
        have h1 := rk_colV_lt (G := wnetR w Z) (b := colP hbal τ ⟨⟨0, h0⟩, i⟩)
          (t := ⟨0, h0⟩) ((key _ (hC0 i) (hC i)).mpr hi) e
        have h2 := rk_colV_lo (G := wnetR w Z) ⟨⟨0, h0⟩, i⟩ e
        exact lt_of_lt_of_le h1 h2
      refine small_of hbal σ τ Z hr hN (net_bound_sub (wpairR hbal σ τ Z) hN _ _ ?_
        (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt) (Or.inr hlt) (fun f hf => Net.sol_col (wpairR hbal σ τ Z) hf _ e))
      exact free_colV (wpairR hbal σ τ Z) _ e (hnc _) (fun _ => hnc _) (fun _ => n1)
theorem step2 (hr : 2 ≤ w.length) (hN : 1 ≤ N) (Z : Fin w.length)
    (hZ : ∀ i : Fin (len (w.get ⟨0, h0⟩)),
      (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1 = Z ∧ (colP hbal τ ⟨⟨0, h0⟩, i⟩).1 = Z) :
    (∀ i : Fin (len (w.get ⟨0, h0⟩)), rowP hbal σ ⟨⟨0, h0⟩, i⟩ = colP hbal τ ⟨⟨0, h0⟩, i⟩) ∨
      small N w hbal σ τ := by
  by_cases hall : ∀ i : Fin (len (w.get ⟨0, h0⟩)),
      rowP hbal σ ⟨⟨0, h0⟩, i⟩ = colP hbal τ ⟨⟨0, h0⟩, i⟩
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  have hcl : ∀ b : Bx w, b.1 = Z → Net.closed (wpairR hbal σ τ (nxt Z)) b := by
    intro b hb
    obtain ⟨t, j⟩ := b
    simp only at hb
    subst hb
    exact (closed_R hbal σ τ _ _ _).mpr
      ⟨rotO_nxt_last _ _ (letter_rowP_ne hbal σ _), rotO_nxt_last _ _ (letter_colP_ne hbal τ _)⟩
  refine small_of hbal σ τ (nxt Z) hr hN (net_bound_two_closed (wpairR hbal σ τ (nxt Z)) hN
    (rowP hbal σ ⟨⟨0, h0⟩, i⟩) (colP hbal τ ⟨⟨0, h0⟩, i⟩) hi (hcl _ (hZ i).1) (hcl _ (hZ i).2) ?_)
  apply Quotient.sound
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    (Relation.EqvGen.rel _ _ (Or.inr rfl))
theorem step3 (hr : 2 ≤ w.length) (hN : 1 ≤ N) (Z : Fin w.length)
    (hZ : ∀ i : Fin (len (w.get ⟨0, h0⟩)), (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1 = Z)
    (hRC : ∀ i : Fin (len (w.get ⟨0, h0⟩)), rowP hbal σ ⟨⟨0, h0⟩, i⟩ = colP hbal τ ⟨⟨0, h0⟩, i⟩) :
    (∀ γ : Bx w, γ.1 = Z → ∃ i, rowP hbal σ ⟨⟨0, h0⟩, i⟩ = γ) ∨ small N w hbal σ τ := by
  by_cases hall : ∀ γ : Bx w, γ.1 = Z → ∃ i, rowP hbal σ ⟨⟨0, h0⟩, i⟩ = γ
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨γ, hγZ, hγ⟩ := hall
  have hlen := len_pos (w.get ⟨0, h0⟩)
  have hZ0 : Z.val ≠ 0 := fun h =>
    letter_rowP_ne hbal σ ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩ ((hZ ⟨0, hlen⟩).trans (Fin.ext h))
  have ha0 : (rowP hbal σ γ).1.val ≠ 0 := by
    intro h
    rcases hx : rowP hbal σ γ with ⟨t, j⟩
    rw [hx] at h
    simp only at h
    have ht : t = ⟨0, h0⟩ := Fin.ext h
    subst ht
    apply hγ j
    rw [← hx, rowP_rowP]
  have hc0 : (colP hbal τ γ).1.val ≠ 0 := by
    intro h
    rcases hx : colP hbal τ γ with ⟨t, j⟩
    rw [hx] at h
    simp only at h
    have ht : t = ⟨0, h0⟩ := Fin.ext h
    subst ht
    apply hγ j
    rw [hRC j, ← hx, colP_colP]
  have haZ : (rowP hbal σ γ).1.val ≠ Z.val := fun h =>
    letter_rowP_ne hbal σ γ ((Fin.ext h).trans hγZ.symm)
  have hcZ : (colP hbal τ γ).1.val ≠ Z.val := fun h =>
    letter_colP_ne hbal τ γ ((Fin.ext h).trans hγZ.symm)
  have hZr := Z.isLt
  have ha := (rowP hbal σ γ).1.isLt
  have hc := (colP hbal τ γ).1.isLt
  set i0 : Fin (len (w.get ⟨0, h0⟩)) := ⟨0, hlen⟩ with hi0
  have hm1 : 1 < w.length := hr
  have hnZ1 : nxt Z ≠ ⟨1, hm1⟩ := by
    intro h
    have := congrArg Fin.val h
    rw [nxt_val] at this
    simp only at this
    split_ifs at this <;> omega
  have hnc1 : ¬ Net.closed (wpairR hbal σ τ ⟨1, hm1⟩) (rowP hbal σ ⟨⟨0, h0⟩, i0⟩) := by
    intro hcl
    have h1' : (rotO ⟨1, hm1⟩ (rowP hbal σ (rowP hbal σ ⟨⟨0, h0⟩, i0⟩)).1).val <
        (rotO ⟨1, hm1⟩ (rowP hbal σ ⟨⟨0, h0⟩, i0⟩).1).val := hcl.1
    rw [rowP_rowP, hZ i0, rotO_val, rotO_val] at h1'
    simp only at h1'
    split_ifs at h1' <;> omega
  by_cases hγ1 : Net.closed (wpairR hbal σ τ ⟨1, hm1⟩) γ
  · exact partial_strict hbal σ τ ⟨1, hm1⟩ Z hr hN hnZ1 γ _ hγZ (hZ i0) hγ1 hnc1
  · have hgt : Z.val < (rowP hbal σ γ).1.val ∨ Z.val < (colP hbal τ γ).1.val := by
      by_contra hcon
      push Not at hcon
      apply hγ1
      obtain ⟨t, j⟩ := γ
      simp only at hγZ
      subst hγZ
      refine (closed_R hbal σ τ _ _ _).mpr ⟨?_, ?_⟩
      · rw [rotO_val, rotO_val]; simp only; split_ifs <;> omega
      · rw [rotO_val, rotO_val]; simp only; split_ifs <;> omega
    have hnZ0 : nxt Z ≠ ⟨0, h0⟩ := by
      intro h
      have := congrArg Fin.val h
      rw [nxt_val] at this
      simp only at this
      split_ifs at this <;> omega
    have hc0' : Net.closed (wpairR hbal σ τ ⟨0, h0⟩) (rowP hbal σ ⟨⟨0, h0⟩, i0⟩) := by
      have e1 : rowP hbal σ (rowP hbal σ ⟨⟨0, h0⟩, i0⟩) = ⟨⟨0, h0⟩, i0⟩ := rowP_rowP hbal σ _
      have e2 : colP hbal τ (rowP hbal σ ⟨⟨0, h0⟩, i0⟩) = ⟨⟨0, h0⟩, i0⟩ := by
        rw [hRC i0, colP_colP]
      constructor
      · show (rotO ⟨0, h0⟩ (rowP hbal σ (rowP hbal σ ⟨⟨0, h0⟩, i0⟩)).1).val <
          (rotO ⟨0, h0⟩ (rowP hbal σ ⟨⟨0, h0⟩, i0⟩).1).val
        rw [e1, hZ i0, rotO_val, rotO_val]; simp only; split_ifs <;> omega
      · show (rotO ⟨0, h0⟩ (colP hbal τ (rowP hbal σ ⟨⟨0, h0⟩, i0⟩)).1).val <
          (rotO ⟨0, h0⟩ (rowP hbal σ ⟨⟨0, h0⟩, i0⟩).1).val
        rw [e2, hZ i0, rotO_val, rotO_val]; simp only; split_ifs <;> omega
    have hγ0 : ¬ Net.closed (wpairR hbal σ τ ⟨0, h0⟩) γ := by
      obtain ⟨t, j⟩ := γ
      simp only at hγZ
      subst hγZ
      intro hc
      obtain ⟨h1, h2⟩ := (closed_R hbal σ τ _ _ _).mp hc
      rw [rotO_val, rotO_val] at h1 h2
      simp only at h1 h2
      split_ifs at h1 h2 <;> omega
    exact partial_strict hbal σ τ ⟨0, h0⟩ Z hr hN hnZ0 _ γ (hZ i0) hγZ hc0' hγ0
lemma slot_new_first (hr : 2 ≤ w.length) (m : Fin w.length) (x : Fin w.length × Bool × Fin 2)
    (hx : x.1 = m) : isNew (G := wnetR w m) x := by
  apply isNew_of_lt
  show (rotO m x.1) < (rotO m (wgl w x).1)
  rw [Fin.lt_def, hx, rotO_self]
  apply rotO_pos
  rcases slot_cases (w := w) x with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, wgl_lslot, rslot_fst, ← hx]
    intro e
    have := congrArg nxt e
    rw [nxt_prv] at this
    exact nxt_ne_self hr _ this.symm
  · rw [h, wgl_rslot, lslot_fst, ← hx]
    exact nxt_ne_self hr _
theorem step4 (hr : 2 ≤ w.length) (hN : 1 ≤ N) (Z : Fin w.length)
    (hZ : ∀ i : Fin (len (w.get ⟨0, h0⟩)), (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1 = Z)
    (hRC : ∀ i : Fin (len (w.get ⟨0, h0⟩)), rowP hbal σ ⟨⟨0, h0⟩, i⟩ = colP hbal τ ⟨⟨0, h0⟩, i⟩)
    (hsurj : ∀ γ : Bx w, γ.1 = Z → ∃ i, rowP hbal σ ⟨⟨0, h0⟩, i⟩ = γ) :
    (∀ i : Fin (len (w.get ⟨0, h0⟩)), (rowP hbal σ ⟨⟨0, h0⟩, i⟩).2.val = i.val) ∨
      small N w hbal σ τ := by
  classical
  have hlen := len_pos (w.get ⟨0, h0⟩)
  have hZ0 : Z ≠ ⟨0, h0⟩ := fun h =>
    letter_rowP_ne hbal σ ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩ ((hZ ⟨0, hlen⟩).trans h)
  set k := len (w.get ⟨0, h0⟩) with hk
  let pos : ℕ → ℕ := fun i => if h : i < k then (rowP hbal σ ⟨⟨0, h0⟩, ⟨i, h⟩⟩).2.val else 0
  have hpos : ∀ i (h : i < k), pos i = (rowP hbal σ ⟨⟨0, h0⟩, ⟨i, h⟩⟩).2.val := fun i h =>
    dif_pos h
  by_cases hstep : ∀ a < k, ∀ c < k, pos a + 1 = pos c → a + 1 = c
  · left
    have hkZ : k ≤ len (w.get Z) := by
      have := 𝕙                            (s := 𝒪            k) (t := 𝒪            (len (w.get Z)))
        pos (fun ⦃i⦄ hi => by
          simp only [𝕏               , 𝕼          ] at hi ⊢
          rw [hpos i hi]
          exact pos_lt _ _ (hZ ⟨i, hi⟩))
        (fun ⦃a⦄ ha ⦃c⦄ hc hac => by
          simp only [𝕏               , 𝕼          ] at ha hc
          rw [hpos a ha, hpos c hc] at hac
          have h1 := bx_ext ((hZ ⟨a, ha⟩).trans (hZ ⟨c, hc⟩).symm) hac
          have h2 := congrArg (rowP hbal σ) h1
          rw [rowP_rowP, rowP_rowP] at h2
          have := congrArg (fun b : Bx w => b.2.val) h2
          simpa using this)
      simpa using this
    have hsurj' : ∀ j < k, ∃ i < k, pos i = j := by
      intro j hj
      obtain ⟨i, hi⟩ := hsurj ⟨Z, ⟨j, by omega⟩⟩ rfl
      refine ⟨i.val, i.isLt, ?_⟩
      rw [hpos i.val i.isLt]
      have := congrArg (fun b : Bx w => b.2.val) hi
      simpa using this
    have hid := chain_id k pos hsurj' hstep
    intro i
    have := hid i.val i.isLt
    rwa [hpos i.val i.isLt] at this
  · right
    push Not at hstep
    obtain ⟨a, ha, c, hc, hac, hne⟩ := hstep
    rw [hpos a ha, hpos c hc] at hac
    set G := wnetR w ⟨0, h0⟩
    set P := wpairR hbal σ τ ⟨0, h0⟩
    have hnc : ∀ j, ¬ Net.closedN P ⟨0, h0⟩ j := by
      intro j hj
      obtain ⟨hlt, hcl⟩ := hj
      have h1 := hcl.1
      have h1' : (rotO ⟨0, h0⟩ (rowP hbal σ ⟨⟨0, h0⟩, ⟨j, hlt⟩⟩).1).val <
          (rotO ⟨0, h0⟩ (⟨0, h0⟩ : Fin w.length)).val := h1
      rw [rotO_self] at h1'
      omega
    have hv : free P (colV G ⟨⟨0, h0⟩, ⟨a, ha⟩⟩ 0) :=
      free_colV P _ 0 (hnc _) (fun _ => hnc _) (fun _ => slot_new_first hr ⟨0, h0⟩ _ rfl)
    have hu : free P (rowV G ⟨⟨0, h0⟩, ⟨c, hc⟩⟩ 0) :=
      free_rowV P _ 0 (hnc _) (fun _ => hnc _) (fun _ => slot_new_first hr ⟨0, h0⟩ _ rfl)
    have huv : rowV G ⟨⟨0, h0⟩, ⟨c, hc⟩⟩ 0 ≠ colV G ⟨⟨0, h0⟩, ⟨a, ha⟩⟩ 0 := by
      intro h
      have := colV_rowV_pos (G := G) ⟨⟨0, h0⟩, ⟨a, ha⟩⟩ ⟨⟨0, h0⟩, ⟨c, hc⟩⟩ 0 rfl h.symm
      exact hne this
    have heq : ∀ f ∈ sol P N, f (colV G ⟨⟨0, h0⟩, ⟨a, ha⟩⟩ 0) = f (rowV G ⟨⟨0, h0⟩, ⟨c, hc⟩⟩ 0) := by
      intro f hf
      have e1 := Net.sol_col P hf ⟨⟨0, h0⟩, ⟨a, ha⟩⟩ 0
      have e2 := Net.sol_row P hf ⟨⟨0, h0⟩, ⟨c, hc⟩⟩ 0
      have e3 : colV G (P.colP ⟨⟨0, h0⟩, ⟨a, ha⟩⟩) 0 = rowV G (P.rowP ⟨⟨0, h0⟩, ⟨c, hc⟩⟩) 0 := by
        show colV G (colP hbal τ ⟨⟨0, h0⟩, ⟨a, ha⟩⟩) 0 = rowV G (rowP hbal σ ⟨⟨0, h0⟩, ⟨c, hc⟩⟩) 0
        rw [← hRC]
        exact colV_eq_rowV _ _ 0 ((hZ _).trans (hZ _).symm) hac
      rw [e1, e3, ← e2]
    exact small_of hbal σ τ ⟨0, h0⟩ hr hN (net_bound_sub P hN _ _ hv huv (Or.inl hu) heq)
end First
end
end OMA.Box
end
section
namespace OMA.Net
variable {G : Net} (P : Pairing G)
lemma mem_sol {Q : Pairing G} {N : ℕ} {f : V G → Fin N} : f ∈ sol Q N ↔
    (∀ x, f (Sum.inr x) = f (Sum.inr (G.gl x))) ∧
      (∀ b e, f (rowV G b e) = f (rowV G (Q.rowP b) e)) ∧
      (∀ b e, f (colV G b e) = f (colV G (Q.colP b) e)) := by
  simp only [sol, 𝒞                , 𝒥              , true_and]
lemma free_outer2 (x : OS G) (t : Fin G.n) (hx : x.1 = t) (hnc : ∀ j, ¬ Net.closedN P t j)
    (hn : isNew x) : free P (Sum.inr x) := by
  subst hx
  exact free_outer P x hnc hn
omit P in
lemma rowV_first (b : Bx G) (e : Fin 2) (hb : b.2.val = 0) : rowV G b e = Sum.inr (b.1, false, e) := by
  unfold rowV; rw [dif_pos hb]
omit P in
lemma colV_last (b : Bx G) (e : Fin 2) (hb : b.2.val + 1 = G.len b.1) :
    colV G b e = Sum.inr (b.1, true, e) := by
  unfold colV; rw [dif_pos hb]
omit P in
lemma rk_rowV_hi (b : Bx G) (e : Fin 2) : Net.rk (rowV G b e) < 4 * (Net.start G b.1 + G.len b.1) := by
  rcases rowV_cases b e with h | ⟨j, h⟩ <;> rw [h]
  · exact (rk_lo_outer _ b.1 rfl).2
  · exact (rk_lo b.1 _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, e, rfl⟩))))).2
omit P in
lemma rk_colV_hi (b : Bx G) (e : Fin 2) : Net.rk (colV G b e) < 4 * (Net.start G b.1 + G.len b.1) := by
  rcases colV_cases b e with h | ⟨j, h⟩ <;> rw [h]
  · exact (rk_lo_outer _ b.1 rfl).2
  · exact (rk_lo b.1 _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, e, rfl⟩))))).2
end OMA.Net
namespace OMA.Box
noncomputable section
open OMA.Net
lemma lslot_inj {w : List Letter} (t : Fin w.length) : lslot w t 0 ≠ lslot w t 1 := by
  unfold lslot; split_ifs <;> simp_all
lemma slot_pair {w : List Letter} {a b : Fin w.length} (ha : (w.get a).1 ≠ 0) (hb : (w.get b).1 ≠ 0)
    (hab : (w.get a).2 ≠ (w.get b).2) (l : Fin 2) :
    (rslot w a l).2 = (lslot w b l).2 ∧ (lslot w a l).2 = (rslot w b l).2 := by
  unfold rslot lslot
  simp only [if_neg ha, if_neg hb]
  rcases h1 : (w.get a).2 <;> rcases h2 : (w.get b).2
  · exact absurd (h1.trans h2.symm) hab
  · fin_cases l <;> simp
  · fin_cases l <;> simp
  · exact absurd (h1.trans h2.symm) hab
def wglV (w : List Letter) (ν : Equiv.Perm (Fin w.length)) (x : Fin w.length × Bool × Fin 2) :
    Fin w.length × Bool × Fin 2 :=
  if (cls w x).1 then rslot w (ν.symm x.1) (cls w x).2 else lslot w (ν x.1) (cls w x).2
lemma wglV_lslot {w : List Letter} (ν : Equiv.Perm (Fin w.length)) (u : Fin w.length) (l : Fin 2) :
    wglV w ν (lslot w u l) = rslot w (ν.symm u) l := by
  unfold wglV; rw [cls_lslot, lslot_fst]; rfl
lemma wglV_rslot {w : List Letter} (ν : Equiv.Perm (Fin w.length)) (u : Fin w.length) (l : Fin 2) :
    wglV w ν (rslot w u l) = lslot w (ν u) l := by
  unfold wglV; rw [cls_rslot, rslot_fst]; rfl
lemma wglV_wglV {w : List Letter} (ν : Equiv.Perm (Fin w.length)) (x : Fin w.length × Bool × Fin 2) :
    wglV w ν (wglV w ν x) = x := by
  rcases slot_cases (w := w) x with ⟨_, hx⟩ | ⟨_, hx⟩
  · rw [hx, wglV_lslot, wglV_rslot, Equiv.apply_symm_apply]
  · rw [hx, wglV_rslot, wglV_lslot, Equiv.symm_apply_apply]
lemma wglV_ne {w : List Letter} (ν : Equiv.Perm (Fin w.length)) (x : Fin w.length × Bool × Fin 2) :
    wglV w ν x ≠ x := by
  rcases slot_cases (w := w) x with ⟨_, hx⟩ | ⟨_, hx⟩
  · rw [hx, wglV_lslot]; exact fun h => lslot_ne_rslot _ _ _ _ h.symm
  · rw [hx, wglV_rslot]; exact lslot_ne_rslot _ _ _ _
def wnetV (w : List Letter) (ν o : Equiv.Perm (Fin w.length)) : Net where
  n := w.length
  len t := len (w.get t)
  len_pos t := len_pos _
  adj t := (w.get t).2
  gl := wglV w ν
  gl_gl := wglV_wglV ν
  gl_ne := wglV_ne ν
  o := o
variable {N : ℕ} {w : List Letter} (hbal : 𝒜            (BU w) = 𝒜            (BV w))
  (σ τ : Equiv.Perm (Fin (𝒜            (BU w))))
def wpairV (ν o : Equiv.Perm (Fin w.length)) : Pairing (wnetV w ν o) where
  rowP := rowP hbal σ
  colP := colP hbal τ
  rowP_rowP := rowP_rowP hbal σ
  colP_colP := colP_colP hbal τ
  rowP_adj := adj_rowP hbal σ
  colP_adj := adj_colP hbal τ
lemma all_new_V {w : List Letter} (ν o : Equiv.Perm (Fin w.length)) (t : Fin w.length)
    (h1 : o t < o (ν t)) (h2 : o t < o (ν.symm t)) :
    ∀ s e, isNew (G := wnetV w ν o) (t, s, e) := by
  intro s e
  apply isNew_of_lt
  show o (t, s, e).1 < o (wglV w ν (t, s, e)).1
  rcases slot_cases (w := w) (t, s, e) with ⟨_, hx⟩ | ⟨_, hx⟩
  · rw [hx, wglV_lslot, rslot_fst, lslot_fst]; exact h2
  · rw [hx, wglV_rslot, lslot_fst, rslot_fst]; exact h1
lemma newOuter_geV (ν o : Equiv.Perm (Fin w.length)) (u : Fin w.length)
    (h : ν u = u ∨ o u < o (ν u)) : 2 ≤ newOuter (wnetV w ν o) u := by
  classical
  unfold newOuter
  have hgl : ∀ l, (wnetV w ν o).gl (rslot w u l) = lslot w (ν u) l := fun l => wglV_rslot ν u l
  have hnew : ∀ l : Fin 2, ∃ x : Fin w.length × Bool × Fin 2,
      (x = rslot w u l ∨ x = lslot w u l) ∧ isNew (G := wnetV w ν o) x := by
    intro l
    rcases h with h | h
    · by_cases hx : isNew (G := wnetV w ν o) (rslot w u l)
      · exact ⟨_, Or.inl rfl, hx⟩
      · refine ⟨lslot w u l, Or.inr rfl, ?_⟩
        have := (isNew_gl_iff (G := wnetV w ν o) (rslot w u l)).mpr hx
        rwa [hgl, h] at this
    · refine ⟨rslot w u l, Or.inl rfl, isNew_of_lt _ ?_⟩
      show o (rslot w u l).1 < o ((wnetV w ν o).gl (rslot w u l)).1
      rw [hgl, rslot_fst, lslot_fst]
      exact h
  obtain ⟨x0, hx0, n0⟩ := hnew 0
  obtain ⟨x1, hx1, n1⟩ := hnew 1
  have f0 : x0.1 = u := by rcases hx0 with rfl | rfl <;> simp [rslot_fst, lslot_fst]
  have f1 : x1.1 = u := by rcases hx1 with rfl | rfl <;> simp [rslot_fst, lslot_fst]
  have hne : x0.2 ≠ x1.2 := by
    intro he
    have hx : x0 = x1 := Prod.ext (f0.trans f1.symm) he
    rcases hx0 with rfl | rfl <;> rcases hx1 with h1 | h1 <;> rw [h1] at hx
    · exact rslot_inj u hx
    · exact lslot_ne_rslot _ _ _ _ hx.symm
    · exact lslot_ne_rslot _ _ _ _ hx
    · exact lslot_inj u hx
  have hsub : ({x0.2, x1.2} : Finset (Bool × Fin 2)) ⊆
      𝒢.filter           fun se : Bool × Fin 2 => isNew (G := wnetV w ν o) (u, se.1, se.2) := by
    intro se hse
    simp only [𝒶                , 𝒵                   ] at hse
    simp only [𝒞                , 𝒥              , true_and]
    rcases hse with rfl | rfl
    · have e0 : ((u, x0.2.1, x0.2.2) : OS (wnetV w ν o)) = x0 := Prod.ext f0.symm rfl
      rw [e0]; exact n0
    · have e1 : ((u, x1.2.1, x1.2.2) : OS (wnetV w ν o)) = x1 := Prod.ext f1.symm rfl
      rw [e1]; exact n1
  have := 𝒷                   hsub
  rw [𝓱                hne] at this
  exact this
lemma loss_leV (ν o : Equiv.Perm (Fin w.length)) :
    loss (wnetV w ν o) ≤ 2 * (𝒢.filter           fun u : Fin w.length => ¬ (ν u = u ∨ o u < o (ν u))).card := by
  classical
  unfold loss
  rw [Ő                      , 𝓅             , 𝔃                ]
  refine 𝔂                 fun u _ => ?_
  split_ifs with h
  · have := newOuter_geV ν o u h
    omega
  · omega
section First
variable (h0 : 0 < w.length)
theorem step5 (hr : 2 ≤ w.length) (hN : 1 ≤ N) (Z : Fin w.length)
    (hZ : ∀ i : Fin (len (w.get ⟨0, h0⟩)), (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1 = Z)
    (hpos : ∀ i : Fin (len (w.get ⟨0, h0⟩)), (rowP hbal σ ⟨⟨0, h0⟩, i⟩).2.val = i.val)
    (hRC : ∀ i : Fin (len (w.get ⟨0, h0⟩)), rowP hbal σ ⟨⟨0, h0⟩, i⟩ = colP hbal τ ⟨⟨0, h0⟩, i⟩)
    (hk : (w.get ⟨0, h0⟩).1 ≠ 0) (hU : (w.get Z).1 = 0) : small N w hbal σ τ := by
  have hlen := len_pos (w.get ⟨0, h0⟩)
  have hlZ : len (w.get Z) = 1 := by unfold len; rw [hU]; rfl
  have hk1 : len (w.get ⟨0, h0⟩) = 1 := by
    by_contra hc
    have h1 : 1 < len (w.get ⟨0, h0⟩) := by omega
    have h3 := hpos ⟨1, h1⟩
    have h2 := pos_lt _ _ (hZ ⟨1, h1⟩)
    rw [hlZ] at h2
    simp only at h3
    omega
  have hZ0 : Z ≠ ⟨0, h0⟩ := fun h =>
    letter_rowP_ne hbal σ ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩ ((hZ ⟨0, hlen⟩).trans h)
  have hadj : (w.get Z).2 ≠ (w.get ⟨0, h0⟩).2 := by
    have := adj_rowP hbal σ ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩
    rwa [hZ ⟨0, hlen⟩] at this
  have hγ : rowP hbal σ ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩ = ⟨Z, ⟨0, by omega⟩⟩ :=
    bx_ext (hZ ⟨0, hlen⟩) (by rw [hpos ⟨0, hlen⟩])
  have hfirst : ∀ b : Bx w, b.1 = nxt Z → ¬ Net.closed (wpairR hbal σ τ (nxt Z)) b := by
    intro b hb hcl
    have h1 : (rotO (nxt Z) (rowP hbal σ b).1).val < (rotO (nxt Z) b.1).val := hcl.1
    rw [hb, rotO_self] at h1
    omega
  have hnc0 : ∀ j, ¬ Net.closedN (wpairR hbal σ τ (nxt Z)) ⟨0, h0⟩ j := by
    rintro j ⟨hj, hcl⟩
    have h1 : (rotO (nxt Z) (rowP hbal σ ⟨⟨0, h0⟩, ⟨j, hj⟩⟩).1).val <
        (rotO (nxt Z) ⟨0, h0⟩).val := hcl.1
    rw [hZ ⟨j, hj⟩] at h1
    have := rotO_nxt_last Z ⟨0, h0⟩ (Ne.symm hZ0)
    omega
  have hfreeU : ∀ l, free (wpairR hbal σ τ (nxt Z)) (Sum.inr (lslot w (nxt Z) l)) := fun l =>
    free_outer2 _ _ (nxt Z) (lslot_fst _ _)
      (fun j ⟨hj, hcl⟩ => hfirst ⟨nxt Z, ⟨j, hj⟩⟩ rfl hcl)
      (slot_new_first hr (nxt Z) _ (lslot_fst _ _))
  have hfreeV : ∀ l, free (wpairR hbal σ τ (nxt Z)) (Sum.inr (rslot w ⟨0, h0⟩ l)) := fun l =>
    free_outer2 _ _ ⟨0, h0⟩ (rslot_fst _ _) hnc0
      (rslot_new _ _ hr (fun h => hZ0 (nxt_inj h).symm) l)
  rcases hb0 : (w.get ⟨0, h0⟩).2 with _ | _
  · have hZa : (w.get Z).2 = true := by
      rw [hb0] at hadj; simpa using hadj
    have hv : rslot w ⟨0, h0⟩ 0 = (⟨0, h0⟩, false, 1) := by
      unfold rslot; rw [if_neg hk, hb0]; rfl
    have hZs : rslot w Z 1 = (Z, false, 1) := by
      unfold rslot; rw [if_pos hU, hZa]; rfl
    refine small_of hbal σ τ (nxt Z) hr hN (net_bound_sub (wpairR hbal σ τ (nxt Z)) hN
      (Sum.inr (rslot w ⟨0, h0⟩ 0)) (Sum.inr (lslot w (nxt Z) 1)) (hfreeV 0)
      (fun h => lslot_ne_rslot _ _ _ _ (Sum.inr_injective h)) (Or.inl (hfreeU 1)) ?_)
    intro f hf
    have e1 : f (Sum.inr (⟨0, h0⟩, false, 1)) = f (Sum.inr (Z, false, 1)) := by
      have := Net.sol_row (wpairR hbal σ τ (nxt Z)) hf ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩ 1
      have hr1 : rowV (wnetR w (nxt Z)) ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩ 1 = Sum.inr (⟨0, h0⟩, false, 1) :=
        rowV_first _ _ rfl
      have hr2 : rowV (wnetR w (nxt Z)) ((wpairR hbal σ τ (nxt Z)).rowP ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩) 1 =
          Sum.inr (Z, false, 1) := by
        show rowV (wnetR w (nxt Z)) (rowP hbal σ ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩) 1 = _
        rw [hγ]; exact rowV_first _ _ rfl
      rw [hr1, hr2] at this
      exact this
    have e2 := sol_gl (wpairR hbal σ τ (nxt Z)) hf (rslot w Z 1)
    have e3 : (wnetR w (nxt Z)).gl (rslot w Z 1) = lslot w (nxt Z) 1 := wgl_rslot Z 1
    rw [e3, hZs] at e2
    rw [hv, ← e2]
    exact e1
  · have hZa : (w.get Z).2 = false := by
      rw [hb0] at hadj; simpa using hadj
    have hv : rslot w ⟨0, h0⟩ 1 = (⟨0, h0⟩, true, 0) := by
      unfold rslot; rw [if_neg hk, hb0]; rfl
    have hZs : rslot w Z 0 = (Z, true, 0) := by
      unfold rslot; rw [if_pos hU, hZa]; rfl
    refine small_of hbal σ τ (nxt Z) hr hN (net_bound_sub (wpairR hbal σ τ (nxt Z)) hN
      (Sum.inr (rslot w ⟨0, h0⟩ 1)) (Sum.inr (lslot w (nxt Z) 0)) (hfreeV 1)
      (fun h => lslot_ne_rslot _ _ _ _ (Sum.inr_injective h)) (Or.inl (hfreeU 0)) ?_)
    intro f hf
    have e1 : f (Sum.inr (⟨0, h0⟩, true, 0)) = f (Sum.inr (Z, true, 0)) := by
      have := Net.sol_col (wpairR hbal σ τ (nxt Z)) hf ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩ 0
      have hc1 : colV (wnetR w (nxt Z)) ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩ 0 = Sum.inr (⟨0, h0⟩, true, 0) :=
        colV_last _ _ (by show 0 + 1 = len (w.get ⟨0, h0⟩); omega)
      have hc2 : colV (wnetR w (nxt Z)) ((wpairR hbal σ τ (nxt Z)).colP ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩) 0 =
          Sum.inr (Z, true, 0) := by
        show colV (wnetR w (nxt Z)) (colP hbal τ ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩) 0 = _
        rw [← hRC, hγ]
        exact colV_last _ _ (by show 0 + 1 = len (w.get Z); omega)
      rw [hc1, hc2] at this
      exact this
    have e2 := sol_gl (wpairR hbal σ τ (nxt Z)) hf (rslot w Z 0)
    have e3 : (wnetR w (nxt Z)).gl (rslot w Z 0) = lslot w (nxt Z) 0 := wgl_rslot Z 0
    rw [e3, hZs] at e2
    rw [hv, ← e2]
    exact e1
def nuN (r Z u : ℕ) : ℕ :=
  if u = 0 then Z else if u = Z then 0 else if u + 1 = Z then 1 else if u + 1 = r then Z + 1 else u + 1
def oN (r Z tb u : ℕ) : ℕ :=
  if 1 ≤ u ∧ u < Z then u - 1
  else if Z < u then Z - 1 + (if tb ≤ u then u - tb else u + (r - 1 - Z) - tb)
  else if u = 0 then r - 2 else r - 1
lemma nuN_lt {r Z u : ℕ} (hr : 2 ≤ r) (hZ : Z < r) (hu : u < r) : nuN r Z u < r := by
  unfold nuN; split_ifs <;> omega
lemma nuN_inj {r Z a b : ℕ} (hZ0 : Z ≠ 0) (hZ : Z < r) (ha : a < r) (hb : b < r)
    (h : nuN r Z a = nuN r Z b) : a = b := by
  unfold nuN at h; split_ifs at h <;> omega
lemma oN_lt {r Z tb u : ℕ} (hZ1 : 1 ≤ Z) (htb : Z < tb) (htbr : tb < r) (hu : u < r) :
    oN r Z tb u < r := by
  unfold oN; split_ifs <;> omega
lemma oN_inj {r Z tb a b : ℕ} (hZ1 : 1 ≤ Z) (htb : Z < tb) (htbr : tb < r) (ha : a < r) (hb : b < r)
    (h : oN r Z tb a = oN r Z tb b) : a = b := by
  unfold oN at h; split_ifs at h <;> omega
lemma U_cases {r Z tb u : ℕ} (hZ1 : 1 ≤ Z) (htb : Z < tb) (htbr : tb < r) (hu : u < r)
    (h : ¬ (nuN r Z u = u ∨ oN r Z tb u < oN r Z tb (nuN r Z u))) :
    u = Z ∨ (u + 1 = Z ∧ 3 ≤ Z) ∨ (u = (if tb = Z + 1 then r - 1 else tb - 1) ∧ Z + 3 ≤ r) := by
  unfold nuN oN at h
  split_ifs at h ⊢ <;> omega
lemma nxt_of_val {r : ℕ} (t u : Fin r) (h : (if t.val + 1 = r then 0 else t.val + 1) = u.val) :
    nxt t = u := Fin.ext (by rw [nxt_val]; exact h)
def nuS {r : ℕ} (hr : 2 ≤ r) (Z : Fin r) (u : Fin r) : Fin r :=
  ⟨nuN r Z.val u.val, nuN_lt hr Z.isLt u.isLt⟩
def nuP {r : ℕ} (hr : 2 ≤ r) (Z : Fin r) (hZ0 : Z.val ≠ 0) : Equiv.Perm (Fin r) :=
  Equiv.ofBijective (nuS hr Z) (𝓨.mp                              (fun a b h =>
    Fin.ext (nuN_inj hZ0 Z.isLt a.isLt b.isLt (congrArg Fin.val h))))
lemma nuP_val {r : ℕ} (hr : 2 ≤ r) (Z : Fin r) (hZ0 : Z.val ≠ 0) (u : Fin r) :
    (nuP hr Z hZ0 u).val = nuN r Z.val u.val := rfl
def oP {r : ℕ} (Z tb : Fin r) (hZ1 : 1 ≤ Z.val) (htb : Z.val < tb.val) : Equiv.Perm (Fin r) :=
  Equiv.ofBijective (fun u => ⟨oN r Z.val tb.val u.val, oN_lt hZ1 htb tb.isLt u.isLt⟩)
    (𝓨.mp                              (fun a b h =>
      Fin.ext (oN_inj hZ1 htb tb.isLt a.isLt b.isLt (congrArg Fin.val h))))
lemma oP_val {r : ℕ} (Z tb : Fin r) (hZ1 : 1 ≤ Z.val) (htb : Z.val < tb.val) (u : Fin r) :
    (oP Z tb hZ1 htb u).val = oN r Z.val tb.val u.val := rfl
lemma mirror_ends (Z : Fin w.length)
    (hZ : ∀ i : Fin (len (w.get ⟨0, h0⟩)), (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1 = Z)
    (hpos : ∀ i : Fin (len (w.get ⟨0, h0⟩)), (rowP hbal σ ⟨⟨0, h0⟩, i⟩).2.val = i.val)
    (hRC : ∀ i : Fin (len (w.get ⟨0, h0⟩)), rowP hbal σ ⟨⟨0, h0⟩, i⟩ = colP hbal τ ⟨⟨0, h0⟩, i⟩)
    (hlZ : len (w.get Z) = len (w.get ⟨0, h0⟩))
    {f : V (wnet w) → Fin N} (hf : f ∈ sol (wpair hbal σ τ) N) (s : Bool) (e : Fin 2) :
    f (Sum.inr (⟨0, h0⟩, s, e)) = f (Sum.inr (Z, s, e)) := by
  have hlen := len_pos (w.get ⟨0, h0⟩)
  cases s
  · have := Net.sol_row (wpair hbal σ τ) hf ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩ e
    have hr1 : rowV (wnet w) ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩ e = Sum.inr (⟨0, h0⟩, false, e) :=
      rowV_first _ _ rfl
    have hr2 : rowV (wnet w) ((wpair hbal σ τ).rowP ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩) e =
        Sum.inr (Z, false, e) := by
      show rowV (wnet w) (rowP hbal σ ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩) e = _
      rw [bx_ext (y := ⟨Z, ⟨0, by omega⟩⟩) (hZ _) (hpos _)]
      exact rowV_first _ _ rfl
    rw [hr1, hr2] at this
    exact this
  · have hl1 : len (w.get ⟨0, h0⟩) - 1 < len (w.get ⟨0, h0⟩) := by omega
    have := Net.sol_col (wpair hbal σ τ) hf ⟨⟨0, h0⟩, ⟨_, hl1⟩⟩ e
    have hc1 : colV (wnet w) ⟨⟨0, h0⟩, ⟨_, hl1⟩⟩ e = Sum.inr (⟨0, h0⟩, true, e) :=
      colV_last _ _ (by show len (w.get ⟨0, h0⟩) - 1 + 1 = len (w.get ⟨0, h0⟩); omega)
    have hc2 : colV (wnet w) ((wpair hbal σ τ).colP ⟨⟨0, h0⟩, ⟨_, hl1⟩⟩) e =
        Sum.inr (Z, true, e) := by
      show colV (wnet w) (colP hbal τ ⟨⟨0, h0⟩, ⟨_, hl1⟩⟩) e = _
      rw [← hRC, bx_ext (y := ⟨Z, ⟨len (w.get ⟨0, h0⟩) - 1, by omega⟩⟩) (hZ _) (hpos _)]
      exact colV_last _ _ (by show len (w.get ⟨0, h0⟩) - 1 + 1 = len (w.get Z); omega)
    rw [hc1, hc2] at this
    exact this
theorem sol_sub_V (hr : 2 ≤ w.length) (Z : Fin w.length) (hZ0 : Z.val ≠ 0)
    (o : Equiv.Perm (Fin w.length))
    (hZ : ∀ i : Fin (len (w.get ⟨0, h0⟩)), (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1 = Z)
    (hpos : ∀ i : Fin (len (w.get ⟨0, h0⟩)), (rowP hbal σ ⟨⟨0, h0⟩, i⟩).2.val = i.val)
    (hRC : ∀ i : Fin (len (w.get ⟨0, h0⟩)), rowP hbal σ ⟨⟨0, h0⟩, i⟩ = colP hbal τ ⟨⟨0, h0⟩, i⟩)
    (hlZ : len (w.get Z) = len (w.get ⟨0, h0⟩))
    (hk : (w.get ⟨0, h0⟩).1 ≠ 0) (hZk : (w.get Z).1 ≠ 0)
    (hadj : (w.get ⟨0, h0⟩).2 ≠ (w.get Z).2) :
    sol (wpair hbal σ τ) N ⊆ sol (wpairV hbal σ τ (nuP hr Z hZ0) o) N := by
  intro f hf
  have hf : f ∈ sol (wpair hbal σ τ) N := hf
  have mends := mirror_ends hbal σ τ h0 Z hZ hpos hRC hlZ hf
  obtain ⟨hgl, hrow, hcol⟩ := Net.mem_sol.mp hf
  refine Net.mem_sol.mpr ⟨?_, hrow, hcol⟩
  have hw : ∀ u l, f (Sum.inr (rslot w u l)) = f (Sum.inr (lslot w (nxt u) l)) := fun u l => by
    have := hgl (rslot w u l)
    rwa [show (wnet w).gl (rslot w u l) = lslot w (nxt u) l from wgl_rslot u l] at this
  have m1 : ∀ l, f (Sum.inr (rslot w ⟨0, h0⟩ l)) = f (Sum.inr (lslot w Z l)) := fun l => by
    have a1 : rslot w ⟨0, h0⟩ l = (⟨0, h0⟩, (rslot w ⟨0, h0⟩ l).2) :=
      Prod.ext (rslot_fst _ _) rfl
    have a2 : lslot w Z l = (Z, (rslot w ⟨0, h0⟩ l).2) :=
      Prod.ext (lslot_fst _ _) (slot_pair hk hZk hadj l).1.symm
    rw [a2, a1]
    exact mends _ _
  have m2 : ∀ l, f (Sum.inr (rslot w Z l)) = f (Sum.inr (lslot w ⟨0, h0⟩ l)) := fun l => by
    have a1 : lslot w ⟨0, h0⟩ l = (⟨0, h0⟩, (lslot w ⟨0, h0⟩ l).2) :=
      Prod.ext (lslot_fst _ _) rfl
    have a2 : rslot w Z l = (Z, (lslot w ⟨0, h0⟩ l).2) :=
      Prod.ext (rslot_fst _ _) (slot_pair hk hZk hadj l).2.symm
    rw [a2, a1]
    exact (mends _ _).symm
  have hZr := Z.isLt
  have key : ∀ u l, f (Sum.inr (rslot w u l)) = f (Sum.inr (lslot w (nuP hr Z hZ0 u) l)) := by
    intro u l
    have hu := u.isLt
    by_cases c0 : u.val = 0
    · have e1 : u = ⟨0, h0⟩ := Fin.ext c0
      have e2 : nuP hr Z hZ0 u = Z := Fin.ext (by rw [nuP_val]; unfold nuN; rw [if_pos c0])
      rw [e2, e1]
      exact m1 l
    by_cases cZ : u.val = Z.val
    · have e1 : u = Z := Fin.ext cZ
      have e2 : nuP hr Z hZ0 u = ⟨0, h0⟩ :=
        Fin.ext (by rw [nuP_val]; unfold nuN; rw [if_neg c0, if_pos cZ])
      rw [e2, e1]
      exact m2 l
    by_cases cA : u.val + 1 = Z.val
    · have e2 : nuP hr Z hZ0 u = ⟨1, hr⟩ :=
        Fin.ext (by rw [nuP_val]; unfold nuN; rw [if_neg c0, if_neg cZ, if_pos cA])
      have e3 : nxt u = Z := nxt_of_val _ _ (by split_ifs <;> omega)
      have e4 : nxt (⟨0, h0⟩ : Fin w.length) = ⟨1, hr⟩ := nxt_of_val _ _ (by
        show (if 0 + 1 = w.length then 0 else 0 + 1) = 1
        split_ifs <;> omega)
      rw [e2, hw, e3, ← m1, hw, e4]
    by_cases cB : u.val + 1 = w.length
    · have e2 : nuP hr Z hZ0 u = nxt Z := Fin.ext (by
        rw [nuP_val, nxt_val]; unfold nuN; rw [if_neg c0, if_neg cZ, if_neg cA, if_pos cB]
        split_ifs <;> omega)
      have e3 : nxt u = ⟨0, h0⟩ := nxt_of_val _ _ (by
        show (if u.val + 1 = w.length then 0 else u.val + 1) = 0
        rw [if_pos cB])
      rw [e2, hw, e3, ← m2, hw]
    · have e2 : nuP hr Z hZ0 u = nxt u := Fin.ext (by
        rw [nuP_val, nxt_val]; unfold nuN; rw [if_neg c0, if_neg cZ, if_neg cA, if_neg cB, if_neg cB])
      rw [e2]
      exact hw u l
  have key2 : ∀ y : Fin w.length × Bool × Fin 2,
      f (Sum.inr y) = f (Sum.inr (wglV w (nuP hr Z hZ0) y)) := by
    intro y
    rcases slot_cases (w := w) y with ⟨_, hy⟩ | ⟨_, hy⟩
    · rw [hy, wglV_lslot]
      have := key ((nuP hr Z hZ0).symm y.1) (cls w y).2
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    · rw [hy, wglV_rslot]
      exact key _ _
  intro x
  exact key2 x
lemma nuN_cases (r Z u : ℕ) :
    (u = 0 ∧ nuN r Z u = Z) ∨ (u ≠ 0 ∧ u = Z ∧ nuN r Z u = 0) ∨
      (u ≠ 0 ∧ u ≠ Z ∧ u + 1 = Z ∧ nuN r Z u = 1) ∨
      (u ≠ 0 ∧ u ≠ Z ∧ u + 1 ≠ Z ∧ u + 1 = r ∧ nuN r Z u = Z + 1) ∨
      (u ≠ 0 ∧ u ≠ Z ∧ u + 1 ≠ Z ∧ u + 1 ≠ r ∧ nuN r Z u = u + 1) := by
  unfold nuN; split_ifs <;> omega
lemma hb1N {r Z tb : ℕ} (hZ1 : 1 ≤ Z) (htb : Z < tb) (htbr : tb < r) (hr3 : Z + 3 ≤ r) :
    oN r Z tb tb < oN r Z tb (nuN r Z tb) := by
  rcases nuN_cases r Z tb with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ |
    ⟨h1, h2, h3, h4, h5⟩
  · omega
  · omega
  · omega
  · rw [h5]; unfold oN; split_ifs <;> omega
  · rw [h5]; unfold oN; split_ifs <;> omega
lemma hb2N {r Z tb y : ℕ} (hZ1 : 1 ≤ Z) (htb : Z < tb) (htbr : tb < r) (hr3 : Z + 3 ≤ r)
    (hy : y < r) (hν : nuN r Z y = tb) : oN r Z tb tb < oN r Z tb y := by
  rcases nuN_cases r Z y with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ |
    ⟨h1, h2, h3, h4, h5⟩
  · omega
  · omega
  · omega
  · rw [h5] at hν; unfold oN; split_ifs <;> omega
  · rw [h5] at hν; unfold oN; split_ifs <;> omega
lemma oN_0 {r Z tb : ℕ} (hZ1 : 1 ≤ Z) : oN r Z tb 0 = r - 2 := by
  unfold oN; split_ifs <;> omega
lemma oN_Z {r Z tb : ℕ} (hZ1 : 1 ≤ Z) : oN r Z tb Z = r - 1 := by
  unfold oN; split_ifs <;> omega
set_option maxHeartbeats 1000000 in
theorem step6 (hr : 2 ≤ w.length) (hN : 1 ≤ N) (Z : Fin w.length)
    (hZ : ∀ i : Fin (len (w.get ⟨0, h0⟩)), (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1 = Z)
    (hpos : ∀ i : Fin (len (w.get ⟨0, h0⟩)), (rowP hbal σ ⟨⟨0, h0⟩, i⟩).2.val = i.val)
    (hRC : ∀ i : Fin (len (w.get ⟨0, h0⟩)), rowP hbal σ ⟨⟨0, h0⟩, i⟩ = colP hbal τ ⟨⟨0, h0⟩, i⟩)
    (hlZ : len (w.get Z) = len (w.get ⟨0, h0⟩))
    (hk : (w.get ⟨0, h0⟩).1 ≠ 0) (hZk : (w.get Z).1 ≠ 0)
    (hadj : (w.get ⟨0, h0⟩).2 ≠ (w.get Z).2)
    (b : Bx w) (hbB : Z.val < b.1.val)
    (hbA : (1 ≤ (rowP hbal σ b).1.val ∧ (rowP hbal σ b).1.val < Z.val) ∨
      (1 ≤ (colP hbal τ b).1.val ∧ (colP hbal τ b).1.val < Z.val)) :
    small N w hbal σ τ := by
  classical
  have hZ2 : 2 ≤ Z.val := by rcases hbA with h | h <;> omega
  have hZ0 : Z.val ≠ 0 := by omega
  have hZ1 : 1 ≤ Z.val := by omega
  have hbr := b.1.isLt
  have hZr := Z.isLt
  have hr4 : 4 ≤ w.length := by omega
  have hS : sol (wpair hbal σ τ) N ⊆ sol (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) N :=
    sol_sub_V hbal σ τ h0 hr Z hZ0 _ hZ hpos hRC hlZ hk hZk hadj
  have olt : ∀ x y : Fin w.length, oN w.length Z.val b.1.val x.val < oN w.length Z.val b.1.val y.val →
      (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)).o x < (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)).o y :=
    fun x y h => h
  have rkout : ∀ x y : Fin w.length × Bool × Fin 2,
      oN w.length Z.val b.1.val y.1.val < oN w.length Z.val b.1.val x.1.val →
      Net.rk (Sum.inr y : V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))) <
        Net.rk (Sum.inr x : V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))) := by
    intro x y h
    have h1 := (rk_lo_outer (G := wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) y y.1 rfl).2
    have h2 := (rk_lo_outer (G := wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) x x.1 rfl).1
    have h3 := start_add_le (G := wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) (olt _ _ h)
    omega
  have hnc0 : ∀ j, ¬ Net.closedN (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) ⟨0, h0⟩ j := by
    rintro j ⟨hj, hcl⟩
    have h1 : oN w.length Z.val b.1.val (rowP hbal σ ⟨⟨0, h0⟩, ⟨j, hj⟩⟩).1.val <
        oN w.length Z.val b.1.val 0 := hcl.1
    rw [hZ ⟨j, hj⟩, oN_Z hZ1, oN_0 hZ1] at h1
    omega
  have hνz : nuP hr Z hZ0 ⟨0, h0⟩ = Z := Fin.ext (by rw [nuP_val]; unfold nuN; simp)
  have hνZ : (nuP hr Z hZ0).symm ⟨0, h0⟩ = Z := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by rw [nuP_val]; unfold nuN; rw [if_neg hZ0, if_pos rfl])
  have o0Z : oN w.length Z.val b.1.val 0 < oN w.length Z.val b.1.val Z.val := by
    rw [oN_Z hZ1, oN_0 hZ1]; omega
  have newR : ∀ l, isNew (G := wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) (rslot w ⟨0, h0⟩ l) := by
    intro l
    apply isNew_of_lt
    show (oP Z b.1 hZ1 hbB) (rslot w ⟨0, h0⟩ l).1 <
      (oP Z b.1 hZ1 hbB) (wglV w (nuP hr Z hZ0) (rslot w ⟨0, h0⟩ l)).1
    rw [wglV_rslot, rslot_fst, lslot_fst, hνz]
    exact o0Z
  have newL : ∀ l, isNew (G := wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) (lslot w ⟨0, h0⟩ l) := by
    intro l
    apply isNew_of_lt
    show (oP Z b.1 hZ1 hbB) (lslot w ⟨0, h0⟩ l).1 <
      (oP Z b.1 hZ1 hbB) (wglV w (nuP hr Z hZ0) (lslot w ⟨0, h0⟩ l)).1
    rw [wglV_lslot, rslot_fst, lslot_fst, hνZ]
    exact o0Z
  have hnxt0 : nxt (⟨0, h0⟩ : Fin w.length) = ⟨1, hr⟩ := nxt_of_val _ _ (by
    show (if 0 + 1 = w.length then 0 else 0 + 1) = 1
    split_ifs <;> omega)
  have hprv0 : prv (⟨0, h0⟩ : Fin w.length) = ⟨w.length - 1, by omega⟩ := Fin.ext (by simp [prv])
  have o10 : oN w.length Z.val b.1.val 1 < oN w.length Z.val b.1.val 0 := by
    rw [oN_0 hZ1]; unfold oN; split_ifs <;> omega
  have ol0 : oN w.length Z.val b.1.val (w.length - 1) < oN w.length Z.val b.1.val 0 := by
    rw [oN_0 hZ1]; unfold oN; split_ifs <;> omega
  set D : Finset (V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))) :=
    {(Sum.inr (rslot w ⟨0, h0⟩ 0) : V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))),
      (Sum.inr (rslot w ⟨0, h0⟩ 1) : V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))),
      (Sum.inr (lslot w ⟨0, h0⟩ 0) : V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))),
      (Sum.inr (lslot w ⟨0, h0⟩ 1) : V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)))} with hD
  have hDc : D.card = 4 := by
    rw [hD, 𝓬                           , 𝓬                           , 𝓱               ]
    · intro h; exact lslot_inj _ (Sum.inr_injective h)
    · simp only [𝒶                , 𝒵                   , not_or]
      exact ⟨fun h => lslot_ne_rslot _ _ _ _ (Sum.inr_injective h).symm,
        fun h => lslot_ne_rslot _ _ _ _ (Sum.inr_injective h).symm⟩
    · simp only [𝒶                , 𝒵                   , not_or]
      exact ⟨fun h => rslot_inj _ (Sum.inr_injective h),
        fun h => lslot_ne_rslot _ _ _ _ (Sum.inr_injective h).symm,
        fun h => lslot_ne_rslot _ _ _ _ (Sum.inr_injective h).symm⟩
  have hDg : ∀ v ∈ D, free (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) v ∧
      ∃ u : V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)), Net.rk u < Net.rk v ∧ ∀ f ∈ sol (wpair hbal σ τ) N, f v = f u := by
    intro v hv
    rw [hD] at hv
    simp only [𝒶                , 𝒵                   ] at hv
    have gR : ∀ l, free (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))
        (Sum.inr (rslot w ⟨0, h0⟩ l)) ∧ ∃ u : V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)), Net.rk u < Net.rk (Sum.inr (rslot w ⟨0, h0⟩ l) :
          V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))) ∧
        ∀ f ∈ sol (wpair hbal σ τ) N, f (Sum.inr (rslot w ⟨0, h0⟩ l)) = f u := by
      intro l
      refine ⟨free_outer2 _ _ ⟨0, h0⟩ (rslot_fst _ _) hnc0 (newR l),
        Sum.inr (lslot w ⟨1, hr⟩ l), rkout _ _ ?_, fun f hf => ?_⟩
      · rw [rslot_fst, lslot_fst]; exact o10
      · have := sol_gl (wpair hbal σ τ) hf (rslot w ⟨0, h0⟩ l)
        rw [show (wnet w).gl (rslot w ⟨0, h0⟩ l) = lslot w (nxt ⟨0, h0⟩) l from wgl_rslot _ _,
          hnxt0] at this
        exact this
    have gL : ∀ l, free (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))
        (Sum.inr (lslot w ⟨0, h0⟩ l)) ∧ ∃ u : V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)), Net.rk u < Net.rk (Sum.inr (lslot w ⟨0, h0⟩ l) :
          V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))) ∧
        ∀ f ∈ sol (wpair hbal σ τ) N, f (Sum.inr (lslot w ⟨0, h0⟩ l)) = f u := by
      intro l
      refine ⟨free_outer2 _ _ ⟨0, h0⟩ (lslot_fst _ _) hnc0 (newL l),
        Sum.inr (rslot w ⟨w.length - 1, by omega⟩ l), rkout _ _ ?_, fun f hf => ?_⟩
      · rw [rslot_fst, lslot_fst]; exact ol0
      · have := sol_gl (wpair hbal σ τ) hf (lslot w ⟨0, h0⟩ l)
        rw [show (wnet w).gl (lslot w ⟨0, h0⟩ l) = rslot w (prv ⟨0, h0⟩) l from wgl_lslot _ _,
          hprv0] at this
        exact this
    rcases hv with rfl | rfl | rfl | rfl
    · exact gR 0
    · exact gR 1
    · exact gL 0
    · exact gL 1
  have hU : ∀ u ∈ 𝒢.filter           (fun u : Fin w.length =>
      ¬ (nuP hr Z hZ0 u = u ∨ oP Z b.1 hZ1 hbB u < oP Z b.1 hZ1 hbB (nuP hr Z hZ0 u))),
      u.val = Z.val ∨ (u.val + 1 = Z.val ∧ 3 ≤ Z.val) ∨
        (u.val = (if b.1.val = Z.val + 1 then w.length - 1 else b.1.val - 1) ∧ Z.val + 3 ≤ w.length) := by
    intro u hu
    simp only [𝒞                , 𝒥              , true_and] at hu
    refine U_cases hZ1 hbB b.1.isLt u.isLt (fun h => hu ?_)
    rcases h with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr h
  set U := 𝒢.filter           (fun u : Fin w.length =>
      ¬ (nuP hr Z hZ0 u = u ∨ oP Z b.1 hZ1 hbB u < oP Z b.1 hZ1 hbB (nuP hr Z hZ0 u))) with hUdef
  have hloss := loss_leV (w := w) (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)
  rw [← hUdef] at hloss
  have hBx : 𝒜            (Net.Bx (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))) =
      2 * 𝒜            (BU w) := card_Bx_eq hbal
  have hBlk : 𝒜            (Blk (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))) =
      𝒜            (Blk (wpair hbal σ τ)) := rfl
  have hcyc := card_cycles_le_blk hbal σ τ
  set aL : Fin w.length := ⟨Z.val - 1, by omega⟩ with haL
  set bL : Fin w.length := ⟨if b.1.val = Z.val + 1 then w.length - 1 else b.1.val - 1,
    by split_ifs <;> omega⟩ with hbL
  by_cases hbig : 3 ≤ Z.val ∧ Z.val + 3 ≤ w.length
  ·
    have hU3 : U.card ≤ 3 := by
      have hsub : U ⊆ {Z, aL, bL} := by
        intro u hu
        simp only [𝒶                , 𝒵                   ]
        rcases hU u hu with h | ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext (by simp only [haL]; omega)))
        · exact Or.inr (Or.inr (Fin.ext (by simp only [hbL]; exact h)))
      exact (𝒷                   hsub).trans ō                   
    have hb1 : oP Z b.1 hZ1 hbB b.1 < oP Z b.1 hZ1 hbB (nuP hr Z hZ0 b.1) := by
      rw [Fin.lt_def, oP_val, oP_val, nuP_val]
      exact hb1N hZ1 hbB hbr hbig.2
    have hb2 : oP Z b.1 hZ1 hbB b.1 < oP Z b.1 hZ1 hbB ((nuP hr Z hZ0).symm b.1) := by
      have hy := ((nuP hr Z hZ0).symm b.1).isLt
      have hν : nuN w.length Z.val ((nuP hr Z hZ0).symm b.1).val = b.1.val := by
        rw [← nuP_val hr Z hZ0, Equiv.apply_symm_apply]
      rw [Fin.lt_def, oP_val, oP_val]
      exact hb2N hZ1 hbB hbr hbig.2 hy hν
    have hbnew := all_new_V (w := w) (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB) b.1 hb1 hb2
    by_cases hcl : ∃ i, Net.closedN (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) b.1 i
    · obtain ⟨i, hi⟩ := hcl
      have h := net_bound_gain_strict (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) hN _ hS
        D hDg b.1 (strict_of_four (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) b.1 hbnew i hi)
      refine h.trans (𝒽                    hN ?_)
      rw [hDc]
      show _ ≤ 2 + 4 * 𝒜            (BU w) -
        2 * 𝒜            (Quotient (Equiv.Perm.SameCycle.setoid (σ⁻¹ * τ))) - 1
      omega
    · push Not at hcl
      have hlo0 : ∀ v ∈ D, 4 * Net.start (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) ⟨0, h0⟩ ≤ Net.rk v := by
        intro v hv
        rw [hD] at hv
        simp only [𝒶                , 𝒵                   ] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact (rk_lo_outer _ ⟨0, h0⟩ (rslot_fst _ _)).1
        · exact (rk_lo_outer _ ⟨0, h0⟩ (rslot_fst _ _)).1
        · exact (rk_lo_outer _ ⟨0, h0⟩ (lslot_fst _ _)).1
        · exact (rk_lo_outer _ ⟨0, h0⟩ (lslot_fst _ _)).1
      have hst : Net.start (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) b.1 +
          (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)).len b.1 ≤
          Net.start (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) ⟨0, h0⟩ :=
        start_add_le (olt _ _ (by
          show oN w.length Z.val b.1.val b.1.val < oN w.length Z.val b.1.val 0
          rw [oN_0 hZ1]; unfold oN; split_ifs <;> omega))
      obtain ⟨v5, u5, hv5D, hv5f, hu5, heq5⟩ : ∃ (v : V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))) (u : V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))), v ∉ D ∧
          free (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) v ∧ Net.rk u < Net.rk v ∧
          ∀ f ∈ sol (wpair hbal σ τ) N, f v = f u := by
        rcases hbA with hA | hA
        · have hlt : (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)).o (rowP hbal σ b).1 <
              (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)).o b.1 :=
            olt _ _ (by unfold oN; split_ifs <;> omega)
          refine ⟨rowV (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) b 0,
            rowV (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) (rowP hbal σ b) 0, fun hm => ?_,
            free_rowV (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) b 0 (hcl _) (fun _ => hcl _) (fun _ => hbnew _ _), ?_,
            fun f hf => Net.sol_row (wpair hbal σ τ) hf b 0⟩
          · have h1 := hlo0 _ hm
            have h2 := rk_rowV_hi (G := wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) b 0
            omega
          · have h1 := rk_rowV_lt (G := wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))
              (b := rowP hbal σ b) (t := b.1) hlt 0
            have h2 := rk_rowV_lo (G := wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) b 0
            omega
        · have hlt : (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)).o (colP hbal τ b).1 <
              (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)).o b.1 :=
            olt _ _ (by unfold oN; split_ifs <;> omega)
          refine ⟨colV (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) b 0,
            colV (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) (colP hbal τ b) 0, fun hm => ?_,
            free_colV (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) b 0 (hcl _) (fun _ => hcl _) (fun _ => hbnew _ _), ?_,
            fun f hf => Net.sol_col (wpair hbal σ τ) hf b 0⟩
          · have h1 := hlo0 _ hm
            have h2 := rk_colV_hi (G := wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) b 0
            omega
          · have h1 := rk_colV_lt (G := wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB))
              (b := colP hbal τ b) (t := b.1) hlt 0
            have h2 := rk_colV_lo (G := wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) b 0
            omega
      have hD5 : ∀ v ∈ insert v5 D, free (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) v ∧
          ∃ u : V (wnetV w (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)), Net.rk u < Net.rk v ∧ ∀ f ∈ sol (wpair hbal σ τ) N, f v = f u := by
        intro v hv
        rcases 𝒶.mp                 hv with rfl | hv
        · exact ⟨hv5f, u5, hu5, heq5⟩
        · exact hDg v hv
      have h := net_bound_gain (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) hN _ hS
        (insert v5 D) hD5
      rw [𝓬                            hv5D, hDc] at h
      refine h.trans (𝒽                    hN ?_)
      show _ ≤ 2 + 4 * 𝒜            (BU w) -
        2 * 𝒜            (Quotient (Equiv.Perm.SameCycle.setoid (σ⁻¹ * τ))) - 1
      omega
  · have hU2 : U.card ≤ 2 := by
      by_cases h3 : 3 ≤ Z.val
      · have hsub : U ⊆ {Z, aL} := by
          intro u hu
          simp only [𝒶                , 𝒵                   ]
          rcases hU u hu with h | ⟨h, -⟩ | ⟨-, h⟩
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext (by simp only [haL]; omega))
          · exact absurd ⟨h3, h⟩ hbig
        exact (𝒷                   hsub).trans 𝕹                 
      · have hsub : U ⊆ {Z, bL} := by
          intro u hu
          simp only [𝒶                , 𝒵                   ]
          rcases hU u hu with h | ⟨-, h⟩ | ⟨h, -⟩
          · exact Or.inl (Fin.ext h)
          · exact absurd h h3
          · exact Or.inr (Fin.ext (by simp only [hbL]; exact h))
        exact (𝒷                   hsub).trans 𝕹                 
    have h := net_bound_gain (wpairV hbal σ τ (nuP hr Z hZ0) (oP Z b.1 hZ1 hbB)) hN _ hS D hDg
    rw [hDc] at h
    refine h.trans (𝒽                    hN ?_)
    show _ ≤ 2 + 4 * 𝒜            (BU w) -
      2 * 𝒜            (Quotient (Equiv.Perm.SameCycle.setoid (σ⁻¹ * τ))) - 1
    omega
end First
end
end OMA.Box
end
section
namespace OMA.Box
noncomputable section
open OMA.Net
structure Sub (u w : List Letter) where
  c : ℕ
  hlen : u.length + c ≤ w.length
  hget : ∀ s : Fin u.length, u.get s = w.get ⟨s.val + c, by have := s.isLt; omega⟩
namespace Sub
variable {u w : List Letter} (S : Sub u w)
def letter (s : Fin u.length) : Fin w.length :=
  ⟨s.val + S.c, by have := s.isLt; have := S.hlen; omega⟩
lemma letter_val (s : Fin u.length) : (S.letter s).val = s.val + S.c := rfl
lemma get_letter (s : Fin u.length) : w.get (S.letter s) = u.get s := (S.hget s).symm
lemma len_eq (s : Fin u.length) : len (u.get s) = len (w.get (S.letter s)) := by
  rw [S.get_letter]
def box (b : Bx u) : Bx w := ⟨S.letter b.1, Fin.cast (S.len_eq b.1) b.2⟩
lemma box_fst (b : Bx u) : (S.box b).1 = S.letter b.1 := rfl
lemma box_snd (b : Bx u) : (S.box b).2.val = b.2.val := rfl
lemma box_inj : 𝒾                  S.box := by
  rintro ⟨s, i⟩ ⟨s', i'⟩ h
  have h1 : s = s' := Fin.ext (by
    have := congrArg (fun b : Bx w => b.1.val) h
    simp only [box, letter] at this
    omega)
  subst h1
  have h2 := congrArg (fun b : Bx w => b.2.val) h
  simp only [box, Fin.coe_cast] at h2
  exact congrArg (Sigma.mk s) (Fin.ext h2)
lemma adj_box (b : Bx u) : (w.get (S.box b).1).2 = (u.get b.1).2 := by
  rw [box_fst, S.get_letter]
def unbox (b : Bx w) (h1 : S.c ≤ b.1.val) (h2 : b.1.val < S.c + u.length) : Bx u :=
  ⟨⟨b.1.val - S.c, by omega⟩, Fin.cast (by
    rw [S.len_eq]
    congr 2
    exact Fin.ext (by simp only [letter_val]; omega)) b.2⟩
lemma box_unbox (b : Bx w) (h1 : S.c ≤ b.1.val) (h2 : b.1.val < S.c + u.length) :
    S.box (S.unbox b h1 h2) = b := by
  apply bx_ext
  · exact Fin.ext (by simp only [box_fst, letter_val, unbox]; omega)
  · rfl
lemma unbox_box (b : Bx u) (h1 : S.c ≤ (S.box b).1.val) (h2 : (S.box b).1.val < S.c + u.length) :
    S.unbox (S.box b) h1 h2 = b :=
  S.box_inj (S.box_unbox _ h1 h2)
def var : V (wnet u) → V (wnet w)
  | Sum.inl (⟨s, j⟩, e) => Sum.inl (⟨S.letter s, Fin.cast (by
      show len (u.get s) - 1 = len (w.get (S.letter s)) - 1
      exact congrArg (fun n => n - 1) (S.len_eq s)) j⟩, e)
  | Sum.inr (s, sd, e) => Sum.inr (S.letter s, sd, e)
lemma var_rowV (b : Bx u) (e : Fin 2) :
    S.var (rowV (wnet u) b e) = rowV (wnet w) (S.box b) e := by
  obtain ⟨s, i⟩ := b
  unfold rowV
  by_cases h : i.val = 0
  · rw [dif_pos h, dif_pos (show (S.box ⟨s, i⟩).2.val = 0 from h)]
    rfl
  · rw [dif_neg h, dif_neg (show ¬ (S.box ⟨s, i⟩).2.val = 0 from h)]
    rfl
lemma var_colV (b : Bx u) (e : Fin 2) :
    S.var (colV (wnet u) b e) = colV (wnet w) (S.box b) e := by
  obtain ⟨s, i⟩ := b
  unfold colV
  have hl : (wnet w).len (S.box ⟨s, i⟩).1 = (wnet u).len s := by
    show len (w.get (S.letter s)) = len (u.get s)
    rw [S.len_eq]
  by_cases h : i.val + 1 = (wnet u).len s
  · rw [dif_pos h, dif_pos (show (S.box ⟨s, i⟩).2.val + 1 = (wnet w).len (S.box ⟨s, i⟩).1 by
      rw [hl]; exact h)]
    rfl
  · rw [dif_neg h, dif_neg (show ¬ (S.box ⟨s, i⟩).2.val + 1 = (wnet w).len (S.box ⟨s, i⟩).1 by
      rw [hl]; exact h)]
    rfl
lemma var_rslot (s : Fin u.length) (l : Fin 2) :
    S.var (Sum.inr (rslot u s l)) = Sum.inr (rslot w (S.letter s) l) := by
  unfold rslot
  rw [S.get_letter]
  split_ifs <;> rfl
lemma var_lslot (s : Fin u.length) (l : Fin 2) :
    S.var (Sum.inr (lslot u s l)) = Sum.inr (lslot w (S.letter s) l) := by
  unfold lslot
  rw [S.get_letter]
  split_ifs <;> rfl
theorem sol_restrict {N : ℕ} (hu : 0 < u.length) (Pu : Pairing (wnet u)) (Pw : Pairing (wnet w))
    (hrow : ∀ b, Pw.rowP (S.box b) = S.box (Pu.rowP b))
    (hcol : ∀ b, Pw.colP (S.box b) = S.box (Pu.colP b))
    (hin : ∀ (s : Fin u.length) (hs : s.val + 1 < u.length), nxt (S.letter s) =
      S.letter ⟨s.val + 1, hs⟩)
    {f : V (wnet w) → Fin N} (hf : f ∈ sol Pw N)
    (hwrap : ∀ l, f (Sum.inr (rslot w (S.letter ⟨u.length - 1, by omega⟩) l)) =
      f (Sum.inr (lslot w (S.letter ⟨0, hu⟩) l))) :
    (f ∘ S.var) ∈ sol Pu N := by
  obtain ⟨hgl, hr, hc⟩ := Net.mem_sol.mp hf
  have hR : ∀ (s : Fin u.length) (l : Fin 2),
      f (S.var (Sum.inr (rslot u s l))) = f (S.var (Sum.inr (lslot u (nxt s) l))) := by
    intro s l
    have hsl := s.isLt
    rw [S.var_rslot, S.var_lslot]
    by_cases hs : s.val + 1 < u.length
    · have e1 : nxt s = ⟨s.val + 1, hs⟩ := Fin.ext (by rw [nxt_val, if_neg (by omega)])
      rw [e1, ← hin s hs]
      have := hgl (rslot w (S.letter s) l)
      rwa [show (wnet w).gl (rslot w (S.letter s) l) = lslot w (nxt (S.letter s)) l from
        wgl_rslot _ _] at this
    · have e1 : nxt s = ⟨0, hu⟩ := Fin.ext (by rw [nxt_val, if_pos (by omega)])
      have e2 : s = ⟨u.length - 1, by omega⟩ := Fin.ext (by show s.val = u.length - 1; omega)
      rw [e1, e2]
      exact hwrap l
  have key2 : ∀ y : Fin u.length × Bool × Fin 2,
      f (S.var (Sum.inr y)) = f (S.var (Sum.inr (wgl u y))) := by
    intro y
    rcases slot_cases (w := u) y with ⟨_, hy⟩ | ⟨_, hy⟩
    · rw [hy, wgl_lslot]
      have := hR (prv y.1) (cls u y).2
      rw [nxt_prv] at this
      exact this.symm
    · rw [hy, wgl_rslot]
      exact hR _ _
  refine Net.mem_sol.mpr ⟨fun x => key2 x, fun b e => ?_, fun b e => ?_⟩
  · show f (S.var (rowV (wnet u) b e)) = f (S.var (rowV (wnet u) (Pu.rowP b) e))
    have h1 := S.var_rowV b e
    have h2 := S.var_rowV (Pu.rowP b) e
    rw [h1, h2, ← hrow b]
    exact hr _ e
  · show f (S.var (colV (wnet u) b e)) = f (S.var (colV (wnet u) (Pu.colP b) e))
    have h1 := S.var_colV b e
    have h2 := S.var_colV (Pu.colP b) e
    rw [h1, h2, ← hcol b]
    exact hc _ e
end Sub
end
end OMA.Box
end
section
namespace OMA.Box
noncomputable section
open OMA.Net
lemma ivx_ext {u : List Letter} {a b : Σ s : Fin (wnet u).n, Fin ((wnet u).len s - 1)}
    (h1 : a.1 = b.1) (h2 : a.2.val = b.2.val) : a = b := by
  obtain ⟨s, i⟩ := a
  obtain ⟨s', i'⟩ := b
  simp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk s) (Fin.ext h2)
lemma not_ne_self (a : Bool) : (!a) ≠ a := by cases a <;> decide
lemma len_take (rest : List Letter) (t : ℕ) (ht : t < rest.length) : (rest.take t).length = t := by
  simp only [𝔮               ]; omega
lemma len_drop (rest : List Letter) (t : ℕ) : (rest.drop (t + 1)).length = rest.length - (t + 1) := by
  simp only [𝓴               ]
def subA (x : Letter) (rest : List Letter) (t : ℕ) : Sub (rest.take t) (x :: rest) where
  c := 1
  hlen := by simp only [𝔮               , 𝒩               ]; omega
  hget s := by
    have := s.isLt
    simp only [𝕁                  , List.getElem_take, 𝕬                     ]
def subB (x : Letter) (rest : List Letter) (t : ℕ) (ht : t < rest.length) :
    Sub (rest.drop (t + 1)) (x :: rest) where
  c := t + 2
  hlen := by simp only [𝓴               , 𝒩               ]; omega
  hget s := by
    have := s.isLt
    simp only [𝕁                  , List.getElem_drop]
    simp only [show s.val + (t + 2) = (t + 1 + s.val) + 1 by omega, 𝕬                     ]
lemma subA_letter (x : Letter) (rest : List Letter) (t : ℕ) (s : Fin (rest.take t).length) :
    ((subA x rest t).letter s).val = s.val + 1 := rfl
lemma subB_letter (x : Letter) (rest : List Letter) (t : ℕ) (ht : t < rest.length)
    (s : Fin (rest.drop (t + 1)).length) : ((subB x rest t ht).letter s).val = s.val + (t + 2) := rfl
def z0 (x : Letter) (rest : List Letter) : Fin (x :: rest).length := ⟨0, by simp⟩
def zZ (x : Letter) (rest : List Letter) (t : ℕ) (ht : t < rest.length) : Fin (x :: rest).length :=
  ⟨t + 1, by simp only [𝒩               ]; omega⟩
section Glue
variable (x : Letter) (rest : List Letter) (t : ℕ) (ht : t < rest.length)
  (hZx : rest.get ⟨t, ht⟩ = (x.1, !x.2))
include hZx in
lemma len_zZ : len ((x :: rest).get (zZ x rest t ht)) = len x := by
  show len (rest.get ⟨t, ht⟩) = len x
  rw [hZx]; rfl
include hZx in
lemma adj_zZ : ((x :: rest).get (zZ x rest t ht)).2 = !x.2 := by
  show (rest.get ⟨t, ht⟩).2 = !x.2
  rw [hZx]
lemma len_z0 : len ((x :: rest).get (z0 x rest)) = len x := rfl
lemma box_cases (b : Bx (x :: rest)) :
    (b.1 = z0 x rest) ∨ (b.1 = zZ x rest t ht) ∨
      (∃ b', b = (subA x rest t).box b') ∨ (∃ b', b = (subB x rest t ht).box b') := by
  have hb := b.1.isLt
  simp only [𝒩               ] at hb
  by_cases h0 : b.1.val = 0
  · exact Or.inl (Fin.ext h0)
  by_cases hZ : b.1.val = t + 1
  · exact Or.inr (Or.inl (Fin.ext hZ))
  by_cases hA : b.1.val < t + 1
  · refine Or.inr (Or.inr (Or.inl ⟨(subA x rest t).unbox b (by show 1 ≤ b.1.val; omega)
      (by show b.1.val < 1 + (rest.take t).length; have := len_take rest t ht; omega), ?_⟩))
    exact ((subA x rest t).box_unbox _ _ _).symm
  · refine Or.inr (Or.inr (Or.inr ⟨(subB x rest t ht).unbox b (by show t + 2 ≤ b.1.val; omega)
      (by show b.1.val < t + 2 + (rest.drop (t + 1)).length; have := len_drop rest t; omega), ?_⟩))
    exact ((subB x rest t ht).box_unbox _ _ _).symm
def glueF (FA : Bx (rest.take t) → Bx (rest.take t))
    (FB : Bx (rest.drop (t + 1)) → Bx (rest.drop (t + 1))) (b : Bx (x :: rest)) : Bx (x :: rest) :=
  if h0 : b.1.val = 0 then
    ⟨zZ x rest t ht, ⟨b.2.val, by
      rw [len_zZ x rest t ht hZx]
      have := pos_lt b (z0 x rest) (Fin.ext h0)
      exact this⟩⟩
  else if hZ : b.1.val = t + 1 then
    ⟨z0 x rest, ⟨b.2.val, by
      have := pos_lt b (zZ x rest t ht) (Fin.ext hZ)
      rw [len_zZ x rest t ht hZx] at this
      exact this⟩⟩
  else if hA : b.1.val < t + 1 then
    (subA x rest t).box (FA ((subA x rest t).unbox b (by show 1 ≤ b.1.val; omega)
      (by show b.1.val < 1 + (rest.take t).length; have := len_take rest t ht; omega)))
  else
    (subB x rest t ht).box (FB ((subB x rest t ht).unbox b (by show t + 2 ≤ b.1.val; omega)
      (by
        show b.1.val < t + 2 + (rest.drop (t + 1)).length
        have := b.1.isLt
        simp only [𝓴               , 𝒩               ] at this ⊢
        omega)))
variable (FA : Bx (rest.take t) → Bx (rest.take t))
  (FB : Bx (rest.drop (t + 1)) → Bx (rest.drop (t + 1)))
lemma glueF_z0 (b : Bx (x :: rest)) (hb : b.1 = z0 x rest) :
    (glueF x rest t ht hZx FA FB b).1 = zZ x rest t ht ∧
      (glueF x rest t ht hZx FA FB b).2.val = b.2.val := by
  have h0 : b.1.val = 0 := by rw [hb]; rfl
  unfold glueF
  rw [dif_pos h0]
  exact ⟨rfl, rfl⟩
lemma glueF_zZ (b : Bx (x :: rest)) (hb : b.1 = zZ x rest t ht) :
    (glueF x rest t ht hZx FA FB b).1 = z0 x rest ∧
      (glueF x rest t ht hZx FA FB b).2.val = b.2.val := by
  have hZ : b.1.val = t + 1 := by rw [hb]; rfl
  unfold glueF
  rw [dif_neg (by omega), dif_pos hZ]
  exact ⟨rfl, rfl⟩
lemma glueF_A (b : Bx (rest.take t)) :
    glueF x rest t ht hZx FA FB ((subA x rest t).box b) = (subA x rest t).box (FA b) := by
  have hb0 := b.1.isLt
  have hb : b.1.val < t := by have := len_take rest t ht; omega
  have hv : ((subA x rest t).box b).1.val = b.1.val + 1 := rfl
  unfold glueF
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega), Sub.unbox_box]
lemma glueF_B (b : Bx (rest.drop (t + 1))) :
    glueF x rest t ht hZx FA FB ((subB x rest t ht).box b) = (subB x rest t ht).box (FB b) := by
  have hv : ((subB x rest t ht).box b).1.val = b.1.val + (t + 2) := rfl
  unfold glueF
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), Sub.unbox_box]
lemma glueF_inv (hA : ∀ b, FA (FA b) = b) (hB : ∀ b, FB (FB b) = b) (b : Bx (x :: rest)) :
    glueF x rest t ht hZx FA FB (glueF x rest t ht hZx FA FB b) = b := by
  rcases box_cases x rest t ht b with h | h | ⟨b', rfl⟩ | ⟨b', rfl⟩
  · obtain ⟨h1, h2⟩ := glueF_z0 x rest t ht hZx FA FB b h
    obtain ⟨h3, h4⟩ := glueF_zZ x rest t ht hZx FA FB _ h1
    exact bx_ext (h3.trans h.symm) (h4.trans h2)
  · obtain ⟨h1, h2⟩ := glueF_zZ x rest t ht hZx FA FB b h
    obtain ⟨h3, h4⟩ := glueF_z0 x rest t ht hZx FA FB _ h1
    exact bx_ext (h3.trans h.symm) (h4.trans h2)
  · rw [glueF_A, glueF_A, hA]
  · rw [glueF_B, glueF_B, hB]
lemma glueF_adj (hA : ∀ b, ((rest.take t).get (FA b).1).2 ≠ ((rest.take t).get b.1).2)
    (hB : ∀ b, ((rest.drop (t + 1)).get (FB b).1).2 ≠ ((rest.drop (t + 1)).get b.1).2)
    (b : Bx (x :: rest)) :
    ((x :: rest).get (glueF x rest t ht hZx FA FB b).1).2 ≠ ((x :: rest).get b.1).2 := by
  rcases box_cases x rest t ht b with h | h | ⟨b', rfl⟩ | ⟨b', rfl⟩
  · rw [(glueF_z0 x rest t ht hZx FA FB b h).1, adj_zZ x rest t ht hZx, h]
    exact not_ne_self x.2
  · rw [(glueF_zZ x rest t ht hZx FA FB b h).1, h, adj_zZ x rest t ht hZx]
    exact fun e => not_ne_self x.2 e.symm
  · rw [glueF_A, Sub.adj_box, Sub.adj_box]; exact hA b'
  · rw [glueF_B, Sub.adj_box, Sub.adj_box]; exact hB b'
def glueP (PA : Pairing (wnet (rest.take t))) (PB : Pairing (wnet (rest.drop (t + 1)))) :
    Pairing (wnet (x :: rest)) where
  rowP := glueF x rest t ht hZx PA.rowP PB.rowP
  colP := glueF x rest t ht hZx PA.colP PB.colP
  rowP_rowP := glueF_inv x rest t ht hZx _ _ PA.rowP_rowP PB.rowP_rowP
  colP_colP := glueF_inv x rest t ht hZx _ _ PA.colP_colP PB.colP_colP
  rowP_adj := glueF_adj x rest t ht hZx _ _ PA.rowP_adj PB.rowP_adj
  colP_adj := glueF_adj x rest t ht hZx _ _ PA.colP_adj PB.colP_adj
end Glue
def solA {u : List Letter} (P : Pairing (wnet u)) (N : ℕ) :
    Finset ((V (wnet u) → Fin N) × (Fin 2 → Fin N)) :=
  𝒢.filter           fun fg => fg.1 ∈ Net.sol P N ∧
    ∀ h : 0 < u.length, ∀ l, fg.2 l = fg.1 (Sum.inr (lslot u ⟨0, h⟩ l))
lemma sol_of_empty {u : List Letter} (hu : u.length = 0) (P : Pairing (wnet u)) {N : ℕ}
    (f : V (wnet u) → Fin N) : f ∈ Net.sol P N := by
  simp only [Net.sol, 𝒞                , 𝒥              , true_and]
  refine ⟨fun y => absurd y.1.isLt (by show ¬ y.1.val < u.length; omega),
    fun b _ => absurd b.1.isLt (by show ¬ b.1.val < u.length; omega),
    fun b _ => absurd b.1.isLt (by show ¬ b.1.val < u.length; omega)⟩
lemma cls_pair {w : List Letter} {a b : Fin w.length} (ha : (w.get a).1 ≠ 0) (hb : (w.get b).1 ≠ 0)
    (hab : (w.get a).2 ≠ (w.get b).2) (s : Bool) (e : Fin 2) :
    (cls w (a, s, e)).1 = !(cls w (b, s, e)).1 ∧ (cls w (a, s, e)).2 = (cls w (b, s, e)).2 := by
  unfold cls
  simp only [if_neg ha, if_neg hb]
  rcases h1 : (w.get a).2 <;> rcases h2 : (w.get b).2
  · exact absurd (h1.trans h2.symm) hab
  · fin_cases e <;> cases s <;> simp
  · fin_cases e <;> cases s <;> simp
  · exact absurd (h1.trans h2.symm) hab
abbrev GData (x : Letter) (rest : List Letter) (t : ℕ) (N : ℕ) :=
  (Fin (len x - 1) × Fin 2 → Fin N) × ((V (wnet (rest.take t)) → Fin N) × (Fin 2 → Fin N)) ×
    ((V (wnet (rest.drop (t + 1))) → Fin N) × (Fin 2 → Fin N))
def gI (x : Letter) (rest : List Letter) (t : ℕ) (ht : t < rest.length)
    (hZx : rest.get ⟨t, ht⟩ = (x.1, !x.2)) (N : ℕ) (y : GData x rest t N)
    (u : Fin (x :: rest).length) (j : ℕ) (hj : j < len ((x :: rest).get u) - 1) (e : Fin 2) : Fin N :=
  if h0 : u.val = 0 then y.1 (⟨j, by rw [show u = z0 x rest from Fin.ext h0] at hj; exact hj⟩, e)
  else if hZ : u.val = t + 1 then
    y.1 (⟨j, by rw [show u = zZ x rest t ht from Fin.ext hZ, len_zZ x rest t ht hZx] at hj; exact hj⟩, e)
  else if hA : u.val < t + 1 then
    y.2.1.1 (Sum.inl (⟨⟨u.val - 1, by
      show u.val - 1 < (rest.take t).length; have := len_take rest t ht; omega⟩, ⟨j, by
      show j < len ((rest.take t).get ⟨u.val - 1, by have := len_take rest t ht; omega⟩) - 1
      rw [(subA x rest t).len_eq, show (subA x rest t).letter ⟨u.val - 1, by
        have := len_take rest t ht; omega⟩ = u from Fin.ext (by
          show u.val - 1 + 1 = u.val; omega)]
      exact hj⟩⟩, e))
  else
    y.2.2.1 (Sum.inl (⟨⟨u.val - (t + 2), by
      show u.val - (t + 2) < (rest.drop (t + 1)).length
      have := u.isLt; simp only [𝒩               ] at this; have := len_drop rest t; omega⟩, ⟨j, by
      show j < len ((rest.drop (t + 1)).get ⟨u.val - (t + 2), by
        have := u.isLt; simp only [𝒩               ] at this; have := len_drop rest t; omega⟩) - 1
      rw [(subB x rest t ht).len_eq, show (subB x rest t ht).letter ⟨u.val - (t + 2), by
        have := u.isLt; simp only [𝒩               ] at this; have := len_drop rest t; omega⟩ = u from
        Fin.ext (by show u.val - (t + 2) + (t + 2) = u.val; omega)]
      exact hj⟩⟩, e))
def gO (x : Letter) (rest : List Letter) (t : ℕ) (ht : t < rest.length) (N : ℕ)
    (y : GData x rest t N) (v : Fin (x :: rest).length × Bool × Fin 2) : Fin N :=
  if h0 : v.1.val = 0 then (if (cls (x :: rest) v).1 then y.2.2.2 (cls (x :: rest) v).2
    else y.2.1.2 (cls (x :: rest) v).2)
  else if hZ : v.1.val = t + 1 then (if (cls (x :: rest) v).1 then y.2.1.2 (cls (x :: rest) v).2
    else y.2.2.2 (cls (x :: rest) v).2)
  else if hA : v.1.val < t + 1 then
    y.2.1.1 (Sum.inr (⟨v.1.val - 1, by
      show v.1.val - 1 < (rest.take t).length; have := len_take rest t ht; omega⟩, v.2.1, v.2.2))
  else
    y.2.2.1 (Sum.inr (⟨v.1.val - (t + 2), by
      show v.1.val - (t + 2) < (rest.drop (t + 1)).length
      have := v.1.isLt; simp only [𝒩               ] at this; have := len_drop rest t; omega⟩,
        v.2.1, v.2.2))
def gV (x : Letter) (rest : List Letter) (t : ℕ) (ht : t < rest.length)
    (hZx : rest.get ⟨t, ht⟩ = (x.1, !x.2)) (N : ℕ) (y : GData x rest t N) :
    V (wnet (x :: rest)) → Fin N
  | Sum.inl iv => gI x rest t ht hZx N y iv.1.1 iv.1.2.val iv.1.2.isLt iv.2
  | Sum.inr v => gO x rest t ht N y v
section Fact
variable (x : Letter) (rest : List Letter) (t : ℕ) (ht : t < rest.length)
  (hZx : rest.get ⟨t, ht⟩ = (x.1, !x.2)) (N : ℕ)
lemma gV_A (y : GData x rest t N) (v : V (wnet (rest.take t))) :
    gV x rest t ht hZx N y ((subA x rest t).var v) = y.2.1.1 v := by
  rcases v with ⟨⟨s, j⟩, e⟩ | ⟨s, sd, e⟩
  · have hs0 : s.val < (rest.take t).length := s.isLt
    have hs : s.val < t := by have := len_take rest t ht; omega
    have hl := subA_letter x rest t s
    dsimp only [Sub.var, gV, gI]
    split_ifs <;> first
      | (exfalso; omega)
      | exact congrArg (fun z => y.2.1.1 (Sum.inl (z, e)))
          (ivx_ext (Fin.ext (by show ((subA x rest t).letter s).val - 1 = s.val; omega)) rfl)
  · have hs0 : s.val < (rest.take t).length := s.isLt
    have hs : s.val < t := by have := len_take rest t ht; omega
    have hl := subA_letter x rest t s
    dsimp only [Sub.var, gV, gO]
    split_ifs <;> first
      | (exfalso; omega)
      | exact congrArg (fun z => y.2.1.1 (Sum.inr (z, sd, e)))
          (Fin.ext (by show ((subA x rest t).letter s).val - 1 = s.val; omega))
lemma gV_B (y : GData x rest t N) (v : V (wnet (rest.drop (t + 1)))) :
    gV x rest t ht hZx N y ((subB x rest t ht).var v) = y.2.2.1 v := by
  rcases v with ⟨⟨s, j⟩, e⟩ | ⟨s, sd, e⟩
  · have hl := subB_letter x rest t ht s
    dsimp only [Sub.var, gV, gI]
    split_ifs <;> first
      | (exfalso; omega)
      | exact congrArg (fun z => y.2.2.1 (Sum.inl (z, e)))
          (ivx_ext (Fin.ext (by show ((subB x rest t ht).letter s).val - (t + 2) = s.val; omega)) rfl)
  · have hl := subB_letter x rest t ht s
    dsimp only [Sub.var, gV, gO]
    split_ifs <;> first
      | (exfalso; omega)
      | exact congrArg (fun z => y.2.2.1 (Sum.inr (z, sd, e)))
          (Fin.ext (by show ((subB x rest t ht).letter s).val - (t + 2) = s.val; omega))
lemma gV_I0 (y : GData x rest t N) (j : Fin (len x - 1)) (e : Fin 2) :
    gV x rest t ht hZx N y (Sum.inl (⟨z0 x rest, j⟩, e)) = y.1 (j, e) := by
  have c0 : (z0 x rest).val = 0 := rfl
  dsimp only [gV, gI]
  rw [dif_pos c0]
lemma gV_IZ (y : GData x rest t N) (j : Fin (len ((x :: rest).get (zZ x rest t ht)) - 1))
    (e : Fin 2) :
    gV x rest t ht hZx N y (Sum.inl (⟨zZ x rest t ht, j⟩, e)) =
      y.1 (⟨j.val, by have := j.isLt; have h2 := len_zZ x rest t ht hZx; omega⟩, e) := by
  have c1 : ¬ (zZ x rest t ht).val = 0 := by show ¬ t + 1 = 0; omega
  have c2 : (zZ x rest t ht).val = t + 1 := rfl
  dsimp only [gV, gI]
  rw [dif_neg c1, dif_pos c2]
variable (hk : x.1 ≠ 0)
include hk hZx in
lemma cls_z0_zZ (s : Bool) (e : Fin 2) :
    (cls (x :: rest) (z0 x rest, s, e)).1 = !(cls (x :: rest) (zZ x rest t ht, s, e)).1 ∧
      (cls (x :: rest) (z0 x rest, s, e)).2 = (cls (x :: rest) (zZ x rest t ht, s, e)).2 := by
  refine cls_pair (w := x :: rest) (a := z0 x rest) (b := zZ x rest t ht) hk ?_ ?_ s e
  · show (rest.get ⟨t, ht⟩).1 ≠ 0; rw [hZx]; exact hk
  · show x.2 ≠ (rest.get ⟨t, ht⟩).2; rw [hZx]; exact fun e => not_ne_self x.2 e.symm
lemma gV_O0 (y : GData x rest t N) (s : Bool) (e : Fin 2) :
    gV x rest t ht hZx N y (Sum.inr (z0 x rest, s, e)) =
      if (cls (x :: rest) (z0 x rest, s, e)).1 then y.2.2.2 (cls (x :: rest) (z0 x rest, s, e)).2
      else y.2.1.2 (cls (x :: rest) (z0 x rest, s, e)).2 := by
  have c0 : (z0 x rest).val = 0 := rfl
  dsimp only [gV, gO]
  rw [dif_pos c0]
  try rfl
lemma gV_OZ (y : GData x rest t N) (s : Bool) (e : Fin 2) :
    gV x rest t ht hZx N y (Sum.inr (zZ x rest t ht, s, e)) =
      if (cls (x :: rest) (zZ x rest t ht, s, e)).1 then
        y.2.1.2 (cls (x :: rest) (zZ x rest t ht, s, e)).2
      else y.2.2.2 (cls (x :: rest) (zZ x rest t ht, s, e)).2 := by
  have c1 : ¬ (zZ x rest t ht).val = 0 := by show ¬ t + 1 = 0; omega
  have c2 : (zZ x rest t ht).val = t + 1 := rfl
  dsimp only [gV, gO]
  rw [dif_neg c1, dif_pos c2]
  try rfl
include hk in
lemma gV_ends (y : GData x rest t N) (s : Bool) (e : Fin 2) :
    gV x rest t ht hZx N y (Sum.inr (z0 x rest, s, e)) =
      gV x rest t ht hZx N y (Sum.inr (zZ x rest t ht, s, e)) := by
  rw [gV_O0, gV_OZ]
  obtain ⟨h1, h2⟩ := cls_z0_zZ x rest t ht hZx hk s e
  rw [h1, h2]
  cases (cls (x :: rest) (zZ x rest t ht, s, e)).1 <;> rfl
lemma gV_O0' (y : GData x rest t N) (v : Fin (x :: rest).length × Bool × Fin 2)
    (hv : v.1 = z0 x rest) :
    gV x rest t ht hZx N y (Sum.inr v) =
      if (cls (x :: rest) v).1 then y.2.2.2 (cls (x :: rest) v).2 else y.2.1.2 (cls (x :: rest) v).2 := by
  obtain ⟨a, sd, e⟩ := v
  simp only at hv
  subst hv
  exact gV_O0 x rest t ht hZx N y sd e
lemma gV_OZ' (y : GData x rest t N) (v : Fin (x :: rest).length × Bool × Fin 2)
    (hv : v.1 = zZ x rest t ht) :
    gV x rest t ht hZx N y (Sum.inr v) =
      if (cls (x :: rest) v).1 then y.2.1.2 (cls (x :: rest) v).2 else y.2.2.2 (cls (x :: rest) v).2 := by
  obtain ⟨a, sd, e⟩ := v
  simp only at hv
  subst hv
  exact gV_OZ x rest t ht hZx N y sd e
lemma gV_rslot0 (y : GData x rest t N) (l : Fin 2) :
    gV x rest t ht hZx N y (Sum.inr (rslot (x :: rest) (z0 x rest) l)) = y.2.1.2 l := by
  rw [gV_O0' x rest t ht hZx N y _ (rslot_fst _ _), cls_rslot]
  try rfl
lemma gV_lslot0 (y : GData x rest t N) (l : Fin 2) :
    gV x rest t ht hZx N y (Sum.inr (lslot (x :: rest) (z0 x rest) l)) = y.2.2.2 l := by
  rw [gV_O0' x rest t ht hZx N y _ (lslot_fst _ _), cls_lslot]
  try rfl
lemma gV_lslotZ (y : GData x rest t N) (l : Fin 2) :
    gV x rest t ht hZx N y (Sum.inr (lslot (x :: rest) (zZ x rest t ht) l)) = y.2.1.2 l := by
  rw [gV_OZ' x rest t ht hZx N y _ (lslot_fst _ _), cls_lslot]
  try rfl
lemma gV_rslotZ (y : GData x rest t N) (l : Fin 2) :
    gV x rest t ht hZx N y (Sum.inr (rslot (x :: rest) (zZ x rest t ht) l)) = y.2.2.2 l := by
  rw [gV_OZ' x rest t ht hZx N y _ (rslot_fst _ _), cls_rslot]
  try rfl
end Fact
end
end OMA.Box
end
section
namespace OMA.Net
variable {G : Net}
lemma rowV_int (b : Bx G) (e : Fin 2) (h : b.2.val ≠ 0) :
    rowV G b e = Sum.inl (⟨b.1, ⟨b.2.val - 1, by have := b.2.isLt; omega⟩⟩, e) := by
  unfold rowV; rw [dif_neg h]
lemma colV_int (b : Bx G) (e : Fin 2) (h : b.2.val + 1 ≠ G.len b.1) :
    colV G b e = Sum.inl (⟨b.1, ⟨b.2.val, by have := b.2.isLt; omega⟩⟩, e) := by
  unfold colV; rw [dif_neg h]
end OMA.Net
namespace OMA.Box
noncomputable section
open OMA.Net
lemma nxt_eq_of {r : ℕ} (a b : Fin r) (h : a.val + 1 = b.val) : nxt a = b :=
  Fin.ext (by rw [nxt_val, if_neg (by have := b.isLt; omega)]; exact h)
lemma nxt_wrap {r : ℕ} (a b : Fin r) (h : a.val + 1 = r) (hb : b.val = 0) : nxt a = b :=
  Fin.ext (by rw [nxt_val, if_pos h]; exact hb.symm)
lemma forall_slot {w : List Letter} (p : Fin w.length × Bool × Fin 2 → Prop)
    (h1 : ∀ u l, p (lslot w u l)) (h2 : ∀ u l, p (rslot w u l)) : ∀ x, p x := by
  intro x
  rcases slot_cases (w := w) x with ⟨_, hx⟩ | ⟨_, hx⟩
  · rw [hx]; exact h1 _ _
  · rw [hx]; exact h2 _ _
namespace Sub
variable {u w : List Letter} (S : Sub u w)
lemma exists_letter (a : Fin w.length) (h1 : S.c ≤ a.val) (h2 : a.val < S.c + u.length) :
    ∃ s, S.letter s = a :=
  ⟨⟨a.val - S.c, by omega⟩, Fin.ext (by show a.val - S.c + S.c = a.val; omega)⟩
lemma var_surj_inl (a : Σ s : Fin (wnet w).n, Fin ((wnet w).len s - 1)) (e : Fin 2)
    (h1 : S.c ≤ a.1.val) (h2 : a.1.val < S.c + u.length) : ∃ v, S.var v = Sum.inl (a, e) := by
  obtain ⟨a1, j⟩ := a
  obtain ⟨s, rfl⟩ := S.exists_letter a1 h1 h2
  refine ⟨Sum.inl (⟨s, Fin.cast (by
    show len (w.get (S.letter s)) - 1 = len (u.get s) - 1
    rw [S.len_eq]) j⟩, e), ?_⟩
  rfl
lemma var_surj_inr (a : Fin w.length × Bool × Fin 2) (h1 : S.c ≤ a.1.val)
    (h2 : a.1.val < S.c + u.length) : ∃ v, S.var v = Sum.inr a := by
  obtain ⟨a1, sd, e⟩ := a
  obtain ⟨s, rfl⟩ := S.exists_letter a1 h1 h2
  exact ⟨Sum.inr (s, sd, e), rfl⟩
end Sub
lemma card_solA_pos {u : List Letter} (hu : 0 < u.length) (P : Pairing (wnet u)) (N : ℕ) :
    (solA P N).card = (sol P N).card := by
  classical
  refine 𝓹               (fun fg _ => fg.1) ?_ ?_ ?_
  · intro fg h
    simp only [solA, 𝒞                , 𝒥              , true_and] at h
    exact h.1
  · intro a ha b hb hab
    simp only [solA, 𝒞                , 𝒥              , true_and] at ha hb
    refine Prod.ext hab (funext fun l => ?_)
    rw [ha.2 hu l, hb.2 hu l, hab]
  · intro f hf
    refine ⟨(f, fun l => f (Sum.inr (lslot u ⟨0, hu⟩ l))), ?_, rfl⟩
    simp only [solA, 𝒞                , 𝒥              , true_and]
    exact ⟨hf, by intros; trivial⟩
lemma card_solA_nil {u : List Letter} (hu : u.length = 0) (P : Pairing (wnet u)) (N : ℕ) :
    (solA P N).card = N ^ 2 := by
  classical
  have hV : 𝒜            (V (wnet u)) = 0 := by
    rw [𝓷                       ]
    refine ⟨fun v => ?_⟩
    rcases v with ⟨⟨s, _⟩, _⟩ | ⟨s, _, _⟩
    · exact absurd s.isLt (by show ¬ s.val < u.length; omega)
    · exact absurd s.isLt (by show ¬ s.val < u.length; omega)
  have h : solA P N = 𝒢           := by
    apply Ŋ                       
    intro fg
    simp only [solA, 𝒞                , 𝒥              , true_and]
    exact ⟨sol_of_empty hu P fg.1, fun h => absurd h (by omega)⟩
  rw [h, 𝓁               , 𝓎                , 𝓮               , 𝓮               , hV]
  simp
section Fact2
variable (x : Letter) (rest : List Letter) (t : ℕ) (ht : t < rest.length)
  (hZx : rest.get ⟨t, ht⟩ = (x.1, !x.2)) (N : ℕ) (hk : x.1 ≠ 0)
  (PA : Pairing (wnet (rest.take t))) (PB : Pairing (wnet (rest.drop (t + 1))))
lemma hW : (x :: rest).length = rest.length + 1 := rfl
include ht in
lemma nxt_z0 : nxt (z0 x rest) = ⟨1, by simp only [𝒩               ]; omega⟩ :=
  nxt_eq_of _ _ rfl
lemma nxt_t : nxt (⟨t, by simp only [𝒩               ]; omega⟩ : Fin (x :: rest).length) =
    zZ x rest t ht :=
  nxt_eq_of _ _ rfl
lemma nxt_last : nxt (⟨rest.length, by simp⟩ : Fin (x :: rest).length) = z0 x rest :=
  nxt_wrap _ _ rfl rfl
lemma glue_mirror (b : Bx (x :: rest)) (hb : b.1 = z0 x rest) :
    (glueP x rest t ht hZx PA PB).rowP b = glueF x rest t ht hZx PA.rowP PB.rowP b ∧
      (glueP x rest t ht hZx PA PB).colP b = glueF x rest t ht hZx PA.colP PB.colP b :=
  ⟨rfl, rfl⟩
include hk in
lemma sol_mirror_out {f : V (wnet (x :: rest)) → Fin N}
    (hf : f ∈ sol (glueP x rest t ht hZx PA PB) N) (s : Bool) (e : Fin 2) :
    f (Sum.inr (z0 x rest, s, e)) = f (Sum.inr (zZ x rest t ht, s, e)) := by
  have hlen : 0 < len x := len_pos x
  have hlZ := len_zZ x rest t ht hZx
  cases s
  · have hl0 : 0 < len ((x :: rest).get (zZ x rest t ht)) := by omega
    obtain ⟨h1, h2⟩ := glueF_z0 x rest t ht hZx PA.rowP PB.rowP ⟨z0 x rest, ⟨0, hlen⟩⟩ rfl
    have hb' : (glueP x rest t ht hZx PA PB).rowP ⟨z0 x rest, ⟨0, hlen⟩⟩ =
        ⟨zZ x rest t ht, ⟨0, hl0⟩⟩ := bx_ext h1 h2
    have := Net.sol_row (glueP x rest t ht hZx PA PB) hf ⟨z0 x rest, ⟨0, hlen⟩⟩ e
    rw [hb', rowV_first (G := wnet (x :: rest)) ⟨z0 x rest, ⟨0, hlen⟩⟩ e rfl,
      rowV_first (G := wnet (x :: rest)) ⟨zZ x rest t ht, ⟨0, hl0⟩⟩ e rfl] at this
    exact this
  · have hl1 : len x - 1 < len x := by omega
    have hl2 : len x - 1 < len ((x :: rest).get (zZ x rest t ht)) := by omega
    obtain ⟨h1, h2⟩ := glueF_z0 x rest t ht hZx PA.colP PB.colP ⟨z0 x rest, ⟨len x - 1, hl1⟩⟩ rfl
    have hb' : (glueP x rest t ht hZx PA PB).colP ⟨z0 x rest, ⟨len x - 1, hl1⟩⟩ =
        ⟨zZ x rest t ht, ⟨len x - 1, hl2⟩⟩ := bx_ext h1 h2
    have := Net.sol_col (glueP x rest t ht hZx PA PB) hf ⟨z0 x rest, ⟨len x - 1, hl1⟩⟩ e
    rw [hb', colV_last (G := wnet (x :: rest)) ⟨z0 x rest, ⟨len x - 1, hl1⟩⟩ e
        (by show len x - 1 + 1 = len x; omega),
      colV_last (G := wnet (x :: rest)) ⟨zZ x rest t ht, ⟨len x - 1, hl2⟩⟩ e
        (by show len x - 1 + 1 = len ((x :: rest).get (zZ x rest t ht)); omega)] at this
    exact this
include hk in
lemma sol_mirror_in {f : V (wnet (x :: rest)) → Fin N}
    (hf : f ∈ sol (glueP x rest t ht hZx PA PB) N) (j : ℕ) (hj : j < len x - 1)
    (hj' : j < (wnet (x :: rest)).len (zZ x rest t ht) - 1) (e : Fin 2) :
    f (Sum.inl (⟨z0 x rest, ⟨j, hj⟩⟩, e)) = f (Sum.inl (⟨zZ x rest t ht, ⟨j, hj'⟩⟩, e)) := by
  have hlZ := len_zZ x rest t ht hZx
  have hj1 : j + 1 < len x := by omega
  have hj2 : j + 1 < len ((x :: rest).get (zZ x rest t ht)) := by omega
  obtain ⟨h1, h2⟩ := glueF_z0 x rest t ht hZx PA.rowP PB.rowP ⟨z0 x rest, ⟨j + 1, hj1⟩⟩ rfl
  have hb' : (glueP x rest t ht hZx PA PB).rowP ⟨z0 x rest, ⟨j + 1, hj1⟩⟩ =
      ⟨zZ x rest t ht, ⟨j + 1, hj2⟩⟩ := bx_ext h1 h2
  have := Net.sol_row (glueP x rest t ht hZx PA PB) hf ⟨z0 x rest, ⟨j + 1, hj1⟩⟩ e
  rw [hb', rowV_int (G := wnet (x :: rest)) ⟨z0 x rest, ⟨j + 1, hj1⟩⟩ e (by show j + 1 ≠ 0; omega),
    rowV_int (G := wnet (x :: rest)) ⟨zZ x rest t ht, ⟨j + 1, hj2⟩⟩ e (by show j + 1 ≠ 0; omega)] at this
  exact this
include hk hZx in
lemma slot_mirror (l : Fin 2) :
    lslot (x :: rest) (zZ x rest t ht) l = (zZ x rest t ht, (rslot (x :: rest) (z0 x rest) l).2) ∧
      rslot (x :: rest) (zZ x rest t ht) l = (zZ x rest t ht, (lslot (x :: rest) (z0 x rest) l).2) := by
  have hZk : ((x :: rest).get (zZ x rest t ht)).1 ≠ 0 := by
    show (rest.get ⟨t, ht⟩).1 ≠ 0; rw [hZx]; exact hk
  have hadj : ((x :: rest).get (z0 x rest)).2 ≠ ((x :: rest).get (zZ x rest t ht)).2 := by
    show x.2 ≠ (rest.get ⟨t, ht⟩).2; rw [hZx]; exact fun e => not_ne_self x.2 e.symm
  obtain ⟨p1, p2⟩ := slot_pair (w := x :: rest) (a := z0 x rest) (b := zZ x rest t ht) hk hZk hadj l
  exact ⟨Prod.ext (lslot_fst _ _) p1.symm, Prod.ext (rslot_fst _ _) p2.symm⟩
include hk in
lemma sol_slot_mirror {f : V (wnet (x :: rest)) → Fin N}
    (hf : f ∈ sol (glueP x rest t ht hZx PA PB) N) (l : Fin 2) :
    f (Sum.inr (lslot (x :: rest) (zZ x rest t ht) l)) =
        f (Sum.inr (rslot (x :: rest) (z0 x rest) l)) ∧
      f (Sum.inr (rslot (x :: rest) (zZ x rest t ht) l)) =
        f (Sum.inr (lslot (x :: rest) (z0 x rest) l)) := by
  obtain ⟨p1, p2⟩ := slot_mirror x rest t ht hZx hk l
  have a1 : rslot (x :: rest) (z0 x rest) l = (z0 x rest, (rslot (x :: rest) (z0 x rest) l).2) :=
    Prod.ext (rslot_fst _ _) rfl
  have a2 : lslot (x :: rest) (z0 x rest) l = (z0 x rest, (lslot (x :: rest) (z0 x rest) l).2) :=
    Prod.ext (lslot_fst _ _) rfl
  constructor
  · rw [p1, a1]; exact (sol_mirror_out x rest t ht hZx N hk PA PB hf _ _).symm
  · rw [p2, a2]; exact (sol_mirror_out x rest t ht hZx N hk PA PB hf _ _).symm
lemma sol_wgl {w : List Letter} (P : Pairing (wnet w)) {f : V (wnet w) → Fin N} (hf : f ∈ sol P N)
    (u : Fin w.length) (l : Fin 2) :
    f (Sum.inr (rslot w u l)) = f (Sum.inr (lslot w (nxt u) l)) := by
  have := sol_gl P hf (rslot w u l)
  rwa [show (wnet w).gl (rslot w u l) = lslot w (nxt u) l from wgl_rslot u l] at this
def valid : Finset (GData x rest t N) :=
  (𝒢           : Finset (Fin (len x - 1) × Fin 2 → Fin N)) ×ˢ (solA PA N ×ˢ solA PB N)
lemma card_valid : (valid x rest t N PA PB).card =
    N ^ ((len x - 1) * 2) * ((solA PA N).card * (solA PB N).card) := by
  rw [valid, 𝕰                  , 𝕰                  , 𝓁               , 𝓮               ,
    𝓎                , 𝒿               , 𝒿               , 𝒿               ]
include hk in
lemma gV_mirror (y : GData x rest t N) (b b' : Bx (x :: rest)) (hb : b.1 = z0 x rest)
    (hb' : b'.1 = zZ x rest t ht) (hv : b.2.val = b'.2.val) (e : Fin 2) :
    gV x rest t ht hZx N y (rowV (wnet (x :: rest)) b e) =
        gV x rest t ht hZx N y (rowV (wnet (x :: rest)) b' e) ∧
      gV x rest t ht hZx N y (colV (wnet (x :: rest)) b e) =
        gV x rest t ht hZx N y (colV (wnet (x :: rest)) b' e) := by
  obtain ⟨u, i⟩ := b
  obtain ⟨u', i'⟩ := b'
  simp only at hb hb' hv
  subst hb hb'
  have hlZ := len_zZ x rest t ht hZx
  have hi' : i'.val < len ((x :: rest).get (zZ x rest t ht)) := i'.isLt
  have hi : i.val < len x := i.isLt
  constructor
  · by_cases h0 : i.val = 0
    · erw [rowV_first (G := wnet (x :: rest)) ⟨z0 x rest, i⟩ e h0,
        rowV_first (G := wnet (x :: rest)) ⟨zZ x rest t ht, i'⟩ e (by show i'.val = 0; omega)]
      exact gV_ends x rest t ht hZx N hk y false e
    · erw [rowV_int (G := wnet (x :: rest)) ⟨z0 x rest, i⟩ e h0,
        rowV_int (G := wnet (x :: rest)) ⟨zZ x rest t ht, i'⟩ e (by show i'.val ≠ 0; omega)]
      refine (gV_I0 x rest t ht hZx N y ⟨i.val - 1, by omega⟩ e).trans ?_
      refine Eq.trans ?_ (gV_IZ x rest t ht hZx N y ⟨i'.val - 1, by omega⟩ e).symm
      exact congrArg (fun z => y.1 (z, e)) (Fin.ext (by show i.val - 1 = i'.val - 1; omega))
  · by_cases h0 : i.val + 1 = len x
    · erw [colV_last (G := wnet (x :: rest)) ⟨z0 x rest, i⟩ e h0,
        colV_last (G := wnet (x :: rest)) ⟨zZ x rest t ht, i'⟩ e
          (by show i'.val + 1 = len ((x :: rest).get (zZ x rest t ht)); omega)]
      exact gV_ends x rest t ht hZx N hk y true e
    · erw [colV_int (G := wnet (x :: rest)) ⟨z0 x rest, i⟩ e h0,
        colV_int (G := wnet (x :: rest)) ⟨zZ x rest t ht, i'⟩ e
          (by show i'.val + 1 ≠ len ((x :: rest).get (zZ x rest t ht)); omega)]
      refine (gV_I0 x rest t ht hZx N y ⟨i.val, by omega⟩ e).trans ?_
      refine Eq.trans ?_ (gV_IZ x rest t ht hZx N y ⟨i'.val, by omega⟩ e).symm
      exact congrArg (fun z => y.1 (z, e)) (Fin.ext (by show i.val = i'.val; omega))
include hk in
theorem gV_mem (y : GData x rest t N) (hy : y ∈ valid x rest t N PA PB) :
    gV x rest t ht hZx N y ∈ sol (glueP x rest t ht hZx PA PB) N := by
  classical
  simp only [valid, 𝓻                 , 𝒥              , true_and] at hy
  obtain ⟨hA, hB⟩ := hy
  simp only [solA, 𝒞                , 𝒥              , true_and] at hA hB
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  set g := gV x rest t ht hZx N y with hg
  have hlA := len_take rest t ht
  have hlB := len_drop rest t
  have hWl := hW x rest
  have keyA : ∀ s : Fin (rest.take t).length, ∀ l,
      g (Sum.inr (rslot (x :: rest) ((subA x rest t).letter s) l)) =
        g (Sum.inr (lslot (x :: rest) (nxt ((subA x rest t).letter s)) l)) := by
    intro s l
    have hs := s.isLt
    erw [← Sub.var_rslot (subA x rest t) s l, hg, gV_A, sol_wgl N PA hA1]
    by_cases h1 : s.val + 1 < (rest.take t).length
    · have e1 : nxt s = ⟨s.val + 1, h1⟩ := nxt_eq_of _ _ rfl
      have e2 : nxt ((subA x rest t).letter s) = (subA x rest t).letter ⟨s.val + 1, h1⟩ :=
        nxt_eq_of _ _ rfl
      erw [e1, e2, ← Sub.var_lslot (subA x rest t) ⟨s.val + 1, h1⟩ l, gV_A]
    · have e1 : nxt s = ⟨0, by omega⟩ := nxt_wrap _ _ (by omega) rfl
      have e2 : nxt ((subA x rest t).letter s) = zZ x rest t ht :=
        nxt_eq_of _ _ (by show s.val + 1 + 1 = t + 1; omega)
      erw [e1, e2, gV_lslotZ, hA2]
  have keyB : ∀ s : Fin (rest.drop (t + 1)).length, ∀ l,
      g (Sum.inr (rslot (x :: rest) ((subB x rest t ht).letter s) l)) =
        g (Sum.inr (lslot (x :: rest) (nxt ((subB x rest t ht).letter s)) l)) := by
    intro s l
    have hs := s.isLt
    erw [← Sub.var_rslot (subB x rest t ht) s l, hg, gV_B, sol_wgl N PB hB1]
    by_cases h1 : s.val + 1 < (rest.drop (t + 1)).length
    · have e1 : nxt s = ⟨s.val + 1, h1⟩ := nxt_eq_of _ _ rfl
      have e2 : nxt ((subB x rest t ht).letter s) = (subB x rest t ht).letter ⟨s.val + 1, h1⟩ :=
        nxt_eq_of _ _ (by show s.val + (t + 2) + 1 = s.val + 1 + (t + 2); omega)
      erw [e1, e2, ← Sub.var_lslot (subB x rest t ht) ⟨s.val + 1, h1⟩ l, gV_B]
    · have e1 : nxt s = ⟨0, by omega⟩ := nxt_wrap _ _ (by omega) rfl
      have e2 : nxt ((subB x rest t ht).letter s) = z0 x rest :=
        nxt_wrap _ _ (by show s.val + (t + 2) + 1 = (x :: rest).length; omega) rfl
      erw [e1, e2, gV_lslot0, hB2]
  have key : ∀ u l, g (Sum.inr (rslot (x :: rest) u l)) =
      g (Sum.inr (lslot (x :: rest) (nxt u) l)) := by
    intro u l
    have hu := u.isLt
    by_cases c0 : u.val = 0
    · obtain rfl : u = z0 x rest := Fin.ext c0
      erw [hg, gV_rslot0, nxt_z0 x rest t ht]
      by_cases ht0 : t = 0
      · have : (⟨1, by simp only [𝒩               ]; omega⟩ : Fin (x :: rest).length) =
            zZ x rest t ht := Fin.ext (by show 1 = t + 1; omega)
        erw [this, gV_lslotZ]
      · have h0 : 0 < (rest.take t).length := by omega
        have : (⟨1, by simp only [𝒩               ]; omega⟩ : Fin (x :: rest).length) =
            (subA x rest t).letter ⟨0, h0⟩ := Fin.ext rfl
        erw [this, ← Sub.var_lslot (subA x rest t) ⟨0, h0⟩ l, gV_A, hA2 h0]
    by_cases cZ : u.val = t + 1
    · obtain rfl : u = zZ x rest t ht := Fin.ext cZ
      erw [hg, gV_rslotZ]
      by_cases hB0 : t + 2 = (x :: rest).length
      · have : nxt (zZ x rest t ht) = z0 x rest :=
          nxt_wrap _ _ (by show t + 1 + 1 = (x :: rest).length; omega) rfl
        erw [this, gV_lslot0]
      · have h0 : 0 < (rest.drop (t + 1)).length := by omega
        have : nxt (zZ x rest t ht) = (subB x rest t ht).letter ⟨0, h0⟩ :=
          nxt_eq_of _ _ (by show t + 1 + 1 = 0 + (t + 2); omega)
        erw [this, ← Sub.var_lslot (subB x rest t ht) ⟨0, h0⟩ l, gV_B, hB2 h0]
    by_cases cA : u.val < t + 1
    · obtain ⟨s, rfl⟩ := (subA x rest t).exists_letter u (by show 1 ≤ u.val; omega)
        (by show u.val < 1 + (rest.take t).length; omega)
      exact keyA s l
    · obtain ⟨s, rfl⟩ := (subB x rest t ht).exists_letter u (by show t + 2 ≤ u.val; omega)
        (by show u.val < t + 2 + (rest.drop (t + 1)).length; omega)
      exact keyB s l
  refine Net.mem_sol.mpr ⟨?_, fun b e => ?_, fun b e => ?_⟩
  · apply forall_slot (fun z => g (Sum.inr z) = g (Sum.inr ((wnet (x :: rest)).gl z)))
    · intro u l
      show g (Sum.inr (lslot (x :: rest) u l)) = g (Sum.inr (wgl (x :: rest) (lslot (x :: rest) u l)))
      erw [wgl_lslot]
      have := key (prv u) l
      erw [nxt_prv] at this
      exact this.symm
    · intro u l
      show g (Sum.inr (rslot (x :: rest) u l)) = g (Sum.inr (wgl (x :: rest) (rslot (x :: rest) u l)))
      erw [wgl_rslot]
      exact key u l
  · show g (rowV _ b e) = g (rowV _ (glueF x rest t ht hZx PA.rowP PB.rowP b) e)
    rcases box_cases x rest t ht b with h | h | ⟨b', rfl⟩ | ⟨b', rfl⟩
    · obtain ⟨h1, h2⟩ := glueF_z0 x rest t ht hZx PA.rowP PB.rowP b h
      exact (gV_mirror x rest t ht hZx N hk y _ _ h h1 h2.symm e).1
    · obtain ⟨h1, h2⟩ := glueF_zZ x rest t ht hZx PA.rowP PB.rowP b h
      exact (gV_mirror x rest t ht hZx N hk y _ _ h1 h h2 e).1.symm
    · erw [glueF_A x rest t ht hZx PA.rowP PB.rowP b', ← Sub.var_rowV (subA x rest t) b' e,
        ← Sub.var_rowV (subA x rest t) (PA.rowP b') e, hg, gV_A, gV_A]
      exact Net.sol_row PA hA1 b' e
    · erw [glueF_B x rest t ht hZx PA.rowP PB.rowP b', ← Sub.var_rowV (subB x rest t ht) b' e,
        ← Sub.var_rowV (subB x rest t ht) (PB.rowP b') e, hg, gV_B, gV_B]
      exact Net.sol_row PB hB1 b' e
  · show g (colV _ b e) = g (colV _ (glueF x rest t ht hZx PA.colP PB.colP b) e)
    rcases box_cases x rest t ht b with h | h | ⟨b', rfl⟩ | ⟨b', rfl⟩
    · obtain ⟨h1, h2⟩ := glueF_z0 x rest t ht hZx PA.colP PB.colP b h
      exact (gV_mirror x rest t ht hZx N hk y _ _ h h1 h2.symm e).2
    · obtain ⟨h1, h2⟩ := glueF_zZ x rest t ht hZx PA.colP PB.colP b h
      exact (gV_mirror x rest t ht hZx N hk y _ _ h1 h h2 e).2.symm
    · erw [glueF_A x rest t ht hZx PA.colP PB.colP b', ← Sub.var_colV (subA x rest t) b' e,
        ← Sub.var_colV (subA x rest t) (PA.colP b') e, hg, gV_A, gV_A]
      exact Net.sol_col PA hA1 b' e
    · erw [glueF_B x rest t ht hZx PA.colP PB.colP b', ← Sub.var_colV (subB x rest t ht) b' e,
        ← Sub.var_colV (subB x rest t ht) (PB.colP b') e, hg, gV_B, gV_B]
      exact Net.sol_col PB hB1 b' e
def enc (f : V (wnet (x :: rest)) → Fin N) : GData x rest t N :=
  (fun je => f (Sum.inl (⟨z0 x rest, je.1⟩, je.2)),
    (f ∘ (subA x rest t).var, fun l => f (Sum.inr (rslot (x :: rest) (z0 x rest) l))),
    (f ∘ (subB x rest t ht).var, fun l => f (Sum.inr (lslot (x :: rest) (z0 x rest) l))))
include hk in
theorem enc_valid {f : V (wnet (x :: rest)) → Fin N}
    (hf : f ∈ sol (glueP x rest t ht hZx PA PB) N) : enc x rest t ht N f ∈ valid x rest t N PA PB := by
  classical
  have hlA := len_take rest t ht
  have hlB := len_drop rest t
  have hWl := hW x rest
  simp only [valid, 𝓻                 , 𝒥              , true_and, enc, solA, 𝒞                ]
  refine ⟨⟨?_, fun h l => ?_⟩, ⟨?_, fun h l => ?_⟩⟩
  · by_cases hA0 : 0 < (rest.take t).length
    · refine Sub.sol_restrict (subA x rest t) hA0 PA _ (fun b => glueF_A x rest t ht hZx _ _ b)
        (fun b => glueF_A x rest t ht hZx _ _ b) (fun s hs => nxt_eq_of _ _ rfl) hf (fun l => ?_)
      have e1 : (subA x rest t).letter ⟨(rest.take t).length - 1, by omega⟩ =
          ⟨t, by simp only [𝒩               ]; omega⟩ :=
        Fin.ext (by show (rest.take t).length - 1 + 1 = t; omega)
      have e2 : (subA x rest t).letter ⟨0, hA0⟩ = nxt (z0 x rest) := by
        erw [nxt_z0 x rest t ht]; exact Fin.ext rfl
      erw [e1, e2, sol_wgl N _ hf, nxt_t x rest t ht, ← sol_wgl N _ hf]
      exact (sol_slot_mirror x rest t ht hZx N hk PA PB hf l).1
    · exact sol_of_empty (by omega) PA _
  · show f (Sum.inr (rslot (x :: rest) (z0 x rest) l)) =
      f ((subA x rest t).var (Sum.inr (lslot (rest.take t) ⟨0, h⟩ l)))
    have e2 : (subA x rest t).letter ⟨0, h⟩ = nxt (z0 x rest) := by
      erw [nxt_z0 x rest t ht]; exact Fin.ext rfl
    erw [Sub.var_lslot (subA x rest t) ⟨0, h⟩ l, e2]
    exact sol_wgl N _ hf _ l
  · by_cases hB0 : 0 < (rest.drop (t + 1)).length
    · refine Sub.sol_restrict (subB x rest t ht) hB0 PB _ (fun b => glueF_B x rest t ht hZx _ _ b)
        (fun b => glueF_B x rest t ht hZx _ _ b)
        (fun s hs => nxt_eq_of _ _ (by show s.val + (t + 2) + 1 = s.val + 1 + (t + 2); omega))
        hf (fun l => ?_)
      have e1 : (subB x rest t ht).letter ⟨(rest.drop (t + 1)).length - 1, by omega⟩ =
          ⟨rest.length, by simp⟩ :=
        Fin.ext (by show (rest.drop (t + 1)).length - 1 + (t + 2) = rest.length; omega)
      have e2 : (subB x rest t ht).letter ⟨0, hB0⟩ = nxt (zZ x rest t ht) :=
        (nxt_eq_of _ _ (by show t + 1 + 1 = 0 + (t + 2); omega)).symm
      erw [e1, e2, sol_wgl N _ hf, nxt_last x rest, ← sol_wgl N _ hf]
      exact (sol_slot_mirror x rest t ht hZx N hk PA PB hf l).2.symm
    · exact sol_of_empty (by omega) PB _
  · show f (Sum.inr (lslot (x :: rest) (z0 x rest) l)) =
      f ((subB x rest t ht).var (Sum.inr (lslot (rest.drop (t + 1)) ⟨0, h⟩ l)))
    have e2 : (subB x rest t ht).letter ⟨0, h⟩ = nxt (zZ x rest t ht) :=
      (nxt_eq_of _ _ (by show t + 1 + 1 = 0 + (t + 2); omega)).symm
    erw [Sub.var_lslot (subB x rest t ht) ⟨0, h⟩ l, e2, ← sol_wgl N _ hf]
    exact (sol_slot_mirror x rest t ht hZx N hk PA PB hf l).2.symm
include hk in
theorem gV_enc {f : V (wnet (x :: rest)) → Fin N}
    (hf : f ∈ sol (glueP x rest t ht hZx PA PB) N) : gV x rest t ht hZx N (enc x rest t ht N f) = f := by
  have hlA := len_take rest t ht
  have hlB := len_drop rest t
  have hWl := hW x rest
  funext v
  rcases v with ⟨⟨u, j⟩, e⟩ | ⟨u, sd, e⟩
  · have hu : u.val < (x :: rest).length := u.isLt
    by_cases c0 : u.val = 0
    · obtain rfl : u = z0 x rest := Fin.ext c0
      exact gV_I0 x rest t ht hZx N _ j e
    by_cases cZ : u.val = t + 1
    · obtain rfl : u = zZ x rest t ht := Fin.ext cZ
      refine (gV_IZ x rest t ht hZx N _ j e).trans ?_
      have h3 : j.val < len ((x :: rest).get (zZ x rest t ht)) - 1 := j.isLt
      have h4 := len_zZ x rest t ht hZx
      exact sol_mirror_in x rest t ht hZx N hk PA PB hf j.val (by omega) j.isLt e
    by_cases cA : u.val < t + 1
    · obtain ⟨v', hv'⟩ := (subA x rest t).var_surj_inl ⟨u, j⟩ e (by show 1 ≤ u.val; omega)
        (by show u.val < 1 + (rest.take t).length; omega)
      exact (congrArg (gV x rest t ht hZx N (enc x rest t ht N f)) hv'.symm).trans
        ((gV_A x rest t ht hZx N _ v').trans (congrArg f hv'))
    · obtain ⟨v', hv'⟩ := (subB x rest t ht).var_surj_inl ⟨u, j⟩ e (by show t + 2 ≤ u.val; omega)
        (by show u.val < t + 2 + (rest.drop (t + 1)).length; omega)
      exact (congrArg (gV x rest t ht hZx N (enc x rest t ht N f)) hv'.symm).trans
        ((gV_B x rest t ht hZx N _ v').trans (congrArg f hv'))
  · have hu : u.val < (x :: rest).length := u.isLt
    by_cases c0 : u.val = 0
    · obtain rfl : u = z0 x rest := Fin.ext c0
      refine (gV_O0' x rest t ht hZx N _ (z0 x rest, sd, e) rfl).trans ?_
      rcases slot_cases (w := x :: rest) (z0 x rest, sd, e) with ⟨h1, hx⟩ | ⟨h1, hx⟩
      · rw [h1]
        exact congrArg f (congrArg Sum.inr hx.symm)
      · rw [h1]
        exact congrArg f (congrArg Sum.inr hx.symm)
    by_cases cZ : u.val = t + 1
    · obtain rfl : u = zZ x rest t ht := Fin.ext cZ
      refine (gV_OZ' x rest t ht hZx N _ (zZ x rest t ht, sd, e) rfl).trans ?_
      rcases slot_cases (w := x :: rest) (zZ x rest t ht, sd, e) with ⟨h1, hx⟩ | ⟨h1, hx⟩
      · rw [h1]
        exact (sol_slot_mirror x rest t ht hZx N hk PA PB hf _).1.symm.trans
          (congrArg f (congrArg Sum.inr hx.symm))
      · rw [h1]
        exact (sol_slot_mirror x rest t ht hZx N hk PA PB hf _).2.symm.trans
          (congrArg f (congrArg Sum.inr hx.symm))
    by_cases cA : u.val < t + 1
    · obtain ⟨v', hv'⟩ := (subA x rest t).var_surj_inr (u, sd, e) (by show 1 ≤ u.val; omega)
        (by show u.val < 1 + (rest.take t).length; omega)
      exact (congrArg (gV x rest t ht hZx N (enc x rest t ht N f)) hv'.symm).trans
        ((gV_A x rest t ht hZx N _ v').trans (congrArg f hv'))
    · obtain ⟨v', hv'⟩ := (subB x rest t ht).var_surj_inr (u, sd, e) (by show t + 2 ≤ u.val; omega)
        (by show u.val < t + 2 + (rest.drop (t + 1)).length; omega)
      exact (congrArg (gV x rest t ht hZx N (enc x rest t ht N f)) hv'.symm).trans
        ((gV_B x rest t ht hZx N _ v').trans (congrArg f hv'))
include hk in
theorem card_sol_glue : (sol (glueP x rest t ht hZx PA PB) N).card =
    N ^ ((len x - 1) * 2) * ((solA PA N).card * (solA PB N).card) := by
  classical
  rw [← card_valid]
  symm
  refine 𝓹               (fun y _ => gV x rest t ht hZx N y)
    (fun y hy => gV_mem x rest t ht hZx N hk PA PB y hy) ?_ ?_
  · intro y1 _ y2 _ h
    have hI : y1.1 = y2.1 := funext fun je => by
      have := congrFun h (Sum.inl (⟨z0 x rest, je.1⟩, je.2))
      rwa [gV_I0, gV_I0] at this
    have hA : y1.2.1.1 = y2.2.1.1 := funext fun v => by
      have := congrFun h ((subA x rest t).var v)
      rwa [gV_A, gV_A] at this
    have hB : y1.2.2.1 = y2.2.2.1 := funext fun v => by
      have := congrFun h ((subB x rest t ht).var v)
      rwa [gV_B, gV_B] at this
    have hA2 : y1.2.1.2 = y2.2.1.2 := funext fun l => by
      have := congrFun h (Sum.inr (rslot (x :: rest) (z0 x rest) l))
      rwa [gV_rslot0, gV_rslot0] at this
    have hB2 : y1.2.2.2 = y2.2.2.2 := funext fun l => by
      have := congrFun h (Sum.inr (lslot (x :: rest) (z0 x rest) l))
      rwa [gV_lslot0, gV_lslot0] at this
    exact Prod.ext hI (Prod.ext (Prod.ext hA hA2) (Prod.ext hB hB2))
  · intro f hf
    exact ⟨enc x rest t ht N f, enc_valid x rest t ht hZx N hk PA PB hf,
      gV_enc x rest t ht hZx N hk PA PB hf⟩
end Fact2
end
end OMA.Box
end
section
namespace OMA.Net
lemma Pairing.ext' {G : Net} {P Q : Pairing G} (h1 : ∀ b, P.rowP b = Q.rowP b)
    (h2 : ∀ b, P.colP b = Q.colP b) : P = Q := by
  obtain ⟨r1, c1, _, _, _, _⟩ := P
  obtain ⟨r2, c2, _, _, _, _⟩ := Q
  simp only at h1 h2
  obtain rfl : r1 = r2 := funext h1
  obtain rfl : c1 = c2 := funext h2
  rfl
end OMA.Net
namespace OMA.Box
noncomputable section
open OMA.Net
section ToPerm
variable {u : List Letter} (hbal : 𝒜            (BU u) = 𝒜            (BV u))
lemma bool_ne_false {a c : Bool} (h : a ≠ c) (hc : c = false) : ¬ a = false := by
  subst hc; simpa using h
lemma bool_eq_false {a c : Bool} (h : a ≠ c) (hc : ¬ c = false) : a = false := by
  cases a <;> cases c <;> simp_all
def permOf (F : Bx u → Bx u) (hF : ∀ b, (u.get (F b).1).2 ≠ (u.get b.1).2)
    (hFF : ∀ b, F (F b) = b) : Equiv.Perm (Fin (𝒜            (BU u))) where
  toFun s := (eV u hbal).symm ⟨F (eU u s).1, bool_ne_false (hF _) (eU u s).2⟩
  invFun v := (eU u).symm ⟨F (eV u hbal v).1, bool_eq_false (hF _) (eV u hbal v).2⟩
  left_inv s := by
    rw [Equiv.symm_apply_eq]
    apply Subtype.ext
    show F (eV u hbal ((eV u hbal).symm ⟨F (eU u s).1, _⟩)).1 = (eU u s).1
    rw [Equiv.apply_symm_apply]
    exact hFF _
  right_inv v := by
    rw [Equiv.symm_apply_eq]
    apply Subtype.ext
    show F (eU u ((eU u).symm ⟨F (eV u hbal v).1, _⟩)).1 = (eV u hbal v).1
    rw [Equiv.apply_symm_apply]
    exact hFF _
def toPerm (P : Pairing (wnet u)) :
    Equiv.Perm (Fin (𝒜            (BU u))) × Equiv.Perm (Fin (𝒜            (BU u))) :=
  (permOf hbal P.rowP P.rowP_adj P.rowP_rowP, permOf hbal P.colP P.colP_adj P.colP_colP)
lemma wpair_toPerm (P : Pairing (wnet u)) :
    wpair hbal (toPerm hbal P).1 (toPerm hbal P).2 = P := by
  refine Pairing.ext' (fun b => ?_) (fun b => ?_)
  · show rowP hbal (permOf hbal P.rowP P.rowP_adj P.rowP_rowP) b = P.rowP b
    unfold rowP
    split_ifs with h
    · simp [permOf] <;> rfl
    · simp [permOf] <;> rfl
  · show colP hbal (permOf hbal P.colP P.colP_adj P.colP_colP) b = P.colP b
    unfold colP
    split_ifs with h
    · simp [permOf] <;> rfl
    · simp [permOf] <;> rfl
lemma toPerm_wpair (σ τ : Equiv.Perm (Fin (𝒜            (BU u)))) :
    toPerm hbal (wpair hbal σ τ) = (σ, τ) := by
  refine Prod.ext (Equiv.ext fun s => ?_) (Equiv.ext fun s => ?_)
  · show (eV u hbal).symm ⟨rowP hbal σ (eU u s).1, _⟩ = σ s
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (rowP_eU hbal σ s)
  · show (eV u hbal).symm ⟨colP hbal τ (eU u s).1, _⟩ = τ s
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (colP_eU hbal τ s)
lemma wpair_inj {q q' : Equiv.Perm (Fin (𝒜            (BU u))) × Equiv.Perm (Fin (𝒜            (BU u)))}
    (h : wpair hbal q.1 q.2 = wpair hbal q'.1 q'.2) : q = q' := by
  have := congrArg (toPerm hbal) h
  rwa [toPerm_wpair, toPerm_wpair] at this
end ToPerm
lemma bal_of_pairing {u : List Letter} (P : Pairing (wnet u)) :
    𝒜            (BU u) = 𝒜            (BV u) :=
  𝓪                 
    { toFun := fun b => ⟨P.rowP b.1, bool_ne_false (P.rowP_adj b.1) b.2⟩
      invFun := fun c => ⟨P.rowP c.1, bool_eq_false (P.rowP_adj c.1) c.2⟩
      left_inv := fun b => Subtype.ext (P.rowP_rowP b.1)
      right_inv := fun c => Subtype.ext (P.rowP_rowP c.1) }
namespace Sub
variable {u w : List Letter} (S : Sub u w)
def resP (P : Pairing (wnet w))
    (hR : ∀ b, S.c ≤ (P.rowP (S.box b)).1.val ∧ (P.rowP (S.box b)).1.val < S.c + u.length)
    (hC : ∀ b, S.c ≤ (P.colP (S.box b)).1.val ∧ (P.colP (S.box b)).1.val < S.c + u.length) :
    Pairing (wnet u) where
  rowP b := S.unbox (P.rowP (S.box b)) (hR b).1 (hR b).2
  colP b := S.unbox (P.colP (S.box b)) (hC b).1 (hC b).2
  rowP_rowP b := S.box_inj (by erw [S.box_unbox, S.box_unbox, P.rowP_rowP])
  colP_colP b := S.box_inj (by erw [S.box_unbox, S.box_unbox, P.colP_colP])
  rowP_adj b := by
    show (u.get (S.unbox _ _ _).1).2 ≠ (u.get b.1).2
    erw [← S.adj_box, ← S.adj_box, S.box_unbox]
    exact P.rowP_adj _
  colP_adj b := by
    show (u.get (S.unbox _ _ _).1).2 ≠ (u.get b.1).2
    erw [← S.adj_box, ← S.adj_box, S.box_unbox]
    exact P.colP_adj _
end Sub
section Classify
variable {N : ℕ}
theorem glue_res (x : Letter) (rest : List Letter) (t : ℕ) (ht : t < rest.length)
    (hZx : rest.get ⟨t, ht⟩ = (x.1, !x.2)) (P : Pairing (wnet (x :: rest)))
    (hM : ∀ b : Bx (x :: rest), b.1 = z0 x rest → (P.rowP b).1 = zZ x rest t ht ∧
      (P.rowP b).2.val = b.2.val ∧ (P.colP b).1 = zZ x rest t ht ∧ (P.colP b).2.val = b.2.val)
    (hRA hCA hRB hCB) :
    glueP x rest t ht hZx ((subA x rest t).resP P hRA hCA) ((subB x rest t ht).resP P hRB hCB) = P := by
  have hlZ := len_zZ x rest t ht hZx
  have back : ∀ (F : Bx (x :: rest) → Bx (x :: rest)) (hFF : ∀ b, F (F b) = b)
      (hF : ∀ b : Bx (x :: rest), b.1 = z0 x rest → (F b).1 = zZ x rest t ht ∧ (F b).2.val = b.2.val)
      (b : Bx (x :: rest)), b.1 = zZ x rest t ht → (F b).1 = z0 x rest ∧ (F b).2.val = b.2.val := by
    intro F hFF hF b hb
    have hi : b.2.val < len x := by
      have := pos_lt b _ hb; rwa [hlZ] at this
    obtain ⟨h1, h2⟩ := hF ⟨z0 x rest, ⟨b.2.val, hi⟩⟩ rfl
    have e : F ⟨z0 x rest, ⟨b.2.val, hi⟩⟩ = b := bx_ext (h1.trans hb.symm) h2
    have e2 := congrArg F e
    rw [hFF] at e2
    exact ⟨(congrArg Sigma.fst e2).symm, (congrArg (fun c : Bx (x :: rest) => c.2.val) e2).symm⟩
  have bR := back P.rowP P.rowP_rowP (fun b hb => ⟨(hM b hb).1, (hM b hb).2.1⟩)
  have bC := back P.colP P.colP_colP (fun b hb => ⟨(hM b hb).2.2.1, (hM b hb).2.2.2⟩)
  refine Pairing.ext' (fun b => ?_) (fun b => ?_)
  · show glueF x rest t ht hZx _ _ b = P.rowP b
    rcases box_cases x rest t ht b with h | h | ⟨b', rfl⟩ | ⟨b', rfl⟩
    · obtain ⟨h1, h2⟩ := glueF_z0 x rest t ht hZx
        ((subA x rest t).resP P hRA hCA).rowP ((subB x rest t ht).resP P hRB hCB).rowP b h
      exact bx_ext (h1.trans (hM b h).1.symm) (h2.trans (hM b h).2.1.symm)
    · obtain ⟨h1, h2⟩ := glueF_zZ x rest t ht hZx
        ((subA x rest t).resP P hRA hCA).rowP ((subB x rest t ht).resP P hRB hCB).rowP b h
      exact bx_ext (h1.trans (bR b h).1.symm) (h2.trans (bR b h).2.symm)
    · exact (glueF_A x rest t ht hZx ((subA x rest t).resP P hRA hCA).rowP
        ((subB x rest t ht).resP P hRB hCB).rowP b').trans
        (Sub.box_unbox (subA x rest t) (P.rowP ((subA x rest t).box b')) (hRA b').1 (hRA b').2)
    · exact (glueF_B x rest t ht hZx ((subA x rest t).resP P hRA hCA).rowP
        ((subB x rest t ht).resP P hRB hCB).rowP b').trans
        (Sub.box_unbox (subB x rest t ht) (P.rowP ((subB x rest t ht).box b')) (hRB b').1 (hRB b').2)
  · show glueF x rest t ht hZx _ _ b = P.colP b
    rcases box_cases x rest t ht b with h | h | ⟨b', rfl⟩ | ⟨b', rfl⟩
    · obtain ⟨h1, h2⟩ := glueF_z0 x rest t ht hZx
        ((subA x rest t).resP P hRA hCA).colP ((subB x rest t ht).resP P hRB hCB).colP b h
      exact bx_ext (h1.trans (hM b h).2.2.1.symm) (h2.trans (hM b h).2.2.2.symm)
    · obtain ⟨h1, h2⟩ := glueF_zZ x rest t ht hZx
        ((subA x rest t).resP P hRA hCA).colP ((subB x rest t ht).resP P hRB hCB).colP b h
      exact bx_ext (h1.trans (bC b h).1.symm) (h2.trans (bC b h).2.symm)
    · exact (glueF_A x rest t ht hZx ((subA x rest t).resP P hRA hCA).colP
        ((subB x rest t ht).resP P hRB hCB).colP b').trans
        (Sub.box_unbox (subA x rest t) (P.colP ((subA x rest t).box b')) (hCA b').1 (hCA b').2)
    · exact (glueF_B x rest t ht hZx ((subA x rest t).resP P hRA hCA).colP
        ((subB x rest t ht).resP P hRB hCB).colP b').trans
        (Sub.box_unbox (subB x rest t ht) (P.colP ((subB x rest t ht).box b')) (hCB b').1 (hCB b').2)
lemma len_eq_of {a c : Letter} (ha : a.1 ≠ 0) (hc : c.1 ≠ 0) (h : len a = len c) : a.1 = c.1 := by
  unfold len at h
  rcases 𝖔            a.1 1 with h1 | h1 <;> rcases 𝖔            c.1 1 with h2 | h2
  all_goals first | omega | (rw [max_eq_left h1, max_eq_left h2] at h; exact h)
theorem classify (x : Letter) (hk : x.1 ≠ 0) (rest : List Letter)
    (hbal : 𝒜            (BU (x :: rest)) = 𝒜            (BV (x :: rest)))
    (hr : 2 ≤ (x :: rest).length) (hN : 1 ≤ N)
    (σ τ : Equiv.Perm (Fin (𝒜            (BU (x :: rest))))) :
    small N (x :: rest) hbal σ τ ∨ ∃ t, ∃ ht : t < rest.length,
      ∃ hZx : rest.get ⟨t, ht⟩ = (x.1, !x.2), ∃ PA : Pairing (wnet (rest.take t)),
        ∃ PB : Pairing (wnet (rest.drop (t + 1))),
          glueP x rest t ht hZx PA PB = wpair hbal σ τ := by
  classical
  have h0 : 0 < (x :: rest).length := by simp
  rcases step1 hbal σ τ h0 hr hN hk with ⟨Z, hZ⟩ | hs
  swap; · exact Or.inl hs
  rcases step2 hbal σ τ h0 hr hN Z hZ with hRC | hs
  swap; · exact Or.inl hs
  have hZr : ∀ i, (rowP hbal σ ⟨⟨0, h0⟩, i⟩).1 = Z := fun i => (hZ i).1
  rcases step3 hbal σ τ h0 hr hN Z hZr hRC with hsurj | hs
  swap; · exact Or.inl hs
  rcases step4 hbal σ τ h0 hr hN Z hZr hRC hsurj with hpos | hs
  swap; · exact Or.inl hs
  by_cases hU : ((x :: rest).get Z).1 = 0
  · exact Or.inl (step5 hbal σ τ h0 hr hN Z hZr hpos hRC hk hU)
  have hlen := len_pos x
  have hZ0 : Z.val ≠ 0 := fun h => letter_rowP_ne hbal σ ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩
    ((hZr ⟨0, hlen⟩).trans (Fin.ext h))
  have hlZ : len ((x :: rest).get Z) = len x := by
    apply le_antisymm
    · by_contra hc
      push Not at hc
      obtain ⟨i, hi⟩ := hsurj ⟨Z, ⟨len x, hc⟩⟩ rfl
      have h1 := hpos i
      rw [hi] at h1
      have h2 : i.val < len x := i.isLt
      simp only at h1
      omega
    · have := pos_lt _ _ (hZr ⟨len x - 1, by show len x - 1 < len x; omega⟩)
      rw [hpos] at this
      simp only at this
      omega
  have hadj : ((x :: rest).get Z).2 ≠ x.2 := by
    have := adj_rowP hbal σ ⟨⟨0, h0⟩, ⟨0, hlen⟩⟩
    rwa [hZr ⟨0, hlen⟩] at this
  set t := Z.val - 1 with htdef
  have ht : t < rest.length := by have := Z.isLt; simp only [𝒩               ] at this; omega
  have hZeq : Z = zZ x rest t ht := Fin.ext (by simp only [zZ]; omega)
  have hget : (x :: rest).get Z = rest.get ⟨t, ht⟩ := by
    rw [hZeq]; rfl
  have hZx : rest.get ⟨t, ht⟩ = (x.1, !x.2) := by
    rw [← hget]
    refine Prod.ext (len_eq_of hU hk hlZ) ?_
    show ((x :: rest).get Z).2 = !x.2
    revert hadj; cases ((x :: rest).get Z).2 <;> cases x.2 <;> decide
  by_cases hsp : ∃ b : Bx (x :: rest), Z.val < b.1.val ∧
      ((1 ≤ (rowP hbal σ b).1.val ∧ (rowP hbal σ b).1.val < Z.val) ∨
        (1 ≤ (colP hbal τ b).1.val ∧ (colP hbal τ b).1.val < Z.val))
  · obtain ⟨b, hbB, hbA⟩ := hsp
    exact Or.inl (step6 hbal σ τ h0 hr hN Z hZr hpos hRC hlZ hk hU (fun e => hadj e.symm) b hbB hbA)
  have hsp' : ∀ b : Bx (x :: rest), Z.val < b.1.val →
      ¬ (1 ≤ (rowP hbal σ b).1.val ∧ (rowP hbal σ b).1.val < Z.val) ∧
        ¬ (1 ≤ (colP hbal τ b).1.val ∧ (colP hbal τ b).1.val < Z.val) :=
    fun b hb => ⟨fun h => hsp ⟨b, hb, Or.inl h⟩, fun h => hsp ⟨b, hb, Or.inr h⟩⟩
  right
  refine ⟨t, ht, hZx, ?_⟩
  set P := wpair hbal σ τ with hP
  have mR : ∀ i : Fin (len x), P.rowP ⟨z0 x rest, i⟩ = ⟨Z, ⟨i.val, by
      change i.val < len ((x :: rest).get Z); rw [hlZ]; exact i.isLt⟩⟩ :=
    fun i => bx_ext (hZr i) (hpos i)
  have mC : ∀ i : Fin (len x), P.colP ⟨z0 x rest, i⟩ = ⟨Z, ⟨i.val, by
      change i.val < len ((x :: rest).get Z); rw [hlZ]; exact i.isLt⟩⟩ :=
    fun i => (hRC i).symm.trans (mR i)
  have hM : ∀ b : Bx (x :: rest), b.1 = z0 x rest → (P.rowP b).1 = zZ x rest t ht ∧
      (P.rowP b).2.val = b.2.val ∧ (P.colP b).1 = zZ x rest t ht ∧ (P.colP b).2.val = b.2.val := by
    rintro ⟨u, i⟩ hb
    simp only at hb
    subst hb
    have e1 := congrArg (fun c : Bx (x :: rest) => c.2.val) (mR i)
    have e2 := congrArg (fun c : Bx (x :: rest) => c.2.val) (mC i)
    exact ⟨(congrArg Sigma.fst (mR i)).trans hZeq, e1, (congrArg Sigma.fst (mC i)).trans hZeq, e2⟩
  have inv0 : ∀ (F : Bx (x :: rest) → Bx (x :: rest)) (hFF : ∀ b, F (F b) = b)
      (hF : ∀ i : Fin (len x), F ⟨z0 x rest, i⟩ = ⟨Z, ⟨i.val, by rw [hlZ]; exact i.isLt⟩⟩)
      (b : Bx (x :: rest)), b.1.val ≠ 0 → b.1 ≠ Z → (F b).1.val ≠ 0 ∧ (F b).1 ≠ Z := by
    intro F hFF hF b hb0 hbZ
    constructor
    · intro h
      have hi : (F b).2.val < len x := by
        have := (F b).2.isLt
        change (F b).2.val < len ((x :: rest).get (F b).1) at this
        have h5 : len ((x :: rest).get (F b).1) = len x := by
          rw [show (F b).1 = z0 x rest from Fin.ext h]; rfl
        omega
      have e : F b = ⟨z0 x rest, ⟨(F b).2.val, hi⟩⟩ := bx_ext (Fin.ext h) rfl
      have e2 := (hFF b).symm.trans ((congrArg F e).trans (hF ⟨(F b).2.val, hi⟩))
      exact hbZ (congrArg Sigma.fst e2)
    · intro h
      have hi : (F b).2.val < len x := by
        have := (F b).2.isLt
        change (F b).2.val < len ((x :: rest).get (F b).1) at this
        have h5 : len ((x :: rest).get (F b).1) = len x := by rw [h, hlZ]
        omega
      have e : F b = F ⟨z0 x rest, ⟨(F b).2.val, hi⟩⟩ :=
        (bx_ext (y := ⟨Z, ⟨(F b).2.val, by rw [hlZ]; exact hi⟩⟩) h rfl).trans
          (hF ⟨(F b).2.val, hi⟩).symm
      have := congrArg F e
      rw [hFF, hFF] at this
      exact hb0 (by rw [this]; rfl)
  have iR := inv0 P.rowP P.rowP_rowP mR
  have iC := inv0 P.colP P.colP_colP mC
  have hZv : Z.val = t + 1 := by omega
  have outB : ∀ (F : Bx (x :: rest) → Bx (x :: rest)) (hFF : ∀ b, F (F b) = b)
      (iF : ∀ b : Bx (x :: rest), b.1.val ≠ 0 → b.1 ≠ Z → (F b).1.val ≠ 0 ∧ (F b).1 ≠ Z)
      (nA : ∀ b : Bx (x :: rest), Z.val < b.1.val → ¬ (1 ≤ (F b).1.val ∧ (F b).1.val < Z.val)),
      (∀ b : Bx (x :: rest), Z.val < b.1.val → Z.val < (F b).1.val) ∧
        (∀ b : Bx (x :: rest), 1 ≤ b.1.val → b.1.val < Z.val →
          1 ≤ (F b).1.val ∧ (F b).1.val < Z.val) := by
    intro F hFF iF nA
    have hB : ∀ b : Bx (x :: rest), Z.val < b.1.val → Z.val < (F b).1.val := by
      intro b hb
      have h1 := iF b (by omega) (fun e => by rw [e] at hb; omega)
      have h2 := nA b hb
      have h3 : (F b).1.val ≠ Z.val := fun e => h1.2 (Fin.ext e)
      omega
    refine ⟨hB, fun b hb1 hb2 => ?_⟩
    have h1 := iF b (by omega) (fun e => by rw [e] at hb2; omega)
    have h3 : (F b).1.val ≠ Z.val := fun e => h1.2 (Fin.ext e)
    by_contra hc
    have h4 : Z.val < (F b).1.val := by omega
    have := hB (F b) h4
    rw [hFF] at this
    omega
  obtain ⟨RB, RA⟩ := outB P.rowP P.rowP_rowP iR (fun b hb => (hsp' b hb).1)
  obtain ⟨CB, CA⟩ := outB P.colP P.colP_colP iC (fun b hb => (hsp' b hb).2)
  have hlA := len_take rest t ht
  have hlB := len_drop rest t
  refine ⟨(subA x rest t).resP P (fun b => ?_) (fun b => ?_),
    (subB x rest t ht).resP P (fun b => ?_) (fun b => ?_), glue_res x rest t ht hZx P hM _ _ _ _⟩
  · have hb := b.1.isLt
    have := RA ((subA x rest t).box b) (by show 1 ≤ b.1.val + 1; omega)
      (by show b.1.val + 1 < Z.val; omega)
    show 1 ≤ _ ∧ _ < 1 + _
    omega
  · have hb := b.1.isLt
    have := CA ((subA x rest t).box b) (by show 1 ≤ b.1.val + 1; omega)
      (by show b.1.val + 1 < Z.val; omega)
    show 1 ≤ _ ∧ _ < 1 + _
    omega
  · have hb := b.1.isLt
    have h1 := RB ((subB x rest t ht).box b) (by show Z.val < b.1.val + (t + 2); omega)
    have h2 : (P.rowP ((subB x rest t ht).box b)).1.val < rest.length + 1 :=
      (P.rowP ((subB x rest t ht).box b)).1.isLt
    show t + 2 ≤ _ ∧ _ < t + 2 + _
    omega
  · have hb := b.1.isLt
    have h1 := CB ((subB x rest t ht).box b) (by show Z.val < b.1.val + (t + 2); omega)
    have h2 : (P.colP ((subB x rest t ht).box b)).1.val < rest.length + 1 :=
      (P.colP ((subB x rest t ht).box b)).1.isLt
    show t + 2 ≤ _ ∧ _ < t + 2 + _
    omega
end Classify
end
end OMA.Box
end
section
open Filter Topology Finset
namespace OMA.Wg
def cyc {p} (π : Equiv.Perm (Fin p)) : ℕ :=
  π.cycleType.card + (𝒢.filter           fun x => π x = x).card
noncomputable def gram (p D : ℕ) : Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℝ :=
  𝔇         fun σ τ => (D:ℝ) ^ cyc (σ⁻¹ * τ)
noncomputable def wg (p D : ℕ) := (gram p D)⁻¹
section Count
variable {p : ℕ}
theorem card_fix_add (π : Equiv.Perm (Fin p)) :
    (𝒢.filter           fun x => π x = x).card + π.support.card = p := by
  have h := 𝒯                                      (s := (𝒢           : Finset (Fin p)))
    (fun x => π x = x)
  have hs : π.support = 𝒢.filter           fun x => ¬ π x = x := by
    ext x; simp
  rw [hs, h, 𝓁               , 𝒿               ]
theorem two_mul_card_le (π : Equiv.Perm (Fin p)) : 2 * π.cycleType.card ≤ π.support.card := by
  rw [← Equiv.Perm.sum_cycleType, mul_comm, ← smul_eq_mul]
  exact Multiset.card_nsmul_le_sum (fun x hx => Equiv.Perm.two_le_of_mem_cycleType hx)
theorem cyc_add (π : Equiv.Perm (Fin p)) : cyc π + π.support.card = p + π.cycleType.card := by
  have := card_fix_add π; unfold cyc; omega
theorem cyc_le (π : Equiv.Perm (Fin p)) : cyc π ≤ p := by
  have := cyc_add π; have := two_mul_card_le π; omega
theorem cyc_eq_iff (π : Equiv.Perm (Fin p)) : cyc π = p ↔ π = 1 := by
  constructor
  · intro h
    have h1 := cyc_add π; have h2 := two_mul_card_le π
    have h3 : π.support.card = 0 := by omega
    exact Equiv.Perm.support_eq_empty_iff.mp (𝓧.mp                   h3)
  · rintro rfl; simp [cyc]
theorem cyc_lt (π : Equiv.Perm (Fin p)) (h : π ≠ 1) : cyc π < p :=
  lt_of_le_of_ne (cyc_le π) (fun h' => h ((cyc_eq_iff π).mp h'))
theorem cyc_one : cyc (1 : Equiv.Perm (Fin p)) = p := (cyc_eq_iff 1).mpr rfl
theorem cyc_conj (ρ π : Equiv.Perm (Fin p)) : cyc (ρ * π * ρ⁻¹) = cyc π := by
  have h1 := cyc_add (ρ * π * ρ⁻¹); have h2 := cyc_add π
  rw [Equiv.Perm.cycleType_conj, Equiv.Perm.card_support_conj] at h1
  omega
end Count
section Fix
variable {p : ℕ}
def Fx (π : Equiv.Perm (Fin p)) : Submodule ℝ (Fin p → ℝ) where
  carrier := {f | ∀ x, f (π x) = f x}
  add_mem' := by
    intro f g hf hg x
    simp only [𝖈                ] at *
    simp [hf x, hg x]
  zero_mem' := by intro x; simp
  smul_mem' := by
    intro c f hf x
    simp only [𝖈                ] at *
    simp [hf x]
theorem mem_Fx {π : Equiv.Perm (Fin p)} {f : Fin p → ℝ} : f ∈ Fx π ↔ ∀ x, f (π x) = f x :=
  Iff.rfl
theorem Fx_one : Fx (1 : Equiv.Perm (Fin p)) = ⊤ := by
  ext f; simp [mem_Fx]
theorem finrank_Fx_one : Module.finrank ℝ (Fx (1 : Equiv.Perm (Fin p))) = p := by
  rw [Fx_one, finrank_top, Module.finrank_fin_fun]
theorem Fx_inf_le (σ τ : Equiv.Perm (Fin p)) : Fx σ ⊓ Fx τ ≤ Fx (σ * τ) := by
  intro f hf
  rw [Submodule.mem_inf, mem_Fx, mem_Fx] at hf
  rw [mem_Fx]; intro x
  simp [Equiv.Perm.mul_apply, hf.1, hf.2]
theorem finrank_Fx_cycle {σ : Equiv.Perm (Fin p)} (hσ : σ.IsCycle) :
    Module.finrank ℝ (Fx σ) + σ.support.card = p + 1 := by
  classical
  obtain ⟨x0, hx0, hsc⟩ := hσ
  have hx0s : x0 ∈ σ.support := Equiv.Perm.mem_support.mpr hx0
  set S := σ.support.erase x0 with hS
  let L : (Fin p → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun f y => f y - f x0
      map_add' := by intro f g; ext y; simp; ring
      map_smul' := by intro c f; ext y; simp; ring }
  have hker : LinearMap.ker L = Fx σ := by
    ext f
    rw [LinearMap.mem_ker, mem_Fx]
    constructor
    · intro hf
      have key : ∀ y ∈ σ.support, f y = f x0 := by
        intro y hy
        by_cases hyx : y = x0
        · rw [hyx]
        · have := congrFun hf ⟨y, 𝓰.mpr                ⟨hyx, hy⟩⟩
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
          linarith
      intro x
      by_cases hx : x ∈ σ.support
      · rw [key x hx, key (σ x) (Equiv.Perm.apply_mem_support.mpr hx)]
      · rw [Equiv.Perm.notMem_support.mp hx]
    · intro hf
      have hpow : ∀ n : ℕ, ∀ x, f ((σ ^ n) x) = f x := by
        intro n; induction n with
        | zero => intro x; simp
        | succ n ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]
      ext ⟨y, hy⟩
      have hy' : y ∈ σ.support := Ň                       hy
      obtain ⟨n, -, hn⟩ := (hsc (Equiv.Perm.mem_support.mp hy')).exists_pow_eq'
      subst hn
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      rw [hpow, sub_self]
  have hsurj : ā                   L := by
    intro g
    refine ⟨fun y => if h : y ∈ S then g ⟨y, h⟩ else 0, ?_⟩
    ext ⟨y, hy⟩
    have hx0S : x0 ∉ S := ń                   x0 _
    simp [L, hy, hx0S]
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fin_fun] at hrk
  have hcard : 𝒜            S = σ.support.card - 1 := by
    rw [č               , hS, 𝕠                        hx0s]
  have hpos : 1 ≤ σ.support.card := 𝔒.mpr               ⟨x0, hx0s⟩
  omega
theorem Fx_mul_of_disjoint {σ τ : Equiv.Perm (Fin p)} (h : σ.Disjoint τ) :
    Fx (σ * τ) = Fx σ ⊓ Fx τ := by
  apply le_antisymm
  · intro f hf
    rw [mem_Fx] at hf
    rw [Submodule.mem_inf, mem_Fx, mem_Fx]
    constructor
    · intro x
      rcases h x with hx | hx
      · rw [hx]
      · have := hf x; rwa [Equiv.Perm.mul_apply, hx] at this
    · intro x
      rcases h x with hx | hx
      · have := hf x
        rwa [h.commute.eq, Equiv.Perm.mul_apply, hx] at this
      · rw [hx]
  · exact Fx_inf_le σ τ
theorem Fx_sup_of_disjoint {σ τ : Equiv.Perm (Fin p)} (h : σ.Disjoint τ) :
    Fx σ ⊔ Fx τ = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [Submodule.mem_sup]
  refine ⟨fun x => if σ x = x then g x else 0, ?_, fun x => if σ x = x then 0 else g x, ?_, ?_⟩
  · rw [mem_Fx]; intro x
    by_cases hx : σ x = x
    · simp [hx]
    · have : σ (σ x) ≠ σ x := fun h' => hx (σ.injective h')
      simp [hx, this]
  · rw [mem_Fx]; intro x
    by_cases hx : τ x = x
    · rw [hx]
    · have h1 : σ x = x := (h x).resolve_right hx
      have h2 : σ (τ x) = τ x := (h (τ x)).resolve_right (fun h' => hx (τ.injective h'))
      simp [h1, h2]
  · ext x; by_cases hx : σ x = x <;> simp [hx]
theorem finrank_Fx (π : Equiv.Perm (Fin p)) : Module.finrank ℝ (Fx π) = cyc π := by
  suffices h : Module.finrank ℝ (Fx π) + π.support.card = p + π.cycleType.card by
    have := cyc_add π; omega
  induction π using Equiv.Perm.cycle_induction_on with
  | base_one =>
    simp only [Equiv.Perm.support_one, Equiv.Perm.cycleType_one, Œ                ,
      Multiset.card_zero, add_zero]
    exact finrank_Fx_one
  | base_cycles σ hσ =>
    rw [hσ.cycleType, Multiset.card_singleton]; exact finrank_Fx_cycle hσ
  | induction_disjoint σ τ hd _ hσ hτ =>
    rw [Fx_mul_of_disjoint hd, hd.cycleType_mul, hd.card_support_mul, Multiset.card_add]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Fx σ) (Fx τ)
    rw [Fx_sup_of_disjoint hd, finrank_top, Module.finrank_fin_fun] at h1
    omega
theorem finrank_le_p (U : Submodule ℝ (Fin p → ℝ)) : Module.finrank ℝ U ≤ p := by
  have := Submodule.finrank_le U; rwa [Module.finrank_fin_fun] at this
theorem cyc_triangle (σ τ : Equiv.Perm (Fin p)) : cyc σ + cyc τ ≤ p + cyc (σ * τ) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Fx σ) (Fx τ)
  have h2 := finrank_le_p (Fx σ ⊔ Fx τ)
  have h3 := Submodule.finrank_mono (Fx_inf_le σ τ)
  rw [finrank_Fx, finrank_Fx] at h1
  rw [finrank_Fx] at h3
  omega
theorem geo_Fx {ρ π : Equiv.Perm (Fin p)} (h : cyc ρ + cyc (ρ⁻¹ * π) = p + cyc π) :
    Fx π ≤ Fx ρ := by
  have hle : Fx ρ ⊓ Fx (ρ⁻¹ * π) ≤ Fx π := by
    have := Fx_inf_le ρ (ρ⁻¹ * π); rwa [mul_inv_cancel_left] at this
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Fx ρ) (Fx (ρ⁻¹ * π))
  have h2 := finrank_le_p (Fx ρ ⊔ Fx (ρ⁻¹ * π))
  rw [finrank_Fx, finrank_Fx] at h1
  have heq : Fx ρ ⊓ Fx (ρ⁻¹ * π) = Fx π :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_Fx]; omega)
  rw [← heq]; exact inf_le_left
end Fix
section Lead
variable {p : ℕ}
def len (π : Equiv.Perm (Fin p)) : ℕ := p - cyc π
def Geo (ρ π : Equiv.Perm (Fin p)) : Prop := cyc ρ + cyc (ρ⁻¹ * π) = p + cyc π
instance (ρ π : Equiv.Perm (Fin p)) : Decidable (Geo ρ π) :=
  inferInstanceAs (Decidable (_ = _))
theorem len_one : len (1 : Equiv.Perm (Fin p)) = 0 := by simp [len, cyc_one]
theorem len_eq_zero_iff (π : Equiv.Perm (Fin p)) : len π = 0 ↔ π = 1 := by
  have := cyc_le π; rw [← cyc_eq_iff]; unfold len; omega
theorem len_tri (σ ρ τ : Equiv.Perm (Fin p)) :
    len (σ⁻¹ * τ) ≤ len (σ⁻¹ * ρ) + len (ρ⁻¹ * τ) := by
  have h := cyc_triangle (σ⁻¹ * ρ) (ρ⁻¹ * τ)
  rw [show σ⁻¹ * ρ * (ρ⁻¹ * τ) = σ⁻¹ * τ by group] at h
  have := cyc_le (σ⁻¹ * ρ); have := cyc_le (ρ⁻¹ * τ); have := cyc_le (σ⁻¹ * τ)
  unfold len; omega
theorem geo_iff_len (σ ρ τ : Equiv.Perm (Fin p)) :
    Geo (σ⁻¹ * ρ) (σ⁻¹ * τ) ↔ len (σ⁻¹ * τ) = len (σ⁻¹ * ρ) + len (ρ⁻¹ * τ) := by
  have e : (σ⁻¹ * ρ)⁻¹ * (σ⁻¹ * τ) = ρ⁻¹ * τ := by group
  unfold Geo len; rw [e]
  have := cyc_le (σ⁻¹ * ρ); have := cyc_le (ρ⁻¹ * τ); have := cyc_le (σ⁻¹ * τ)
  omega
theorem geo_self (π : Equiv.Perm (Fin p)) : Geo π π := by
  unfold Geo; rw [inv_mul_cancel, cyc_one]; omega
theorem len_geo_le {ρ π : Equiv.Perm (Fin p)} (h : Geo ρ π) : len ρ ≤ len π := by
  unfold Geo at h; unfold len
  have := cyc_le ρ; have := cyc_le (ρ⁻¹ * π); have := cyc_le π; omega
theorem len_geo_lt {ρ π : Equiv.Perm (Fin p)} (h : Geo ρ π) (hne : ρ ≠ π) : len ρ < len π := by
  have hne' : ρ⁻¹ * π ≠ 1 := by rwa [Ne, inv_mul_eq_one]
  have := cyc_lt _ hne'
  unfold Geo at h; unfold len
  have := cyc_le ρ; have := cyc_le π; omega
noncomputable def conv (f g : Equiv.Perm (Fin p) → ℝ) (π : Equiv.Perm (Fin p)) : ℝ :=
  ∑ α, if Geo α π then f α * g (α⁻¹ * π) else 0
noncomputable def dl (π : Equiv.Perm (Fin p)) : ℝ := if π = 1 then 1 else 0
noncomputable def cpow (f : Equiv.Perm (Fin p) → ℝ) : ℕ → Equiv.Perm (Fin p) → ℝ
  | 0 => dl
  | k + 1 => conv (cpow f k) f
def Lead (M : ℕ → Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℝ)
    (f : Equiv.Perm (Fin p) → ℝ) : Prop :=
  ∀ σ τ, Tendsto (fun D : ℕ => (D:ℝ) ^ len (σ⁻¹ * τ) * M D σ τ) atTop (𝓝 (f (σ⁻¹ * τ)))
theorem tendsto_inv_pow {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun D : ℕ => ((D:ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
  have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow k
  rw [zero_pow hk] at this
  exact this
theorem tendsto_inv_pow' (k : ℕ) :
    Tendsto (fun D : ℕ => ((D:ℝ)⁻¹) ^ k) atTop (𝓝 (if k = 0 then 1 else 0)) := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]; exact tendsto_inv_pow hk
theorem tendsto_entry {X : Type*} {l : Filter X}
    {A : X → Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℝ}
    {L : Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℝ} (h : Tendsto A l (𝓝 L))
    (σ τ : Equiv.Perm (Fin p)) : Tendsto (fun x => A x σ τ) l (𝓝 (L σ τ)) :=
  ((continuous_id.matrix_elem σ τ).tendsto L).comp h
variable {M N : ℕ → Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℝ}
  {f g : Equiv.Perm (Fin p) → ℝ}
theorem lead_mul (hM : Lead M f) (hN : Lead N g) : Lead (fun D => M D * N D) (conv f g) := by
  intro σ τ
  have hconv : conv f g (σ⁻¹ * τ) = ∑ ρ, if Geo (σ⁻¹ * ρ) (σ⁻¹ * τ) then
      f (σ⁻¹ * ρ) * g (ρ⁻¹ * τ) else 0 := by
    unfold conv
    refine Ă                 (Equiv.mulLeft σ) _ _ (fun α => ?_)
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_inv_rev, mul_assoc]
  rw [hconv]
  simp only [𝒲               , 𝓅             ]
  refine tendsto_finsetSum _ (fun ρ _ => ?_)
  by_cases hg : Geo (σ⁻¹ * ρ) (σ⁻¹ * τ)
  · rw [if_pos hg]
    have hl := (geo_iff_len σ ρ τ).mp hg
    refine ((hM σ ρ).mul (hN ρ τ)).congr (fun D => ?_)
    rw [hl, pow_add]; ring
  · rw [if_neg hg]
    have hlt : len (σ⁻¹ * τ) < len (σ⁻¹ * ρ) + len (ρ⁻¹ * τ) :=
      lt_of_le_of_ne (len_tri σ ρ τ) (fun h => hg ((geo_iff_len σ ρ τ).mpr h))
    obtain ⟨k, hk⟩ : ∃ k, len (σ⁻¹ * ρ) + len (ρ⁻¹ * τ) = len (σ⁻¹ * τ) + (k + 1) :=
      ⟨len (σ⁻¹ * ρ) + len (ρ⁻¹ * τ) - len (σ⁻¹ * τ) - 1, by omega⟩
    have h2 := ((hM σ ρ).mul (hN ρ τ)).mul (tendsto_inv_pow (k := k + 1) (by omega))
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with D hD
    have hD0 : (D:ℝ) ≠ 0 := 𝓚.mpr                (by omega)
    have e1 : (D:ℝ) ^ (k+1) * ((D:ℝ)⁻¹) ^ (k+1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hD0, one_pow]
    have e2 : (D:ℝ) ^ len (σ⁻¹ * ρ) * (D:ℝ) ^ len (ρ⁻¹ * τ) =
        (D:ℝ) ^ len (σ⁻¹ * τ) * (D:ℝ) ^ (k+1) := by
      rw [← pow_add, hk, pow_add]
    linear_combination (M D σ ρ * N D ρ τ * ((D:ℝ)⁻¹) ^ (k+1)) * e2 +
      ((D:ℝ) ^ len (σ⁻¹ * τ) * (M D σ ρ * N D ρ τ)) * e1
theorem lead_add (hM : Lead M f) (hN : Lead N g) : Lead (fun D => M D + N D) (f + g) := by
  intro σ τ
  rw [Pi.add_apply]
  refine ((hM σ τ).add (hN σ τ)).congr (fun D => ?_)
  simp only [𝕌               ]; ring
theorem lead_sub (hM : Lead M f) (hN : Lead N g) : Lead (fun D => M D - N D) (f - g) := by
  intro σ τ
  rw [Pi.sub_apply]
  refine ((hM σ τ).sub (hN σ τ)).congr (fun D => ?_)
  simp only [𝖁               ]; ring
theorem lead_sum {ι : Type*} (s : Finset ι)
    {M : ι → ℕ → Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℝ}
    {f : ι → Equiv.Perm (Fin p) → ℝ} (h : ∀ i ∈ s, Lead (M i) (f i)) :
    Lead (fun D => ∑ i ∈ s, M i D) (∑ i ∈ s, f i) := by
  intro σ τ
  simp only [ğ               , 𝓅             , 𝓯               ]
  exact tendsto_finsetSum s (fun i hi => h i hi σ τ)
theorem lead_one :
    Lead (fun _ => (1 : Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℝ)) dl := by
  intro σ τ
  by_cases h : σ = τ
  · subst h
    simp [dl, len_one]
  · have h' : σ⁻¹ * τ ≠ 1 := by rwa [Ne, inv_mul_eq_one]
    simp only [𝔾                   h, mul_zero, dl, if_neg h']
    exact tendsto_const_nhds
theorem lead_pow (hM : Lead M f) (k : ℕ) : Lead (fun D => M D ^ k) (cpow f k) := by
  induction k with
  | zero => simp only [pow_zero]; exact lead_one
  | succ k ih => simp only [pow_succ]; exact lead_mul ih hM
theorem lead_congr (h : ∀ᶠ D in atTop, M D = N D) (hM : Lead M f) : Lead N f := by
  intro σ τ
  refine (hM σ τ).congr' ?_
  filter_upwards [h] with D hD
  rw [hD]
theorem lead_unique (hf : Lead M f) (hg : Lead M g) : f = g := by
  funext π
  have h1 := hf 1 π; have h2 := hg 1 π
  simp only [inv_one, one_mul] at h1 h2
  exact tendsto_nhds_unique h1 h2
theorem lead_rem {R : ℕ → Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℝ}
    {L : Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℝ}
    (h : Tendsto (fun D : ℕ => ((D:ℝ) ^ (p+1)) • R D) atTop (𝓝 L)) : Lead R 0 := by
  intro σ τ
  rw [Pi.zero_apply]
  have hent := tendsto_entry h σ τ
  have hlp : len (σ⁻¹ * τ) ≤ p := Nat.sub_le _ _
  obtain ⟨k, hk⟩ : ∃ k, p + 1 = len (σ⁻¹ * τ) + (k + 1) := ⟨p - len (σ⁻¹ * τ), by omega⟩
  have h2 := hent.mul (tendsto_inv_pow (k := k + 1) (by omega))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with D hD
  have hD0 : (D:ℝ) ≠ 0 := 𝓚.mpr                (by omega)
  have e1 : (D:ℝ) ^ (k+1) * ((D:ℝ)⁻¹) ^ (k+1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hD0, one_pow]
  have e2 : (D:ℝ) ^ (p+1) = (D:ℝ) ^ len (σ⁻¹ * τ) * (D:ℝ) ^ (k+1) := by
    rw [← pow_add, ← hk]
  simp only [𝓠                , smul_eq_mul]
  linear_combination (R D σ τ * ((D:ℝ)⁻¹) ^ (k+1)) * e2 +
    ((D:ℝ) ^ len (σ⁻¹ * τ) * R D σ τ) * e1
end Lead
section Main
variable {p : ℕ}
noncomputable def Kn (p D : ℕ) : Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℝ :=
  𝔇         fun σ τ => ((D:ℝ)⁻¹) ^ len (σ⁻¹ * τ)
theorem gram_eq (D : ℕ) (hD : 1 ≤ D) : gram p D = ((D:ℝ) ^ p) • Kn p D := by
  ext σ τ
  simp only [gram, Kn, 𝒳              , 𝓠                , smul_eq_mul]
  have hD0 : (D:ℝ) ≠ 0 := 𝓚.mpr                (by omega)
  have hc := cyc_le (σ⁻¹ * τ)
  have e : (D:ℝ) ^ p = (D:ℝ) ^ cyc (σ⁻¹ * τ) * (D:ℝ) ^ len (σ⁻¹ * τ) := by
    rw [← pow_add]; congr 1; unfold len; omega
  rw [e, mul_assoc, ← mul_pow, mul_inv_cancel₀ hD0, one_pow, mul_one]
theorem Kn_lead : Lead (Kn p) (fun _ => 1) := by
  intro σ τ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with D hD
  have hD0 : (D:ℝ) ≠ 0 := 𝓚.mpr                (by omega)
  simp only [Kn, 𝒳              ]
  rw [← mul_pow, mul_inv_cancel₀ hD0, one_pow]
theorem Kn_tendsto : Tendsto (fun D => Kn p D) atTop (𝓝 1) := by
  refine tendsto_pi_nhds.2 (fun σ => tendsto_pi_nhds.2 (fun τ => ?_))
  simp only [Kn, 𝒳              ]
  have := tendsto_inv_pow' (len (σ⁻¹ * τ))
  by_cases h : σ = τ
  · subst h; simp [len_one]
  · have hl : len (σ⁻¹ * τ) ≠ 0 := by rw [Ne, len_eq_zero_iff, inv_mul_eq_one]; exact h
    rw [𝔾                   h]
    rwa [if_neg hl] at this
theorem Kn_inv_tendsto : Tendsto (fun D => (Kn p D)⁻¹) atTop (𝓝 1) := by
  have h1 : ContinuousAt Inv.inv (1 : Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℝ) := by
    apply continuousAt_matrix_inv
    rw [𝖉             , Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have := h1.tendsto.comp Kn_tendsto
  rwa [inv_one] at this
theorem Kn_det_eventually : ∀ᶠ D in atTop, IsUnit (Kn p D).det := by
  have hc : Continuous fun A : Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℝ => A.det :=
    continuous_id.matrix_det
  have h : Tendsto (fun D => (Kn p D).det) atTop (𝓝 1) := by
    have := (hc.tendsto 1).comp Kn_tendsto
    rwa [𝖉             ] at this
  filter_upwards [h.eventually_ne one_ne_zero] with D hD
  exact isUnit_iff_ne_zero.mpr hD
noncomputable def X1 (p : ℕ) : Matrix (Equiv.Perm (Fin p)) (Equiv.Perm (Fin p)) ℝ :=
  𝔇         fun σ τ => if σ = τ then (0:ℝ) else -(if len (σ⁻¹ * τ) - 1 = 0 then 1 else 0)
theorem DE_tendsto : Tendsto (fun D : ℕ => (D:ℝ) • (1 - Kn p D)) atTop (𝓝 (X1 p)) := by
  refine tendsto_pi_nhds.2 (fun σ => tendsto_pi_nhds.2 (fun τ => ?_))
  simp only [Kn, X1, 𝓠                , 𝖁               , 𝒳              , smul_eq_mul]
  by_cases h : σ = τ
  · subst h
    simp [len_one]
  · rw [if_neg h, 𝔾                   h]
    simp only [zero_sub]
    have hl : len (σ⁻¹ * τ) ≠ 0 := by rw [Ne, len_eq_zero_iff, inv_mul_eq_one]; exact h
    obtain ⟨m, hm⟩ : ∃ m, len (σ⁻¹ * τ) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hl).symm⟩
    rw [hm, 𝓋                 ]
    refine (tendsto_inv_pow' m).neg.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with D hD
    have hD0 : (D:ℝ) ≠ 0 := 𝓚.mpr                (by omega)
    have e : (D:ℝ) * (D:ℝ)⁻¹ = 1 := mul_inv_cancel₀ hD0
    rw [pow_succ]
    linear_combination (((D:ℝ)⁻¹) ^ m) * e
theorem rem_tendsto :
    Tendsto (fun D : ℕ => ((D:ℝ) ^ (p+1)) • ((Kn p D)⁻¹ * (1 - Kn p D) ^ (p+1)))
      atTop (𝓝 (1 * (X1 p) ^ (p+1))) := by
  refine (Kn_inv_tendsto.mul (DE_tendsto.pow (p+1))).congr (fun D => ?_)
  rw [smul_pow, 𝒴              ]
theorem neumann {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (h : IsUnit A.det)
    (m : ℕ) : A⁻¹ = ∑ k ∈ 𝒪            m, (1 - A) ^ k + A⁻¹ * (1 - A) ^ m := by
  have h1 := mul_neg_geom_sum (1 - A) m
  rw [sub_sub_cancel] at h1
  have h2 : ∑ k ∈ 𝒪            m, (1 - A) ^ k = A⁻¹ * (1 - (1 - A) ^ m) := by
    rw [← h1, ģ                                  _ _ h]
  rw [h2, 𝔁             , 𝔞             , sub_add_cancel]
noncomputable def moeb (p : ℕ) : Equiv.Perm (Fin p) → ℝ :=
  ∑ k ∈ 𝒪            (p+1), cpow (dl - fun _ => (1:ℝ)) k
theorem Kn_inv_lead : Lead (fun D => (Kn p D)⁻¹) (moeb p) := by
  have hS := lead_sum (𝒪            (p+1))
    (fun k _ => lead_pow (lead_sub lead_one (Kn_lead (p := p))) k)
  have hR := lead_rem (rem_tendsto (p := p))
  have h := lead_add hS hR
  rw [add_zero] at h
  refine lead_congr ?_ h
  filter_upwards [Kn_det_eventually] with D hD
  exact (neumann _ hD (p+1)).symm
theorem gram_isUnit (p : ℕ) : ∃ D0, ∀ D ≥ D0, IsUnit (gram p D).det := by
  obtain ⟨D0, hD0⟩ := eventually_atTop.mp
    ((Kn_det_eventually (p := p)).and (eventually_ge_atTop 1))
  refine ⟨D0, fun D hD => ?_⟩
  obtain ⟨h1, h2⟩ := hD0 D hD
  have hD' : (D:ℝ) ≠ 0 := 𝓚.mpr                (by omega)
  rw [gram_eq D h2, į              ]
  exact ((isUnit_iff_ne_zero.mpr (pow_ne_zero p hD')).pow _).mul h1
theorem wg_eq (D : ℕ) (hD : 1 ≤ D) (h : IsUnit (Kn p D).det) :
    wg p D = ((D:ℝ) ^ p)⁻¹ • (Kn p D)⁻¹ := by
  have hD0 : (D:ℝ) ^ p ≠ 0 := pow_ne_zero _ (𝓚.mpr                (by omega))
  unfold wg
  rw [gram_eq D hD]
  apply 𝕦                     
  rw [𝒰              , 𝒴              , smul_smul, inv_mul_cancel₀ hD0, one_smul,
    𝔄                      _ h]
theorem wg_tendsto (p : ℕ) (σ τ : Equiv.Perm (Fin p)) :
    Tendsto (fun D : ℕ => (D:ℝ) ^ (2*p - cyc (σ⁻¹*τ)) * wg p D σ τ) atTop
      (𝓝 (moeb p (σ⁻¹*τ))) := by
  refine (Kn_inv_lead σ τ).congr' ?_
  filter_upwards [Kn_det_eventually, eventually_ge_atTop 1] with D h hD
  have hp : (D:ℝ) ^ p ≠ 0 := pow_ne_zero _ (𝓚.mpr                (by omega))
  rw [wg_eq D hD h, 𝓠                , smul_eq_mul]
  have hc := cyc_le (σ⁻¹ * τ)
  have e : 2 * p - cyc (σ⁻¹ * τ) = p + len (σ⁻¹ * τ) := by unfold len; omega
  rw [e, pow_add]
  have e1 : (D:ℝ) ^ p * ((D:ℝ) ^ p)⁻¹ = 1 := mul_inv_cancel₀ hp
  linear_combination (-((D:ℝ) ^ len (σ⁻¹ * τ) * (Kn p D)⁻¹ σ τ)) * e1
theorem wg_bound (p : ℕ) : ∃ C, ∀ᶠ D in atTop, ∀ σ τ : Equiv.Perm (Fin p),
    |wg p D σ τ| * (D:ℝ) ^ (2*p - cyc (σ⁻¹*τ)) ≤ C := by
  refine ⟨∑ π, |moeb p π| + 1, ?_⟩
  rw [eventually_all]; intro σ
  rw [eventually_all]; intro τ
  have h := (wg_tendsto p σ τ).abs
  have h2 : |moeb p (σ⁻¹ * τ)| < ∑ π, |moeb p π| + 1 := by
    have := 𝕭                    (f := fun π => |moeb p π|) (fun π _ => abs_nonneg _)
      (𝒥               (σ⁻¹ * τ))
    linarith
  filter_upwards [h.eventually (gt_mem_nhds h2)] with D hD
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (D:ℝ) ^ (2*p - cyc (σ⁻¹*τ)))] at hD
  rw [mul_comm]; exact hD.le
theorem moeb_rec (p : ℕ) (π : Equiv.Perm (Fin p)) :
    ∑ ρ ∈ 𝒢.filter           (fun ρ => Geo ρ π), moeb p ρ = dl π := by
  have h1 := lead_mul (Kn_inv_lead (p := p)) Kn_lead
  have h2 : Lead (fun D => (Kn p D)⁻¹ * Kn p D) dl := by
    refine lead_congr ?_ lead_one
    filter_upwards [Kn_det_eventually] with D hD
    exact (𝔄                      _ hD).symm
  have := congrFun (lead_unique h1 h2) π
  rw [← this, 𝔃                ]
  simp [conv]
end Main
section Conj
variable {p : ℕ}
theorem Kn_conj (ρ : Equiv.Perm (Fin p)) (D : ℕ) :
    (Kn p D).submatrix (MulAut.conj ρ).toEquiv (MulAut.conj ρ).toEquiv = Kn p D := by
  ext σ τ
  simp only [𝕥                     , Kn, 𝒳              , MulEquiv.toEquiv_eq_coe,
    MulEquiv.coe_toEquiv, MulAut.conj_apply]
  rw [show (ρ * σ * ρ⁻¹)⁻¹ * (ρ * τ * ρ⁻¹) = ρ * (σ⁻¹ * τ) * ρ⁻¹ by group]
  unfold len; rw [cyc_conj]
theorem Kn_inv_conj (ρ σ τ : Equiv.Perm (Fin p)) (D : ℕ) :
    (Kn p D)⁻¹ (ρ * σ * ρ⁻¹) (ρ * τ * ρ⁻¹) = (Kn p D)⁻¹ σ τ := by
  have h := ĭ                          (Kn p D) (MulAut.conj ρ).toEquiv (MulAut.conj ρ).toEquiv
  rw [Kn_conj] at h
  have := congrFun (congrFun h σ) τ
  simp only [𝕥                     , MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
    MulAut.conj_apply] at this
  exact this.symm
theorem moeb_conj (p : ℕ) (ρ π : Equiv.Perm (Fin p)) : moeb p (ρ * π * ρ⁻¹) = moeb p π := by
  have h1 := Kn_inv_lead (p := p) 1 (ρ * π * ρ⁻¹)
  have h2 := Kn_inv_lead (p := p) 1 π
  simp only [inv_one, one_mul] at h1 h2
  have hf : (fun D : ℕ => (D:ℝ) ^ len (ρ * π * ρ⁻¹) * (Kn p D)⁻¹ 1 (ρ * π * ρ⁻¹)) =
      (fun D : ℕ => (D:ℝ) ^ len π * (Kn p D)⁻¹ 1 π) := by
    funext D
    have := Kn_inv_conj ρ 1 π D
    rw [mul_one, mul_inv_cancel] at this
    rw [this]; unfold len; rw [cyc_conj]
  rw [hf] at h1
  exact tendsto_nhds_unique h1 h2
theorem moeb_one (p : ℕ) : moeb p 1 = 1 := by
  have h := moeb_rec p 1
  have hs : 𝒢.filter           (fun ρ => Geo ρ (1 : Equiv.Perm (Fin p))) = {1} := by
    ext ρ
    simp only [𝒞                , 𝒥              , true_and, 𝒵                   ]
    constructor
    · intro hg
      unfold Geo at hg
      rw [mul_one, cyc_one] at hg
      have := cyc_le ρ; have := cyc_le ρ⁻¹
      exact (cyc_eq_iff ρ).mp (by omega)
    · rintro rfl; exact geo_self 1
  rw [hs, Ĵ                   ] at h
  rw [h]; simp [dl]
end Conj
section Blk
variable {a b : ℕ}
def blk (π1 : Equiv.Perm (Fin a)) (π2 : Equiv.Perm (Fin b)) : Equiv.Perm (Fin (a+b)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr π1 π2)
theorem blk_apply (π1 : Equiv.Perm (Fin a)) (π2 : Equiv.Perm (Fin b)) (x : Fin a ⊕ Fin b) :
    blk π1 π2 (finSumFinEquiv x) = finSumFinEquiv (Equiv.sumCongr π1 π2 x) := by
  simp only [blk, Equiv.permCongr_apply, Equiv.symm_apply_apply]
theorem blk_mul (π1 ρ1 : Equiv.Perm (Fin a)) (π2 ρ2 : Equiv.Perm (Fin b)) :
    blk π1 π2 * blk ρ1 ρ2 = blk (π1 * ρ1) (π2 * ρ2) := by
  ext x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  simp only [Equiv.Perm.mul_apply, blk_apply]
  cases y <;> rfl
theorem blk_one : blk (1 : Equiv.Perm (Fin a)) (1 : Equiv.Perm (Fin b)) = 1 := by
  ext x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  rw [blk_apply]
  cases y <;> rfl
theorem blk_inv (π1 : Equiv.Perm (Fin a)) (π2 : Equiv.Perm (Fin b)) :
    (blk π1 π2)⁻¹ = blk π1⁻¹ π2⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, blk_mul, mul_inv_cancel, mul_inv_cancel, blk_one]
theorem blk_injective :
    𝒾                  (fun x : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) => blk x.1 x.2) := by
  rintro ⟨ρ1, ρ2⟩ ⟨σ1, σ2⟩ h
  have h1 : ∀ i, ρ1 i = σ1 i := fun i => by
    have := congrArg (fun f : Equiv.Perm (Fin (a+b)) => f (finSumFinEquiv (Sum.inl i))) h
    simp only [blk_apply] at this
    exact Sum.inl_injective (finSumFinEquiv.injective this)
  have h2 : ∀ j, ρ2 j = σ2 j := fun j => by
    have := congrArg (fun f : Equiv.Perm (Fin (a+b)) => f (finSumFinEquiv (Sum.inr j))) h
    simp only [blk_apply] at this
    exact Sum.inr_injective (finSumFinEquiv.injective this)
  rw [Equiv.ext h1, Equiv.ext h2]
theorem blk_eq_one_iff (π1 : Equiv.Perm (Fin a)) (π2 : Equiv.Perm (Fin b)) :
    blk π1 π2 = 1 ↔ π1 = 1 ∧ π2 = 1 := by
  constructor
  · intro h
    have := @blk_injective a b (π1, π2) (1, 1) (by
      show blk π1 π2 = blk 1 1
      rw [h, blk_one])
    simpa using this
  · rintro ⟨rfl, rfl⟩; exact blk_one
noncomputable def blkEquiv (π1 : Equiv.Perm (Fin a)) (π2 : Equiv.Perm (Fin b)) :
    Fx (blk π1 π2) ≃ₗ[ℝ] (Fx π1 × Fx π2) where
  toFun f := (⟨fun i => f.1 (finSumFinEquiv (Sum.inl i)), mem_Fx.mpr fun i => by
      have := mem_Fx.mp f.2 (finSumFinEquiv (Sum.inl i))
      rwa [blk_apply] at this⟩,
    ⟨fun j => f.1 (finSumFinEquiv (Sum.inr j)), mem_Fx.mpr fun j => by
      have := mem_Fx.mp f.2 (finSumFinEquiv (Sum.inr j))
      rwa [blk_apply] at this⟩)
  invFun g := ⟨fun x => Sum.elim g.1.1 g.2.1 (finSumFinEquiv.symm x), mem_Fx.mpr fun x => by
      obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
      simp only [blk_apply, Equiv.symm_apply_apply]
      cases y with
      | inl i => exact mem_Fx.mp g.1.2 i
      | inr j => exact mem_Fx.mp g.2.2 j⟩
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := by
    apply Subtype.ext
    funext x
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
    simp only [Equiv.symm_apply_apply]
    cases y <;> rfl
  right_inv g := by
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun j => ?_))
    · simp only [Equiv.symm_apply_apply, Sum.elim_inl]
    · simp only [Equiv.symm_apply_apply, Sum.elim_inr]
theorem cyc_blk (π1 : Equiv.Perm (Fin a)) (π2 : Equiv.Perm (Fin b)) :
    cyc (blk π1 π2) = cyc π1 + cyc π2 := by
  rw [← finrank_Fx, ← finrank_Fx, ← finrank_Fx, (blkEquiv π1 π2).finrank_eq,
    Module.finrank_prod]
theorem mem_range_blk {π1 : Equiv.Perm (Fin a)} {π2 : Equiv.Perm (Fin b)}
    {ρ : Equiv.Perm (Fin (a+b))} (h : Fx (blk π1 π2) ≤ Fx ρ) : ∃ ρ1 ρ2, ρ = blk ρ1 ρ2 := by
  let f : Fin (a+b) → ℝ := fun x => Sum.elim (fun _ => (1:ℝ)) (fun _ => 0) (finSumFinEquiv.symm x)
  have hf : f ∈ Fx (blk π1 π2) := mem_Fx.mpr fun x => by
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
    simp only [f, blk_apply, Equiv.symm_apply_apply]
    cases y <;> rfl
  have hρ := mem_Fx.mp (h hf)
  let ρ' : Equiv.Perm (Fin a ⊕ Fin b) := finSumFinEquiv.symm.permCongr ρ
  have hmaps : Set.MapsTo ρ' (𝔐         Sum.inl) (𝔐         Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    have := hρ (finSumFinEquiv (Sum.inl i))
    simp only [f, Equiv.symm_apply_apply, Sum.elim_inl] at this
    show finSumFinEquiv.symm (ρ (finSumFinEquiv (Sum.inl i))) ∈ 𝔐         Sum.inl
    revert this
    generalize finSumFinEquiv.symm (ρ (finSumFinEquiv (Sum.inl i))) = z
    cases z with
    | inl y => intro _; exact ⟨y, rfl⟩
    | inr j => intro hj; simp at hj
  obtain ⟨⟨ρ1, ρ2⟩, hr⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
  refine ⟨ρ1, ρ2, ?_⟩
  rw [Equiv.Perm.sumCongrHom_apply] at hr
  dsimp only at hr
  refine Equiv.ext fun x => ?_
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  rw [blk_apply, show Equiv.sumCongr ρ1 ρ2 = ρ' from hr]
  show ρ (finSumFinEquiv y) = finSumFinEquiv (finSumFinEquiv.symm (ρ (finSumFinEquiv y)))
  rw [Equiv.apply_symm_apply]
theorem geo_blk_iff (ρ1 π1 : Equiv.Perm (Fin a)) (ρ2 π2 : Equiv.Perm (Fin b)) :
    Geo (blk ρ1 ρ2) (blk π1 π2) ↔ Geo ρ1 π1 ∧ Geo ρ2 π2 := by
  unfold Geo
  rw [blk_inv, blk_mul, cyc_blk, cyc_blk, cyc_blk]
  have h1 := cyc_triangle ρ1 (ρ1⁻¹ * π1)
  have h2 := cyc_triangle ρ2 (ρ2⁻¹ * π2)
  rw [mul_inv_cancel_left] at h1 h2
  omega
theorem moeb_blk_aux (a b : ℕ) (n : ℕ) : ∀ (π1 : Equiv.Perm (Fin a))
    (π2 : Equiv.Perm (Fin b)), len π1 + len π2 = n →
      moeb (a+b) (blk π1 π2) = moeb a π1 * moeb b π2 := by
  induction n using 𝔲                       with
  | _ n ih =>
  intro π1 π2 hn
  set S1 := 𝒢.filter           (fun ρ => Geo ρ π1) with hS1
  set S2 := 𝒢.filter           (fun ρ => Geo ρ π2) with hS2
  have hR := moeb_rec (a+b) (blk π1 π2)
  have hset : 𝒢.filter           (fun ρ => Geo ρ (blk π1 π2)) =
      (S1 ×ˢ S2).image (fun x => blk x.1 x.2) := by
    ext ρ
    simp only [𝒞                , 𝒥              , true_and, 𝒻               ,
      𝓻                 , hS1, hS2, Prod.exists]
    constructor
    · intro hg
      obtain ⟨ρ1, ρ2, rfl⟩ := mem_range_blk (geo_Fx hg)
      exact ⟨ρ1, ρ2, (geo_blk_iff ρ1 π1 ρ2 π2).mp hg, rfl⟩
    · rintro ⟨ρ1, ρ2, hg, rfl⟩
      exact (geo_blk_iff ρ1 π1 ρ2 π2).mpr hg
  rw [hset, ĺ                (fun x _ y _ hxy => blk_injective hxy)] at hR
  have hx0 : ((π1, π2) : Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) ∈ S1 ×ˢ S2 := by
    simp only [𝓻                 , hS1, hS2, 𝒞                , 𝒥              , true_and]
    exact ⟨geo_self π1, geo_self π2⟩
  have hsplit := 𝔏                    (S1 ×ˢ S2) (fun x => moeb (a+b) (blk x.1 x.2)) hx0
  have hsplit2 := 𝔏                    (S1 ×ˢ S2) (fun x => moeb a x.1 * moeb b x.2) hx0
  have hcongr : ∑ x ∈ (S1 ×ˢ S2).erase (π1, π2), moeb (a+b) (blk x.1 x.2) =
      ∑ x ∈ (S1 ×ˢ S2).erase (π1, π2), moeb a x.1 * moeb b x.2 := by
    apply 𝒦                rfl
    rintro ⟨ρ1, ρ2⟩ hx
    simp only [𝓰               , 𝓻                 , hS1, hS2, 𝒞                ,
      𝒥              , true_and] at hx
    obtain ⟨hne, h1, h2⟩ := hx
    have l1 := len_geo_le h1
    have l2 := len_geo_le h2
    have hlt : len ρ1 + len ρ2 < n := by
      by_cases e1 : ρ1 = π1
      · have e2 : ρ2 ≠ π2 := fun e2 => hne (by rw [e1, e2])
        have := len_geo_lt h2 e2; omega
      · have := len_geo_lt h1 e1; omega
    exact ih _ hlt ρ1 ρ2 rfl
  have hprod : ∑ x ∈ S1 ×ˢ S2, moeb a x.1 * moeb b x.2 = dl π1 * dl π2 := by
    rw [ķ                 , ← moeb_rec a π1, ← moeb_rec b π2, 𝕂                 ]
  have hdl : dl (blk π1 π2) = dl π1 * dl π2 := by
    by_cases h1 : π1 = 1 <;> by_cases h2 : π2 = 1 <;> simp [dl, blk_eq_one_iff, h1, h2]
  dsimp only at hsplit hsplit2
  linarith
theorem moeb_mul (a b : ℕ) (π1 : Equiv.Perm (Fin a)) (π2 : Equiv.Perm (Fin b)) :
    moeb (a+b) (finSumFinEquiv.permCongr (Equiv.sumCongr π1 π2)) = moeb a π1 * moeb b π2 :=
  moeb_blk_aux a b _ π1 π2 rfl
end Blk
end OMA.Wg
end
section
namespace OMA.Wg
open Equiv
section Q
variable {p : ℕ}
lemma pow_inv {α : Type*} (π : Perm (Fin p)) (f : Fin p → α) (hf : ∀ x, f (π x) = f x)
    (x : Fin p) (n : ℕ) : f ((π ^ n) x) = f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, hf, ih]
lemma inv_sameCycle {α : Type*} (π : Perm (Fin p)) (f : Fin p → α) (hf : ∀ x, f (π x) = f x)
    {x y : Fin p} (h : π.SameCycle x y) : f x = f y := by
  obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
  exact (pow_inv π f hf x i).symm
lemma sameCycle_self_apply (π : Perm (Fin p)) (x : Fin p) : π.SameCycle (π x) x :=
  Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl _ _)
def invEquiv (α : Type*) (π : Perm (Fin p)) :
    {f : Fin p → α // ∀ x, f (π x) = f x} ≃ (Quotient (Perm.SameCycle.setoid π) → α) where
  toFun f q := Quotient.liftOn q f.1 (fun _ _ h => inv_sameCycle π f.1 f.2 h)
  invFun g := ⟨fun x => g (Quotient.mk _ x), fun x => congrArg g (Quotient.sound (sameCycle_self_apply π x))⟩
  left_inv f := rfl
  right_inv g := funext fun q => Quotient.inductionOn q fun _ => rfl
theorem cyc_eq_card (π : Perm (Fin p)) :
    cyc π = 𝒜            (Quotient (Perm.SameCycle.setoid π)) := by
  classical
  rw [← finrank_Fx, ← Module.finrank_fintype_fun_eq_card (R := ℝ)]
  refine LinearEquiv.finrank_eq
    { toFun := fun f q => Quotient.liftOn q f.1 (fun _ _ h => inv_sameCycle π f.1 (mem_Fx.mp f.2) h)
      invFun := fun g => ⟨fun x => g (Quotient.mk _ x), mem_Fx.mpr fun x =>
        congrArg g (Quotient.sound (sameCycle_self_apply π x))⟩
      map_add' := fun f g => funext fun q => Quotient.inductionOn q fun _ => rfl
      map_smul' := fun c f => funext fun q => Quotient.inductionOn q fun _ => rfl
      left_inv := fun f => rfl
      right_inv := fun g => funext fun q => Quotient.inductionOn q fun _ => rfl }
theorem card_eq_pow_cyc {ι : Type*} [Fintype ι] [DecidableEq ι] (σ τ : Perm (Fin p)) :
    (𝒢.filter           fun J : Fin p → ι => J ∘ σ = J ∘ τ).card =
      𝒜            ι ^ cyc (σ⁻¹ * τ) := by
  classical
  set π := τ * σ⁻¹ with hπ
  have hc : cyc (σ⁻¹ * τ) = cyc π := by
    rw [← cyc_conj σ⁻¹ π, hπ, inv_inv]
    congr 1
    group
  have e1 : (𝒢.filter           fun J : Fin p → ι => J ∘ σ = J ∘ τ).card =
      𝒜            {f : Fin p → ι // ∀ x, f (π x) = f x} := by
    rw [𝒸                   ]
    congr 1
    ext J
    simp only [𝒞                , 𝒥              , true_and, hπ, Perm.mul_apply, Perm.inv_def]
    constructor
    · intro h x
      have := congrFun h (σ.symm x)
      simp only [𝓌                  , Equiv.apply_symm_apply] at this
      exact this.symm
    · intro h
      funext s
      have := h (σ s)
      simp only [Equiv.symm_apply_apply] at this
      simp only [𝓌                  ]
      exact this.symm
  rw [e1, 𝓪                  (invEquiv ι π), 𝓮               , ← cyc_eq_card, hc]
end Q
section Transport
lemma moeb_transport {p q : ℕ} (e : Fin p ≃ Fin q) (π : Perm (Fin p)) :
    moeb q (e.permCongr π) = moeb p π := by
  obtain rfl : p = q := Fin.equiv_iff_eq.mp ⟨e⟩
  have : e.permCongr π = (e : Perm (Fin p)) * π * (e : Perm (Fin p))⁻¹ := by
    ext x; simp [Perm.mul_apply, Perm.inv_def]
  rw [this, moeb_conj]
lemma cyc_transport {p q : ℕ} (e : Fin p ≃ Fin q) (π : Perm (Fin p)) :
    cyc (e.permCongr π) = cyc π := by
  obtain rfl : p = q := Fin.equiv_iff_eq.mp ⟨e⟩
  have : e.permCongr π = (e : Perm (Fin p)) * π * (e : Perm (Fin p))⁻¹ := by
    ext x; simp [Perm.mul_apply, Perm.inv_def]
  rw [this, cyc_conj]
variable {X Y X1 X2 : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype X1] [DecidableEq X1] [Fintype X2] [DecidableEq X2]
noncomputable def moebX (π : Perm X) : ℝ := moeb (𝒜            X) ((𝒱                X).permCongr π)
noncomputable def cycX (π : Perm X) : ℕ := cyc ((𝒱                X).permCongr π)
lemma permCongr_trans' (e : X ≃ Y) (f : Y ≃ Fin (𝒜            Y)) (g : X ≃ Fin (𝒜            X))
    (π : Perm X) : f.permCongr (e.permCongr π) =
      (g.symm.trans (e.trans f)).permCongr (g.permCongr π) := by
  ext x; simp
lemma moebX_congr (e : X ≃ Y) (π : Perm X) : moebX (e.permCongr π) = moebX π := by
  unfold moebX
  rw [permCongr_trans' e (𝒱                Y) (𝒱                X), moeb_transport]
lemma cycX_congr (e : X ≃ Y) (π : Perm X) : cycX (e.permCongr π) = cycX π := by
  unfold cycX
  rw [permCongr_trans' e (𝒱                Y) (𝒱                X), cyc_transport]
lemma moebX_fin {p : ℕ} (π : Perm (Fin p)) : moebX π = moeb p π := by
  unfold moebX; exact moeb_transport _ π
lemma cycX_fin {p : ℕ} (π : Perm (Fin p)) : cycX π = cyc π := by
  unfold cycX; exact cyc_transport _ π
lemma sum_permCongr (π1 : Perm X1) (π2 : Perm X2) :
    ((Equiv.sumCongr (𝒱                X1) (𝒱                X2)).trans finSumFinEquiv).permCongr
        (Equiv.sumCongr π1 π2) =
      finSumFinEquiv.permCongr (Equiv.sumCongr ((𝒱                X1).permCongr π1)
        ((𝒱                X2).permCongr π2)) := by
  ext x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  rcases y with y | y <;> simp
lemma moebX_sum (π1 : Perm X1) (π2 : Perm X2) :
    moebX (Equiv.sumCongr π1 π2) = moebX π1 * moebX π2 := by
  rw [← moebX_congr ((Equiv.sumCongr (𝒱                X1) (𝒱                X2)).trans
    finSumFinEquiv), moebX_fin, sum_permCongr, moeb_mul]
  try rfl
lemma cycX_sum (π1 : Perm X1) (π2 : Perm X2) :
    cycX (Equiv.sumCongr π1 π2) = cycX π1 + cycX π2 := by
  rw [← cycX_congr ((Equiv.sumCongr (𝒱                X1) (𝒱                X2)).trans
    finSumFinEquiv), cycX_fin, sum_permCongr]
  exact cyc_blk _ _
lemma moebX_one : moebX (1 : Perm X) = 1 := by
  unfold moebX
  rw [show (𝒱                X).permCongr (1 : Perm X) = 1 by ext x; simp]
  exact moeb_one _
lemma cycX_one : cycX (1 : Perm X) = 𝒜            X := by
  unfold cycX
  rw [show (𝒱                X).permCongr (1 : Perm X) = 1 by ext x; simp]
  exact cyc_one
end Transport
end OMA.Wg
namespace OMA.HaarProj
open OMA.Wg
theorem gramC_eq_map {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] :
    gramC p ι = (gram p (𝒜            ι)).map (algebraMap ℝ ℂ) := by
  ext σ τ
  rw [gramC_apply_card, card_eq_pow_cyc]
  simp [gram]
theorem gramC_inv_eq {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (hp : p ≤ 𝒜            ι) :
    (gramC p ι)⁻¹ = (wg p (𝒜            ι)).map (algebraMap ℝ ℂ) := by
  have hU := gramC_isUnit (ι := ι) hp
  rw [gramC_eq_map] at hU ⊢
  have hdet : IsUnit (gram p (𝒜            ι)).det := by
    rw [𝕖                           ] at hU
    have e := RingHom.map_det (algebraMap ℝ ℂ) (gram p (𝒜            ι))
    rw [RingHom.mapMatrix_apply] at e
    rw [← e, isUnit_iff_ne_zero] at hU
    rw [isUnit_iff_ne_zero]
    intro h
    apply hU
    rw [h, map_zero]
  apply 𝕦                     
  rw [← ī             , wg, 𝔄                      _ hdet]
  exact Ī              _ (by simp) (by simp)
end OMA.HaarProj
namespace OMA.Box
noncomputable section
open OMA.Net OMA.Wg
def piU {u : List Letter} (σ τ : Equiv.Perm (Fin (𝒜            (BU u)))) : Equiv.Perm (BU u) :=
  (eU u).permCongr (σ⁻¹ * τ)
lemma piU_val {u : List Letter} (hbal : 𝒜            (BU u) = 𝒜            (BV u))
    (σ τ : Equiv.Perm (Fin (𝒜            (BU u)))) (b : BU u) :
    (piU σ τ b).1 = rowP hbal σ (colP hbal τ b.1) := by
  obtain ⟨s, rfl⟩ := (eU u).surjective b
  unfold piU
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, colP_eU, rowP_eV]
  try rfl
lemma moeb_piU {u : List Letter} (σ τ : Equiv.Perm (Fin (𝒜            (BU u)))) :
    moebX (piU σ τ) = moeb (𝒜            (BU u)) (σ⁻¹ * τ) := by
  unfold piU; rw [moebX_congr, moebX_fin]
lemma cyc_piU {u : List Letter} (σ τ : Equiv.Perm (Fin (𝒜            (BU u)))) :
    cycX (piU σ τ) = cyc (σ⁻¹ * τ) := by
  unfold piU; rw [cycX_congr, cycX_fin]
section Split
variable (x : Letter) (rest : List Letter) (t : ℕ) (ht : t < rest.length)
  (hZx : rest.get ⟨t, ht⟩ = (x.1, !x.2))
abbrev KU := {b : BU (x :: rest) // b.1.1.val = 0 ∨ b.1.1.val = t + 1}
lemma adjA (b : Bx (x :: rest)) (h1 : 1 ≤ b.1.val) (h2 : b.1.val < 1 + (rest.take t).length) :
    ((rest.take t).get ((subA x rest t).unbox b h1 h2).1).2 = ((x :: rest).get b.1).2 := by
  have := (subA x rest t).adj_box ((subA x rest t).unbox b h1 h2)
  rw [Sub.box_unbox (subA x rest t) b h1 h2] at this
  exact this.symm
lemma adjB (b : Bx (x :: rest)) (h1 : t + 2 ≤ b.1.val)
    (h2 : b.1.val < t + 2 + (rest.drop (t + 1)).length) :
    ((rest.drop (t + 1)).get ((subB x rest t ht).unbox b h1 h2).1).2 = ((x :: rest).get b.1).2 := by
  have := (subB x rest t ht).adj_box ((subB x rest t ht).unbox b h1 h2)
  rw [Sub.box_unbox (subB x rest t ht) b h1 h2] at this
  exact this.symm
def splitU : BU (x :: rest) ≃ KU x rest t ⊕ (BU (rest.take t) ⊕ BU (rest.drop (t + 1))) where
  toFun b :=
    if h : b.1.1.val = 0 ∨ b.1.1.val = t + 1 then Sum.inl ⟨b, h⟩
    else if h' : b.1.1.val < t + 1 then
      Sum.inr (Sum.inl ⟨(subA x rest t).unbox b.1 (by show 1 ≤ b.1.1.val; omega)
        (by show b.1.1.val < 1 + (rest.take t).length; have := len_take rest t ht; omega),
        (adjA x rest t b.1 _ _).trans b.2⟩)
    else
      Sum.inr (Sum.inr ⟨(subB x rest t ht).unbox b.1 (by show t + 2 ≤ b.1.1.val; omega)
        (by
          show b.1.1.val < t + 2 + (rest.drop (t + 1)).length
          have := b.1.1.isLt
          simp only [𝓴               , 𝒩               ] at this ⊢
          omega),
        (adjB x rest t ht b.1 _ _).trans b.2⟩)
  invFun y := match y with
    | Sum.inl k => k.1
    | Sum.inr (Sum.inl a) => ⟨(subA x rest t).box a.1, ((subA x rest t).adj_box a.1).trans a.2⟩
    | Sum.inr (Sum.inr c) => ⟨(subB x rest t ht).box c.1, ((subB x rest t ht).adj_box c.1).trans c.2⟩
  left_inv b := by
    by_cases h : b.1.1.val = 0 ∨ b.1.1.val = t + 1
    · simp only [dif_pos h]
    · by_cases h' : b.1.1.val < t + 1
      · simp only [dif_neg h, dif_pos h']
        exact Subtype.ext (Sub.box_unbox _ _ _ _)
      · simp only [dif_neg h, dif_neg h']
        exact Subtype.ext (Sub.box_unbox _ _ _ _)
  right_inv y := by
    rcases y with k | a | c
    · simp only [dif_pos k.2]
    · have hb0 : a.1.1.val < (rest.take t).length := a.1.1.isLt
      have hb : a.1.1.val < t := by have := len_take rest t ht; omega
      have hv : ((subA x rest t).box a.1).1.val = a.1.1.val + 1 := rfl
      simp only
      rw [dif_neg (by rw [hv]; omega), dif_pos (by rw [hv]; omega)]
      congr 2
      try exact Subtype.ext (Sub.unbox_box _ _ _ _)
    · have hv : ((subB x rest t ht).box c.1).1.val = c.1.1.val + (t + 2) := rfl
      simp only
      rw [dif_neg (by rw [hv]; omega), dif_neg (by rw [hv]; omega)]
      congr 2
      apply Subtype.ext
      exact (subB x rest t ht).unbox_box c.1 (by show t + 2 ≤ c.1.1.val + (t + 2); omega)
        (by
          have := c.1.1.isLt
          show c.1.1.val + (t + 2) < t + 2 + (rest.drop (t + 1)).length
          omega)
include hZx in
lemma card_KU : 𝒜            (KU x rest t) = len x := by
  classical
  have hlZ := len_zZ x rest t ht hZx
  have hadjZ := adj_zZ x rest t ht hZx
  rw [← 𝒿                (len x)]
  refine 𝓪                  (Equiv.ofBijective (fun k => ⟨k.1.1.2.val, ?_⟩) ⟨?_, ?_⟩)
  · rcases k.2 with h | h
    · have := pos_lt k.1.1 (z0 x rest) (Fin.ext h); exact this
    · have := pos_lt k.1.1 (zZ x rest t ht) (Fin.ext h); rwa [hlZ] at this
  · intro k1 k2 he
    have hv : k1.1.1.2.val = k2.1.1.2.val := congrArg Fin.val he
    have hl : k1.1.1.1 = k2.1.1.1 := by
      have a1 := k1.1.2
      have a2 := k2.1.2
      apply Fin.ext
      rcases k1.2 with h1 | h1 <;> rcases k2.2 with h2 | h2
      · omega
      · exfalso
        rw [show k1.1.1.1 = z0 x rest from Fin.ext h1] at a1
        rw [show k2.1.1.1 = zZ x rest t ht from Fin.ext h2, hadjZ] at a2
        change x.2 = false at a1
        rw [a1] at a2; exact absurd a2 (by decide)
      · exfalso
        rw [show k1.1.1.1 = zZ x rest t ht from Fin.ext h1, hadjZ] at a1
        rw [show k2.1.1.1 = z0 x rest from Fin.ext h2] at a2
        change x.2 = false at a2
        rw [a2] at a1; exact absurd a1 (by decide)
      · omega
    exact Subtype.ext (Subtype.ext (bx_ext hl hv))
  · intro i
    rcases hx : x.2 with _ | _
    · refine ⟨⟨⟨⟨z0 x rest, i⟩, hx⟩, Or.inl rfl⟩, rfl⟩
    · refine ⟨⟨⟨⟨zZ x rest t ht, ⟨i.val, by rw [hlZ]; exact i.isLt⟩⟩, by
        show ((x :: rest).get (zZ x rest t ht)).2 = false
        rw [hadjZ, hx]; rfl⟩, Or.inr rfl⟩, rfl⟩
include hZx in
lemma card_BU_split : 𝒜            (BU (x :: rest)) =
    len x + (𝒜            (BU (rest.take t)) + 𝒜            (BU (rest.drop (t + 1)))) := by
  rw [𝓪                  (splitU x rest t ht), 𝔅               , 𝔅               ,
    card_KU x rest t ht hZx]
variable (hk : x.1 ≠ 0)
  {hbal : 𝒜            (BU (x :: rest)) = 𝒜            (BV (x :: rest))}
  {hbA : 𝒜            (BU (rest.take t)) = 𝒜            (BV (rest.take t))}
  {hbB : 𝒜            (BU (rest.drop (t + 1))) = 𝒜            (BV (rest.drop (t + 1)))}
  (σ τ : Equiv.Perm (Fin (𝒜            (BU (x :: rest)))))
  (σA τA : Equiv.Perm (Fin (𝒜            (BU (rest.take t)))))
  (σB τB : Equiv.Perm (Fin (𝒜            (BU (rest.drop (t + 1))))))
include hk in
theorem piU_glue (hP : glueP x rest t ht hZx (wpair hbA σA τA) (wpair hbB σB τB) = wpair hbal σ τ) :
    (splitU x rest t ht).permCongr (piU σ τ) =
      Equiv.sumCongr 1 (Equiv.sumCongr (piU σA τA) (piU σB τB)) := by
  have hR : ∀ b, rowP hbal σ b = glueF x rest t ht hZx (rowP hbA σA) (rowP hbB σB) b := fun b =>
    (congrArg (fun P : Pairing (wnet (x :: rest)) => P.rowP b) hP).symm
  have hC : ∀ b, colP hbal τ b = glueF x rest t ht hZx (colP hbA τA) (colP hbB τB) b := fun b =>
    (congrArg (fun P : Pairing (wnet (x :: rest)) => P.colP b) hP).symm
  refine Equiv.ext fun y => ?_
  rw [Equiv.permCongr_apply]
  rcases y with k | a | c
  ·
    have hfix : piU σ τ k.1 = k.1 := by
      apply Subtype.ext
      rw [piU_val hbal, hC, hR]
      rcases k.2 with h | h
      · obtain ⟨h1, h2⟩ := glueF_z0 x rest t ht hZx (colP hbA τA) (colP hbB τB) k.1.1 (Fin.ext h)
        obtain ⟨h3, h4⟩ := glueF_zZ x rest t ht hZx (rowP hbA σA) (rowP hbB σB) _ h1
        exact bx_ext (h3.trans (Fin.ext h).symm) (h4.trans h2)
      · obtain ⟨h1, h2⟩ := glueF_zZ x rest t ht hZx (colP hbA τA) (colP hbB τB) k.1.1 (Fin.ext h)
        obtain ⟨h3, h4⟩ := glueF_z0 x rest t ht hZx (rowP hbA σA) (rowP hbB σB) _ h1
        exact bx_ext (h3.trans (Fin.ext h).symm) (h4.trans h2)
    show (splitU x rest t ht) (piU σ τ k.1) = Sum.inl k
    rw [hfix]
    exact (splitU x rest t ht).apply_symm_apply (Sum.inl k)
  · have e1 : piU σ τ ((splitU x rest t ht).symm (Sum.inr (Sum.inl a))) =
        (splitU x rest t ht).symm (Sum.inr (Sum.inl (piU σA τA a))) := by
      apply Subtype.ext
      show (piU σ τ ⟨(subA x rest t).box a.1, _⟩).1 = (subA x rest t).box (piU σA τA a).1
      rw [piU_val hbal, hC, hR, glueF_A, glueF_A, piU_val hbA]
    show (splitU x rest t ht) (piU σ τ ((splitU x rest t ht).symm (Sum.inr (Sum.inl a)))) = _
    rw [e1, Equiv.apply_symm_apply]
    try rfl
  · have e1 : piU σ τ ((splitU x rest t ht).symm (Sum.inr (Sum.inr c))) =
        (splitU x rest t ht).symm (Sum.inr (Sum.inr (piU σB τB c))) := by
      apply Subtype.ext
      show (piU σ τ ⟨(subB x rest t ht).box c.1, _⟩).1 = (subB x rest t ht).box (piU σB τB c).1
      rw [piU_val hbal, hC, hR, glueF_B, glueF_B, piU_val hbB]
    show (splitU x rest t ht) (piU σ τ ((splitU x rest t ht).symm (Sum.inr (Sum.inr c)))) = _
    rw [e1, Equiv.apply_symm_apply]
    try rfl
include hk in
theorem moeb_glue (hP : glueP x rest t ht hZx (wpair hbA σA τA) (wpair hbB σB τB) = wpair hbal σ τ) :
    moeb (𝒜            (BU (x :: rest))) (σ⁻¹ * τ) =
      moeb (𝒜            (BU (rest.take t))) (σA⁻¹ * τA) *
        moeb (𝒜            (BU (rest.drop (t + 1)))) (σB⁻¹ * τB) := by
  rw [← moeb_piU, ← moeb_piU, ← moeb_piU, ← moebX_congr (splitU x rest t ht),
    piU_glue x rest t ht hZx hk σ τ σA τA σB τB hP, moebX_sum, moebX_sum, moebX_one, one_mul]
include hk in
theorem cyc_glue (hP : glueP x rest t ht hZx (wpair hbA σA τA) (wpair hbB σB τB) = wpair hbal σ τ) :
    cyc (σ⁻¹ * τ) = len x + (cyc (σA⁻¹ * τA) + cyc (σB⁻¹ * τB)) := by
  rw [← cyc_piU, ← cyc_piU, ← cyc_piU, ← cycX_congr (splitU x rest t ht),
    piU_glue x rest t ht hZx hk σ τ σA τA σB τB hP, cycX_sum, cycX_sum, cycX_one,
    card_KU x rest t ht hZx]
end Split
end
end OMA.Box
end
section
namespace OMA.Box
noncomputable section
open OMA.Net
abbrev Bal (u : List Letter) : Prop := 𝒜            (BU u) = 𝒜            (BV u)
abbrev PP (u : List Letter) :=
  Equiv.Perm (Fin (𝒜            (BU u))) × Equiv.Perm (Fin (𝒜            (BU u)))
def cnt (u : List Letter) (N : ℕ) (h : Bal u) (q : PP u) : ℕ := (solA (wpair h q.1 q.2) N).card
def ee (u : List Letter) (q : PP u) : ℕ := 2 * 𝒜            (BU u) - OMA.Wg.cyc (q.1⁻¹ * q.2)
def W (u : List Letter) (N : ℕ) (q : PP u) : ℝ := OMA.Wg.wg (𝒜            (BU u)) (N * N) q.1 q.2
def mm (u : List Letter) (N : ℕ) : ℝ :=
  if h : Bal u then 1 / ((N * N : ℕ) : ℝ) * ∑ q : PP u, W u N q * cnt u N h q else 0
lemma card_BU_nil : 𝒜            (BU ([] : List Letter)) = 0 :=
  𝓷.mpr                        ⟨fun b => Fin.elim0 b.1.1⟩
lemma count_eq_cnt (u : List Letter) (N : ℕ) (h : Bal u) (σ τ : Equiv.Perm (Fin (𝒜            (BU u)))) :
    count u N h σ τ = cnt u N h (σ, τ) := by
  classical
  by_cases hu : u = []
  · subst hu
    unfold cnt
    rw [card_solA_nil (u := []) rfl]
    have hp := card_BU_nil
    unfold count
    rw [ň                        ]
    · rw [𝓁               ]
      simp [Cfg, Ċ              , 𝓎                , 𝓮               , sq]
    · intro c _
      refine ⟨⟨rfl, fun t => Fin.elim0 t⟩, fun s => absurd s.isLt (by omega),
        fun s => absurd s.isLt (by omega)⟩
  · have h0 : 0 < u.length := 𝔘.mpr                   hu
    unfold cnt
    rw [count_eq_card_solSet h0, card_solSet_eq_sol, card_solA_pos h0]
lemma two_le_of_bal (u : List Letter) (h : Bal u) (hne : u ≠ []) : 2 ≤ u.length := by
  classical
  have h0 : 0 < u.length := 𝔘.mpr                   hne
  by_contra hc
  have h1 : u.length = 1 := by omega
  have hB := card_Bx_eq (w := u) h
  have hne' : 0 < 𝒜            (Bx u) :=
    𝔵.mpr                    ⟨⟨⟨0, h0⟩, ⟨0, len_pos _⟩⟩⟩
  have hall : ∀ b : Bx u, (u.get b.1).2 = (u.get ⟨0, h0⟩).2 := fun b => by
    congr 2; exact Fin.ext (by have := b.1.isLt; omega)
  rcases hy : (u.get ⟨0, h0⟩).2 with _ | _
  · have : 𝒜            (BV u) = 0 :=
      𝓷.mpr                        ⟨fun b => b.2 (by rw [hall, hy])⟩
    omega
  · have : 𝒜            (BU u) = 0 :=
      𝓷.mpr                        ⟨fun b => by have := b.2; rw [hall, hy] at this; simp at this⟩
    omega
lemma ee_eq (u : List Letter) (q : PP u) :
    2 + 4 * 𝒜            (BU u) - 2 * 𝒜            (Quotient (Equiv.Perm.SameCycle.setoid (q.1⁻¹ * q.2)))
      = 2 + 2 * ee u q := by
  rw [← OMA.Wg.cyc_eq_card]
  have := OMA.Wg.cyc_le (q.1⁻¹ * q.2)
  unfold ee
  omega
lemma cnt_le (u : List Letter) (h : Bal u) (q : PP u) (N : ℕ) (hN : 1 ≤ N) :
    cnt u N h q ≤ N ^ (2 + 2 * ee u q) := by
  by_cases hu : u = []
  · subst hu
    unfold cnt
    rw [card_solA_nil (u := []) rfl]
    exact 𝒽                    hN (by omega)
  · have h0 : 0 < u.length := 𝔘.mpr                   hu
    unfold cnt
    rw [card_solA_pos h0, ← ee_eq]
    exact word_bound h q.1 q.2 ⟨0, h0⟩ (two_le_of_bal u h hu) hN
lemma cnt_small {u : List Letter} (hu : u ≠ []) (h : Bal u) (q : PP u) (N : ℕ)
    (hs : small N u h q.1 q.2) : cnt u N h q ≤ N ^ (1 + 2 * ee u q) := by
  have h0 : 0 < u.length := 𝔘.mpr                   hu
  unfold cnt
  rw [card_solA_pos h0]
  refine hs.trans (le_of_eq ?_)
  have := ee_eq u q
  have h2 : emax u q.1 q.2 - 1 = 1 + 2 * ee u q := by unfold emax; omega
  rw [h2]
lemma glueP_inj (x : Letter) (rest : List Letter) (t : ℕ) (ht : t < rest.length)
    (hZx : rest.get ⟨t, ht⟩ = (x.1, !x.2)) {PA PA' : Pairing (wnet (rest.take t))}
    {PB PB' : Pairing (wnet (rest.drop (t + 1)))}
    (h : glueP x rest t ht hZx PA PB = glueP x rest t ht hZx PA' PB') : PA = PA' ∧ PB = PB' := by
  have hR : ∀ b, glueF x rest t ht hZx PA.rowP PB.rowP b = glueF x rest t ht hZx PA'.rowP PB'.rowP b :=
    fun b => congrArg (fun P : Pairing (wnet (x :: rest)) => P.rowP b) h
  have hC : ∀ b, glueF x rest t ht hZx PA.colP PB.colP b = glueF x rest t ht hZx PA'.colP PB'.colP b :=
    fun b => congrArg (fun P : Pairing (wnet (x :: rest)) => P.colP b) h
  refine ⟨Pairing.ext' (fun b => ?_) (fun b => ?_), Pairing.ext' (fun b => ?_) (fun b => ?_)⟩
  · exact Sub.box_inj _ ((glueF_A x rest t ht hZx PA.rowP PB.rowP b).symm.trans
      ((hR ((subA x rest t).box b)).trans (glueF_A x rest t ht hZx PA'.rowP PB'.rowP b)))
  · exact Sub.box_inj _ ((glueF_A x rest t ht hZx PA.colP PB.colP b).symm.trans
      ((hC ((subA x rest t).box b)).trans (glueF_A x rest t ht hZx PA'.colP PB'.colP b)))
  · exact Sub.box_inj _ ((glueF_B x rest t ht hZx PA.rowP PB.rowP b).symm.trans
      ((hR ((subB x rest t ht).box b)).trans (glueF_B x rest t ht hZx PA'.rowP PB'.rowP b)))
  · exact Sub.box_inj _ ((glueF_B x rest t ht hZx PA.colP PB.colP b).symm.trans
      ((hC ((subB x rest t ht).box b)).trans (glueF_B x rest t ht hZx PA'.colP PB'.colP b)))
section Dec
variable (x : Letter) (rest : List Letter)
abbrev IT := {t : Fin rest.length // rest.get t = (x.1, !x.2)}
def isGoodT (hbal : Bal (x :: rest)) (t : IT x rest) (q : PP (x :: rest)) : Prop :=
  ∃ PA : Pairing (wnet (rest.take t.1.val)), ∃ PB : Pairing (wnet (rest.drop (t.1.val + 1))),
    glueP x rest t.1.val t.1.isLt t.2 PA PB = wpair hbal q.1 q.2
lemma mirror_of_good (hbal : Bal (x :: rest)) (t : IT x rest) (q : PP (x :: rest))
    (hq : isGoodT x rest hbal t q) :
    (rowP hbal q.1 ⟨z0 x rest, ⟨0, len_pos x⟩⟩).1.val = t.1.val + 1 := by
  obtain ⟨PA, PB, hP⟩ := hq
  have h2 : ((glueP x rest t.1.val t.1.isLt t.2 PA PB).rowP ⟨z0 x rest, ⟨0, len_pos x⟩⟩).1 =
      zZ x rest t.1.val t.1.isLt :=
    (glueF_z0 x rest t.1.val t.1.isLt t.2 PA.rowP PB.rowP ⟨z0 x rest, ⟨0, len_pos x⟩⟩ rfl).1
  rw [hP] at h2
  exact congrArg Fin.val h2
open Classical in
theorem sum_split (hbal : Bal (x :: rest)) (G : PP (x :: rest) → ℝ) :
    ∑ q, G q = ∑ t : IT x rest, ∑ q ∈ 𝒢.filter           (isGoodT x rest hbal t), G q +
      ∑ q ∈ 𝒢.filter           (fun q => ∀ t, ¬ isGoodT x rest hbal t q), G q := by
  classical
  have hdisj : (↑(𝒢           : Finset (IT x rest)) : Set (IT x rest)).PairwiseDisjoint
      (fun t => 𝒢.filter           (isGoodT x rest hbal t)) := by
    intro t1 _ t2 _ hne
    simp only [𝖟             ]
    rw [𝔹                   ]
    intro q h1 h2
    simp only [𝒞                , 𝒥              , true_and] at h1 h2
    apply hne
    have e1 := mirror_of_good x rest hbal t1 q h1
    have e2 := mirror_of_good x rest hbal t2 q h2
    exact Subtype.ext (Fin.ext (by omega))
  rw [← Ļ                                    𝒢           (fun q => ∃ t, isGoodT x rest hbal t q),
    ← ľ                  hdisj]
  have e1 : 𝒢.filter           (fun q => ∃ t, isGoodT x rest hbal t q) =
      𝒢.biUnion           (fun t => 𝒢.filter           (isGoodT x rest hbal t)) := by
    ext q; simp
  have e2 : 𝒢.filter           (fun q => ¬ ∃ t, isGoodT x rest hbal t q) =
      𝒢.filter           (fun q => ∀ t, ¬ isGoodT x rest hbal t q) := by
    ext q; simp
  rw [𝒦                e1 (fun _ _ => rfl), 𝒦                e2 (fun _ _ => rfl)]
def gl (hbal : Bal (x :: rest)) (t : IT x rest) (hA : Bal (rest.take t.1.val))
    (hB : Bal (rest.drop (t.1.val + 1))) (qA : PP (rest.take t.1.val))
    (qB : PP (rest.drop (t.1.val + 1))) : PP (x :: rest) :=
  toPerm hbal (glueP x rest t.1.val t.1.isLt t.2 (wpair hA qA.1 qA.2) (wpair hB qB.1 qB.2))
lemma wpair_gl (hbal : Bal (x :: rest)) (t : IT x rest) (hA : Bal (rest.take t.1.val))
    (hB : Bal (rest.drop (t.1.val + 1))) (qA : PP (rest.take t.1.val))
    (qB : PP (rest.drop (t.1.val + 1))) :
    glueP x rest t.1.val t.1.isLt t.2 (wpair hA qA.1 qA.2) (wpair hB qB.1 qB.2) =
      wpair hbal (gl x rest hbal t hA hB qA qB).1 (gl x rest hbal t hA hB qA qB).2 :=
  (wpair_toPerm hbal _).symm
open Classical in
theorem sum_goodT (hbal : Bal (x :: rest)) (t : IT x rest) (hA : Bal (rest.take t.1.val))
    (hB : Bal (rest.drop (t.1.val + 1))) (G : PP (x :: rest) → ℝ) :
    ∑ q ∈ 𝒢.filter           (isGoodT x rest hbal t), G q =
      ∑ qA : PP (rest.take t.1.val), ∑ qB : PP (rest.drop (t.1.val + 1)),
        G (gl x rest hbal t hA hB qA qB) := by
  classical
  rw [← Ķ                  ]
  symm
  refine 𝖋              (fun ab _ => gl x rest hbal t hA hB ab.1 ab.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ab _
    simp only [𝒞                , 𝒥              , true_and]
    exact ⟨_, _, wpair_gl x rest hbal t hA hB ab.1 ab.2⟩
  · intro a _ b _ hab
    have h1 := (wpair_gl x rest hbal t hA hB a.1 a.2).trans
      ((congrArg (fun q : PP (x :: rest) => wpair hbal q.1 q.2) hab).trans
        (wpair_gl x rest hbal t hA hB b.1 b.2).symm)
    obtain ⟨e1, e2⟩ := glueP_inj x rest t.1.val t.1.isLt t.2 h1
    exact Prod.ext (wpair_inj hA e1) (wpair_inj hB e2)
  · intro q hq
    simp only [𝒞                , 𝒥              , true_and] at hq
    obtain ⟨PA, PB, hP⟩ := hq
    refine ⟨(toPerm hA PA, toPerm hB PB), by simp, ?_⟩
    show toPerm hbal (glueP x rest t.1.val t.1.isLt t.2 (wpair hA (toPerm hA PA).1 (toPerm hA PA).2)
      (wpair hB (toPerm hB PB).1 (toPerm hB PB).2)) = q
    rw [wpair_toPerm, wpair_toPerm, hP, toPerm_wpair]
open Classical in
theorem goodT_empty (hbal : Bal (x :: rest)) (t : IT x rest)
    (h : ¬ (Bal (rest.take t.1.val) ∧ Bal (rest.drop (t.1.val + 1)))) :
    𝒢.filter           (isGoodT x rest hbal t) = ∅ := by
  classical
  apply ŉ                         
  rintro q - ⟨PA, PB, -⟩
  exact h ⟨bal_of_pairing PA, bal_of_pairing PB⟩
theorem bad_small (hk : x.1 ≠ 0) (hbal : Bal (x :: rest)) {N : ℕ} (hN : 1 ≤ N) (q : PP (x :: rest))
    (hq : ∀ t, ¬ isGoodT x rest hbal t q) : small N (x :: rest) hbal q.1 q.2 := by
  rcases classify x hk rest hbal (two_le_of_bal _ hbal (𝖊                _ _)) hN q.1 q.2 with h | h
  · exact h
  · exfalso
    obtain ⟨t, ht, hZx, PA, PB, hP⟩ := h
    exact hq ⟨⟨t, ht⟩, hZx⟩ ⟨PA, PB, hP⟩
theorem cnt_gl (hk : x.1 ≠ 0) (hbal : Bal (x :: rest)) (t : IT x rest) (hA : Bal (rest.take t.1.val))
    (hB : Bal (rest.drop (t.1.val + 1))) (qA : PP (rest.take t.1.val))
    (qB : PP (rest.drop (t.1.val + 1))) (N : ℕ) :
    cnt (x :: rest) N hbal (gl x rest hbal t hA hB qA qB) =
      N ^ ((len x - 1) * 2) * (cnt _ N hA qA * cnt _ N hB qB) := by
  unfold cnt
  rw [card_solA_pos (u := x :: rest) (by simp), ← wpair_gl]
  exact card_sol_glue x rest t.1.val t.1.isLt t.2 N hk _ _
theorem ee_gl (hk : x.1 ≠ 0) (hbal : Bal (x :: rest)) (t : IT x rest) (hA : Bal (rest.take t.1.val))
    (hB : Bal (rest.drop (t.1.val + 1))) (qA : PP (rest.take t.1.val))
    (qB : PP (rest.drop (t.1.val + 1))) :
    ee (x :: rest) (gl x rest hbal t hA hB qA qB) = len x + (ee _ qA + ee _ qB) := by
  have h1 := cyc_glue x rest t.1.val t.1.isLt t.2 hk _ _ qA.1 qA.2 qB.1 qB.2
    (wpair_gl x rest hbal t hA hB qA qB)
  have h2 := card_BU_split x rest t.1.val t.1.isLt t.2
  have h3 := OMA.Wg.cyc_le (qA.1⁻¹ * qA.2)
  have h4 := OMA.Wg.cyc_le (qB.1⁻¹ * qB.2)
  unfold ee
  omega
theorem moeb_gl (hk : x.1 ≠ 0) (hbal : Bal (x :: rest)) (t : IT x rest) (hA : Bal (rest.take t.1.val))
    (hB : Bal (rest.drop (t.1.val + 1))) (qA : PP (rest.take t.1.val))
    (qB : PP (rest.drop (t.1.val + 1))) :
    OMA.Wg.moeb _ ((gl x rest hbal t hA hB qA qB).1⁻¹ * (gl x rest hbal t hA hB qA qB).2) =
      OMA.Wg.moeb _ (qA.1⁻¹ * qA.2) * OMA.Wg.moeb _ (qB.1⁻¹ * qB.2) :=
  moeb_glue x rest t.1.val t.1.isLt t.2 hk _ _ qA.1 qA.2 qB.1 qB.2 (wpair_gl x rest hbal t hA hB qA qB)
end Dec
lemma W_lim (u : List Letter) (q : PP u) :
    𝖌              (fun N : ℕ => ((N * N : ℕ) : ℝ) ^ ee u q * W u N q) 𝖑           
      (nhds (OMA.Wg.moeb _ (q.1⁻¹ * q.2))) :=
  (OMA.Wg.wg_tendsto _ q.1 q.2).comp
    (Ŕ                         (fun N => 𝖏               N) œ                )
end
end OMA.Box
end
section
namespace OMA.Lim
abbrev Letter := ℕ × Bool
def sg (x : Letter) : ℤ := if x.2 then 1 else -1
def bar (x : Letter) : Letter := (x.1, !x.2)
lemma bar_bar (x : Letter) : bar (bar x) = x := by simp [bar]
lemma eq_bar_comm (x y : Letter) : x = bar y ↔ y = bar x := by
  constructor <;> intro h <;> subst h <;> simp [bar]
def g : List Letter → ℤ → ℚ
  | [], d => if d = 0 then 1 else 0
  | x :: rest, d =>
    if x.1 = 0 then g rest (d + sg x)
    else ∑ t ∈ 𝒪            rest.length,
      if rest[t]? = some (bar x) then g (rest.take t) 0 * g (rest.drop (t + 1)) d else 0
termination_by w _ => w.length
decreasing_by
  all_goals simp_wf
  all_goals (try simp only [𝔮               , 𝓴               ])
  all_goals omega
def phi (w : List Letter) : ℚ := g w 0
lemma g_nil (d : ℤ) : g [] d = if d = 0 then 1 else 0 := by rw [g]
lemma g_cons (x : Letter) (rest : List Letter) (d : ℤ) :
    g (x :: rest) d = if x.1 = 0 then g rest (d + sg x)
      else ∑ t ∈ 𝒪            rest.length,
        if rest[t]? = some (bar x) then g (rest.take t) 0 * g (rest.drop (t + 1)) d else 0 := by
  rw [g]
lemma phi_nil : phi [] = 1 := by simp [phi, g_nil]
def spl (y : Letter) : (List Letter → List Letter → ℚ) → List Letter → ℚ
  | _, [] => 0
  | f, z :: r => (if z = y then f [] r else 0) + spl y (fun a b => f (z :: a) b) r
@[simp] lemma spl_nil (y : Letter) (f : List Letter → List Letter → ℚ) : spl y f [] = 0 := rfl
lemma spl_cons (y : Letter) (f : List Letter → List Letter → ℚ) (z : Letter) (r : List Letter) :
    spl y f (z :: r) = (if z = y then f [] r else 0) + spl y (fun a b => f (z :: a) b) r := rfl
lemma spl_eq (y : Letter) (f : List Letter → List Letter → ℚ) (r : List Letter) :
    spl y f r = ∑ t ∈ 𝒪            r.length,
      if r[t]? = some y then f (r.take t) (r.drop (t + 1)) else 0 := by
  induction r generalizing f with
  | nil => simp
  | cons z r ih =>
    rw [spl_cons, ih, 𝒩               , ĵ                     ]
    simp only [List.getElem?_cons_succ, ś                  , List.drop_succ_cons,
      𝔀                      , Ś             , List.drop_zero, 𝓛                , zero_add,
      List.drop_one, 𝖐             ]
    ring
lemma g_cons_circ (x : Letter) (hx : x.1 ≠ 0) (rest : List Letter) (d : ℤ) :
    g (x :: rest) d = spl (bar x) (fun a b => g a 0 * g b d) rest := by
  rw [g_cons, if_neg hx, spl_eq]
lemma g_cons_zero (x : Letter) (hx : x.1 = 0) (rest : List Letter) (d : ℤ) :
    g (x :: rest) d = g rest (d + sg x) := by
  rw [g_cons, if_pos hx]
lemma spl_congr (y : Letter) (f f' : List Letter → List Letter → ℚ) (r : List Letter)
    (h : ∀ a b, a ++ y :: b = r → f a b = f' a b) : spl y f r = spl y f' r := by
  induction r generalizing f f' with
  | nil => rfl
  | cons z r ih =>
    rw [spl_cons, spl_cons]
    congr 1
    · split_ifs with hz
      · exact h [] r (by simp [hz])
      · rfl
    · exact ih _ _ (fun a b hab => h (z :: a) b (by simp [hab]))
lemma spl_const_zero (y : Letter) (r : List Letter) : spl y (fun _ _ => 0) r = 0 := by
  induction r with
  | nil => rfl
  | cons z r ih => rw [spl_cons]; simp only [ite_self, zero_add]; exact ih
lemma spl_zero (y : Letter) (f : List Letter → List Letter → ℚ) (r : List Letter)
    (h : ∀ a b, a ++ y :: b = r → f a b = 0) : spl y f r = 0 := by
  rw [spl_congr y f (fun _ _ => 0) r h, spl_const_zero]
lemma spl_add (y : Letter) (f f' : List Letter → List Letter → ℚ) (r : List Letter) :
    spl y (fun a b => f a b + f' a b) r = spl y f r + spl y f' r := by
  induction r generalizing f f' with
  | nil => simp
  | cons z r ih =>
    simp only [spl_cons]
    rw [ih (fun a b => f (z :: a) b) (fun a b => f' (z :: a) b)]
    split_ifs <;> ring
lemma spl_sub (y : Letter) (f f' : List Letter → List Letter → ℚ) (r : List Letter) :
    spl y (fun a b => f a b - f' a b) r = spl y f r - spl y f' r := by
  induction r generalizing f f' with
  | nil => simp
  | cons z r ih =>
    simp only [spl_cons]
    rw [ih (fun a b => f (z :: a) b) (fun a b => f' (z :: a) b)]
    split_ifs <;> ring
lemma spl_mul_left (y : Letter) (c : ℚ) (f : List Letter → List Letter → ℚ) (r : List Letter) :
    spl y (fun a b => c * f a b) r = c * spl y f r := by
  induction r generalizing f with
  | nil => simp
  | cons z r ih =>
    simp only [spl_cons]
    rw [ih (fun a b => f (z :: a) b)]
    split_ifs <;> ring
lemma spl_ite (y : Letter) (P : Prop) [Decidable P] (f : List Letter → List Letter → ℚ)
    (r : List Letter) :
    spl y (fun a b => if P then f a b else 0) r = if P then spl y f r else 0 := by
  by_cases hP : P
  · simp only [hP, if_true]
  · simp only [hP, if_false]; exact spl_const_zero y r
lemma spl_append (y : Letter) (f : List Letter → List Letter → ℚ) (r s : List Letter) :
    spl y f (r ++ s) = spl y (fun a b => f a (b ++ s)) r + spl y (fun a b => f (r ++ a) b) s := by
  induction r generalizing f with
  | nil => simp
  | cons z r ih =>
    simp only [𝓇               , spl_cons]
    rw [ih (fun a b => f (z :: a) b)]
    ring
lemma spl_spl (y1 y2 : Letter) (F : List Letter → List Letter → List Letter → ℚ) (w : List Letter) :
    spl y1 (fun a b => spl y2 (F a) b) w = spl y2 (fun a b => spl y1 (fun c e => F c e b) a) w := by
  induction w generalizing F with
  | nil => simp
  | cons z w ih =>
    simp only [spl_cons, spl_nil, ite_self, zero_add]
    rw [spl_add, spl_ite, ih (fun c e f => F (z :: c) e f)]
lemma g_snoc_zero (x : Letter) (hx : x.1 = 0) :
    ∀ n (w : List Letter), w.length ≤ n → ∀ d, g (w ++ [x]) d = g w (d + sg x) := by
  intro n
  induction n with
  | zero =>
    intro w hw d
    rw [𝓿.mp                       (𝕛.mp           hw)]
    simp [g_cons_zero x hx, g_nil]
  | succ n ih =>
    intro w hw d
    cases w with
    | nil => simp [g_cons_zero x hx, g_nil]
    | cons y w =>
      simp only [𝒩               ] at hw
      by_cases hy : y.1 = 0
      · rw [𝓇               , g_cons_zero y hy, g_cons_zero y hy, ih w (by omega)]
        congr 1; ring
      · rw [𝓇               , g_cons_circ y hy, g_cons_circ y hy, spl_append]
        rw [spl_zero (bar y) _ [x] ?_, add_zero]
        · apply spl_congr
          intro a b hab
          rw [ih b ?_]
          have := congrArg 𝕴           hab
          simp only [𝓜                 , 𝒩               ] at this
          omega
        · intro a b hab
          exfalso
          cases a with
          | nil =>
            simp only [𝔗              , List.cons.injEq] at hab
            have h1 := congrArg Prod.fst hab.1
            simp only [bar] at h1
            omega
          | cons c a => simp at hab
lemma g_snoc_circ (x : Letter) (hx : x.1 ≠ 0) :
    ∀ n (w : List Letter), w.length ≤ n → ∀ d,
      g (w ++ [x]) d = spl (bar x) (fun a b => g a d * g b 0) w := by
  intro n
  induction n with
  | zero =>
    intro w hw d
    rw [𝓿.mp                       (𝕛.mp           hw)]
    simp [g_cons_circ x hx]
  | succ n ih =>
    intro w hw d
    cases w with
    | nil => simp [g_cons_circ x hx]
    | cons y w =>
      simp only [𝒩               ] at hw
      by_cases hy : y.1 = 0
      · rw [𝓇               , g_cons_zero y hy, ih w (by omega), spl_cons]
        have hne : y ≠ bar x := by
          intro h; apply hx; rw [← hy, h]; rfl
        rw [if_neg hne, zero_add]
        apply spl_congr; intro a b _
        rw [g_cons_zero y hy]
      · rw [𝓇               , g_cons_circ y hy, spl_append, spl_cons (bar x) _ y w]
        have h1 : spl (bar y) (fun a b => g a 0 * g (b ++ [x]) d) w
            = spl (bar y) (fun a b => spl (bar x) (fun c e => g a 0 * (g c d * g e 0)) b) w := by
          apply spl_congr
          intro a b hab
          have hl := congrArg 𝕴           hab
          simp only [𝓜                 , 𝒩               ] at hl
          rw [ih b (by omega) d, spl_mul_left]
        have h2 : spl (bar x) (fun a b => g (y :: a) d * g b 0) w
            = spl (bar x) (fun a b => spl (bar y) (fun c e => g c 0 * (g e d * g b 0)) a) w := by
          apply spl_congr
          intro a b _
          rw [g_cons_circ y hy, mul_comm, ← spl_mul_left]
          apply spl_congr
          intro c e _
          ring
        rw [h1, spl_spl (bar y) (bar x) (fun a c e => g a 0 * (g c d * g e 0)) w, h2]
        simp only [spl_cons, spl_nil, add_zero, 𝓽              ]
        by_cases hxy : x = bar y
        · rw [if_pos hxy, if_pos ((eq_bar_comm x y).mp hxy)]; ring
        · rw [if_neg hxy, if_neg (fun h => hxy ((eq_bar_comm x y).mpr h))]; ring
lemma phi_rot (x : Letter) (w : List Letter) : phi (x :: w) = phi (w ++ [x]) := by
  unfold phi
  by_cases hx : x.1 = 0
  · rw [g_cons_zero x hx, g_snoc_zero x hx w.length w le_rfl]
  · rw [g_cons_circ x hx, g_snoc_circ x hx w.length w le_rfl]
theorem E2 (u v : List Letter) : phi (u ++ v) = phi (v ++ u) := by
  induction u generalizing v with
  | nil => simp
  | cons x u ih =>
    rw [𝓇               , phi_rot, 𝔫                , ih]
    simp [𝔫                ]
lemma g_allzero (w : List Letter) (h : ∀ x ∈ w, x.1 = 0) (d : ℤ) :
    g w d = if d + (((w.map Prod.snd).count true : ℤ) - ((w.map Prod.snd).count false : ℤ)) = 0
      then 1 else 0 := by
  induction w generalizing d with
  | nil => simp [g_nil]
  | cons x w ih =>
    rw [g_cons_zero x (h x (by simp)), ih (fun y hy => h y (by simp [hy]))]
    have : d + sg x + (((w.map Prod.snd).count true : ℤ) - ((w.map Prod.snd).count false : ℤ)) =
        d + ((((x :: w).map Prod.snd).count true : ℤ)
          - (((x :: w).map Prod.snd).count false : ℤ)) := by
      rcases x with ⟨k, b⟩
      cases b <;> (simp [sg, List.count_cons]; try ring)
    rw [this]
theorem E0 (w : List Letter) (h : ∀ x ∈ w, x.1 = 0) :
    phi w = if (w.map Prod.snd).count true = (w.map Prod.snd).count false then 1 else 0 := by
  rw [phi, g_allzero w h 0]
  simp only [zero_add, sub_eq_zero, Nat.cast_inj]
theorem E0' (w : List Bool) :
    phi (w.map fun b => ((0 : ℕ), b)) = if w.count true = w.count false then 1 else 0 := by
  rw [E0 _ (by
    intro x hx
    simp only [𝖓           ] at hx
    obtain ⟨b, _, rfl⟩ := hx
    rfl)]
  simp [𝕩           , Ā                ]
theorem E1 (x : Letter) (hx : 1 ≤ x.1) (rest : List Letter) :
    phi (x :: rest) = ∑ t ∈ (𝒪            rest.length).filter (fun t => rest[t]? = some (x.1, !x.2)),
      phi (rest.take t) * phi (rest.drop (t + 1)) := by
  rw [𝔃                , phi, g_cons, if_neg (by omega)]
  rfl
lemma phi_cons_circ (x : Letter) (hx : x.1 ≠ 0) (rest : List Letter) :
    phi (x :: rest) = spl (bar x) (fun a b => phi a * phi b) rest :=
  g_cons_circ x hx rest 0
example : phi [(1, false), (1, true), (1, false), (1, true)] = 2 := by
  simp [phi_cons_circ, spl_cons, bar, phi_nil]; norm_num
example : phi [(1, false), (0, false), (1, true), (0, true)] = 0 := by
  simp [phi, g_cons_circ, g_cons_zero, spl_cons, bar, g_nil, sg]
example : phi [(1, false), (1, false), (1, true), (1, true)] = 1 := by
  simp [phi_cons_circ, spl_cons, bar, phi_nil]
end OMA.Lim
namespace OMA.Lim
def T : List (List Letter) → List Letter → List Letter → ℚ
  | [], pre, suf => phi (pre ++ suf)
  | B :: Bs, pre, suf => T Bs (pre ++ B) suf - phi B * T Bs pre suf
def E (Bs : List (List Letter)) : ℚ := T Bs [] []
lemma T_nil (pre suf : List Letter) : T [] pre suf = phi (pre ++ suf) := rfl
lemma T_cons (B : List Letter) (Bs : List (List Letter)) (pre suf : List Letter) :
    T (B :: Bs) pre suf = T Bs (pre ++ B) suf - phi B * T Bs pre suf := rfl
lemma T_cyc (Bs : List (List Letter)) (pre suf : List Letter) :
    T Bs pre suf = T Bs (suf ++ pre) [] := by
  induction Bs generalizing pre with
  | nil => rw [T_nil, T_nil, 𝓽              ]; exact E2 pre suf
  | cons B Bs ih => rw [T_cons, T_cons, ih (pre ++ B), ih pre, 𝔫                ]
lemma T_snoc (Bs : List (List Letter)) (B pre suf : List Letter) :
    T (Bs ++ [B]) pre suf = T Bs pre (B ++ suf) - phi B * T Bs pre suf := by
  induction Bs generalizing pre with
  | nil => simp only [𝔗              , T_cons, T_nil, 𝔫                ]
  | cons C Bs ih => rw [𝓇               , T_cons, ih (pre ++ C), ih pre, T_cons, T_cons]; ring
lemma E_cons (B : List Letter) (Bs : List (List Letter)) :
    E (B :: Bs) = T Bs B [] - phi B * E Bs := by
  simp only [E, T_cons, 𝔗              ]
lemma E_snoc (Bs : List (List Letter)) (B : List Letter) :
    E (Bs ++ [B]) = T Bs [] B - phi B * E Bs := by
  simp only [E, T_snoc, 𝓽              ]
lemma T_eq_E (L : List (List Letter)) (C : List Letter) : T L C [] = E (C :: L) + phi C * E L := by
  rw [E_cons]; ring
lemma E_rot (B : List Letter) (Bs : List (List Letter)) : E (B :: Bs) = E (Bs ++ [B]) := by
  rw [E_cons, E_snoc, T_cyc Bs [] B, 𝓽              ]
lemma E_head_nil (Bs : List (List Letter)) : E ([] :: Bs) = 0 := by
  rw [E_cons, phi_nil, E]; ring
lemma E_single (B : List Letter) : E [B] = 0 := by
  rw [E_cons, T_nil, 𝓽              , E, T_nil, 𝓽              , phi_nil]; ring
def bspl (y : Letter) :
    (List (List Letter) → List Letter → List Letter → List (List Letter) → ℚ) →
      List (List Letter) → ℚ
  | _, [] => 0
  | F, B :: Bs => spl y (fun p q => F [] p q Bs) B + bspl y (fun L p q R => F (B :: L) p q R) Bs
@[simp] lemma bspl_nil (y : Letter)
    (F : List (List Letter) → List Letter → List Letter → List (List Letter) → ℚ) :
    bspl y F [] = 0 := rfl
lemma bspl_cons (y : Letter)
    (F : List (List Letter) → List Letter → List Letter → List (List Letter) → ℚ)
    (B : List Letter) (Bs : List (List Letter)) :
    bspl y F (B :: Bs) = spl y (fun p q => F [] p q Bs) B
      + bspl y (fun L p q R => F (B :: L) p q R) Bs := rfl
lemma bspl_sub (y : Letter)
    (F F' : List (List Letter) → List Letter → List Letter → List (List Letter) → ℚ)
    (Bs : List (List Letter)) :
    bspl y (fun L p q R => F L p q R - F' L p q R) Bs = bspl y F Bs - bspl y F' Bs := by
  induction Bs generalizing F F' with
  | nil => simp
  | cons B Bs ih =>
    simp only [bspl_cons]
    rw [spl_sub, ih (fun L p q R => F (B :: L) p q R) (fun L p q R => F' (B :: L) p q R)]
    ring
lemma bspl_mul_left (y : Letter) (c : ℚ)
    (F : List (List Letter) → List Letter → List Letter → List (List Letter) → ℚ)
    (Bs : List (List Letter)) :
    bspl y (fun L p q R => c * F L p q R) Bs = c * bspl y F Bs := by
  induction Bs generalizing F with
  | nil => simp
  | cons B Bs ih =>
    simp only [bspl_cons]
    rw [spl_mul_left, ih (fun L p q R => F (B :: L) p q R)]
    ring
lemma bspl_zero (y : Letter)
    (F : List (List Letter) → List Letter → List Letter → List (List Letter) → ℚ)
    (Bs : List (List Letter))
    (h : ∀ L p q R, L ++ (p ++ y :: q) :: R = Bs → F L p q R = 0) : bspl y F Bs = 0 := by
  induction Bs generalizing F with
  | nil => rfl
  | cons B Bs ih =>
    rw [bspl_cons, spl_zero _ _ _ (fun p q hpq => h [] p q Bs (by simp [hpq])), zero_add]
    exact ih _ (fun L p q R hL => h (B :: L) p q R (by simp [hL]))
lemma T_first (x : Letter) (hx : x.1 ≠ 0) (Bs : List (List Letter)) (pre suf : List Letter) :
    T Bs (x :: pre) suf = spl (bar x) (fun u v => phi u * T Bs v suf) pre
      + bspl (bar x) (fun L p q R => T L pre p * T R q suf) Bs
      + spl (bar x) (fun p q => T Bs pre p * phi q) suf := by
  induction Bs generalizing pre with
  | nil =>
    rw [T_nil, 𝓇               , phi_cons_circ x hx, spl_append, bspl_nil, add_zero]
    rfl
  | cons B Bs ih =>
    rw [T_cons, 𝓇               , ih (pre ++ B), ih pre, spl_append, bspl_cons]
    have e1 : spl (bar x) (fun u v => phi u * T (B :: Bs) v suf) pre
        = spl (bar x) (fun u v => phi u * T Bs (v ++ B) suf) pre
          - phi B * spl (bar x) (fun u v => phi u * T Bs v suf) pre := by
      rw [← spl_mul_left, ← spl_sub]
      apply spl_congr; intro u v _
      simp only [T_cons]; ring
    have e2 : bspl (bar x) (fun L p q R => T (B :: L) pre p * T R q suf) Bs
        = bspl (bar x) (fun L p q R => T L (pre ++ B) p * T R q suf) Bs
          - phi B * bspl (bar x) (fun L p q R => T L pre p * T R q suf) Bs := by
      rw [← bspl_mul_left, ← bspl_sub]
      congr 1; funext L p q R
      simp only [T_cons]; ring
    have e3 : spl (bar x) (fun p q => T (B :: Bs) pre p * phi q) suf
        = spl (bar x) (fun p q => T Bs (pre ++ B) p * phi q) suf
          - phi B * spl (bar x) (fun p q => T Bs pre p * phi q) suf := by
      rw [← spl_mul_left, ← spl_sub]
      apply spl_congr; intro p q _
      simp only [T_cons]; ring
    rw [e1, e2, e3]
    simp only [T_nil]
    ring
def Good (LL : List (List Letter × ℕ)) : Prop :=
  (∀ P ∈ LL, ∀ x ∈ P.1, x.1 = P.2) ∧ (LL.map Prod.snd).IsChain (· ≠ ·)
def size (LL : List (List Letter × ℕ)) : ℕ := (LL.map fun P => P.1.length).sum
lemma size_cons (P : List Letter × ℕ) (LL : List (List Letter × ℕ)) :
    size (P :: LL) = P.1.length + size LL := by simp [size]
lemma size_append (L1 L2 : List (List Letter × ℕ)) : size (L1 ++ L2) = size L1 + size L2 := by
  simp [size]
lemma size_nil : size [] = 0 := rfl
lemma head_label {a : ℕ} {LL : List (List Letter × ℕ)}
    (h : 𝔚            (· ≠ ·) (a :: LL.map Prod.snd)) : ∀ P ∈ LL.head?, P.2 ≠ a := by
  intro P hP e
  have h1 := (List.isChain_cons.mp h).1 P.2 (by rw [List.head?_map]; exact Ę                     _ hP)
  exact h1 e.symm
lemma lemA (N : ℕ) (IH : ∀ LL, Good LL → LL ≠ [] → size LL < N → E (LL.map Prod.fst) = 0)
    (x : Letter) (w1 : List Letter) (a : ℕ) (LL' : List (List Letter × ℕ))
    (hG : Good ((x :: w1, a) :: LL')) (ha : a ≠ 0) (hs : size ((x :: w1, a) :: LL') ≤ N) :
    E ((x :: w1) :: LL'.map Prod.fst) = 0 := by
  have hlet : ∀ y ∈ x :: w1, y.1 = a := hG.1 _ 𝓾                 
  have hx : x.1 ≠ 0 := by rw [hlet x 𝓾                 ]; exact ha
  have hLL' : ∀ P ∈ LL', ∀ y ∈ P.1, y.1 = P.2 := fun P hP => hG.1 P (𝓲                    _ hP)
  have hC : 𝔚            (· ≠ ·) (a :: LL'.map Prod.snd) := hG.2
  rw [size_cons] at hs
  simp only [𝒩               ] at hs
  rw [E_cons, T_first x hx _ w1 [], spl_nil, add_zero, phi_cons_circ x hx]
  have hint : spl (bar x) (fun u v => phi u * T (LL'.map Prod.fst) v []) w1
      - E (LL'.map Prod.fst) * spl (bar x) (fun u v => phi u * phi v) w1 = 0 := by
    rw [← spl_mul_left, ← spl_sub]
    apply spl_zero
    intro u v huv
    beta_reduce
    have hl := congrArg 𝕴           huv
    simp only [𝓜                 , 𝒩               ] at hl
    have hv : E (((v, a) :: LL').map Prod.fst) = 0 := by
      apply IH
      · refine ⟨?_, hC⟩
        intro P hP y hy
        rcases 𝖒.mp             hP with rfl | hP
        · exact hlet y (𝓲                    _ (by rw [← huv]; simp [hy]))
        · exact hLL' P hP y hy
      · simp
      · rw [size_cons]; dsimp only; omega
    have hv' : E (v :: LL'.map Prod.fst) = 0 := hv
    rw [E_cons] at hv'
    linear_combination phi u * hv'
  have hext : bspl (bar x) (fun L p q R => T L w1 p * T R q []) (LL'.map Prod.fst) = 0 := by
    apply bspl_zero
    intro L p q R hLR
    obtain ⟨L1, L2, hsplit, hL1, hL2⟩ := List.map_eq_append_iff.mp hLR.symm
    obtain ⟨⟨B', a'⟩, R', rfl, hB', -⟩ := List.map_eq_cons_iff.mp hL2
    have hB : B' = p ++ bar x :: q := hB'
    subst hsplit
    have hLm : ∀ P ∈ L1, ∀ y ∈ P.1, y.1 = P.2 := fun P hP => hLL' P (by simp [hP])
    have ha' : a' = a := by
      have h1 := hLL' (B', a') (by simp) (bar x) (by rw [hB]; simp)
      have h2 := hlet x 𝓾                 
      simp only [bar] at h1
      omega
    have hC2 : 𝔚            (· ≠ ·)
        ((a :: L1.map Prod.snd) ++ ((B', a') :: R').map Prod.snd) := by
      rw [𝓇               , ← 𝓑              ]; exact hC
    have hL1ne : L1 ≠ [] := by
      rintro rfl
      rw [𝔗              , 𝓉            , 𝕫                     ] at hC
      exact hC.1 ha'.symm
    have hsz : size (L1 ++ (B', a') :: R') = size L1 + (B'.length + size R') := by
      rw [size_append, size_cons]
    have hBl : B'.length = p.length + 1 + q.length := by
      rw [hB, 𝓜                 , 𝒩               ]; omega
    have hT : T L w1 p = 0 := by
      rw [T_cyc, T_eq_E, ← hL1]
      have e1 : E (((p ++ w1, a) :: L1).map Prod.fst) = 0 := by
        apply IH
        · refine ⟨?_, hC2.left_of_append⟩
          intro P hP y hy
          rcases 𝖒.mp             hP with rfl | hP
          · rcases 𝔳.mp               hy with hy | hy
            · rw [← ha']; exact hLL' (B', a') (by simp) y (by rw [hB]; simp [hy])
            · exact hlet y (𝓲                    _ hy)
          · exact hLm P hP y hy
        · simp
        · rw [size_cons]; dsimp only; rw [𝓜                 ]; omega
      have e2 : E (L1.map Prod.fst) = 0 := by
        apply IH
        · exact ⟨hLm, hC2.left_of_append.tail⟩
        · exact hL1ne
        · omega
      have e1' : E ((p ++ w1) :: L1.map Prod.fst) = 0 := e1
      rw [e1', e2]; ring
    rw [hT, zero_mul]
  linear_combination hint + hext
lemma lemB (N : ℕ) (IH : ∀ LL, Good LL → LL ≠ [] → size LL < N → E (LL.map Prod.fst) = 0)
    (LL : List (List Letter × ℕ)) (hG : Good LL) (hne : LL ≠ []) (hhd : ∀ P ∈ LL.head?, P.2 ≠ 0)
    (hs : size LL ≤ N) : E (LL.map Prod.fst) = 0 := by
  obtain ⟨⟨B, a⟩, LL', rfl⟩ := 𝓳                          hne
  have ha : a ≠ 0 := hhd (B, a) (by simp)
  cases B with
  | nil => exact E_head_nil _
  | cons x w1 => exact lemA N IH x w1 a LL' hG ha hs
lemma lemB_app (N : ℕ) (IH : ∀ LL, Good LL → LL ≠ [] → size LL < N → E (LL.map Prod.fst) = 0)
    (LL X : List (List Letter × ℕ)) (hne : LL ≠ []) (hhd : ∀ P ∈ LL.head?, P.2 ≠ 0)
    (hG : Good (LL ++ X)) (hs : size (LL ++ X) ≤ N) : E ((LL ++ X).map Prod.fst) = 0 := by
  apply lemB N IH _ hG (by simp [hne]) _ hs
  obtain ⟨Q, LL2, rfl⟩ := 𝓳                          hne
  intro P hP
  simp only [𝓇               , 𝔴              , 𝔛             , 𝓛                ] at hP
  subst hP
  exact hhd Q (by simp)
theorem E_alt : ∀ N LL, Good LL → LL ≠ [] → size LL < N → E (LL.map Prod.fst) = 0 := by
  intro N
  induction N with
  | zero => intro LL _ _ h; omega
  | succ N IH =>
    intro LL hG hne hs
    have hsN : size LL ≤ N := by omega
    obtain ⟨⟨B1, a1⟩, LL', rfl⟩ := 𝓳                          hne
    by_cases ha1 : a1 = 0
    swap
    · refine lemB N IH _ hG hne (fun P hP => ?_) hsN
      simp only [𝔴              , 𝔛             , 𝓛                ] at hP
      rw [← hP]; exact ha1
    subst ha1
    have hC : 𝔚            (· ≠ ·) (0 :: LL'.map Prod.snd) := hG.2
    have hlet1 : ∀ y ∈ B1, y.1 = 0 := hG.1 _ 𝓾                 
    have hLL' : ∀ P ∈ LL', ∀ y ∈ P.1, y.1 = P.2 := fun P hP => hG.1 P (𝓲                    _ hP)
    rw [size_cons] at hsN
    cases B1 with
    | nil => exact E_head_nil _
    | cons x1 w1 =>
    rcases List.eq_nil_or_concat LL' with h0 | ⟨LL'', ⟨Br, ar⟩, hcat⟩
    · subst h0; exact E_single _
    rw [List.concat_eq_append] at hcat
    subst hcat
    have hhd' := head_label hC
    have hCt : 𝔚            (· ≠ ·) (LL''.map Prod.snd ++ [ar]) := by
      have := hC.tail; simpa only [𝖐             , 𝓑              , 𝓉            , 𝓡           ] using this
    rw [size_append, size_cons, size_nil] at hsN
    dsimp only at hsN
    simp only [𝒩               ] at hsN
    have hrot : E (((x1 :: w1, 0) :: (LL'' ++ [(Br, ar)])).map Prod.fst)
        = E (((LL'' ++ [(Br, ar)]) ++ [(x1 :: w1, 0)]).map Prod.fst) := by
      simp only [𝓉            , 𝓑              , 𝓡           ]
      rw [E_rot]
    rw [hrot]
    by_cases har : ar = 0
    swap
    · apply lemB_app N IH _ _ (by simp) hhd'
      · refine ⟨?_, ?_⟩
        · intro P hP y hy
          rcases 𝔳.mp               hP with hP | hP
          · exact hLL' P hP y hy
          · simp only [𝖂                 ] at hP; subst hP; exact hlet1 y hy
        · rw [𝓑              , 𝓑              ]
          refine 𝔚.append            hCt (List.isChain_singleton _) ?_
          intro u hu v hv
          simp only [List.getLast?_append, List.getLast?_singleton, 𝔛             ] at hu
          simp only [𝓉            , 𝓡           , 𝔴              , 𝔛             ,
            𝓛                ] at hv
          simp at hu
          rw [← hu, ← hv]; exact har
      · rw [size_append, size_append, size_cons, size_cons, size_nil]; dsimp only
        simp only [𝒩               ]; omega
    subst har
    have hne'' : LL'' ≠ [] := by
      rintro rfl
      simp only [𝔗              , 𝓉            , 𝓡           , 𝕫                     ] at hC
      exact hC.1 rfl
    have hhd'' : ∀ P ∈ LL''.head?, P.2 ≠ 0 := by
      obtain ⟨Q, L3, rfl⟩ := 𝓳                          hne''
      intro P hP
      simp only [𝔴              , 𝔛             , 𝓛                ] at hP
      subst hP
      exact hhd' Q (by simp)
    have hW : ∀ W : List Letter, (∀ y ∈ W, y.1 = 0) → size LL'' + W.length ≤ N →
        E (LL''.map Prod.fst ++ [W]) = 0 := by
      intro W hWl hWs
      have := lemB_app N IH LL'' [(W, 0)] hne'' hhd'' ?_ ?_
      · simpa only [𝓑              , 𝓉            , 𝓡           ] using this
      · refine ⟨?_, ?_⟩
        · intro P hP y hy
          rcases 𝔳.mp               hP with hP | hP
          · exact hLL' P (𝕶                    _ hP) y hy
          · simp only [𝖂                 ] at hP; subst hP; exact hWl y hy
        · simpa only [𝓑              , 𝓉            , 𝓡           ] using hCt
      · rw [size_append, size_cons, size_nil]; dsimp only; omega
    have hBr : ∀ y ∈ Br, y.1 = 0 := hLL' (Br, 0) (by simp)
    have h1 := hW (Br ++ x1 :: w1) (by
      intro y hy; rcases 𝔳.mp               hy with hy | hy
      · exact hBr y hy
      · exact hlet1 y hy) (by simp only [𝓜                 , 𝒩               ]; omega)
    have h2 := hW (x1 :: w1) hlet1 (by simp only [𝒩               ]; omega)
    have h3 := hW Br hBr (by omega)
    have h4 : E (LL''.map Prod.fst) = 0 := IH LL'' ⟨fun P hP => hLL' P (𝕶                    _ hP),
      by have := hCt; exact this.left_of_append⟩ hne'' (by omega)
    rw [E_snoc] at h1 h2 h3
    simp only [𝓑              , 𝓉            , 𝓡           ]
    rw [E_snoc, T_snoc, E_snoc (LL''.map Prod.fst) Br]
    linear_combination h1 - phi Br * h2 - phi (x1 :: w1) * h3
      + (phi (Br ++ x1 :: w1) - phi Br * phi (x1 :: w1)) * h4
end OMA.Lim
namespace OMA.Lim
noncomputable def circularMoment (w : List Bool) : ℂ :=
  ({p : Equiv.Perm (Fin w.length) | 𝓐                   p ∧
    (∀ i, p i ≠ i ∧ w.get (p i) ≠ w.get i) ∧
    ∀ i j, i < j → j < p i → ¬ p i < p j}.ncard : ℂ)
def NCF (w : List Bool) : Set (ℕ → ℕ) :=
  {f | (∀ i, w.length ≤ i → f i = i) ∧
       (∀ i, i < w.length → f i < w.length ∧ f (f i) = i ∧ f i ≠ i ∧ w[f i]? ≠ w[i]?) ∧
       (∀ i j, i < j → j < f i → ¬ f i < f j)}
def extP {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ → ℕ := fun i => if h : i < n then (p ⟨i, h⟩ : ℕ) else i
lemma extP_fin {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) : extP p x = p x := by
  simp [extP, x.2]
lemma extP_out {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) (h : n ≤ i) : extP p i = i := by
  simp [extP, show ¬ i < n by omega]
lemma extP_injective {n : ℕ} : 𝒾                  (@extP n) := by
  intro p q h
  apply Equiv.ext; intro x; apply Fin.ext
  have := congrFun h x
  rwa [extP_fin, extP_fin] at this
lemma ncf_eq_image (w : List Bool) :
    NCF w = extP '' {p : Equiv.Perm (Fin w.length) | 𝓐                   p ∧
      (∀ i, p i ≠ i ∧ w.get (p i) ≠ w.get i) ∧ ∀ i j, i < j → j < p i → ¬ p i < p j} := by
  ext f
  constructor
  · rintro ⟨ho, hp, hnc⟩
    let g : Fin w.length → Fin w.length := fun x => ⟨f x, (hp x x.2).1⟩
    have hg : 𝓐                   g := fun x => Fin.ext (by simp [g, (hp x x.2).2.1])
    refine ⟨𝖇                          g hg, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x; simp [hg x]
    · intro x
      simp only [𝔭                             ]
      constructor
      · intro h
        have := congrArg Fin.val h
        exact (hp x x.2).2.2.1 this
      · intro h
        apply (hp x x.2).2.2.2
        have h' : w[f x]'(hp x x.2).1 = w[(x : ℕ)] := by simpa [g] using h
        simp only [𝓥                        (hp x x.2).1, 𝓥                        x.2, h']
    · intro x y hxy hy
      simp only [𝔭                             ] at hy ⊢
      rw [Fin.lt_def] at hxy hy ⊢
      exact hnc x y hxy hy
    · funext i
      by_cases hi : i < w.length
      · simp [extP, hi, g]
      · rw [extP_out _ _ (by omega), ho i (by omega)]
  · rintro ⟨p, ⟨hinv, hp, hnc⟩, rfl⟩
    refine ⟨fun i hi => extP_out p i hi, ?_, ?_⟩
    · intro i hi
      have e1 : extP p i = p ⟨i, hi⟩ := extP_fin p ⟨i, hi⟩
      refine ⟨by rw [e1]; exact (p ⟨i, hi⟩).2, ?_, ?_, ?_⟩
      · rw [e1, extP_fin, hinv]
      · rw [e1]; intro h; apply (hp ⟨i, hi⟩).1; exact Fin.ext h
      · rw [e1, 𝓥                        (p ⟨i, hi⟩).2, 𝓥                        hi]
        intro h
        apply (hp ⟨i, hi⟩).2
        simp only [𝕁                  ]
        simpa using h
    · intro i j hij hj
      by_cases hi : i < w.length
      · have e1 : extP p i = p ⟨i, hi⟩ := extP_fin p ⟨i, hi⟩
        rw [e1] at hj ⊢
        have hjn : j < w.length := lt_trans hj (p ⟨i, hi⟩).2
        have e2 : extP p j = p ⟨j, hjn⟩ := extP_fin p ⟨j, hjn⟩
        rw [e2]
        have := hnc ⟨i, hi⟩ ⟨j, hjn⟩ (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hj)
        rwa [Fin.lt_def] at this
      · rw [extP_out p i (by omega)] at hj; omega
lemma ncf_finite (w : List Bool) : (NCF w).Finite := by
  rw [ncf_eq_image]; exact (Set.toFinite _).image _
lemma ncf_ncard (w : List Bool) :
    (NCF w).ncard = ({p : Equiv.Perm (Fin w.length) | 𝓐                   p ∧
      (∀ i, p i ≠ i ∧ w.get (p i) ≠ w.get i) ∧ ∀ i j, i < j → j < p i → ¬ p i < p j}).ncard := by
  rw [ncf_eq_image, Set.ncard_image_of_injective _ extP_injective]
lemma ncf_nil : NCF [] = {fun i => i} := by
  ext f
  constructor
  · rintro ⟨h0, -, -⟩
    rw [𝕵                    ]; funext i; exact h0 i (𝖖           _)
  · intro hf
    rw [𝕵                    ] at hf
    subst hf
    refine ⟨fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i j hij hj => ?_⟩
    simp only at hj; omega
lemma getc (b : Bool) (w : List Bool) (i : ℕ) (hi : 1 ≤ i) : (b :: w)[i]? = w[i - 1]? := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  simp
def fwd1 (t : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := fun i => if i < t then f (i + 1) - 1 else i
def fwd2 (n t : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  fun j => if j < n - (t + 1) then f (j + t + 2) - (t + 2) else j
def bwd (n t : ℕ) (f1 f2 : ℕ → ℕ) : ℕ → ℕ := fun i =>
  if i = 0 then t + 1 else if i ≤ t then f1 (i - 1) + 1 else if i = t + 1 then 0
  else if i < n + 1 then f2 (i - (t + 2)) + (t + 2) else i
lemma fib_struct (b : Bool) (w : List Bool) (t : ℕ) (f : ℕ → ℕ) (hf : f ∈ NCF (b :: w))
    (h0 : f 0 = t + 1) :
    f (t + 1) = 0 ∧ (∀ i, 1 ≤ i → i ≤ t → 1 ≤ f i ∧ f i ≤ t) ∧
      (∀ i, t + 2 ≤ i → i < w.length + 1 → t + 2 ≤ f i ∧ f i < w.length + 1) := by
  obtain ⟨_, hp, hnc⟩ := hf
  simp only [𝒩               ] at hp
  have hp0 := hp 0 (by omega)
  have S0 : f (t + 1) = 0 := by rw [← h0]; exact hp0.2.1
  have S1 : ∀ i, 1 ≤ i → i ≤ t → 1 ≤ f i ∧ f i ≤ t := by
    intro i hi1 hit
    have hpi := hp i (by omega)
    have hnc0 := hnc 0 i (by omega) (by omega)
    constructor
    · by_contra hc
      have e : f i = 0 := by omega
      have h2 := hpi.2.1
      rw [e, h0] at h2
      omega
    · by_contra hc
      have e : f i = t + 1 := by omega
      have h2 := hpi.2.1
      rw [e, S0] at h2
      omega
  refine ⟨S0, S1, ?_⟩
  intro i hi hin
  have hpi := hp i hin
  refine ⟨?_, hpi.1⟩
  by_contra hc
  have h2 := hpi.2.1
  by_cases e0 : f i = 0
  · rw [e0, h0] at h2; omega
  by_cases e1 : f i = t + 1
  · rw [e1, S0] at h2; omega
  have := S1 (f i) (by omega) (by omega)
  rw [h2] at this; omega
lemma fwd_mem (b : Bool) (w : List Bool) (t : ℕ) (ht : t < w.length) (f : ℕ → ℕ)
    (hf : f ∈ NCF (b :: w)) (h0 : f 0 = t + 1) :
    fwd1 t f ∈ NCF (w.take t) ∧ fwd2 w.length t f ∈ NCF (w.drop (t + 1)) := by
  obtain ⟨S0, S1, S2⟩ := fib_struct b w t f hf h0
  obtain ⟨ho, hp, hnc⟩ := hf
  simp only [𝒩               ] at hp ho
  have hl1 : (w.take t).length = t := by simp; omega
  have hl2 : (w.drop (t + 1)).length = w.length - (t + 1) := by simp
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi; rw [hl1] at hi; simp [fwd1, show ¬ i < t by omega]
    · intro i hi
      rw [hl1] at hi ⊢
      have hs := S1 (i + 1) (by omega) (by omega)
      have hpi := hp (i + 1) (by omega)
      have e1 : fwd1 t f i = f (i + 1) - 1 := by simp [fwd1, hi]
      have e2 : fwd1 t f (f (i + 1) - 1) = f (f (i + 1)) - 1 := by
        simp only [fwd1, show f (i + 1) - 1 < t by omega, if_true]
        rw [𝔥                  hs.1]
      rw [e1, e2, hpi.2.1]
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [𝔢                 , 𝔢                 , if_pos (by omega), if_pos hi]
      have hl := hpi.2.2.2
      rw [getc b w _ hs.1, getc b w _ (by omega)] at hl
      simpa using hl
    · intro i j hij hj
      by_cases hi : i < t
      · have e1 : fwd1 t f i = f (i + 1) - 1 := by simp [fwd1, hi]
        rw [e1] at hj ⊢
        have hs := S1 (i + 1) (by omega) (by omega)
        have hjt : j < t := by omega
        have hs' := S1 (j + 1) (by omega) (by omega)
        have e2 : fwd1 t f j = f (j + 1) - 1 := by simp [fwd1, hjt]
        rw [e2]
        have := hnc (i + 1) (j + 1) (by omega) (by omega)
        omega
      · have e1 : fwd1 t f i = i := by simp [fwd1, hi]
        rw [e1] at hj; omega
  · refine ⟨?_, ?_, ?_⟩
    · intro j hj; rw [hl2] at hj; simp [fwd2, show ¬ j < w.length - (t + 1) by omega]
    · intro j hj
      rw [hl2] at hj ⊢
      have hs := S2 (j + t + 2) (by omega) (by omega)
      have hpi := hp (j + t + 2) (by omega)
      have e1 : fwd2 w.length t f j = f (j + t + 2) - (t + 2) := by simp [fwd2, hj]
      have e2 : fwd2 w.length t f (f (j + t + 2) - (t + 2)) = f (f (j + t + 2)) - (t + 2) := by
        simp only [fwd2, show f (j + t + 2) - (t + 2) < w.length - (t + 1) by omega, if_true]
        congr 2; omega
      rw [e1, e2, hpi.2.1]
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [𝔣                 , 𝔣                 ]
      have hl := hpi.2.2.2
      rw [getc b w _ (by omega), getc b w _ (by omega)] at hl
      have q1 : f (j + t + 2) - 1 = t + 1 + (f (j + t + 2) - (t + 2)) := by omega
      have q2 : j + t + 2 - 1 = t + 1 + j := by omega
      rw [q1, q2] at hl
      exact hl
    · intro i j hij hj
      by_cases hi : i < w.length - (t + 1)
      · have e1 : fwd2 w.length t f i = f (i + t + 2) - (t + 2) := by simp [fwd2, hi]
        rw [e1] at hj ⊢
        have hs := S2 (i + t + 2) (by omega) (by omega)
        have hjt : j < w.length - (t + 1) := by omega
        have hs' := S2 (j + t + 2) (by omega) (by omega)
        have e2 : fwd2 w.length t f j = f (j + t + 2) - (t + 2) := by simp [fwd2, hjt]
        rw [e2]
        have := hnc (i + t + 2) (j + t + 2) (by omega) (by omega)
        omega
      · have e1 : fwd2 w.length t f i = i := by simp [fwd2, hi]
        rw [e1] at hj; omega
lemma bwd_fwd (b : Bool) (w : List Bool) (t : ℕ) (ht : t < w.length) (f : ℕ → ℕ)
    (hf : f ∈ NCF (b :: w)) (h0 : f 0 = t + 1) :
    bwd w.length t (fwd1 t f) (fwd2 w.length t f) = f := by
  obtain ⟨S0, S1, S2⟩ := fib_struct b w t f hf h0
  obtain ⟨ho, -, -⟩ := hf
  simp only [𝒩               ] at ho
  funext i
  simp only [bwd]
  split_ifs with h1 h2 h3 h4
  · subst h1; exact h0.symm
  · have := S1 i (by omega) h2
    simp only [fwd1, show i - 1 < t by omega, if_true]
    rw [𝔥                  (by omega : 1 ≤ i)]; omega
  · subst h3; exact S0.symm
  · have := S2 i (by omega) h4
    simp only [fwd2, show i - (t + 2) < w.length - (t + 1) by omega, if_true]
    rw [show i - (t + 2) + t + 2 = i by omega]; omega
  · exact (ho i (by omega)).symm
lemma bwd_mem (b : Bool) (w : List Bool) (t : ℕ) (ht : t < w.length) (hwt : w[t]? = some (!b))
    (f1 f2 : ℕ → ℕ) (h1 : f1 ∈ NCF (w.take t)) (h2 : f2 ∈ NCF (w.drop (t + 1))) :
    bwd w.length t f1 f2 ∈ NCF (b :: w) ∧ fwd1 t (bwd w.length t f1 f2) = f1 ∧
      fwd2 w.length t (bwd w.length t f1 f2) = f2 := by
  have hl1 : (w.take t).length = t := by simp; omega
  have hl2 : (w.drop (t + 1)).length = w.length - (t + 1) := by simp
  obtain ⟨o1, p1, n1⟩ := h1
  obtain ⟨o2, p2, n2⟩ := h2
  rw [hl1] at o1 p1
  rw [hl2] at o2 p2
  set n := w.length with hn
  set F := bwd n t f1 f2 with hF
  have F0 : F 0 = t + 1 := by simp [hF, bwd]
  have Flow : ∀ i, 1 ≤ i → i ≤ t → F i = f1 (i - 1) + 1 := by
    intro i hi hit; simp only [hF, bwd]; rw [if_neg (by omega), if_pos hit]
  have Fmid : F (t + 1) = 0 := by simp [hF, bwd]
  have Fhigh : ∀ i, t + 2 ≤ i → i < n + 1 → F i = f2 (i - (t + 2)) + (t + 2) := by
    intro i hi hin; simp only [hF, bwd]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hin]
  have Fout : ∀ i, n + 1 ≤ i → F i = i := by
    intro i hi; simp only [hF, bwd]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi; simp only [𝒩               ] at hi; exact Fout i (by omega)
  · intro i hi
    simp only [𝒩               ] at hi ⊢
    rcases 𝔦                  i with rfl | hipos
    · rw [F0, Fmid]
      refine ⟨by omega, rfl, by omega, ?_⟩
      rw [getc b w _ (by omega)]
      simp only [𝓋                 , hwt, 𝔀                      , ne_eq, 𝓛                ]
      cases b <;> simp
    by_cases hit : i ≤ t
    · have hq := p1 (i - 1) (by omega)
      rw [Flow i (by omega) hit, Flow (f1 (i - 1) + 1) (by omega) (by omega)]
      simp only [𝓋                 ]
      rw [hq.2.1]
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [getc b w _ (by omega), getc b w _ (by omega), 𝓋                 ]
      have hl := hq.2.2.2
      rw [𝔢                 , 𝔢                 , if_pos hq.1, if_pos (by omega)] at hl
      exact hl
    by_cases hit1 : i = t + 1
    · subst hit1
      rw [Fmid, F0]
      refine ⟨by omega, rfl, by omega, ?_⟩
      rw [getc b w (t + 1) (by omega)]
      simp only [𝓋                 , hwt, 𝔀                      , ne_eq, 𝓛                ]
      cases b <;> simp
    · have hq := p2 (i - (t + 2)) (by omega)
      rw [Fhigh i (by omega) hi, Fhigh (f2 (i - (t + 2)) + (t + 2)) (by omega) (by omega)]
      simp only [𝓋                 ]
      rw [hq.2.1, show i - (t + 2) + (t + 2) = i by omega]
      refine ⟨by omega, rfl, by omega, ?_⟩
      rw [getc b w _ (by omega), getc b w _ (by omega)]
      have hl := hq.2.2.2
      rw [𝔣                 , 𝔣                 ] at hl
      rw [show f2 (i - (t + 2)) + (t + 2) - 1 = t + 1 + f2 (i - (t + 2)) by omega,
        show i - 1 = t + 1 + (i - (t + 2)) by omega]
      exact hl
  · intro i j hij hj
    rcases 𝔦                  i with rfl | hipos
    · rw [F0] at hj ⊢
      rw [Flow j (by omega) (by omega)]
      have := (p1 (j - 1) (by omega)).1
      omega
    by_cases hit : i ≤ t
    · rw [Flow i (by omega) hit] at hj ⊢
      have hq := (p1 (i - 1) (by omega)).1
      rw [Flow j (by omega) (by omega)]
      have := n1 (i - 1) (j - 1) (by omega) (by omega)
      omega
    by_cases hit1 : i = t + 1
    · subst hit1; rw [Fmid] at hj; omega
    by_cases hin : i < n + 1
    · rw [Fhigh i (by omega) hin] at hj ⊢
      have hq := (p2 (i - (t + 2)) (by omega)).1
      rw [Fhigh j (by omega) (by omega)]
      have := n2 (i - (t + 2)) (j - (t + 2)) (by omega) (by omega)
      omega
    · rw [Fout i (by omega)] at hj; omega
  · funext i
    simp only [fwd1]
    split_ifs with hi
    · rw [Flow (i + 1) (by omega) (by omega)]; simp
    · exact (o1 i (by omega)).symm
  · funext j
    simp only [fwd2]
    split_ifs with hj
    · rw [Fhigh (j + t + 2) (by omega) (by omega)]
      rw [show j + t + 2 - (t + 2) = j by omega]; simp
    · exact (o2 j (by omega)).symm
theorem ncf_cons (b : Bool) (w : List Bool) :
    (NCF (b :: w)).ncard = ∑ t ∈ (𝒪            w.length).filter (fun t => w[t]? = some (!b)),
      (NCF (w.take t)).ncard * (NCF (w.drop (t + 1))).ncard := by
  have hfin := ncf_finite (b :: w)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  rw [ő                                 (f := fun f => f 0 - 1) (t := 𝒪            w.length)]
  swap
  · intro f hf
    simp only [𝕏               , 𝕼          ]
    simp only [𝖘                      ] at hf
    obtain ⟨-, hp, -⟩ := hf
    have := hp 0 (by simp)
    simp only [𝒩               ] at this
    omega
  rw [𝔃                ]
  apply 𝒦                rfl
  intro t ht
  rw [𝒬               ] at ht
  split_ifs with hwt
  · rw [← Set.ncard_prod, ← Set.ncard_coe_finset]
    have hmem : ∀ f, f ∈ (↑({a ∈ hfin.toFinset | a 0 - 1 = t} : Finset (ℕ → ℕ)) : Set (ℕ → ℕ)) ↔
        f ∈ NCF (b :: w) ∧ f 0 = t + 1 := by
      intro f
      simp only [𝔨                , 𝕚                      , 𝓶               ]
      constructor
      · rintro ⟨hf, h⟩
        refine ⟨hf, ?_⟩
        have := (hf.2.1 0 (by simp)).2.2.1
        omega
      · rintro ⟨hf, h⟩; exact ⟨hf, by omega⟩
    apply Set.ncard_congr (fun f _ => (fwd1 t f, fwd2 w.length t f))
    · intro f hf
      rw [hmem] at hf
      exact fwd_mem b w t ht f hf.1 hf.2
    · intro f g hf hg heq
      rw [hmem] at hf hg
      simp only [Prod.mk.injEq] at heq
      rw [← bwd_fwd b w t ht f hf.1 hf.2, ← bwd_fwd b w t ht g hg.1 hg.2, heq.1, heq.2]
    · rintro ⟨f1, f2⟩ ⟨h1, h2⟩
      obtain ⟨hm, e1, e2⟩ := bwd_mem b w t ht hwt f1 f2 h1 h2
      refine ⟨bwd w.length t f1 f2, ?_, ?_⟩
      · rw [hmem]; exact ⟨hm, by simp [bwd]⟩
      · rw [e1, e2]
  · rw [𝓧                  , 𝓙                         ]
    intro f hf hft
    simp only [𝕚                      ] at hf
    have hp0 := hf.2.1 0 (by simp)
    simp only [𝒩               ] at hp0
    have e : f 0 = t + 1 := by omega
    have hl := hp0.2.2.2
    rw [e, getc b w _ (by omega)] at hl
    simp only [𝓋                 , 𝔀                      ] at hl
    rw [𝓥                        ht] at hl hwt
    apply hwt
    cases hb : b <;> cases hw : w[t] <;> simp_all
theorem phi_map_eq (k : ℕ) (hk : 1 ≤ k) : ∀ n (w : List Bool), w.length ≤ n →
    phi (w.map fun b => (k, b)) = ((NCF w).ncard : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro w hw
    rw [𝓿.mp                       (𝕛.mp           hw)]
    simp [phi_nil, ncf_nil]
  | succ n ih =>
    intro w hw
    cases w with
    | nil => simp [phi_nil, ncf_nil]
    | cons b w =>
      simp only [𝒩               ] at hw
      rw [𝓉            , phi_cons_circ (k, b) (by simp; omega), spl_eq, ncf_cons, Nat.cast_sum,
        𝔃                , List.length_map]
      apply 𝒦                rfl
      intro t ht
      rw [𝒬               ] at ht
      rw [List.getElem?_map]
      by_cases hwt : w[t]? = some (!b)
      · rw [hwt, if_pos rfl, if_pos (by simp [bar]), ← List.map_take, ← List.map_drop,
          ih _ (by simp; omega), ih _ (by simp; omega)]
        push_cast; ring
      · rw [if_neg hwt, if_neg]
        intro h
        apply hwt
        rcases hc : w[t]? with _ | c
        · rw [hc] at h; simp at h
        · rw [hc] at h; simp [bar] at h; rw [h]
theorem P2 (k : ℕ) (hk : 1 ≤ k) (w : List Bool) :
    ((phi (w.map fun b => (k, b)) : ℚ) : ℂ) = circularMoment w := by
  rw [phi_map_eq k hk w.length w le_rfl, circularMoment, ncf_ncard]
  push_cast
  rfl
end OMA.Lim
namespace OMA.Lim
abbrev A := MonoidAlgebra ℂ (FreeMonoid Letter)
noncomputable def phiL : A →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ
    (fun w : FreeMonoid Letter => ((phi (FreeMonoid.toList w) : ℚ) : ℂ))).comp
    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
noncomputable def P (a : ℕ) (q : List Bool →₀ ℂ) : A :=
  Finsupp.sum q (fun w c => c • MonoidAlgebra.of _ _ (FreeMonoid.ofList (w.map fun b => (a, b))))
lemma phiL_single (m : FreeMonoid Letter) (c : ℂ) :
    phiL (MonoidAlgebra.single m c) = c * ((phi (FreeMonoid.toList m) : ℚ) : ℂ) := by
  simp [phiL, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
lemma phiL_ofm (m : FreeMonoid Letter) :
    phiL (MonoidAlgebra.of ℂ (FreeMonoid Letter) m) = ((phi (FreeMonoid.toList m) : ℚ) : ℂ) := by
  rw [MonoidAlgebra.of_apply, phiL_single, one_mul]
lemma phiL_of (l : List Letter) :
    phiL (MonoidAlgebra.of ℂ (FreeMonoid Letter) (FreeMonoid.ofList l)) = ((phi l : ℚ) : ℂ) := by
  rw [phiL_ofm, FreeMonoid.toList_ofList]
lemma phiL_one : phiL 1 = 1 := by
  rw [MonoidAlgebra.one_def, phiL_single, FreeMonoid.toList_one, phi_nil]; simp
lemma phiL_algebraMap (c : ℂ) : phiL (algebraMap ℂ A c) = c := by
  rw [𝕆                             , map_smul, phiL_one, smul_eq_mul, mul_one]
lemma phiL_comm (x y : A) : phiL (x * y) = phiL (y * x) := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    induction y using MonoidAlgebra.induction_on with
    | of m' =>
      rw [← map_mul (MonoidAlgebra.of ℂ (FreeMonoid Letter)),
        ← map_mul (MonoidAlgebra.of ℂ (FreeMonoid Letter)), phiL_ofm, phiL_ofm,
        FreeMonoid.toList_mul, FreeMonoid.toList_mul, E2]
    | add y y' hy hy' => rw [mul_add, add_mul, map_add, map_add, hy, hy']
    | smul c y hy => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hy]
  | add x x' hx hx' => rw [mul_add, add_mul, map_add, map_add, hx, hx']
  | smul c x hx => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hx]
lemma split_alg (U X Pr V : A) (c : ℂ) :
    U * ((X - algebraMap ℂ A c) * Pr) * V = U * X * Pr * V - c • (U * Pr * V) := by
  have h1 : U * (algebraMap ℂ A c * Pr) * V = algebraMap ℂ A c * (U * Pr * V) := by
    rw [𝕻                ]; simp only [mul_assoc]
  rw [𝖀               , sub_mul, mul_sub, sub_mul, h1, ← mul_assoc U X Pr]
lemma phiL_T (Bs : List (List Letter)) (pre suf : List Letter) :
    phiL (MonoidAlgebra.of ℂ (FreeMonoid Letter) (FreeMonoid.ofList pre) *
      (Bs.map fun B => MonoidAlgebra.of ℂ (FreeMonoid Letter) (FreeMonoid.ofList B)
        - algebraMap ℂ A (phiL (MonoidAlgebra.of ℂ (FreeMonoid Letter) (FreeMonoid.ofList B)))).prod *
      MonoidAlgebra.of ℂ (FreeMonoid Letter) (FreeMonoid.ofList suf)) = ((T Bs pre suf : ℚ) : ℂ) := by
  induction Bs generalizing pre with
  | nil =>
    rw [𝓡           , 𝕄            , mul_one, ← map_mul, ← FreeMonoid.ofList_append, phiL_of, T_nil]
  | cons B Bs ih =>
    rw [𝓉            , 𝔡             , phiL_of B, T_cons, split_alg, map_sub, map_smul, smul_eq_mul,
      ← map_mul (MonoidAlgebra.of ℂ (FreeMonoid Letter)), ← FreeMonoid.ofList_append, ih (pre ++ B),
      ih pre]
    push_cast; ring
noncomputable def cen : A →ₗ[ℂ] A := LinearMap.id - (ė                 ℂ A).comp phiL
lemma cen_apply (Y : A) : cen Y = Y - algebraMap ℂ A (phiL Y) := by
  simp [cen]
noncomputable def Fm (r : ℕ) : MultilinearMap ℂ (fun _ : Fin r => A) ℂ :=
  phiL.compMultilinearMap ((MultilinearMap.mkPiAlgebraFin ℂ r A).compLinearMap (fun _ => cen))
lemma Fm_apply (r : ℕ) (Y : Fin r → A) :
    Fm r Y = phiL ((𝓍         fun i => Y i - algebraMap ℂ A (phiL (Y i))).prod) := by
  simp [Fm, cen_apply]
lemma Fm_words (r : ℕ) (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i j : Fin r, i.val + 1 = j.val → a i ≠ a j)
    (f : Fin r → List Bool) :
    Fm r (fun i => MonoidAlgebra.of ℂ (FreeMonoid Letter)
      (FreeMonoid.ofList ((f i).map fun b => (a i, b)))) = 0 := by
  rw [Fm_apply]
  have hlist : (𝓍         fun i => MonoidAlgebra.of ℂ (FreeMonoid Letter)
        (FreeMonoid.ofList ((f i).map fun b => (a i, b)))
      - algebraMap ℂ A (phiL (MonoidAlgebra.of ℂ (FreeMonoid Letter)
        (FreeMonoid.ofList ((f i).map fun b => (a i, b))))))
      = (𝓍         fun i => (f i).map fun b => (a i, b)).map
        (fun B => MonoidAlgebra.of ℂ (FreeMonoid Letter) (FreeMonoid.ofList B)
          - algebraMap ℂ A (phiL (MonoidAlgebra.of ℂ (FreeMonoid Letter) (FreeMonoid.ofList B)))) := by
    rw [𝔑            ]; rfl
  rw [hlist]
  have h1 := phiL_T (𝓍         fun i => (f i).map fun b => (a i, b)) [] []
  rw [FreeMonoid.ofList_nil, map_one, one_mul, mul_one] at h1
  rw [h1]
  have hG : Good (𝓍         fun i => ((f i).map fun b => (a i, b), a i)) := by
    refine ⟨?_, ?_⟩
    · intro P hP x hx
      rw [List.mem_ofFn] at hP
      obtain ⟨i, rfl⟩ := hP
      simp only [𝖓           ] at hx
      obtain ⟨b, _, rfl⟩ := hx
      rfl
    · rw [𝔑            , List.isChain_ofFn]
      intro i hi
      exact ha ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
  have hne : (𝓍         fun i => ((f i).map fun b => (a i, b), a i)) ≠ [] := by
    intro h
    rw [List.ofFn_eq_nil_iff] at h; omega
  have hE := E_alt _ _ hG hne (Nat.lt_succ_self _)
  have hmap : (𝓍         fun i => ((f i).map fun b => (a i, b), a i)).map Prod.fst
      = 𝓍         fun i => (f i).map fun b => (a i, b) := by
    rw [𝔑            ]; rfl
  rw [hmap] at hE
  rw [show T (𝓍         fun i => (f i).map fun b => (a i, b)) [] []
      = E (𝓍         fun i => (f i).map fun b => (a i, b)) from rfl, hE]
  simp
theorem P3 (r : ℕ) (hr : 1 ≤ r) (a : Fin r → ℕ)
    (ha : ∀ i j : Fin r, i.val + 1 = j.val → a i ≠ a j) (q : Fin r → (List Bool →₀ ℂ)) :
    phiL ((𝓍         fun i => P (a i) (q i) - algebraMap ℂ A (phiL (P (a i) (q i)))).prod) = 0 := by
  rw [← Fm_apply r (fun i => P (a i) (q i))]
  have hP : (fun i => P (a i) (q i)) = fun i => ∑ w ∈ (q i).support,
      q i w • MonoidAlgebra.of ℂ (FreeMonoid Letter) (FreeMonoid.ofList (w.map fun b => (a i, b))) :=
    rfl
  rw [hP, MultilinearMap.map_sum_finset]
  apply 𝓊                 
  intro f _
  rw [MultilinearMap.map_smul_univ, Fm_words r hr a ha f, smul_zero]
end OMA.Lim
open Filter MeasureTheory
open scoped BigOperators Topology
namespace OMA.P_arxiv_2110_07115
open OMA.S_arxiv_2110_07115
noncomputable section
local instance instMeasMat (N : ℕ) : MeasurableSpace (Mat N) := borel (Mat N)
variable {N : ℕ}
lemma wordMatrix_append (A : Mat N) (w : List Bool) (a : Bool) :
    wordMatrix A (w ++ [a]) = wordMatrix A w * (if a then A.conjTranspose else A) := by
  simp [wordMatrix, List.foldl_append]
lemma wordMatrix_smul (ζ : ℂ) (A : Mat N) (w : List Bool) :
    wordMatrix (ζ • A) w =
      (ζ ^ (w.count false) * (star ζ) ^ (w.count true)) • wordMatrix A w := by
  induction w using 𝕍                 with
  | nil => simp [wordMatrix]
  | append_singleton w a ih =>
    rw [wordMatrix_append, wordMatrix_append, ih]
    cases a
    · simp only [𝔤                 , if_false, 𝔪                , 𝕢                        ,
        𝕷                   , 𝒰              , 𝒴              , smul_smul]
      congr 1
      simp
      ring
    · simp only [if_true, 𝔪                , 𝕢                        , 𝕷                   ,
        𝓃                        , 𝒰              , 𝒴              , smul_smul]
      congr 1
      simp
      ring
def unitOf (U : Mat N) (hU : IsUnitary U) : (Mat N)ˣ :=
  ⟨U, U.conjTranspose, hU.2, hU.1⟩
lemma wordMatrix_unitary (U : Mat N) (hU : IsUnitary U) (w : List Bool) :
    wordMatrix U w = ((unitOf U hU ^ ((w.count false : ℤ) - w.count true) : (Mat N)ˣ) : Mat N) := by
  induction w using 𝕍                 with
  | nil => simp [wordMatrix]
  | append_singleton w a ih =>
    rw [wordMatrix_append, ih]
    cases a
    · have h1 : ((𝕟          false (w ++ [false]) : ℕ) : ℤ) - (𝕟          true (w ++ [false]) : ℕ)
          = ((w.count false : ℤ) - w.count true) + 1 := by
        simp [𝔪                ]
        ring
      rw [h1, zpow_add_one, Units.val_mul]
      simp [unitOf]
    · have h1 : ((𝕟          false (w ++ [true]) : ℕ) : ℤ) - (𝕟          true (w ++ [true]) : ℕ)
          = ((w.count false : ℤ) - w.count true) - 1 := by
        simp [𝔪                ]
        ring
      rw [h1, zpow_sub_one, Units.val_mul]
      simp [unitOf]
lemma continuous_wordMatrix (w : List Bool) : Continuous (fun A : Mat N => wordMatrix A w) := by
  induction w using 𝕍                 with
  | nil => simpa [wordMatrix] using continuous_const
  | append_singleton w a ih =>
    have : (fun A : Mat N => wordMatrix A (w ++ [a])) =
        fun A => wordMatrix A w * (if a then A.conjTranspose else A) := by
      funext A
      exact wordMatrix_append A w a
    rw [this]
    cases a
    · simpa using ih.matrix_mul continuous_id
    · simpa using ih.matrix_mul continuous_id.matrix_conjTranspose
lemma normalizedTrace_smul (c : ℂ) (A : Mat N) :
    normalizedTrace N (c • A) = c * normalizedTrace N A := by
  simp [normalizedTrace, Ĝ                , mul_div_assoc]
lemma normalizedTrace_one (hN : 0 < N) : normalizedTrace N (1 : Mat N) = 1 := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [normalizedTrace, ĝ               , 𝓎                , 𝒿               ]
  field_simp
theorem k0_moment (hN : 0 < N) (μ : Measure (Mat N)) (hμ : IsHaarLaw N μ) (w : List Bool) :
    ∫ U, normalizedTrace N (wordMatrix (variableMatrix U 0) w) ∂μ =
      if w.count true = w.count false then 1 else 0 := by
  have _ : BorelSpace (Mat N) := ⟨rfl⟩
  have : IsProbabilityMeasure μ := hμ.1
  simp only [variableMatrix, if_true]
  split_ifs with h
  · have hS : MeasurableSet {U : Mat N | IsUnitary U} := by
      have hc : IsClosed {U : Mat N | IsUnitary U} := by
        apply IsClosed.inter
        · exact isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
            continuous_const
        · exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
            continuous_const
      exact hc.measurableSet
    have hae : ∀ᵐ U ∂μ, IsUnitary U := by
      rw [ae_iff]
      change μ {U : Mat N | IsUnitary U}ᶜ = 0
      rw [prob_compl_eq_zero_iff hS]
      exact hμ.2.1
    have hf : ∀ᵐ U ∂μ, normalizedTrace N (wordMatrix U w) = 1 := by
      filter_upwards [hae] with U hU
      rw [wordMatrix_unitary U hU w, h, sub_self, zpow_zero, Units.val_one]
      exact normalizedTrace_one hN
    rw [integral_congr_ae hf]
    simp
  · set d : ℤ := (w.count false : ℤ) - w.count true with hd_def
    have hd : (d : ℂ) ≠ 0 := by
      have : d ≠ 0 := by
        rw [hd_def]
        intro h0
        apply h
        omega
      exact_mod_cast this
    set x : ℂ := (Real.pi : ℂ) * Complex.I / d with hx
    set ζ : ℂ := 𝕊           x with hζ
    have hstar : star ζ = 𝕊           (-x) := by
      change (starRingEnd ℂ) ζ = _
      rw [hζ, ← 𝕿               ]
      congr 1
      rw [hx, map_div₀, map_mul, 𝔔                  , 𝖆             , map_intCast]
      ring
    have hW : IsUnitary (ζ • (1 : Mat N)) := by
      have hz : star ζ * ζ = 1 := by
        rw [hstar, hζ, ← 𝔯              , neg_add_cancel, 𝕾               ]
      constructor
      · rw [𝓃                        , 𝓢                       , 𝒰              , 𝒴              ,
          𝓔             , smul_smul, hz, one_smul]
      · rw [𝓃                        , 𝓢                       , 𝒰              , 𝒴              ,
          𝓔             , smul_smul, mul_comm, hz, one_smul]
    have hc : ζ ^ (w.count false) * (star ζ) ^ (w.count true) = -1 := by
      rw [hstar, hζ, ← 𝔓                  , ← 𝔓                  , ← 𝔯              ]
      have : (w.count false : ℂ) * x + (w.count true : ℂ) * -x = (Real.pi : ℂ) * Complex.I := by
        rw [hx]
        have hd' : (d : ℂ) = (w.count false : ℂ) - w.count true := by
          rw [hd_def]; push_cast; ring
        field_simp
        rw [hd']
        ring
      rw [this, 𝕨                   ]
    have hcont : Continuous (fun U : Mat N => normalizedTrace N (wordMatrix U w)) := by
      have := (continuous_wordMatrix (N := N) w).matrix_trace
      simpa [normalizedTrace] using this.div_const _
    have hmeas : Measurable (fun U : Mat N => (ζ • (1 : Mat N)) * U) :=
      (continuous_const.matrix_mul continuous_id).measurable
    have key : ∫ U, normalizedTrace N (wordMatrix U w) ∂μ =
        ∫ U, normalizedTrace N (wordMatrix ((ζ • (1 : Mat N)) * U) w) ∂μ := by
      conv_lhs => rw [← hμ.2.2 _ hW]
      rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
    have key2 : ∀ U : Mat N, normalizedTrace N (wordMatrix ((ζ • (1 : Mat N)) * U) w) =
        -normalizedTrace N (wordMatrix U w) := by
      intro U
      rw [𝒰              , 𝓔             , wordMatrix_smul, hc, normalizedTrace_smul]
      ring
    simp_rw [key2, integral_neg] at key
    linear_combination key / 2
theorem k0_tendsto (μ : (N : ℕ) → Measure (Mat N)) (hμ : ∀ N, 0 < N → IsHaarLaw N (μ N))
    (w : List Bool) :
    𝖌              (fun N => ∫ U, normalizedTrace N (wordMatrix (variableMatrix U 0) w) ∂(μ N))
      𝖑            (𝓝 (if w.count true = w.count false then 1 else 0)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [ŕ                          1] with N hN
  exact (k0_moment hN (μ N) (hμ N hN) w).symm
open scoped Matrix
def letterM {N : ℕ} (U : Mat N) (x : ℕ × Bool) : Mat N :=
  if x.2 then (variableMatrix U x.1)ᴴ else variableMatrix U x.1
def wordM {N : ℕ} (U : Mat N) (w : List (ℕ × Bool)) : Mat N := (w.map (letterM U)).prod
def mom (μ : (N : ℕ) → Measure (Mat N)) (w : List (ℕ × Bool)) (N : ℕ) : ℂ :=
  ∫ U, normalizedTrace N (wordM U w) ∂(μ N)
def R1 (μ : (N : ℕ) → Measure (Mat N)) : Prop :=
  ∀ k, 1 ≤ k → ∀ b rest, Tendsto (fun N => mom μ ((k, b) :: rest) N -
    ∑ t ∈ (𝒪            rest.length).filter (fun t => rest[t]? = some (k, !b)),
      mom μ (rest.take t) N * mom μ (rest.drop (t + 1)) N) atTop (𝓝 0)
lemma foldl_mul_eq {M α : Type*} [Monoid M] (f : α → M) (l : List α) (C : M) :
    l.foldl (fun B a => B * f a) C = C * (l.map f).prod := by
  induction l generalizing C with
  | nil => simp
  | cons a l ih => rw [𝖎              , ih, 𝓉            , 𝔡             , mul_assoc]
lemma foldl_prod {M : Type*} [Monoid M] (l : List M) (C : M) : l.foldl (· * ·) C = C * l.prod := by
  induction l generalizing C with
  | nil => simp
  | cons a l ih => rw [𝖎              , ih, 𝔡             , mul_assoc]
lemma wordMatrix_eq (U : Mat N) (k : ℕ) (w : List Bool) :
    wordMatrix (variableMatrix U k) w = wordM U (w.map fun b => (k, b)) := by
  have h := foldl_mul_eq
    (fun adj : Bool => if adj then (variableMatrix U k)ᴴ else variableMatrix U k) w 1
  rw [one_mul] at h
  refine h.trans ?_
  rw [wordM, 𝕩           ]
  rfl
lemma wordM_append (U : Mat N) (u v : List (ℕ × Bool)) :
    wordM U (u ++ v) = wordM U u * wordM U v := by
  simp [wordM, 𝓑              , ŝ               ]
lemma wordM_cons (U : Mat N) (x : ℕ × Bool) (w : List (ℕ × Bool)) :
    wordM U (x :: w) = letterM U x * wordM U w := by
  simp [wordM]
lemma mom_cyc (μ : (N : ℕ) → Measure (Mat N)) (u v : List (ℕ × Bool)) (N : ℕ) :
    mom μ (u ++ v) N = mom μ (v ++ u) N := by
  unfold mom
  refine integral_congr_ae (𝓦                           fun U => ?_)
  simp only [wordM_append]
  unfold normalizedTrace
  rw [𝕧                    ]
lemma map_k0 (w : List (ℕ × Bool)) (hw : ∀ x ∈ w, x.1 = 0) :
    w = (w.map Prod.snd).map fun b => ((0 : ℕ), b) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [𝓉            ]
    congr 1
    · exact Prod.ext (hw x 𝓾                 ) rfl
    · exact ih (fun y hy => hw y (𝓲                    _ hy))
lemma mom_k0 (μ : (N : ℕ) → Measure (Mat N)) (hμ : ∀ N, 0 < N → IsHaarLaw N (μ N)) (N : ℕ)
    (hN : 0 < N) (w : List (ℕ × Bool)) (hw : ∀ x ∈ w, x.1 = 0) :
    mom μ w N = if (w.map Prod.snd).count true = (w.map Prod.snd).count false then 1 else 0 := by
  have e := map_k0 w hw
  have hm : mom μ w N = ∫ U, normalizedTrace N (wordMatrix (variableMatrix U 0) (w.map Prod.snd))
      ∂(μ N) := by
    unfold mom
    refine integral_congr_ae (𝓦                           fun U => ?_)
    simp only [wordMatrix_eq]
    rw [← e]
  rw [hm, k0_moment hN (μ N) (hμ N hN)]
lemma k0_case (μ : (N : ℕ) → Measure (Mat N)) (hμ : ∀ N, 0 < N → IsHaarLaw N (μ N))
    (w : List (ℕ × Bool)) (hw : ∀ x ∈ w, x.1 = 0) :
    Tendsto (fun N => mom μ w N) atTop (𝓝 ((OMA.Lim.phi w : ℚ) : ℂ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [𝕞                          0] with N hN
  rw [mom_k0 μ hμ N hN w hw, OMA.Lim.E0 w hw]
  split_ifs <;> simp
theorem mom_tendsto (μ : (N : ℕ) → Measure (Mat N)) (hμ : ∀ N, 0 < N → IsHaarLaw N (μ N))
    (hR : R1 μ) : ∀ n (w : List (ℕ × Bool)), w.length ≤ n →
      Tendsto (fun N => mom μ w N) atTop (𝓝 ((OMA.Lim.phi w : ℚ) : ℂ)) := by
  intro n
  induction n with
  | zero =>
    intro w hw
    rw [𝓿.mp                       (𝕛.mp           hw)]
    exact k0_case μ hμ [] (by simp)
  | succ n ih =>
    intro w hw
    by_cases hc : ∃ x ∈ w, x.1 ≠ 0
    · obtain ⟨x, hx, hx0⟩ := hc
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
      have hmom : (fun N => mom μ (u ++ x :: v) N) = fun N => mom μ (x :: (v ++ u)) N := by
        funext N; rw [mom_cyc]; rfl
      have hphi : OMA.Lim.phi (u ++ x :: v) = OMA.Lim.phi (x :: (v ++ u)) := by
        rw [OMA.Lim.E2]; rfl
      rw [hmom, hphi]
      obtain ⟨k, b⟩ := x
      have hk : 1 ≤ k := by
        have : k ≠ 0 := hx0
        omega
      have hlen : (v ++ u).length ≤ n := by
        simp only [𝓜                 , 𝒩               ] at hw ⊢; omega
      have hS : Tendsto (fun N => ∑ t ∈ (𝒪            (v ++ u).length).filter
            (fun t => (v ++ u)[t]? = some (k, !b)),
            mom μ ((v ++ u).take t) N * mom μ ((v ++ u).drop (t + 1)) N) atTop
          (𝓝 (∑ t ∈ (𝒪            (v ++ u).length).filter (fun t => (v ++ u)[t]? = some (k, !b)),
            ((OMA.Lim.phi ((v ++ u).take t) : ℚ) : ℂ) *
              ((OMA.Lim.phi ((v ++ u).drop (t + 1)) : ℚ) : ℂ))) := by
        apply tendsto_finset_sum
        intro t _
        exact (ih _ (by simp only [𝔮               ]; omega)).mul
          (ih _ (by simp only [𝓴               ]; omega))
      have hE1 := OMA.Lim.E1 (k, b) hk (v ++ u)
      dsimp only at hE1
      have hval : ((OMA.Lim.phi ((k, b) :: (v ++ u)) : ℚ) : ℂ) =
          0 + ∑ t ∈ (𝒪            (v ++ u).length).filter (fun t => (v ++ u)[t]? = some (k, !b)),
            ((OMA.Lim.phi ((v ++ u).take t) : ℚ) : ℂ) *
              ((OMA.Lim.phi ((v ++ u).drop (t + 1)) : ℚ) : ℂ) := by
        rw [hE1]; push_cast; ring
      rw [hval]
      exact ((hR k hk b (v ++ u)).add hS).congr (fun N => by ring)
    · push_neg at hc
      exact k0_case μ hμ w hc
theorem claim1 (m : ℕ) (μ : (N : ℕ) → Measure (Mat N)) (hμ : ∀ N, 0 < N → IsHaarLaw N (μ N))
    (hR : R1 μ) (k : Fin (m + 1)) (w : List Bool) :
    Tendsto (fun N => ∫ U, normalizedTrace N (wordMatrix (variableMatrix U k.val) w) ∂(μ N))
      atTop (𝓝 (if k.val = 0 then (if w.count true = w.count false then 1 else 0)
        else circularMoment w)) := by
  have h := mom_tendsto μ hμ hR _ (w.map fun b => (k.val, b)) le_rfl
  have hfun : (fun N => ∫ U, normalizedTrace N (wordMatrix (variableMatrix U k.val) w) ∂(μ N))
      = fun N => mom μ (w.map fun b => (k.val, b)) N := by
    funext N; simp only [mom, wordMatrix_eq]
  rw [hfun]
  convert h using 2
  by_cases hk : k.val = 0
  · rw [if_pos hk, hk, OMA.Lim.E0']
    split_ifs <;> simp
  · rw [if_neg hk, OMA.Lim.P2 k.val (by omega) w]
    rfl
lemma continuous_mix : Continuous (fun A : Mat N => mix A) :=
  continuous_matrix fun i j => continuous_id.matrix_elem _ _
lemma continuous_letterM (x : ℕ × Bool) : Continuous (fun U : Mat N => letterM U x) := by
  have hV : Continuous (fun U : Mat N => variableMatrix U x.1) := by
    by_cases hk : x.1 = 0
    · simp only [variableMatrix, hk, if_true]; exact continuous_id
    · simp only [variableMatrix, hk, if_false]; exact continuous_mix.comp (continuous_id.pow _)
  by_cases hb : x.2 = true
  · simp only [letterM, hb, if_true]; exact hV.matrix_conjTranspose
  · simp only [letterM, hb, if_false, 𝔤                 ]; exact hV
lemma continuous_wordM (w : List (ℕ × Bool)) : Continuous (fun U : Mat N => wordM U w) := by
  induction w with
  | nil => simp only [wordM, 𝓡           , 𝕄            ]; exact continuous_const
  | cons x w ih =>
    simp only [wordM_cons]
    exact (continuous_letterM x).matrix_mul ih
lemma unitary_mem (U : Mat N) (hU : IsUnitary U) : U ∈ ę                   (Fin N × Fin N) ℂ := by
  rw [ĩ                          , Ġ                           ]; exact hU.2
lemma letter_entry_bound (U : Mat N) (hU : IsUnitary U) (x : ℕ × Bool) (i j : Fin N × Fin N) :
    ‖letterM U x i j‖ ≤ 1 := by
  have hV : ∀ i j, ‖variableMatrix U x.1 i j‖ ≤ 1 := by
    intro i j
    unfold variableMatrix
    split_ifs
    · exact entry_norm_bound_of_unitary (unitary_mem U hU) i j
    · unfold mix
      exact entry_norm_bound_of_unitary (pow_mem (unitary_mem U hU) x.1) _ _
  unfold letterM
  split_ifs
  · rw [𝓂                         , norm_star]; exact hV j i
  · exact hV i j
lemma mul_entry_bound (A B : Mat N) (a b : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b)
    (i j : Fin N × Fin N) : ‖(A * B) i j‖ ≤ (𝒜            (Fin N × Fin N) : ℝ) * (a * b) := by
  rw [𝒲               ]
  calc ‖∑ l, A i l * B l j‖ ≤ ∑ l, ‖A i l * B l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin N × Fin N, a * b := 𝔂                 fun l _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i l) (hB l j) (norm_nonneg _) (le_trans (norm_nonneg _) (hA i l))
    _ = _ := by rw [𝖃               , 𝓁               , nsmul_eq_mul]
lemma wordM_entry_bound (U : Mat N) (hU : IsUnitary U) (w : List (ℕ × Bool))
    (i j : Fin N × Fin N) :
    ‖wordM U w i j‖ ≤ (𝒜            (Fin N × Fin N) : ℝ) ^ w.length := by
  induction w generalizing i j with
  | nil =>
    simp only [wordM, 𝓡           , 𝕄            , List.length_nil, pow_zero]
    rw [𝓓               ]; split_ifs <;> simp
  | cons x w ih =>
    rw [wordM_cons, 𝒩               ]
    calc _ ≤ (𝒜            (Fin N × Fin N) : ℝ) *
          (1 * (𝒜            (Fin N × Fin N) : ℝ) ^ w.length) :=
          mul_entry_bound _ _ 1 _ (letter_entry_bound U hU x) ih i j
      _ = _ := by ring
lemma trace_bound (M : Mat N) (B : ℝ) (hM : ∀ i j, ‖M i j‖ ≤ B) :
    ‖𝓈            M‖ ≤ (𝒜            (Fin N × Fin N) : ℝ) * B := by
  unfold 𝓈           
  calc ‖∑ i, 𝔎           M i‖ ≤ ∑ i, ‖𝔎           M i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N × Fin N, B := 𝔂                 fun i _ => hM i i
    _ = _ := by rw [𝖃               , 𝓁               , nsmul_eq_mul]
lemma nT_le (hN : 0 < N) (M : Mat N) : ‖normalizedTrace N M‖ ≤ ‖𝓈            M‖ := by
  unfold normalizedTrace
  rw [norm_div]
  apply div_le_self (norm_nonneg _)
  rw [norm_pow, Ē                   ]
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith
lemma ae_unitary (ν : Measure (Mat N)) (hν : IsHaarLaw N ν) : ∀ᵐ U ∂ν, IsUnitary U := by
  have _ : BorelSpace (Mat N) := ⟨rfl⟩
  have : IsProbabilityMeasure ν := hν.1
  have hS : MeasurableSet {U : Mat N | IsUnitary U} := by
    have hc : IsClosed {U : Mat N | IsUnitary U} := by
      apply IsClosed.inter
      · exact isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
          continuous_const
      · exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
          continuous_const
    exact hc.measurableSet
  rw [ae_iff]
  change ν {U : Mat N | IsUnitary U}ᶜ = 0
  rw [prob_compl_eq_zero_iff hS]
  exact hν.2.1
lemma integrable_word (hN : 0 < N) (ν : Measure (Mat N)) (hν : IsHaarLaw N ν)
    (w : List (ℕ × Bool)) : Integrable (fun U => normalizedTrace N (wordM U w)) ν := by
  have _ : BorelSpace (Mat N) := ⟨rfl⟩
  have : IsProbabilityMeasure ν := hν.1
  have hcont : Continuous (fun U : Mat N => normalizedTrace N (wordM U w)) := by
    have := (continuous_wordM (N := N) w).matrix_trace
    simpa [normalizedTrace] using this.div_const _
  refine Integrable.of_bound hcont.aestronglyMeasurable
    ((𝒜            (Fin N × Fin N) : ℝ) * (𝒜            (Fin N × Fin N) : ℝ) ^ w.length) ?_
  filter_upwards [ae_unitary ν hν] with U hU
  exact (nT_le hN _).trans (trace_bound _ _ (wordM_entry_bound U hU w))
noncomputable def evA (U : Mat N) : OMA.Lim.A →ₐ[ℂ] Mat N :=
  MonoidAlgebra.lift ℂ (Mat N) (FreeMonoid (ℕ × Bool)) (FreeMonoid.lift (letterM U))
lemma evA_of (U : Mat N) (m : FreeMonoid (ℕ × Bool)) :
    evA U (MonoidAlgebra.of ℂ (FreeMonoid (ℕ × Bool)) m) = wordM U (FreeMonoid.toList m) := by
  rw [evA, MonoidAlgebra.lift_of, FreeMonoid.lift_apply]; rfl
noncomputable def Psi (μ : (N : ℕ) → Measure (Mat N)) (N : ℕ) : OMA.Lim.A →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ
    (fun m : FreeMonoid (ℕ × Bool) => mom μ (FreeMonoid.toList m) N)).comp
    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
lemma Psi_of (μ : (N : ℕ) → Measure (Mat N)) (N : ℕ) (m : FreeMonoid (ℕ × Bool)) :
    Psi μ N (MonoidAlgebra.of ℂ (FreeMonoid (ℕ × Bool)) m) = mom μ (FreeMonoid.toList m) N := by
  simp [Psi, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
lemma Psi_eq (μ : (N : ℕ) → Measure (Mat N)) (N : ℕ) (hN : 0 < N) (hμN : IsHaarLaw N (μ N))
    (x : OMA.Lim.A) :
    Integrable (fun U => normalizedTrace N (evA U x)) (μ N) ∧
      Psi μ N x = ∫ U, normalizedTrace N (evA U x) ∂(μ N) := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    simp only [evA_of, Psi_of]
    exact ⟨integrable_word hN _ hμN _, rfl⟩
  | add x y hx hy =>
    have e : ∀ U : Mat N, normalizedTrace N (evA U (x + y)) =
        normalizedTrace N (evA U x) + normalizedTrace N (evA U y) := by
      intro U; rw [map_add]; unfold normalizedTrace; rw [Ğ               , add_div]
    simp only [e]
    exact ⟨hx.1.add hy.1, by rw [map_add, integral_add hx.1 hy.1, hx.2, hy.2]⟩
  | smul c x hx =>
    have e : ∀ U : Mat N, normalizedTrace N (evA U (c • x)) = c * normalizedTrace N (evA U x) := by
      intro U; rw [map_smul]; exact normalizedTrace_smul c _
    simp only [e]
    exact ⟨hx.1.const_mul c, by rw [map_smul, smul_eq_mul, integral_const_mul, hx.2]⟩
lemma Psi_tendsto (μ : (N : ℕ) → Measure (Mat N)) (hμ : ∀ N, 0 < N → IsHaarLaw N (μ N))
    (hR : R1 μ) (x : OMA.Lim.A) : Tendsto (fun N => Psi μ N x) atTop (𝓝 (OMA.Lim.phiL x)) := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    simp only [Psi_of, OMA.Lim.phiL_ofm]
    exact mom_tendsto μ hμ hR _ _ le_rfl
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | smul c x hx => simp only [map_smul, smul_eq_mul]; exact hx.const_mul c
def TT (ψ : OMA.Lim.A →ₗ[ℂ] ℂ) (Ys : List OMA.Lim.A) (pre : OMA.Lim.A) : ℂ :=
  ψ (pre * (Ys.map fun Y => Y - algebraMap ℂ OMA.Lim.A (ψ Y)).prod)
lemma TT_cons (ψ : OMA.Lim.A →ₗ[ℂ] ℂ) (Y : OMA.Lim.A) (Ys : List OMA.Lim.A) (pre : OMA.Lim.A) :
    TT ψ (Y :: Ys) pre = TT ψ Ys (pre * Y) - ψ Y * TT ψ Ys pre := by
  unfold TT
  rw [𝓉            , 𝔡             , sub_mul, mul_sub, 𝕻                , ← 𝖀               ,
    map_sub, map_smul, smul_eq_mul, ← mul_assoc pre Y]
lemma TT_tendsto (ψ : ℕ → OMA.Lim.A →ₗ[ℂ] ℂ) (φ : OMA.Lim.A →ₗ[ℂ] ℂ)
    (h : ∀ x, Tendsto (fun N => ψ N x) atTop (𝓝 (φ x))) :
    ∀ (Ys : List OMA.Lim.A) (pre : OMA.Lim.A),
      Tendsto (fun N => TT (ψ N) Ys pre) atTop (𝓝 (TT φ Ys pre)) := by
  intro Ys
  induction Ys with
  | nil => intro pre; simpa [TT] using h pre
  | cons Y Ys ih =>
    intro pre
    simp only [TT_cons]
    exact (ih (pre * Y)).sub ((h Y).mul (ih pre))
lemma evalPoly_eq (U : Mat N) (k : ℕ) (p : StarPolynomial) :
    evalPolynomial (variableMatrix U k) p = evA U (OMA.Lim.P k p) := by
  unfold evalPolynomial OMA.Lim.P
  rw [map_finsuppSum]
  apply Finsupp.sum_congr
  intro w _
  rw [map_smul, evA_of, FreeMonoid.toList_ofList, wordMatrix_eq]
lemma mixed_eq (μ : (N : ℕ) → Measure (Mat N)) (N : ℕ) (hN : 0 < N) (hμN : IsHaarLaw N (μ N))
    {r : ℕ} (a : Fin r → ℕ) (p : Fin r → StarPolynomial) :
    mixedMoment N (μ N) a p = TT (Psi μ N) (𝓍         fun i => OMA.Lim.P (a i) (p i)) 1 := by
  have hc : ∀ i (U : Mat N), centered N (μ N) (a i) (p i) U =
      evA U (OMA.Lim.P (a i) (p i) - algebraMap ℂ OMA.Lim.A (Psi μ N (OMA.Lim.P (a i) (p i)))) := by
    intro i U
    simp only [centered, evalPoly_eq]
    rw [← (Psi_eq μ N hN hμN (OMA.Lim.P (a i) (p i))).2, map_sub, AlgHom.commutes,
      𝕆                             ]
  unfold mixedMoment TT
  rw [one_mul, (Psi_eq μ N hN hμN _).2]
  refine integral_congr_ae (𝓦                           fun U => ?_)
  have hf : (fun i => centered N (μ N) (a i) (p i) U) =
      ((⇑(evA U)) ∘ fun Y => Y - algebraMap ℂ OMA.Lim.A (Psi μ N Y)) ∘
        fun i => OMA.Lim.P (a i) (p i) := by
    funext i; simp only [𝓌                  ]; exact hc i U
  beta_reduce
  rw [hf, foldl_prod, one_mul, map_list_prod, 𝕩           , 𝔑            ]
theorem claim2 (m : ℕ) (μ : (N : ℕ) → Measure (Mat N)) (hμ : ∀ N, 0 < N → IsHaarLaw N (μ N))
    (hR : R1 μ) (r : ℕ) (hr : 0 < r) (a : Fin r → Fin (m + 1)) (p : Fin r → StarPolynomial)
    (ha : ∀ i j, i.val + 1 = j.val → a i ≠ a j) :
    Tendsto (fun N => mixedMoment N (μ N) (fun i => (a i).val) p) atTop (𝓝 0) := by
  have hT := TT_tendsto (fun N => Psi μ N) OMA.Lim.phiL (Psi_tendsto μ hμ hR)
    (𝓍         fun i => OMA.Lim.P (a i).val (p i)) 1
  have hlim : TT OMA.Lim.phiL (𝓍         fun i => OMA.Lim.P (a i).val (p i)) 1 = 0 := by
    unfold TT
    rw [one_mul, 𝔑            ]
    exact OMA.Lim.P3 r hr (fun i => (a i).val) (fun i j hij h => ha i j hij (Fin.ext h)) p
  rw [hlim] at hT
  apply hT.congr'
  filter_upwards [𝕞                          0] with N hN
  exact (mixed_eq μ N hN (hμ N hN) _ p).symm
theorem main_of_R1 : ∀ m : ℕ, 0 < m → ∀ μ : (N : ℕ) → Measure (Mat N),
    (∀ N, 0 < N → IsHaarLaw N (μ N)) → R1 μ →
      (∀ (k : Fin (m + 1)) (w : List Bool),
        Tendsto (fun N => ∫ U, normalizedTrace N (wordMatrix (variableMatrix U k.val) w) ∂(μ N))
          atTop (𝓝 (if k.val = 0 then (if w.count true = w.count false then 1 else 0)
            else circularMoment w))) ∧
      ∀ r : ℕ, 0 < r → ∀ (a : Fin r → Fin (m + 1)) (p : Fin r → StarPolynomial),
        (∀ i j, i.val + 1 = j.val → a i ≠ a j) →
        Tendsto (fun N => mixedMoment N (μ N) (fun i => (a i).val) p) atTop (𝓝 0) := by
  intro m _ μ hμ hR
  exact ⟨fun k w => claim1 m μ hμ hR k w, fun r hr a p ha => claim2 m μ hμ hR r hr a p ha⟩
end
end OMA.P_arxiv_2110_07115
end
section
open Filter Topology
namespace OMA.Box
noncomputable section
open OMA.Net
lemma good_lim {Ww WA WB a c : ℕ → ℝ} {k eA eB : ℕ} {mA mB : ℝ} (hk : 1 ≤ k)
    (hw : Tendsto (fun N : ℕ => ((N * N : ℕ) : ℝ) ^ (k + (eA + eB)) * Ww N) atTop (𝓝 (mA * mB)))
    (hA : Tendsto (fun N : ℕ => ((N * N : ℕ) : ℝ) ^ eA * WA N) atTop (𝓝 mA))
    (hB : Tendsto (fun N : ℕ => ((N * N : ℕ) : ℝ) ^ eB * WB N) atTop (𝓝 mB))
    (ha : ∀ N : ℕ, 1 ≤ N → 0 ≤ a N ∧ a N ≤ ((N * N : ℕ) : ℝ) ^ (1 + eA))
    (hc : ∀ N : ℕ, 1 ≤ N → 0 ≤ c N ∧ c N ≤ ((N * N : ℕ) : ℝ) ^ (1 + eB)) :
    Tendsto (fun N : ℕ => 1 / ((N * N : ℕ) : ℝ) * Ww N * (((N * N : ℕ) : ℝ) ^ (k - 1) * (a N * c N)) -
      (1 / ((N * N : ℕ) : ℝ) * WA N * a N) * (1 / ((N * N : ℕ) : ℝ) * WB N * c N)) atTop (𝓝 0) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hlim : Tendsto (fun N : ℕ => ((N * N : ℕ) : ℝ) ^ (j + 1 + (eA + eB)) * Ww N -
      (((N * N : ℕ) : ℝ) ^ eA * WA N) * (((N * N : ℕ) : ℝ) ^ eB * WB N)) atTop (𝓝 0) := by
    have := hw.sub (hA.mul hB)
    rwa [sub_self] at this
  have hlim' := hlim.norm
  rw [norm_zero] at hlim'
  refine squeeze_zero_norm' ?_ hlim'
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨a0, a1⟩ := ha N hN
  obtain ⟨c0, c1⟩ := hc N hN
  have hD1 : (1 : ℝ) ≤ ((N * N : ℕ) : ℝ) := by
    have : 1 ≤ N * N := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  show ‖1 / ((N * N : ℕ) : ℝ) * Ww N * (((N * N : ℕ) : ℝ) ^ (j + 1 - 1) * (a N * c N)) -
      (1 / ((N * N : ℕ) : ℝ) * WA N * a N) * (1 / ((N * N : ℕ) : ℝ) * WB N * c N)‖ ≤
    ‖((N * N : ℕ) : ℝ) ^ (j + 1 + (eA + eB)) * Ww N -
      (((N * N : ℕ) : ℝ) ^ eA * WA N) * (((N * N : ℕ) : ℝ) ^ eB * WB N)‖
  rw [𝓋                 ]
  generalize ((N * N : ℕ) : ℝ) = D at hD1 a1 c1 ⊢
  have hD0 : 0 < D := by linarith
  have hDne : D ≠ 0 := hD0.ne'
  have e1 : 1 / D * Ww N * (D ^ j * (a N * c N)) - 1 / D * WA N * a N * (1 / D * WB N * c N) =
      (a N * c N / D ^ 2) * (D ^ (j + 1) * Ww N - WA N * WB N) := by
    field_simp
    try ring
  have e2 : D ^ (j + 1 + (eA + eB)) * Ww N - D ^ eA * WA N * (D ^ eB * WB N) =
      D ^ (eA + eB) * (D ^ (j + 1) * Ww N - WA N * WB N) := by ring
  rw [e1, e2, 𝕔               , 𝕔               , abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg (mul_nonneg a0 c0) (pow_pos hD0 2).le),
    abs_of_nonneg (pow_nonneg hD0.le (eA + eB))]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [div_le_iff₀ (pow_pos hD0 2)]
  calc a N * c N ≤ D ^ (1 + eA) * D ^ (1 + eB) := mul_le_mul a1 c1 c0 (pow_nonneg hD0.le _)
    _ = D ^ (eA + eB) * D ^ 2 := by ring
lemma bad_lim {Wf c : ℕ → ℝ} {e : ℕ} {m : ℝ}
    (hW : Tendsto (fun N : ℕ => ((N * N : ℕ) : ℝ) ^ e * Wf N) atTop (𝓝 m))
    (hc : ∀ N : ℕ, 1 ≤ N → 0 ≤ c N ∧ c N ≤ (N : ℝ) * ((N * N : ℕ) : ℝ) ^ e) :
    Tendsto (fun N : ℕ => 1 / ((N * N : ℕ) : ℝ) * (Wf N * c N)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => |((N * N : ℕ) : ℝ) ^ e * Wf N| * (1 / (N : ℝ))) atTop (𝓝 0) := by
    have := hW.abs.mul tendsto_one_div_atTop_nhds_zero_nat
    rwa [mul_zero] at this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨c0, c1⟩ := hc N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : ((N * N : ℕ) : ℝ) = (N : ℝ) * N := by push_cast; ring
  show ‖1 / ((N * N : ℕ) : ℝ) * (Wf N * c N)‖ ≤ |((N * N : ℕ) : ℝ) ^ e * Wf N| * (1 / (N : ℝ))
  rw [hD] at c1 ⊢
  generalize (N : ℝ) = n at hN1 c1 ⊢
  have hn0 : 0 < n := by linarith
  have hnn : 0 < n * n := mul_pos hn0 hn0
  have hne : n ≠ 0 := hn0.ne'
  rw [𝕔               , abs_mul, abs_mul, abs_mul, abs_of_nonneg c0,
    abs_of_pos (one_div_pos.mpr hnn), abs_of_pos (pow_pos hnn e)]
  calc 1 / (n * n) * (|Wf N| * c N) ≤ 1 / (n * n) * (|Wf N| * (n * (n * n) ^ e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c1 (abs_nonneg _))
          (one_div_pos.mpr hnn).le
    _ = ((n * n) ^ e * |Wf N|) * (1 / n) := by
        field_simp
        try ring
section Key
variable (x : Letter) (hk : x.1 ≠ 0) (rest : List Letter)
include hk in
theorem key : Tendsto (fun N : ℕ => mm (x :: rest) N -
    ∑ t : IT x rest, mm (rest.take t.1.val) N * mm (rest.drop (t.1.val + 1)) N) atTop (𝓝 0) := by
  classical
  by_cases hbal : Bal (x :: rest)
  ·
    let gt : IT x rest → ℕ → ℝ := fun t N =>
      ∑ q ∈ 𝒢.filter           (isGoodT x rest hbal t),
          1 / ((N * N : ℕ) : ℝ) * (W (x :: rest) N q * cnt (x :: rest) N hbal q) -
        mm (rest.take t.1.val) N * mm (rest.drop (t.1.val + 1)) N
    let bt : PP (x :: rest) → ℕ → ℝ := fun q N =>
      1 / ((N * N : ℕ) : ℝ) * (W (x :: rest) N q * cnt (x :: rest) N hbal q)
    have hform : ∀ N : ℕ, mm (x :: rest) N -
        ∑ t : IT x rest, mm (rest.take t.1.val) N * mm (rest.drop (t.1.val + 1)) N =
        ∑ t : IT x rest, gt t N +
          ∑ q ∈ 𝒢.filter           (fun q => ∀ t, ¬ isGoodT x rest hbal t q), bt q N := by
      intro N
      have h1 : mm (x :: rest) N = ∑ q : PP (x :: rest), bt q N := by
        simp only [mm, dif_pos hbal, bt, 𝓅             ]
      rw [h1, sum_split x rest hbal]
      simp only [gt, bt, 𝔰                     ]
      ring
    refine (Tendsto.congr (fun N => (hform N).symm) ?_)
    rw [show (0 : ℝ) = ∑ _t : IT x rest, (0 : ℝ) +
      ∑ _q ∈ 𝒢.filter           (fun q => ∀ t, ¬ isGoodT x rest hbal t q), (0 : ℝ) by simp]
    refine Tendsto.add (tendsto_finset_sum _ fun t _ => ?_) (tendsto_finset_sum _ fun q hq => ?_)
    ·
      by_cases hAB : Bal (rest.take t.1.val) ∧ Bal (rest.drop (t.1.val + 1))
      · obtain ⟨hA, hB⟩ := hAB
        have hgt : ∀ N, gt t N = ∑ qA : PP (rest.take t.1.val), ∑ qB : PP (rest.drop (t.1.val + 1)),
            (1 / ((N * N : ℕ) : ℝ) * W (x :: rest) N (gl x rest hbal t hA hB qA qB) *
              (((N * N : ℕ) : ℝ) ^ (len x - 1) * ((cnt _ N hA qA : ℝ) * (cnt _ N hB qB : ℝ))) -
              (1 / ((N * N : ℕ) : ℝ) * W _ N qA * (cnt _ N hA qA : ℝ)) *
                (1 / ((N * N : ℕ) : ℝ) * W _ N qB * (cnt _ N hB qB : ℝ))) := by
          intro N
          have hmm : mm (rest.take t.1.val) N * mm (rest.drop (t.1.val + 1)) N =
              ∑ qA : PP (rest.take t.1.val), ∑ qB : PP (rest.drop (t.1.val + 1)),
                (1 / ((N * N : ℕ) : ℝ) * W _ N qA * (cnt _ N hA qA : ℝ)) *
                  (1 / ((N * N : ℕ) : ℝ) * W _ N qB * (cnt _ N hB qB : ℝ)) := by
            simp only [mm, dif_pos hA, dif_pos hB]
            rw [𝓅             , 𝓅             , 𝕂                 ]
            refine 𝒦                rfl fun qA _ => 𝒦                rfl fun qB _ => ?_
            ring
          simp only [gt]
          rw [hmm, sum_goodT x rest hbal t hA hB, ← 𝔰                     ]
          refine 𝒦                rfl fun qA _ => ?_
          rw [← 𝔰                     ]
          refine 𝒦                rfl fun qB _ => ?_
          rw [cnt_gl x rest hk hbal t hA hB qA qB N]
          push_cast
          rw [show ((N : ℝ) ^ ((len x - 1) * 2)) = ((N : ℝ) * N) ^ (len x - 1) by
            rw [pow_mul', sq]]
          ring
        rw [show (0 : ℝ) = ∑ _qA : PP (rest.take t.1.val), ∑ _qB : PP (rest.drop (t.1.val + 1)),
          (0 : ℝ) by simp]
        refine Tendsto.congr (fun N => (hgt N).symm) (tendsto_finset_sum _ fun qA _ =>
          tendsto_finset_sum _ fun qB _ => ?_)
        refine good_lim (by have := len_pos x; omega) ?_ (W_lim _ qA) (W_lim _ qB)
          (fun N hN => ⟨by positivity, ?_⟩) (fun N hN => ⟨by positivity, ?_⟩)
        · have h1 := W_lim (x :: rest) (gl x rest hbal t hA hB qA qB)
          rw [ee_gl x rest hk hbal t hA hB qA qB, moeb_gl x rest hk hbal t hA hB qA qB] at h1
          exact h1
        · have := cnt_le _ hA qA N hN
          have h2 : ((N * N : ℕ) : ℝ) ^ (1 + ee _ qA) = ((N ^ (2 + 2 * ee _ qA) : ℕ) : ℝ) := by
            push_cast; ring
          rw [h2]
          exact_mod_cast this
        · have := cnt_le _ hB qB N hN
          have h2 : ((N * N : ℕ) : ℝ) ^ (1 + ee _ qB) = ((N ^ (2 + 2 * ee _ qB) : ℕ) : ℝ) := by
            push_cast; ring
          rw [h2]
          exact_mod_cast this
      · have hgt : ∀ N, gt t N = 0 := by
          intro N
          simp only [gt]
          rw [goodT_empty x rest hbal t hAB, Ľ               , zero_sub, neg_eq_zero]
          simp only [mm]
          by_cases hA : Bal (rest.take t.1.val)
          · rw [dif_neg (fun hB => hAB ⟨hA, hB⟩), mul_zero]
          · rw [dif_neg hA, zero_mul]
        exact (tendsto_const_nhds (x := (0 : ℝ))).congr (fun N => (hgt N).symm)
    ·
      simp only [𝒞                , 𝒥              , true_and] at hq
      show Tendsto (fun N : ℕ => 1 / ((N * N : ℕ) : ℝ) *
        (W (x :: rest) N q * (cnt (x :: rest) N hbal q : ℝ))) atTop (𝓝 0)
      refine bad_lim (W_lim (x :: rest) q) (fun N hN => ⟨by positivity, ?_⟩)
      have := cnt_small (𝖊                x rest) hbal q N (bad_small x rest hk hbal hN q hq)
      have h2 : ((N ^ (1 + 2 * ee (x :: rest) q) : ℕ) : ℝ) = (N : ℝ) * ((N * N : ℕ) : ℝ) ^ ee (x :: rest) q := by
        push_cast; ring
      rw [← h2]
      exact_mod_cast this
  ·
    have hz : ∀ N, mm (x :: rest) N -
        ∑ t : IT x rest, mm (rest.take t.1.val) N * mm (rest.drop (t.1.val + 1)) N = 0 := by
      intro N
      rw [show mm (x :: rest) N = 0 by simp only [mm, dif_neg hbal]]
      rw [zero_sub, neg_eq_zero]
      refine 𝓊                  fun t _ => ?_
      simp only [mm]
      by_cases hA : Bal (rest.take t.1.val)
      · by_cases hB : Bal (rest.drop (t.1.val + 1))
        · exact absurd (bal_of_pairing (glueP x rest t.1.val t.1.isLt t.2 (wpair hA 1 1) (wpair hB 1 1)))
            hbal
        · rw [dif_neg hB, mul_zero]
      · rw [dif_neg hA, zero_mul]
    simp only [hz]
    exact tendsto_const_nhds
end Key
end
end OMA.Box
namespace OMA.P_arxiv_2110_07115
open OMA.S_arxiv_2110_07115 MeasureTheory
noncomputable section
local instance instMeasMatR (N : ℕ) : MeasurableSpace (Mat N) := borel (Mat N)
lemma haarData {N : ℕ} (ν : Measure (Mat N)) (hν : IsHaarLaw N ν) :
    OMA.HaarProj.HaarData ν (fun U : Mat N => U) (OMA.HaarProj.unitaries (OMA.Box.Idx N)) where
  prob := hν.1
  meas F hF := by
    have _ : BorelSpace (Mat N) := ⟨rfl⟩
    exact hF.aestronglyMeasurable
  mem := by
    filter_upwards [ae_unitary ν hν] with U hU
    exact hU
  unit g hg := hg
  inv g hg F hF := by
    have _ : BorelSpace (Mat N) := ⟨rfl⟩
    have hmeas : Measurable (fun U : Mat N => g * U) :=
      (continuous_const.matrix_mul continuous_id).measurable
    show ∫ ω, F (g * ω) ∂ν = ∫ ω, F ω ∂ν
    rw [← integral_map hmeas.aemeasurable hF.aestronglyMeasurable, hν.2.2 g hg]
lemma card_idx (N : ℕ) : 𝒜            (OMA.Box.Idx N) = N * N := by
  simp [OMA.Box.Idx]
lemma mom_eq (μ : (N : ℕ) → Measure (Mat N)) (hμ : ∀ N, 0 < N → IsHaarLaw N (μ N))
    (u : List (ℕ × Bool)) (N : ℕ) (hN : 0 < N) (hp : 𝒜            (OMA.Box.BU u) ≤ N * N) :
    mom μ u N = (OMA.Box.mm u N : ℂ) := by
  classical
  have hd := haarData (μ N) (hμ N hN)
  have hw : ∀ U : Mat N, normalizedTrace N (wordM U u) = (OMA.Box.wordMat U u).trace / (N : ℂ) ^ 2 :=
    fun U => rfl
  unfold mom
  simp_rw [hw]
  rw [integral_div]
  unfold OMA.Box.mm
  split_ifs with h
  · have hp' : 𝒜            (OMA.Box.BU u) ≤ 𝒜            (OMA.Box.Idx N) := by rw [card_idx]; exact hp
    have := OMA.Box.integral_trace_word hd u h hp'
    try simp only at this
    rw [this, OMA.HaarProj.gramC_inv_eq hp', card_idx]
    simp only [Ĭ               , OMA.Box.count_eq_cnt]
    rw [𝓘                    ]
    push_cast
    simp only [OMA.Box.W, Ĕ                     ]
    rw [div_eq_inv_mul, one_div, sq]
  · have := OMA.Box.integral_trace_word_unbal hd u h
    try simp only at this
    rw [this]
    simp
lemma sum_IT (k : ℕ) (b : Bool) (rest : List (ℕ × Bool)) (F : ℕ → ℂ) :
    ∑ t ∈ (𝒪            rest.length).filter (fun t => rest[t]? = some (k, !b)), F t =
      ∑ t : OMA.Box.IT (k, b) rest, F t.1.val := by
  classical
  refine 𝖋              (fun t ht => (⟨⟨t, 𝒬.mp                (𝒞.mp                 ht).1⟩, by
      have h := (𝒞.mp                 ht).2
      obtain ⟨h1, h2⟩ := 𝕡.mp                         h
      simpa using h2⟩ : OMA.Box.IT (k, b) rest)) (fun _ _ => 𝒥               _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ c _ h
    have := congrArg (fun t : OMA.Box.IT (k, b) rest => t.1.val) h
    simpa using this
  · intro t _
    refine ⟨t.1.val, 𝒞.mpr                 ⟨𝒬.mpr                t.1.isLt, ?_⟩, rfl⟩
    rw [𝕡                        ]
    exact ⟨t.1.isLt, by simpa using t.2⟩
theorem R1_holds (μ : (N : ℕ) → Measure (Mat N)) (hμ : ∀ N, 0 < N → IsHaarLaw N (μ N)) : R1 μ := by
  intro k hk b rest
  have hx : ((k, b) : ℕ × Bool).1 ≠ 0 := by show k ≠ 0; omega
  have hkey := OMA.Box.key (k, b) hx rest
  have hc := (ē.tendsto                         0).comp hkey
  rw [ď                  ] at hc
  refine hc.congr' ?_
  have hev : ∀ u : List (ℕ × Bool), ∀ᶠ N in atTop, mom μ u N = (OMA.Box.mm u N : ℂ) := fun u => by
    filter_upwards [eventually_ge_atTop (𝒜            (OMA.Box.BU u) + 1)] with N hN
    exact mom_eq μ hμ u N (by omega) (le_trans (by omega) (𝖏               N))
  filter_upwards [hev ((k, b) :: rest),
    eventually_all.mpr (fun t : OMA.Box.IT (k, b) rest => hev (rest.take t.1.val)),
    eventually_all.mpr (fun t : OMA.Box.IT (k, b) rest => hev (rest.drop (t.1.val + 1)))]
    with N h1 h2 h3
  simp only [𝓌                  ]
  rw [h1]
  simp only [sum_IT k b rest]
  push_cast
  refine congrArg₂ (· - ·) rfl (𝒦                rfl fun t _ => ?_)
  rw [h2 t, h3 t]
end
end OMA.P_arxiv_2110_07115
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_07115.main :=
  fun m hm μ hμ => OMA.P_arxiv_2110_07115.main_of_R1 m hm μ hμ
    (OMA.P_arxiv_2110_07115.R1_holds μ hμ)
