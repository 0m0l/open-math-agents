import OMAStatements.S_mo_454133
open Bool renaming false_eq_true → 𝕣
open Complex renaming exp → 𝒱,norm_mul_exp_arg_mul_I → 𝒲,ofRealHom → 𝒻,norm_of_nonneg → 𝓃,exp_nat_mul → 𝓒,exp_sub → 𝓨,ext → 𝓬,im → 𝓱,ofRealCLM → 𝓸,exp_eq_one_iff → 𝓿,abs_re_le_norm → 𝔀,abs_im_le_norm → 𝔁,I_mul_I → 𝔃,exp_ne_zero → 𝔏,re → 𝔔,norm_exp_ofReal_mul_I → 𝔣,cos_arg → 𝔥,normSq → 𝔨,ofReal_injective → 𝔱,normSq_nonneg → 𝔸,continuous_re → 𝔹,re_le_norm → 𝕍,ofReal_pow → 𝕎,zero_re → 𝕡,sin_arg → 𝕢,ofReal_zero → 𝖜,ofRealHom_eq_coe → 𝖝,norm_le_abs_re_add_abs_im → 𝖞,normSq_pos → 𝖟,mul_conj → Ā,exp_two_pi_mul_I → ā,exp_ofReal_mul_I_re → Ă,exp_ofReal_mul_I_im → ă,exp_int_mul_two_pi_mul_I → Ą,exp_add → ą,continuous_im → Ć,arg_mem_Ioc → ć
open ENNReal renaming ofReal → 𝓊,ofReal_pow → 𝕊,ofReal_pos → 𝕌,pow_pos → 𝕠,toReal_pos → 𝖗,ofReal_toReal → 𝖘,ofReal_natCast → 𝖙,ofReal_mul → 𝖚,ofReal_le_ofReal → 𝖛
open Finset renaming univ → 𝒞,sum_congr → 𝒢,mem_univ → 𝒰,mem_filter → 𝒴,mem_insert_of_mem → 𝓀,range → 𝓁,mem_product → 𝓌,sum_comm → 𝓐,mul_sum → 𝓔,card_univ → 𝓖,lt_inf'_iff → 𝓘,ne_of_mem_erase → 𝓙,sum_le_sum → 𝓛,inf'_le → 𝓢,attach_nonempty_iff → 𝓣,sum_apply → 𝓧,mem_powersetCard → 𝓭,mem_attach → 𝓮,mem_insert_self → 𝓯,sum_eq_zero_iff_of_nonneg → 𝓰,notMem_empty → 𝓴,sum_mul → 𝓶,sum_nonneg → 𝓹,sum_const → 𝓻,mem_image → 𝓼,mem_of_mem_erase → 𝓽,sum_add_distrib → 𝔈,induction_on → 𝔒,sum_eq_zero → 𝔗,sup_le_iff → 𝔚,prod_const → 𝔛,prod_congr → 𝔜,mem_range → 𝔡,measurableSet_biUnion → 𝔧,Ico → 𝔩,le_sup' → 𝔫,le_sup → 𝔳,single_le_sum → 𝕂,powersetCard → 𝕆,prod_insert → 𝕓,sum_ite_eq → 𝕗,mem_erase → 𝕟,mem_coe → 𝕮,mem_Ico → 𝕯,univ_eq_empty → ě,sum_sub_distrib → Ĝ,sum_neg_distrib → ĝ,sum_lt_sum_of_nonempty → Ğ,sum_le_sum_of_subset_of_nonneg → ğ,sum_ite_eq' → Ġ,sum_insert → ġ,sum_coe_sort → Ģ,sum_biUnion → ģ,subset_univ → Ĥ,subset_insert → ĥ,range_mono → Ħ,prod_pow_eq_pow_sum → ħ,prod_nonneg → Ĩ,prod_le_prod → ĩ,prod_eq_zero → Ī,prod_empty → ī,mul_prod_erase → Ĭ,mem_insert → ĭ,mem_biUnion → Į,exists_max_image → į,disjoint_left → İ,countable_toSet → ı,coe_subset → Ĳ,card_powersetCard → ĳ,card_le_univ → Ĵ,card_le_one → ĵ,card_insert_of_notMem → Ķ,card_image_of_injective → ķ,card_image_of_injOn → ĸ,card_attach → Ĺ,abs_sum_le_sum_abs → ĺ
open Finset.Subtype renaming fintype → 𝔢
open Fintype renaming card → 𝒷,card_fin → 𝓓,card_coe → 𝓺,ofFinite → 𝔞,sum_equiv → 𝕒,equivFin → 𝕕,card_fun → 𝕖,card_sigma → 𝖔,card_le_of_injective → 𝖕,card_bool → 𝖖
open Function renaming Surjective → 𝒦,update → 𝒶,Bijective → 𝒹,Injective → 𝒿,update_eq_self → 𝓩,update_of_ne → 𝔇,comp_def → 𝕄,onFun → 𝖒,comp_apply → 𝖓
open Matrix renaming fromBlocks → 𝓅,mulVec_mulVec → 𝓑,nonsing_inv_mul → 𝔅,det_apply → 𝔟,det_mul → 𝔪,fromBlocks_multiply → 𝔭,toLin' → 𝔲,dotProduct_mulVec → 𝔵,mulVec_transpose → 𝔷,one_apply → 𝕚,mul_assoc → 𝕛,mul_apply → 𝕝,map_apply → 𝕞,smul_mul → 𝕦,mul_smul → 𝕧,one_mul → 𝕬,mul_one → 𝕭,updateRow_self → Ĉ,updateRow_ne → ĉ,toLin'_apply → Ċ,submatrix_apply → ċ,smul_apply → Č,reindex_apply → č,reindex → Ď,one_mulVec → ď,neg_mul → Đ,neg_apply → đ,mul_zero → Ē,mul_nonsing_inv → ē,mul_neg → Ĕ,mul_adjugate → ĕ,det_transpose → Ė,det_reindex_self → ė,det_one → Ę,adjugate_apply → ę,add_apply → Ě
open MeasureTheory renaming volume_pi → 𝒥,setIntegral_congr_fun → 𝒳,measurePreserving_piFinSuccAbove → 𝓍,setIntegral_union → 𝓪,integral_image_eq_integral_abs_det_fderiv_smul → 𝓫,setIntegral_prod → 𝔐,integral_zero → 𝔙,setIntegral_mono_set → 𝕻,setIntegral_eq_zero_of_forall_eq_zero → 𝕼,measurePreserving_piEquivPiSubtypeProd → 𝕽,measurePreserving_piCongrLeft → 𝕾,measurePreserving_pi → 𝕿,integral_finsetSum → 𝖀,integral_const_mul → 𝖁,integral_const → 𝖂,integral_Ioc_eq_integral_Ioo → 𝖃,integral_Icc_eq_integral_Ioc → 𝖄,addHaar_image_eq_zero_of_det_fderivWithin_eq_zero → 𝖅
open MeasureTheory.Measure renaming pi_pi → 𝓆,prod_apply → 𝕘,measurePreserving_swap → 𝕙
open MvPolynomial renaming eval → 𝒜,C → 𝓇,eval_C → 𝓈,totalDegree → 𝓎,mem_support_iff → 𝓗,X → 𝓚,pderiv → 𝓜,eval_X → 𝓠,totalDegree_C → 𝓲,induction_on → 𝓳,map → 𝓷,totalDegree_sub → 𝔘,coeff → 𝔴,totalDegree_pow → 𝖆,totalDegree_mul → 𝖇,totalDegree_finsetSum → 𝖈,totalDegree_add → 𝖉,totalDegree_X → 𝖊,pderiv_mul → 𝖋,pderiv_X → 𝖌,eval_map → 𝖍,eval_eq' → 𝖎,coeff_pderiv → 𝖏,coeff_map → 𝖐
open Nat renaming card_eq_fintype_card → 𝓾,lt_succ_iff → 𝔍,cast_pos → 𝔤,cast_nonneg → 𝔰,card → 𝔶,cast_ne_zero → 𝕳,reduceSub → 𝕶,succ_pos → 𝕸,cast_sub → 𝕹,cast_one → 𝕺
open Real renaming norm_eq_abs → 𝒯,pi_pos → 𝒸,sin_nonneg_of_nonneg_of_le_pi → 𝒾,tan → 𝓥,exp → 𝓦,sin_neg → 𝓵,sin → 𝔂,tan_eq_sin_div_cos → 𝔄,strictMonoOn_tan → 𝔎,cos → 𝔑,cos_nonpos_of_pi_div_two_le_of_le → 𝔓,sqrt_nonneg → 𝔦,cos_pos_of_mem_Ioo → 𝕀,cos_abs → 𝕁,tan_pi_div_four → 𝕐,rpow_natCast → 𝕥,sqrt → 𝕩,exp_nat_mul → 𝕫,volume_Ioo → 𝕲,rpow_one → 𝕴,rpow_mul → 𝕵,volume_Icc → Ļ,sqrt_sq_eq_abs → ļ,sqrt_pos → Ľ,sqrt_le_sqrt → ľ,rpow_pos_of_pos → Ŀ,norm_of_nonneg → ŀ,dist_eq → Ł,cos_neg → ł,add_one_le_exp → Ń
open Set renaming mem_iUnion → 𝒪,univ → 𝒬,mem_univ → 𝒵,disjoint_left → 𝒽,inter_subset_right → 𝓋,mem_iInter → 𝓏,mem_empty_iff_false → 𝔉,Ioo_subset_Icc_self → 𝔊,InjOn → 𝔖,not_nonempty_iff_eq_empty → 𝔬,mem_univ_pi → 𝔮,image_empty → 𝔯,union_sdiff_cancel → 𝕃,inter_subset_left → 𝕏,pi_mono → 𝕔,sdiff_eq_empty → 𝕤,mem_ofPred_eq → 𝕪,mem_preimage → 𝕰,image_iUnion → 𝕱,mem_prod → 𝕷


namespace MO454133

section -- Sard.lean

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Helper 0: Small algebraic and smoothness utilities -/

private lemma nat_add_le_infty (a b : ℕ) :
    ((a : ℕ) : WithTop ℕ∞) + (b : ℕ) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  have h : ((a + b : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  simpa [Nat.cast_add] using h

private lemma linearMap_det_ne_zero_of_bijective {k : ℕ}
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (hbij : 𝒹                  L) :
    LinearMap.det L ≠ 0 := by
  let e : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) := LinearEquiv.ofBijective L hbij
  intro h0
  have h1 : LinearMap.det (L.comp e.symm.toLinearMap) = 1 := by
    have hcomp : L.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => e.apply_symm_apply v
    rw [hcomp, LinearMap.det_id]
  rw [LinearMap.det_comp, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma linearMap_bijective_of_det_ne_zero {k : ℕ}
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (hdet : LinearMap.det L ≠ 0) :
    𝒹                  L := by
  let M : Matrix (Fin k) (Fin k) ℝ := LinearMap.toMatrix' L
  have hMdet : M.det ≠ 0 := by
    simpa [M, LinearMap.det_toMatrix'] using hdet
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  have hinj : 𝒿                  L := by
    intro u v huv
    have h1 : M.mulVec u = M.mulVec v := by
      simpa [M, LinearMap.toMatrix'_mulVec] using huv
    have h2 : M⁻¹.mulVec (M.mulVec u) = M⁻¹.mulVec (M.mulVec v) := congrArg _ h1
    simpa [𝓑                   , 𝔅                      _ hunit] using h2
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

private lemma linearMap_det_eq_zero_of_not_bijective {k : ℕ}
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (hnb : ¬ 𝒹                  L) :
    LinearMap.det L = 0 := by
  by_contra hne
  exact hnb (linearMap_bijective_of_det_ne_zero L hne)

private lemma hasFDerivAt_pi_coord {k : ℕ} (j : Fin k) (x : Fin k → ℝ) :
    HasFDerivAt (fun z : Fin k → ℝ => z j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) x := by
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).hasFDerivAt

/-! ### Helper 1: Local smooth diffeomorphism from bijective derivative -/

/-- If `f : (Fin k → ℝ) → (Fin k → ℝ)` is `C^∞` on an open set `U` and its derivative at `a ∈ U`
is bijective, then `f` restricts to a `C^∞` diffeomorphism between open neighborhoods `V ⊆ U` of
`a` and `W` of `f a`. -/
lemma local_diffeo_of_bijective {k : ℕ} {U : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → (Fin k → ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {a : Fin k → ℝ} (ha : a ∈ U)
    (hbij : 𝒹                  (fderiv ℝ f a)) :
    ∃ (V W : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → (Fin k → ℝ)),
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ IsOpen W ∧ f a ∈ W ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
      (∀ x ∈ V, f x ∈ W ∧ g (f x) = x) ∧
      (∀ y ∈ W, g y ∈ V ∧ f (g y) = y) := by
  have hfa : ContDiffAt ℝ (⊤ : ℕ∞) f a := hf.contDiffAt (hU.mem_nhds ha)
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let eLin : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ f a).toLinearMap hbij).toContinuousLinearEquiv
  have heLin_coe : (eLin : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) = fderiv ℝ f a := by
    ext x; rfl
  have hstrict : HasStrictFDerivAt f (eLin : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) a := by
    rw [heLin_coe]
    exact hfa.hasStrictFDerivAt hne
  let e := hstrict.toOpenPartialHomeomorph f
  have hcont_fderiv : ContinuousOn (fderiv ℝ f) U := by
    intro x hx
    have hfx : ContDiffAt ℝ (⊤ : ℕ∞) f x := hf.contDiffAt (hU.mem_nhds hx)
    have h1 : ContDiffAt ℝ (0 : ℕ) (fderiv ℝ f) x :=
      hfx.fderiv_right (by simp)
    exact h1.continuousAt.continuousWithinAt
  have hdet_cont : ContinuousOn (fun x => (fderiv ℝ f x).det) U := fun x hx =>
    ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt (hcont_fderiv x hx)
  have hdet_a : (fderiv ℝ f a).det ≠ 0 :=
    linearMap_det_ne_zero_of_bijective (fderiv ℝ f a).toLinearMap hbij
  let V₀ : Set (Fin k → ℝ) := e.source ∩ U ∩ {x | (fderiv ℝ f x).det ≠ 0}
  have hV₀_open : IsOpen V₀ := by
    have h2 : IsOpen (U ∩ {x | (fderiv ℝ f x).det ≠ 0}) :=
      hdet_cont.isOpen_inter_preimage hU isOpen_ne
    have : V₀ = e.source ∩ (U ∩ {x | (fderiv ℝ f x).det ≠ 0}) := by
      ext x; simp [V₀, and_assoc]
    rw [this]
    exact e.open_source.inter h2
  have haV₀ : a ∈ V₀ := ⟨⟨hstrict.mem_toOpenPartialHomeomorph_source, ha⟩, hdet_a⟩
  let W : Set (Fin k → ℝ) := e.target ∩ e.symm ⁻¹' V₀
  have hW_open : IsOpen W := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV₀_open
  have hfaW : f a ∈ W := by
    have hasrc : a ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hcoe : (e : (Fin k → ℝ) → (Fin k → ℝ)) = f := hstrict.toOpenPartialHomeomorph_coe
    refine ⟨?_, ?_⟩
    · rw [← hcoe]; exact e.map_source hasrc
    · change e.symm (f a) ∈ V₀
      rw [← hcoe, e.left_inv hasrc]
      exact haV₀
  let V : Set (Fin k → ℝ) := V₀ ∩ f ⁻¹' W
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have hV_open : IsOpen V := by
    have h1 : IsOpen (U ∩ f ⁻¹' W) := hf_cont.isOpen_inter_preimage hU hW_open
    have : V = V₀ ∩ (U ∩ f ⁻¹' W) := by
      ext x; exact ⟨fun ⟨hx1, hx2⟩ => ⟨hx1, hx1.1.2, hx2⟩, fun ⟨hx1, _, hx2⟩ => ⟨hx1, hx2⟩⟩
    rw [this]
    exact hV₀_open.inter h1
  have haV : a ∈ V := ⟨haV₀, hfaW⟩
  have hVU : V ⊆ U := fun x hx => hx.1.1.2
  have hcoe : (e : (Fin k → ℝ) → (Fin k → ℝ)) = f := hstrict.toOpenPartialHomeomorph_coe
  have hfg : ∀ x ∈ V, f x ∈ W ∧ e.symm (f x) = x := by
    intro x hx
    refine ⟨hx.2, ?_⟩
    rw [← hcoe]
    exact e.left_inv hx.1.1.1
  have hgf : ∀ y ∈ W, e.symm y ∈ V ∧ f (e.symm y) = y := by
    intro y hy
    have hfy : f (e.symm y) = y := by
      rw [← hcoe]; exact e.right_inv hy.1
    exact ⟨⟨hy.2, by simpa [hfy] using hy⟩, hfy⟩
  have hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) e.symm W := by
    intro y hy
    have hgyV : e.symm y ∈ V := (hgf y hy).1
    have hgyU : e.symm y ∈ U := hVU hgyV
    have hdet_y : (fderiv ℝ f (e.symm y)).det ≠ 0 := hgyV.1.2
    have hbij_y : 𝒹                  (fderiv ℝ f (e.symm y)).toLinearMap :=
      linearMap_bijective_of_det_ne_zero _ hdet_y
    let eLin_y : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ) :=
      (LinearEquiv.ofBijective (fderiv ℝ f (e.symm y)).toLinearMap hbij_y).toContinuousLinearEquiv
    have heLin_y_coe : (eLin_y : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) = fderiv ℝ f (e.symm y) := by
      ext v; rfl
    have hf_x : ContDiffAt ℝ (⊤ : ℕ∞) f (e.symm y) := hf.contDiffAt (hU.mem_nhds hgyU)
    have hf'_x : HasFDerivAt f (eLin_y : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) (e.symm y) := by
      rw [heLin_y_coe]
      exact (hf_x.hasStrictFDerivAt hne).hasFDerivAt
    have hstrict_x : HasStrictFDerivAt f (eLin_y : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) (e.symm y) := by
      rw [heLin_y_coe]
      exact hf_x.hasStrictFDerivAt hne
    have hloc_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (hf_x.localInverse hf'_x hne) (f (e.symm y)) :=
      hf_x.to_localInverse hf'_x hne
    rw [(hgf y hy).2] at hloc_smooth
    let e_x := hstrict_x.toOpenPartialHomeomorph f
    have hx_src : e.symm y ∈ e_x.source := hstrict_x.mem_toOpenPartialHomeomorph_source
    have hcont_esymm : ContinuousAt e.symm y :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hy.1)
    have hev_src : ∀ᶠ z in 𝓝 y, e.symm z ∈ e_x.source :=
      hcont_esymm.eventually (e_x.open_source.mem_nhds hx_src)
    have hev_W : ∀ᶠ z in 𝓝 y, z ∈ W := hW_open.mem_nhds hy
    have hev_eq : e.symm =ᶠ[𝓝 y] hf_x.localInverse hf'_x hne := by
      filter_upwards [hev_src, hev_W] with z hz_src hz_W
      have hfz : f (e.symm z) = z := (hgf z hz_W).2
      have h1 : e_x.symm (f (e.symm z)) = e.symm z := by
        rw [← hstrict_x.toOpenPartialHomeomorph_coe]
        exact e_x.left_inv hz_src
      rw [hfz] at h1
      exact h1.symm
    exact (hloc_smooth.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  exact ⟨V, W, e.symm, hV_open, haV, hVU, hW_open, hfaW, hg_smooth, hfg, hgf⟩

/-! ### Helper 2: Closedness of the critical set and shear derivative invertibility -/

/-- A linear map `(Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ)` is surjective iff `det (M * Mᵀ) ≠ 0`. -/
lemma linearMap_surjective_iff_det_mul_transpose_ne_zero {k m : ℕ}
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    𝒦                   L ↔ (LinearMap.toMatrix' L * (LinearMap.toMatrix' L).transpose).det ≠ 0 := by
  let M : Matrix (Fin m) (Fin k) ℝ := LinearMap.toMatrix' L
  change 𝒦                   L ↔ (M * M.transpose).det ≠ 0
  have hmulVec : ∀ x, M.mulVec x = L x := fun x => LinearMap.toMatrix'_mulVec L x
  constructor
  · intro hsurj hdet0
    obtain ⟨v, hv0, hvker⟩ : ∃ v : Fin m → ℝ, v ≠ 0 ∧ (M * M.transpose).mulVec v = 0 := by
      have hnotinj : ¬ 𝒿                  (𝔲             (M * M.transpose)) := by
        intro hinj
        have hbij : 𝒹                  (𝔲             (M * M.transpose)) :=
          ⟨hinj, LinearMap.surjective_of_injective hinj⟩
        have hne := linearMap_det_ne_zero_of_bijective (𝔲             (M * M.transpose)) hbij
        rw [LinearMap.det_toLin'] at hne
        exact hne hdet0
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
      push Not at hnotinj
      obtain ⟨v, hv, hv0⟩ := hnotinj
      exact ⟨v, hv0, by simpa [Ċ                  ] using hv⟩
    have hdot : dotProduct v ((M * M.transpose).mulVec v) = 0 := by simp [hvker]
    have hsq : dotProduct (M.transpose.mulVec v) (M.transpose.mulVec v) = 0 := by
      calc dotProduct (M.transpose.mulVec v) (M.transpose.mulVec v)
          = dotProduct (M.vecMul v) (M.transpose.mulVec v) := by
              rw [𝔷                      ]
        _ = dotProduct v (M.mulVec (M.transpose.mulVec v)) := by
              rw [← 𝔵                       ]
        _ = dotProduct v ((M * M.transpose).mulVec v) := by rw [𝓑                   ]
        _ = 0 := hdot
    have hMtv : M.transpose.mulVec v = 0 := by
      ext j
      have hsum : ∑ i : Fin k, (M.transpose.mulVec v i) * (M.transpose.mulVec v i) = 0 := hsq
      have hnn : ∀ i ∈ 𝒞          , 0 ≤ M.transpose.mulVec v i * M.transpose.mulVec v i :=
        fun i _ => mul_self_nonneg _
      have hj := (𝓰                                hnn).mp hsum j (𝒰               j)
      exact mul_self_eq_zero.mp hj
    obtain ⟨x, hx⟩ := hsurj v
    have hvv : dotProduct v v = 0 := by
      calc dotProduct v v = dotProduct v (L x) := by rw [hx]
        _ = dotProduct v (M.mulVec x) := by rw [hmulVec]
        _ = dotProduct (M.vecMul v) x := by rw [𝔵                       ]
        _ = dotProduct (M.transpose.mulVec v) x := by rw [𝔷                      ]
        _ = 0 := by simp [hMtv]
    have hv_zero : v = 0 := by
      ext i
      have hnn : ∀ j ∈ 𝒞          , 0 ≤ v j * v j := fun j _ => mul_self_nonneg _
      exact mul_self_eq_zero.mp ((𝓰                                hnn).mp hvv i (𝒰               i))
    exact hv0 hv_zero
  · intro hdet
    have hunit : IsUnit (M * M.transpose).det := isUnit_iff_ne_zero.mpr hdet
    let invM := (M * M.transpose)⁻¹
    intro y
    refine ⟨M.transpose.mulVec (invM.mulVec y), ?_⟩
    rw [← hmulVec, 𝓑                   , 𝓑                   ,
        ē                      _ hunit, ď                ]

/-- If `f` is `C^∞` on open `U`, then its critical set in `U` is relatively closed in `U`,
hence its intersection with any compact subset `K ⊆ U` is compact. -/
lemma isCompact_inter_crit {k m : ℕ} {U K : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → (Fin m → ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompact (K ∩ {x ∈ U | ¬ 𝒦                   (fderiv ℝ f x)}) := by
  let φ : (Fin k → ℝ) → ℝ := fun x =>
    (LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap *
      (LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap).transpose).det
  have hcont : ContinuousOn φ U := by
    have hfd : ContinuousOn (fderiv ℝ f) U := fun x hx =>
      ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (by simp) :
        ContDiffAt ℝ (0 : ℕ) _ x).continuousAt.continuousWithinAt
    have hentry : ∀ i j, ContinuousOn (fun x => LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap i j) U := by
      intro i j
      have : (fun x => LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap i j) =
          fun x => fderiv ℝ f x (Pi.single j 1) i := by
        ext x
        simp [LinearMap.toMatrix'_apply]
      rw [this]
      exact (continuous_apply i).comp_continuousOn
        ((ContinuousLinearMap.apply ℝ _ (Pi.single j 1)).continuous.comp_continuousOn hfd)
    have hMMt_entry : ∀ i j, ContinuousOn (fun x => (LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap *
        (LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap).transpose) i j) U := by
      intro i j
      have : (fun x => (LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap *
          (LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap).transpose) i j) =
          fun x => ∑ r : Fin k, LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap i r *
            LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap j r := by
        ext x
        simp [𝕝               ]
      rw [this]
      exact continuousOn_finsetSum _ fun r _ => (hentry i r).mul (hentry j r)
    have hdet_eq : φ = fun x => ∑ σ : Equiv.Perm (Fin m),
        Equiv.Perm.sign σ •
          ∏ i : Fin m, (LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap *
            (LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap).transpose) (σ i) i := by
      ext x
      simp [φ, 𝔟               ]
    rw [hdet_eq]
    exact continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.smul (continuousOn_finsetProd _ fun i _ => hMMt_entry (σ i) i)
  have heq : K ∩ {x ∈ U | ¬ 𝒦                   (fderiv ℝ f x)} = K ∩ φ ⁻¹' {0} := by
    ext x
    constructor
    · rintro ⟨hxK, _, hns⟩
      refine ⟨hxK, ?_⟩
      change φ x = 0
      by_contra hne
      exact hns ((linearMap_surjective_iff_det_mul_transpose_ne_zero (fderiv ℝ f x).toLinearMap).mpr hne)
    · rintro ⟨hxK, h0⟩
      refine ⟨hxK, hKU hxK, ?_⟩
      intro hsurj
      exact (linearMap_surjective_iff_det_mul_transpose_ne_zero (fderiv ℝ f x).toLinearMap).mp hsurj h0
  rw [heq]
  have hclosed : IsClosed (K ∩ φ ⁻¹' {0}) :=
    (hcont.mono hKU).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  exact hK.of_isClosed_subset hclosed 𝕏                    

/-- Replacing coordinate `a` of `z : Fin k → ℝ` by a scalar `C^∞` function `w z` gives a map
whose derivative at `x` is bijective whenever `fderiv ℝ w x (Pi.single a 1) ≠ 0`. -/
lemma bijective_fderiv_update_coord {k : ℕ} {U : Set (Fin k → ℝ)}
    {w : (Fin k → ℝ) → ℝ} (hU : IsOpen U) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U)
    {x : Fin k → ℝ} (hx : x ∈ U) (a : Fin k)
    (hwa : fderiv ℝ w x (Pi.single a 1) ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => 𝒶               z a (w z)) U ∧
    𝒹                  (fderiv ℝ (fun z => 𝒶               z a (w z)) x) := by
  let h : (Fin k → ℝ) → (Fin k → ℝ) := fun z => 𝒶               z a (w z)
  have hh_smooth : ContDiffOn ℝ (⊤ : ℕ∞) h U := by
    rw [contDiffOn_pi]
    intro j
    by_cases hja : j = a
    · subst hja
      simpa [h] using hw
    · have : (fun z : Fin k → ℝ => h z j) = fun z => z j := by
        ext z; simp [h, 𝔇                     hja]
      rw [this]
      exact (contDiff_apply ℝ ℝ j).contDiffOn
  have hhw : DifferentiableAt ℝ w x :=
    (hw.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hderiv : HasFDerivAt h
      (ContinuousLinearMap.pi fun j =>
        if j = a then fderiv ℝ w x else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) x := by
    rw [hasFDerivAt_pi]
    intro j
    by_cases hja : j = a
    · subst hja
      simpa [h] using hhw.hasFDerivAt
    · have heq : (fun z : Fin k → ℝ => h z j) = fun z => z j := by
        ext z; simp [h, 𝔇                     hja]
      rw [heq, if_neg hja]
      exact hasFDerivAt_pi_coord j x
  have hfd_eq : fderiv ℝ h x = ContinuousLinearMap.pi fun j =>
      if j = a then fderiv ℝ w x else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j :=
    hderiv.fderiv
  have hinj : 𝒿                  (fderiv ℝ h x) := by
    intro u v huv
    have hsub : fderiv ℝ h x (u - v) = 0 := by rw [map_sub, huv, sub_self]
    let d := u - v
    have hsubd : fderiv ℝ h x d = 0 := hsub
    have hd_ne : ∀ j, j ≠ a → d j = 0 := by
      intro j hj
      have h1 := congr_fun hsubd j
      rw [hfd_eq, ContinuousLinearMap.pi_apply, if_neg hj] at h1
      exact h1
    have hd_eq : d = d a • Pi.single a 1 := by
      ext j
      by_cases hja : j = a
      · subst hja; simp
      · simp [hd_ne j hja, Pi.single_eq_of_ne hja]
    have hda : fderiv ℝ w x d = 0 := by
      have h1 := congr_fun hsubd a
      rw [hfd_eq, ContinuousLinearMap.pi_apply, if_pos rfl] at h1
      exact h1
    rw [hd_eq, map_smul, smul_eq_mul] at hda
    have hda0 : d a = 0 := (mul_eq_zero.mp hda).resolve_right hwa
    have hd0 : d = 0 := by rw [hd_eq, hda0, zero_smul]
    exact sub_eq_zero.mp hd0
  exact ⟨hh_smooth, hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ h x).toLinearMap) hinj⟩

/-! ### Helper 3: Order-(r+1) Taylor bound via iterated MVT -/

/-- If `f` is `C^∞` on open `U`, `Q ⊆ U` is convex, `iteratedFDeriv ℝ j f x = 0` for `1 ≤ j ≤ r`,
and `‖iteratedFDeriv ℝ (r + 1) f z‖ ≤ M` for all `z ∈ Q`, then
`‖f y - f x‖ ≤ M * ‖y - x‖ ^ (r + 1)` for all `y ∈ Q`. -/
lemma norm_sub_le_of_iteratedFDeriv_eq_zero {k m : ℕ} {U Q : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → (Fin m → ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hQconv : Convex ℝ Q) (hQU : Q ⊆ U) (r : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z ∈ Q, ‖iteratedFDeriv ℝ (r + 1) f z‖ ≤ M)
    {x : Fin k → ℝ} (hxQ : x ∈ Q)
    (hzero : ∀ j, 1 ≤ j → j ≤ r → iteratedFDeriv ℝ j f x = 0) :
    ∀ y ∈ Q, ‖f y - f x‖ ≤ M * ‖y - x‖ ^ (r + 1) := by
  have hstep : ∀ t : ℕ, t ≤ r →
      ∀ y ∈ Q, ‖iteratedFDeriv ℝ (r - t) f y - iteratedFDeriv ℝ (r - t) f x‖ ≤
        M * ‖y - x‖ ^ (t + 1) := by
    intro t
    induction t with
    | zero =>
      intro _ y hyQ
      simp only [Nat.sub_zero, zero_add, pow_one]
      have hdiff : ∀ z ∈ Q, DifferentiableAt ℝ (iteratedFDeriv ℝ r f) z := by
        intro z hz
        have hfz : ContDiffAt ℝ (⊤ : ℕ∞) f z := hf.contDiffAt (hU.mem_nhds (hQU hz))
        have hr : ContDiffAt ℝ (1 : ℕ) (iteratedFDeriv ℝ r f) z :=
          hfz.iteratedFDeriv_right (by simpa using nat_add_le_infty 1 r)
        exact hr.differentiableAt (by simp)
      have hnorm : ∀ z ∈ Q, ‖fderiv ℝ (iteratedFDeriv ℝ r f) z‖ ≤ M := by
        intro z hz
        rw [fderiv_iteratedFDeriv]
        change ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => Fin k → ℝ) (Fin m → ℝ)
            (iteratedFDeriv ℝ (r + 1) f z)‖ ≤ M
        rw [LinearIsometryEquiv.norm_map]
        exact hbound z hz
      exact hQconv.norm_image_sub_le_of_norm_fderiv_le hdiff hnorm hxQ hyQ
    | succ t ih =>
      intro ht y hyQ
      have htr : t ≤ r := Nat.le_of_succ_le ht
      have hsub_eq : r - (t + 1) + 1 = r - t := by omega
      have hge1 : 1 ≤ r - t := by omega
      have hle_r : r - t ≤ r := Nat.sub_le r t
      have hzero_rt : iteratedFDeriv ℝ (r - t) f x = 0 := hzero (r - t) hge1 hle_r
      let seg : Set (Fin k → ℝ) := segment ℝ x y
      have hseg_sub : seg ⊆ Q := hQconv.segment_subset hxQ hyQ
      have hseg_conv : Convex ℝ seg := convex_segment x y
      have hdiff : ∀ z ∈ seg, DifferentiableAt ℝ (iteratedFDeriv ℝ (r - (t + 1)) f) z := by
        intro z hz
        have hfz : ContDiffAt ℝ (⊤ : ℕ∞) f z := hf.contDiffAt (hU.mem_nhds (hQU (hseg_sub hz)))
        have hr : ContDiffAt ℝ (1 : ℕ) (iteratedFDeriv ℝ (r - (t + 1)) f) z :=
          hfz.iteratedFDeriv_right (by simpa using nat_add_le_infty 1 (r - (t + 1)))
        exact hr.differentiableAt (by simp)
      have hnorm : ∀ z ∈ seg, ‖fderiv ℝ (iteratedFDeriv ℝ (r - (t + 1)) f) z‖ ≤
          M * ‖y - x‖ ^ (t + 1) := by
        intro z hz
        rw [fderiv_iteratedFDeriv]
        change ‖continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (r - (t + 1) + 1) => Fin k → ℝ) (Fin m → ℝ)
            (iteratedFDeriv ℝ (r - (t + 1) + 1) f z)‖ ≤ M * ‖y - x‖ ^ (t + 1)
        rw [LinearIsometryEquiv.norm_map]
        have heq_norm : ‖iteratedFDeriv ℝ (r - (t + 1) + 1) f z‖ =
            ‖iteratedFDeriv ℝ (r - t) f z‖ :=
          congrArg (fun n => ‖iteratedFDeriv ℝ n f z‖) hsub_eq
        rw [heq_norm]
        have h1 := ih htr z (hseg_sub hz)
        rw [hzero_rt, sub_zero] at h1
        have hzx : ‖z - x‖ ≤ ‖y - x‖ := by
          rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
          have hsub : (a • x + b • y) - x = b • (y - x) := by
            have : a = 1 - b := by linarith
            rw [this, sub_smul, one_smul, smul_sub]
            abel
          rw [hsub, norm_smul, ŀ                   hb]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzx _) hM)
      have hres := hseg_conv.norm_image_sub_le_of_norm_fderiv_le hdiff hnorm
        (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
      calc ‖iteratedFDeriv ℝ (r - (t + 1)) f y - iteratedFDeriv ℝ (r - (t + 1)) f x‖
          ≤ (M * ‖y - x‖ ^ (t + 1)) * ‖y - x‖ := hres
        _ = M * ‖y - x‖ ^ (t + 1 + 1) := by rw [mul_assoc, ← pow_succ]
  intro y hyQ
  have h0 := hstep r le_rfl y hyQ
  rw [Nat.sub_self] at h0
  have h0_eq : ‖iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 f x‖ = ‖f y - f x‖ := by
    have hmap : iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 f x =
        (continuousMultilinearCurryFin0 ℝ (Fin k → ℝ) (Fin m → ℝ)).symm (f y - f x) := by
      ext v
      simp [iteratedFDeriv_zero_apply]
    rw [hmap, LinearIsometryEquiv.norm_map]
  simpa [h0_eq] using h0

/-! ### Helper 4: Sard's Theorem (Milnor's inductive proof) -/

/-- For a closed cube `Q = Π i, [c i, c i + L]` with `L > 0` inside open `U`, the image of
`Q ∩ C_k` under a `C^∞` map `f : ℝ^k → ℝ^m` (`m ≥ 1`) has measure zero. -/
lemma volume_image_cube_inter_Ck {k m : ℕ} (hm : 1 ≤ m) {U : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → (Fin m → ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (c : Fin k → ℝ) {L : ℝ} (hL : 0 < L)
    (hQU : 𝒬.pi        (fun i => Set.Icc (c i) (c i + L)) ⊆ U) :
    volume (f '' (𝒬.pi        (fun i => Set.Icc (c i) (c i + L)) ∩
      {x ∈ U | ∀ j, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0})) = 0 := by
  let Q : Set (Fin k → ℝ) := 𝒬.pi        (fun i => Set.Icc (c i) (c i + L))
  let Ck : Set (Fin k → ℝ) := {x ∈ U | ∀ j, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0}
  have hQ_compact : IsCompact Q := isCompact_univ_pi fun i => isCompact_Icc
  have hQ_conv : Convex ℝ Q := convex_pi fun i _ => convex_Icc _ _
  have hcont_k1 : ContinuousOn (fun z => ‖iteratedFDeriv ℝ (k + 1) f z‖) Q := by
    intro z hz
    have hfz : ContDiffAt ℝ (⊤ : ℕ∞) f z := hf.contDiffAt (hU.mem_nhds (hQU hz))
    have h1 : ContDiffAt ℝ (0 : ℕ) (iteratedFDeriv ℝ (k + 1) f) z :=
      hfz.iteratedFDeriv_right (by simpa using nat_add_le_infty 0 (k + 1))
    exact h1.continuousAt.norm.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ z ∈ Q, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ M₀ := by
    rcases Q.eq_empty_or_nonempty with hQemp | hQne
    · exact ⟨0, fun z hz => by rw [hQemp] at hz; exact hz.elim⟩
    · obtain ⟨z₀, _, hz₀⟩ := hQ_compact.exists_isMaxOn hQne hcont_k1
      exact ⟨‖iteratedFDeriv ℝ (k + 1) f z₀‖, fun z hz => hz₀ hz⟩
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound : ∀ z ∈ Q, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ M := fun z hz =>
    (hM₀ z hz).trans (le_max_left _ _)
  have hN_bound : ∀ N : ℕ, 1 ≤ N →
      volume (f '' (Q ∩ Ck)) ≤
        𝓊              ((N : ℝ) ^ k * (2 * M * (L / N) ^ (k + 1)) ^ m) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := 𝔤.mpr            hN
    let h : ℝ := L / N
    have hh : 0 < h := div_pos hL hNpos
    let subQ : (Fin k → Fin N) → Set (Fin k → ℝ) := fun α =>
      𝒬.pi        (fun i => Set.Icc (c i + (α i : ℝ) * h) (c i + ((α i : ℝ) + 1) * h))
    have hcover : Q ⊆ ⋃ α : Fin k → Fin N, subQ α := by
      intro y hy
      have hα_ex : ∀ i : Fin k, ∃ a : Fin N,
          c i + (a : ℝ) * h ≤ y i ∧ y i ≤ c i + ((a : ℝ) + 1) * h := by
        intro i
        have hyi := hy i (𝒵            i)
        dsimp only at hyi
        by_cases hyend : y i = c i + L
        · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
          · have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
              rw [𝕹            hN, 𝕺           ]; ring
            have h1 : ((N - 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
              mul_le_mul_of_nonneg_right (by linarith) hh.le
            have hNh : (N : ℝ) * h = L := mul_div_cancel₀ L hNpos.ne'
            linarith
          · have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
              rw [𝕹            hN, 𝕺           ]; ring
            have hNh : (N : ℝ) * h = L := mul_div_cancel₀ L hNpos.ne'
            rw [hyend, hcast, hNh]
        · have hlt : y i < c i + L := lt_of_le_of_ne hyi.2 hyend
          have ht_nn : 0 ≤ (y i - c i) / h := div_nonneg (sub_nonneg.mpr hyi.1) hh.le
          have ht_lt : (y i - c i) / h < N := by
            rw [div_lt_iff₀ hh]
            have hNh : (N : ℝ) * h = L := mul_div_cancel₀ L hNpos.ne'
            linarith
          let aNat : ℕ := Nat.floor ((y i - c i) / h)
          have ha_lt : aNat < N := (Nat.floor_lt ht_nn).mpr ht_lt
          refine ⟨⟨aNat, ha_lt⟩, ?_, ?_⟩
          · have h1 : (aNat : ℝ) ≤ (y i - c i) / h := Nat.floor_le ht_nn
            have h2 := (le_div_iff₀ hh).mp h1
            linarith
          · have h1 : (y i - c i) / h < (aNat : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2 := (div_lt_iff₀ hh).mp h1
            linarith
      choose α hα using hα_ex
      exact 𝒪.mpr              ⟨α, fun i _ => hα i⟩
    have hsub_vol : ∀ α : Fin k → Fin N,
        volume (f '' (Q ∩ subQ α ∩ Ck)) ≤ 𝓊              ((2 * M * h ^ (k + 1)) ^ m) := by
      intro α
      rcases (Q ∩ subQ α ∩ Ck).eq_empty_or_nonempty with hemp | ⟨x₀, ⟨hx₀Q, hx₀sub⟩, hx₀Ck⟩
      · rw [hemp, 𝔯              , measure_empty]; exact bot_le
      · let R : ℝ := M * h ^ (k + 1)
        have hR : 0 ≤ R := mul_nonneg hM (pow_nonneg hh.le _)
        have himg_sub : f '' (Q ∩ subQ α ∩ Ck) ⊆
            𝒬.pi        (fun j => Set.Icc (f x₀ j - R) (f x₀ j + R)) := by
          rintro _ ⟨y, ⟨⟨hyQ, hysub⟩, _⟩, rfl⟩ j _
          have hdist : ‖y - x₀‖ ≤ h := by
            rw [pi_norm_le_iff_of_nonneg hh.le]
            intro i
            have hyi := hysub i (𝒵            i)
            have hxi := hx₀sub i (𝒵            i)
            dsimp only at hyi hxi
            rw [Pi.sub_apply, 𝒯               , abs_le]
            constructor <;> linarith [hyi.1, hyi.2, hxi.1, hxi.2]
          have hfbound : ‖f y - f x₀‖ ≤ R := by
            calc ‖f y - f x₀‖ ≤ M * ‖y - x₀‖ ^ (k + 1) :=
                  norm_sub_le_of_iteratedFDeriv_eq_zero hU hf hQ_conv hQU k hM hbound hx₀Q hx₀Ck.2 y hyQ
              _ ≤ M * h ^ (k + 1) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist _) hM
          have hj := norm_le_pi_norm (f y - f x₀) j
          have habs : |f y j - f x₀ j| ≤ R := by
            simpa [Pi.sub_apply, 𝒯               ] using hj.trans hfbound
          exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
        calc volume (f '' (Q ∩ subQ α ∩ Ck))
            ≤ volume (𝒬.pi        (fun j => Set.Icc (f x₀ j - R) (f x₀ j + R))) :=
              measure_mono himg_sub
          _ = ∏ _j : Fin m, 𝓊              ((f x₀ _j + R) - (f x₀ _j - R)) := by
              rw [𝒥                      , 𝓆                          ]
              congr 1; ext j; exact Ļ              
          _ = 𝓊              ((2 * R) ^ m) := by
              have : ∀ j : Fin m, (f x₀ j + R) - (f x₀ j - R) = 2 * R := fun j => by ring
              simp only [this, 𝔛                , 𝓖               , 𝓓               ]
              rw [← 𝕊                  (by linarith)]
          _ = 𝓊              ((2 * M * h ^ (k + 1)) ^ m) := by
              congr 1; ring
    have hUnion : f '' (Q ∩ Ck) ⊆ ⋃ α : Fin k → Fin N, f '' (Q ∩ subQ α ∩ Ck) := by
      rintro y ⟨x, ⟨hxQ, hxCk⟩, rfl⟩
      obtain ⟨α, hα⟩ := 𝒪.mp              (hcover hxQ)
      exact 𝒪.mpr              ⟨α, x, ⟨⟨hxQ, hα⟩, hxCk⟩, rfl⟩
    calc volume (f '' (Q ∩ Ck))
        ≤ volume (⋃ α : Fin k → Fin N, f '' (Q ∩ subQ α ∩ Ck)) := measure_mono hUnion
      _ ≤ ∑ α : Fin k → Fin N, volume (f '' (Q ∩ subQ α ∩ Ck)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _α : Fin k → Fin N, 𝓊              ((2 * M * h ^ (k + 1)) ^ m) :=
          𝓛                 fun α _ => hsub_vol α
      _ = 𝓊              ((N : ℝ) ^ k * (2 * M * h ^ (k + 1)) ^ m) := by
          simp only [𝓻               , 𝓖               , 𝕖               , 𝓓               ,
            nsmul_eq_mul]
          rw [Nat.cast_pow, 𝖚                  (pow_nonneg hNpos.le _),
              𝕊                  hNpos.le, 𝖙                     ]
  have hzero : volume (f '' (Q ∩ Ck)) ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · exact le_top
    have hεreal : 0 < ε.toReal := 𝖗                  hε.ne' hεtop
    let C₀ : ℝ := (2 * M * L ^ (k + 1)) ^ m
    have hC₀ : 0 ≤ C₀ := pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) (pow_nonneg hL.le _)) _
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C₀ / ε.toReal))
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
      exact_mod_cast this.le
    have hNpos : (0 : ℝ) < N := 𝔤.mpr            hN1
    have hNbig : C₀ / ε.toReal < N := (le_max_right _ _).trans_lt hN
    have hstep_le : (N : ℝ) ^ k * (2 * M * (L / N) ^ (k + 1)) ^ m ≤ C₀ / (N : ℝ) := by
      have hrw : (2 * M * (L / N) ^ (k + 1)) ^ m = C₀ / (N : ℝ) ^ ((k + 1) * m) := by
        rw [div_pow, ← mul_div_assoc, div_pow, ← pow_mul]
      rw [hrw, mul_div_assoc']
      have hpow_ge : (N : ℝ) ^ (k + 1) ≤ (N : ℝ) ^ ((k + 1) * m) := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        exact pow_le_pow_right₀ h1 (Nat.le_mul_of_pos_right (k + 1) hm)
      have hNpow_pos : 0 < (N : ℝ) ^ ((k + 1) * m) := pow_pos hNpos _
      rw [div_le_div_iff₀ hNpow_pos hNpos]
      calc (N : ℝ) ^ k * C₀ * (N : ℝ) = C₀ * (N : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ C₀ * (N : ℝ) ^ ((k + 1) * m) := mul_le_mul_of_nonneg_left hpow_ge hC₀
    have hlt_eps : C₀ / (N : ℝ) ≤ ε.toReal := by
      rw [div_le_iff₀ hNpos]
      have := (div_lt_iff₀ hεreal).mp hNbig
      linarith
    calc volume (f '' (Q ∩ Ck))
        ≤ 𝓊              ((N : ℝ) ^ k * (2 * M * (L / N) ^ (k + 1)) ^ m) := hN_bound N hN1
      _ ≤ 𝓊              ε.toReal := 𝖛                        (hstep_le.trans hlt_eps)
      _ = ε := 𝖘                     hεtop
  exact le_antisymm hzero bot_le

/-- Every open set `U ⊆ (Fin k → ℝ)` is a countable union of closed cubes `Π i, [c i, c i + L]`
with `L > 0` contained in `U`. -/
lemma exists_countable_cube_cover {k : ℕ} {U : Set (Fin k → ℝ)} (hU : IsOpen U) :
    ∃ (ι : Type) (_ : Countable ι) (c : ι → Fin k → ℝ) (L : ι → ℝ),
      (∀ t, 0 < L t) ∧
      (∀ t, 𝒬.pi        (fun i => Set.Icc (c t i) (c t i + L t)) ⊆ U) ∧
      U = ⋃ t, 𝒬.pi        (fun i => Set.Icc (c t i) (c t i + L t)) := by
  let ι := {p : (Fin k → ℚ) × ℕ //
    𝒬.pi        (fun i => Set.Icc ((p.1 i : ℝ)) ((p.1 i : ℝ) + 1 / ((p.2 : ℝ) + 1))) ⊆ U}
  refine ⟨ι, inferInstance, fun t i => (t.1.1 i : ℝ), fun t => 1 / ((t.1.2 : ℝ) + 1),
    fun t => by positivity, fun t => t.2, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
    have hL : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hL_lt : 1 / ((n : ℝ) + 1) < r / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hnr : 2 < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
      nlinarith
    have hq_ex : ∀ i : Fin k, ∃ q : ℚ,
        x i - 1 / ((n : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < x i := fun i =>
      exists_rat_btwn (by linarith)
    choose q hq using hq_ex
    have hsub : 𝒬.pi        (fun i => Set.Icc ((q i : ℝ)) ((q i : ℝ) + 1 / ((n : ℝ) + 1))) ⊆ U := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
      intro i
      have hyi := hy i (𝒵            i)
      dsimp only at hyi
      have hqi := hq i
      rw [Pi.sub_apply, 𝒯               , abs_lt]
      constructor <;> linarith [hyi.1, hyi.2, hqi.1, hqi.2]
    refine 𝒪.mpr              ⟨⟨(q, n), hsub⟩, fun i _ => ?_⟩
    have hqi := hq i
    exact ⟨hqi.2.le, by linarith⟩
  · intro hx
    obtain ⟨t, ht⟩ := 𝒪.mp              hx
    exact t.2 ht

/-- If a nonzero continuous multilinear map `A : (Fin (r + 1) → Fin k → ℝ) →L[ℝ] (Fin m → ℝ)`
is nonzero, then there exist `a : Fin k`, `v : Fin r → Fin k → ℝ`, and `b : Fin m` such that
`A (Fin.cons (Pi.single a 1) v) b ≠ 0`. -/
lemma exists_basis_apply_ne_zero {k m r : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => Fin k → ℝ) (Fin m → ℝ))
    (hA : A ≠ 0) :
    ∃ (a : Fin k) (v : Fin r → Fin k → ℝ) (b : Fin m),
      A (Fin.cons (Pi.single a 1) v) b ≠ 0 := by
  by_contra h
  push Not at h
  apply hA
  ext w b
  have hw0 : w 0 = ∑ a : Fin k, w 0 a • Pi.single a (1 : ℝ) := by
    ext i
    simp [𝓧               , Pi.single_apply]
  have hcons : w = Fin.cons (w 0) (fun j => w j.succ) := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro j'; simp
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    A.toLinearMap (Fin.cons 0 (fun j => w j.succ)) 0
  have hL : ∀ u : Fin k → ℝ, A (Fin.cons u (fun j => w j.succ)) = L u := by
    intro u
    change A (Fin.cons u (fun j => w j.succ)) =
      A (𝒶               (Fin.cons (0 : Fin k → ℝ) (fun j => w j.succ)) 0 u)
    congr 1
    funext j
    refine Fin.cases ?_ ?_ j <;> simp
  rw [hcons, hw0, hL, map_sum, 𝓧               ]
  have hterm : ∀ a : Fin k, L (w 0 a • Pi.single a (1 : ℝ)) b = 0 := by
    intro a
    rw [map_smul, Pi.smul_apply, smul_eq_mul, ← hL, h, mul_zero]
  simp [hterm]

/-- **Sard's Theorem** for `C^∞` maps `f : U ⊆ (Fin k → ℝ) → (Fin m → ℝ)`:
the set of critical values has Lebesgue measure zero in `Fin m → ℝ`. -/
theorem sard_theorem :
    ∀ (k m : ℕ) (U : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → (Fin m → ℝ)),
      IsOpen U → ContDiffOn ℝ (⊤ : ℕ∞) f U →
      volume (f '' {x ∈ U | ¬ 𝒦                   (fderiv ℝ f x)}) = 0 := by
  intro k
  induction k with
  | zero =>
    intro m U f _ _
    cases m with
    | zero =>
      have hemp : {x ∈ U | ¬ 𝒦                   (fderiv ℝ f x)} = ∅ := by
        ext x
        simp only [𝕪                , 𝔉                      , iff_false, not_and, not_not]
        intro _ y
        exact ⟨0, Subsingleton.elim _ _⟩
      rw [hemp, 𝔯              , measure_empty]
    | succ m' =>
      have hsub : (f '' {x ∈ U | ¬ 𝒦                   (fderiv ℝ f x)}).Subsingleton := by
        rintro _ ⟨x₁, _, rfl⟩ _ ⟨x₂, _, rfl⟩
        rw [Subsingleton.elim x₁ x₂]
      rcases hsub.eq_empty_or_singleton with hemp | ⟨y, hy⟩
      · rw [hemp, measure_empty]
      · rw [hy]
        have hsing : ({y} : Set (Fin (m' + 1) → ℝ)) = 𝒬.pi        (fun j => {y j}) := by
          ext z; simp [funext_iff]
        rw [hsing, 𝒥                      , 𝓆                          ]
        simp
  | succ k' ih =>
    intro m U f hU hf
    cases m with
    | zero =>
      have hemp : {x ∈ U | ¬ 𝒦                   (fderiv ℝ f x)} = ∅ := by
        ext x
        simp only [𝕪                , 𝔉                      , iff_false, not_and, not_not]
        intro _ y
        exact ⟨0, Subsingleton.elim _ _⟩
      rw [hemp, 𝔯              , measure_empty]
    | succ m' =>
      by_cases hkm : k' + 1 ≤ m' + 1
      · let π : (Fin (m' + 1) → ℝ) →L[ℝ] (Fin (k' + 1) → ℝ) :=
          ContinuousLinearMap.pi fun i =>
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m' + 1) => ℝ) (Fin.castLE hkm i)
        let F : (Fin (m' + 1) → ℝ) → (Fin (m' + 1) → ℝ) := f ∘ π
        let C : Set (Fin (k' + 1) → ℝ) := {x ∈ U | ¬ 𝒦                   (fderiv ℝ f x)}
        let S : Set (Fin (m' + 1) → ℝ) := π ⁻¹' C
        have himg : f '' C ⊆ F '' S := by
          rintro _ ⟨x, hx, rfl⟩
          let z : Fin (m' + 1) → ℝ := fun j => if hj : j.1 < k' + 1 then x ⟨j.1, hj⟩ else 0
          have hπz : π z = x := by
            ext i
            dsimp only [π, z, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Fin.castLE]
            rw [dif_pos i.isLt]
          exact ⟨z, by simpa [S, hπz] using hx, by simp [F, hπz]⟩
        have hF_deriv : ∀ z ∈ S, HasFDerivWithinAt F ((fderiv ℝ f (π z)).comp π) S z := by
          intro z hz
          have hf_at : DifferentiableAt ℝ f (π z) :=
            (hf.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)
          exact (hf_at.hasFDerivAt.comp z π.hasFDerivAt).hasFDerivWithinAt
        have hF_det : ∀ z ∈ S, ((fderiv ℝ f (π z)).comp π).det = 0 := by
          intro z hz
          have hnot_surj : ¬ 𝒦                   ((fderiv ℝ f (π z)).comp π) := by
            intro hsurj
            exact hz.2 fun y => let ⟨w, hw⟩ := hsurj y; ⟨π w, hw⟩
          have hnot_bij : ¬ 𝒹                  (((fderiv ℝ f (π z)).comp π).toLinearMap) :=
            fun hbij => hnot_surj hbij.2
          rw [ContinuousLinearMap.det]
          exact linearMap_det_eq_zero_of_not_bijective _ hnot_bij
        have hzero : volume (F '' S) = 0 :=
          𝖅                                                               volume hF_deriv hF_det
        exact measure_mono_null himg hzero
      · let C : Set (Fin (k' + 1) → ℝ) := {x ∈ U | ¬ 𝒦                   (fderiv ℝ f x)}
        let Cr : ℕ → Set (Fin (k' + 1) → ℝ) := fun r =>
          {x ∈ U | ∀ j, 1 ≤ j → j ≤ r → iteratedFDeriv ℝ j f x = 0}
        -- Step A: `volume (f '' (C \ Cr 1)) = 0`.
        have hStepA : volume (f '' (C \ Cr 1)) = 0 := by
          have hloc : ∀ x ∈ C \ Cr 1, ∃ V : Set (Fin (k' + 1) → ℝ),
              IsOpen V ∧ x ∈ V ∧ volume (f '' (V ∩ C)) = 0 := by
            intro x ⟨hxC, hxnot1⟩
            have hfd_ne : fderiv ℝ f x ≠ 0 := by
              intro h0
              apply hxnot1
              refine ⟨hxC.1, fun j hj1 hjle => ?_⟩
              have hj : j = 1 := le_antisymm hjle hj1
              subst hj
              ext v b
              have : iteratedFDeriv ℝ 1 f x v = fderiv ℝ f x (v 0) :=
                iteratedFDeriv_one_apply (f := f) (x := x) v
              simp [this, h0]
            obtain ⟨a, b, hab⟩ : ∃ (a : Fin (k' + 1)) (b : Fin (m' + 1)),
                fderiv ℝ f x (Pi.single a 1) b ≠ 0 := by
              by_contra hall
              push Not at hall
              apply hfd_ne
              ext v b
              have hv : v = ∑ a : Fin (k' + 1), v a • Pi.single a (1 : ℝ) := by
                ext i; simp [𝓧               , Pi.single_apply]
              rw [hv, map_sum]
              simp [𝓧               , map_smul, hall]
            let w : (Fin (k' + 1) → ℝ) → ℝ := fun z => f z b
            have hw_smooth : ContDiffOn ℝ (⊤ : ℕ∞) w U :=
              (contDiff_apply ℝ ℝ b).comp_contDiffOn hf
            have hwa : fderiv ℝ w x (Pi.single a 1) ≠ 0 := by
              have hf_diff : DifferentiableAt ℝ f x :=
                (hf.contDiffAt (hU.mem_nhds hxC.1)).differentiableAt (by simp)
              let projB : (Fin (m' + 1) → ℝ) →L[ℝ] ℝ :=
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m' + 1) => ℝ) b
              have hdw : HasFDerivAt w (projB.comp (fderiv ℝ f x)) x :=
                projB.hasFDerivAt.comp x hf_diff.hasFDerivAt
              rw [hdw.fderiv]
              exact hab
            obtain ⟨hh_smooth, hh_bij⟩ := bijective_fderiv_update_coord hU hw_smooth hxC.1 a hwa
            let h : (Fin (k' + 1) → ℝ) → (Fin (k' + 1) → ℝ) := fun z => 𝒶               z a (f z b)
            obtain ⟨V, W, g, hVopen, hxV, hVU, hWopen, _, hg_smooth, hfg, hgf⟩ :=
              local_diffeo_of_bijective hU hh_smooth hxC.1 hh_bij
            obtain ⟨ρ, hρ, hBsub⟩ := Metric.isOpen_iff.mp hVopen x hxV
            let B : Set (Fin (k' + 1) → ℝ) := Metric.closedBall x (ρ / 2)
            have hBV : B ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hBsub
            have hBU : B ⊆ U := hBV.trans hVU
            have hK_compact : IsCompact (B ∩ C) :=
              isCompact_inter_crit hU hf (isCompact_closedBall x (ρ / 2)) hBU
            have hK_img_meas : MeasurableSet (f '' (B ∩ C)) :=
              (hK_compact.image_of_continuousOn
                (hf.continuousOn.mono (inter_subset_left.trans hBU))).isClosed.measurableSet
            let eM := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) b
            have hmp : MeasurePreserving eM volume (volume.prod volume) := by
              rw [𝒥                      , 𝒥                      ]
              exact 𝓍                                             
                (fun _ : Fin (m' + 1) => (volume : Measure ℝ)) b
            have hvol_eq : volume (f '' (B ∩ C)) =
                ∫⁻ t : ℝ, volume {u : Fin m' → ℝ | b.insertNth (α := fun _ => ℝ) t u ∈ f '' (B ∩ C)} := by
              have hpre : eM ⁻¹' (eM '' (f '' (B ∩ C))) = f '' (B ∩ C) :=
                eM.preimage_image _
              have hmeas_img : MeasurableSet (eM '' (f '' (B ∩ C))) :=
                (eM.measurableSet_image).mpr hK_img_meas
              conv_lhs => rw [← hpre]
              rw [hmp.measure_preimage hmeas_img.nullMeasurableSet,
                  𝕘                                hmeas_img]
              refine lintegral_congr fun t => ?_
              congr 1; ext u
              have hsymm : eM.symm (t, u) = b.insertNth (α := fun _ => ℝ) t u := rfl
              constructor
              · intro hu
                have h1 : (t, u) ∈ eM '' (f '' (B ∩ C)) := hu
                rcases h1 with ⟨y, hy, hyu⟩
                have hy_eq : y = b.insertNth (α := fun _ => ℝ) t u := by
                  rw [← hsymm, ← hyu, eM.symm_apply_apply]
                change b.insertNth (α := fun _ => ℝ) t u ∈ f '' (B ∩ C)
                rwa [← hy_eq]
              · intro hu
                change (t, u) ∈ eM '' (f '' (B ∩ C))
                refine ⟨b.insertNth (α := fun _ => ℝ) t u, hu, ?_⟩
                rw [← hsymm, eM.apply_symm_apply]
            have hslice_zero : ∀ t : ℝ,
                volume {u : Fin m' → ℝ | b.insertNth (α := fun _ => ℝ) t u ∈ f '' (B ∩ C)} = 0 := by
              intro t
              let insA : (Fin k' → ℝ) → (Fin (k' + 1) → ℝ) := a.insertNth (α := fun _ => ℝ) t
              let remB : (Fin (m' + 1) → ℝ) → (Fin m' → ℝ) := fun y j => y (b.succAbove j)
              let Wt : Set (Fin k' → ℝ) := insA ⁻¹' W
              let gt : (Fin k' → ℝ) → (Fin m' → ℝ) := fun s => remB (f (g (insA s)))
              have hinsA_smooth : ContDiff ℝ (⊤ : ℕ∞) insA := by
                rw [contDiff_pi]
                intro i
                by_cases hia : i = a
                · subst hia; simpa [insA] using contDiff_const
                · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hia
                  simpa [insA] using contDiff_apply ℝ ℝ j
              have hremB_smooth : ContDiff ℝ (⊤ : ℕ∞) remB :=
                contDiff_pi.mpr fun j => contDiff_apply ℝ ℝ (b.succAbove j)
              have hWt_open : IsOpen Wt := hWopen.preimage hinsA_smooth.continuous
              have hgt_smooth : ContDiffOn ℝ (⊤ : ℕ∞) gt Wt := by
                have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ insA) Wt :=
                  hg_smooth.comp hinsA_smooth.contDiffOn (fun s hs => hs)
                have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ (g ∘ insA)) Wt :=
                  hf.comp h1 (fun s hs => hVU (hgf _ hs).1)
                exact hremB_smooth.comp_contDiffOn h2
              have hsub_crit : {u : Fin m' → ℝ | b.insertNth (α := fun _ => ℝ) t u ∈ f '' (B ∩ C)} ⊆
                  gt '' {s ∈ Wt | ¬ 𝒦                   (fderiv ℝ gt s)} := by
                rintro u ⟨z, ⟨hzB, hzC⟩, hfz⟩
                have hzV : z ∈ V := hBV hzB
                have hhzW : h z ∈ W := (hfg z hzV).1
                have hhz_a : h z a = t := by
                  have h1 : h z a = f z b := by simp [h]
                  rw [h1, hfz, Fin.insertNth_apply_same]
                let s : Fin k' → ℝ := fun j => h z (a.succAbove j)
                have hins_s : insA s = h z := by
                  ext i
                  by_cases hia : i = a
                  · subst hia; simp [insA, hhz_a]
                  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hia
                    simp [insA, s]
                have hsWt : s ∈ Wt := by simpa [Wt, hins_s] using hhzW
                have hg_ins : g (insA s) = z := by rw [hins_s]; exact (hfg z hzV).2
                have hgt_s : gt s = u := by
                  ext j
                  simp [gt, remB, hg_ins, hfz]
                refine ⟨s, ⟨hsWt, ?_⟩, hgt_s⟩
                intro hsurj_gt
                apply hzC.2
                have hfg_b : ∀ y ∈ W, f (g y) b = y a := by
                  intro y hy
                  have h1 := (hgf y hy).2
                  have h2 := congr_fun h1 a
                  simpa [h] using h2
                let y₀ : Fin (k' + 1) → ℝ := h z
                have hy₀W : y₀ ∈ W := hhzW
                have hg_diff : DifferentiableAt ℝ g y₀ :=
                  (hg_smooth.contDiffAt (hWopen.mem_nhds hy₀W)).differentiableAt (by simp)
                have hf_diff : DifferentiableAt ℝ f z :=
                  (hf.contDiffAt (hU.mem_nhds hzC.1)).differentiableAt (by simp)
                have hFg_diff : HasFDerivAt (fun y => f (g y))
                    ((fderiv ℝ f z).comp (fderiv ℝ g y₀)) y₀ := by
                  have hgz : g y₀ = z := (hfg z hzV).2
                  have hfd_f : HasFDerivAt f (fderiv ℝ f z) (g y₀) := by
                    rw [hgz]; exact hf_diff.hasFDerivAt
                  exact hfd_f.comp y₀ hg_diff.hasFDerivAt
                have hFg_b_deriv : ∀ v : Fin (k' + 1) → ℝ,
                    ((fderiv ℝ f z).comp (fderiv ℝ g y₀)) v b = v a := by
                  intro v
                  have hev : (fun y => f (g y) b) =ᶠ[𝓝 y₀] (fun y => y a) := by
                    filter_upwards [hWopen.mem_nhds hy₀W] with y hy
                    exact hfg_b y hy
                  let projB : (Fin (m' + 1) → ℝ) →L[ℝ] ℝ :=
                    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m' + 1) => ℝ) b
                  have h1 : HasFDerivAt (fun y => f (g y) b)
                      (projB.comp ((fderiv ℝ f z).comp (fderiv ℝ g y₀))) y₀ :=
                    projB.hasFDerivAt.comp y₀ hFg_diff
                  have h2 : HasFDerivAt (fun y : Fin (k' + 1) → ℝ => y a)
                      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k' + 1) => ℝ) a) y₀ :=
                    hasFDerivAt_pi_coord a y₀
                  have heq := (h1.congr_of_eventuallyEq hev.symm).unique h2
                  exact congr_arg (fun L => L v) heq
                let insA0 : (Fin k' → ℝ) →L[ℝ] (Fin (k' + 1) → ℝ) :=
                  LinearMap.toContinuousLinearMap
                    { toFun := a.insertNth (α := fun _ => ℝ) 0
                      map_add' := fun u₁ u₂ => by
                        ext i
                        by_cases hia : i = a
                        · subst hia; simp
                        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hia; simp
                      map_smul' := fun c u => by
                        ext i
                        by_cases hia : i = a
                        · subst hia; simp
                        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hia; simp }
                have hinsA_deriv' : HasFDerivAt insA insA0 s := by
                  have hinsA_eq : insA = fun u => a.insertNth (α := fun _ => ℝ) t 0 + insA0 u := by
                    ext u i
                    by_cases hia : i = a
                    · subst hia; simp [insA, insA0]
                    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hia; simp [insA, insA0]
                  rw [hinsA_eq]
                  simpa using (hasFDerivAt_const (a.insertNth (α := fun _ => ℝ) t 0) s).add insA0.hasFDerivAt
                let remB_clm : (Fin (m' + 1) → ℝ) →L[ℝ] (Fin m' → ℝ) :=
                  ContinuousLinearMap.pi fun j =>
                    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m' + 1) => ℝ) (b.succAbove j)
                have hgt_deriv : HasFDerivAt gt
                    (remB_clm.comp (((fderiv ℝ f z).comp (fderiv ℝ g y₀)).comp insA0)) s := by
                  have hFg_at : HasFDerivAt (fun y => f (g y))
                      ((fderiv ℝ f z).comp (fderiv ℝ g y₀)) (insA s) := by
                    rw [hins_s]; exact hFg_diff
                  exact remB_clm.hasFDerivAt.comp s (hFg_at.comp s hinsA_deriv')
                have hgt_fd : fderiv ℝ gt s =
                    remB_clm.comp (((fderiv ℝ f z).comp (fderiv ℝ g y₀)).comp insA0) :=
                  hgt_deriv.fderiv
                intro target
                let c0 : ℝ := target b
                let ea : Fin (k' + 1) → ℝ := Pi.single a 1
                let remTarget : Fin m' → ℝ :=
                  remB (target - c0 • ((fderiv ℝ f z).comp (fderiv ℝ g y₀)) ea)
                obtain ⟨w0, hw0⟩ := hsurj_gt remTarget
                let v : Fin (k' + 1) → ℝ := c0 • ea + insA0 w0
                refine ⟨fderiv ℝ g y₀ v, ?_⟩
                change ((fderiv ℝ f z).comp (fderiv ℝ g y₀)) v = target
                ext i
                by_cases hib : i = b
                · subst hib
                  rw [hFg_b_deriv]
                  have hins0_a : insA0 w0 a = 0 := by simp [insA0]
                  simp [v, ea, hins0_a, c0]
                · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hib
                  have h1 : (((fderiv ℝ f z).comp (fderiv ℝ g y₀)) (insA0 w0)) (b.succAbove j) =
                      remTarget j := by
                    have := congr_fun hw0 j
                    simpa [hgt_fd, remB_clm] using this
                  simp only [v, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1,
                    remTarget, remB, Pi.sub_apply]
                  ring
              exact measure_mono_null hsub_crit (ih m' Wt gt hWt_open hgt_smooth)
            have hball_vol : volume (f '' (Metric.ball x (ρ / 2) ∩ C)) = 0 := by
              have hsub : f '' (Metric.ball x (ρ / 2) ∩ C) ⊆ f '' (B ∩ C) :=
                Set.image_mono (Set.inter_subset_inter_left C Metric.ball_subset_closedBall)
              have h0 : volume (f '' (B ∩ C)) = 0 := by
                rw [hvol_eq]
                simp_rw [hslice_zero]
                simp
              exact measure_mono_null hsub h0
            exact ⟨Metric.ball x (ρ / 2), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), hball_vol⟩
          choose V hVopen hxV hVvol using hloc
          let ι := {x // x ∈ C \ Cr 1}
          obtain ⟨T, hTcount, hTcov⟩ :=
            TopologicalSpace.isOpen_iUnion_countable (fun p : ι => V p.1 p.2) (fun p => hVopen p.1 p.2)
          have hsub : f '' (C \ Cr 1) ⊆ ⋃ p ∈ T, f '' (V p.1 p.2 ∩ C) := by
            rintro _ ⟨x, hx, rfl⟩
            have hxU : x ∈ ⋃ p : ι, V p.1 p.2 := 𝒪.mpr              ⟨⟨x, hx⟩, hxV x hx⟩
            rw [← hTcov] at hxU
            obtain ⟨p, hpT, hxp⟩ := Set.mem_iUnion₂.mp hxU
            exact Set.mem_iUnion₂.mpr ⟨p, hpT, x, ⟨hxp, hx.1⟩, rfl⟩
          exact measure_mono_null hsub (measure_biUnion_null_iff hTcount |>.mpr fun p _ => hVvol p.1 p.2)
        -- Step B: For every `r ≥ 1`, `volume (f '' (Cr r \ Cr (r + 1))) = 0`.
        have hStepB : ∀ r : ℕ, 1 ≤ r → volume (f '' (Cr r \ Cr (r + 1))) = 0 := by
          intro r hr
          have hloc : ∀ x ∈ Cr r \ Cr (r + 1), ∃ V : Set (Fin (k' + 1) → ℝ),
              IsOpen V ∧ x ∈ V ∧ volume (f '' (V ∩ Cr r)) = 0 := by
            intro x ⟨hxCr, hxnot⟩
            have hne : iteratedFDeriv ℝ (r + 1) f x ≠ 0 := by
              intro h0
              apply hxnot
              refine ⟨hxCr.1, fun j hj1 hjle => ?_⟩
              rcases Nat.lt_or_eq_of_le hjle with hlt | rfl
              · exact hxCr.2 j hj1 (𝔍.mp               hlt)
              · exact h0
            obtain ⟨a, v, b, hab⟩ := exists_basis_apply_ne_zero (iteratedFDeriv ℝ (r + 1) f x) hne
            let w : (Fin (k' + 1) → ℝ) → ℝ := fun z => iteratedFDeriv ℝ r f z v b
            let projB : (Fin (m' + 1) → ℝ) →L[ℝ] ℝ :=
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m' + 1) => ℝ) b
            let evalV : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin (k' + 1) → ℝ) (Fin (m' + 1) → ℝ) →L[ℝ]
                (Fin (m' + 1) → ℝ) :=
              ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Fin (k' + 1) → ℝ) (Fin (m' + 1) → ℝ) v
            let eval_vb : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin (k' + 1) → ℝ) (Fin (m' + 1) → ℝ) →L[ℝ] ℝ :=
              projB.comp evalV
            have hw_smooth : ContDiffOn ℝ (⊤ : ℕ∞) w U := by
              have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ r f) U := by
                intro z hz
                have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + (r : ℕ) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
                  norm_cast
                exact ((hf.contDiffAt (hU.mem_nhds hz)).iteratedFDeriv_right hle).contDiffWithinAt
              exact eval_vb.contDiff.comp_contDiffOn h1
            have hwa : fderiv ℝ w x (Pi.single a 1) ≠ 0 := by
              have hdiff_r : DifferentiableAt ℝ (iteratedFDeriv ℝ r f) x :=
                ((hf.contDiffAt (hU.mem_nhds hxCr.1)).iteratedFDeriv_right (m := (1 : ℕ))
                  (by simpa using nat_add_le_infty 1 r)).differentiableAt (by simp)
              have hdw : HasFDerivAt w (eval_vb.comp (fderiv ℝ (iteratedFDeriv ℝ r f) x)) x :=
                eval_vb.hasFDerivAt.comp x hdiff_r.hasFDerivAt
              rw [hdw.fderiv]
              change (fderiv ℝ (iteratedFDeriv ℝ r f) x (Pi.single a 1)) v b ≠ 0
              rw [fderiv_iteratedFDeriv]
              exact hab
            obtain ⟨hh_smooth, hh_bij⟩ := bijective_fderiv_update_coord hU hw_smooth hxCr.1 a hwa
            let h : (Fin (k' + 1) → ℝ) → (Fin (k' + 1) → ℝ) := fun z => 𝒶               z a (w z)
            obtain ⟨V, W, g, hVopen, hxV, hVU, hWopen, _, hg_smooth, hfg, hgf⟩ :=
              local_diffeo_of_bijective hU hh_smooth hxCr.1 hh_bij
            let insA : (Fin k' → ℝ) → (Fin (k' + 1) → ℝ) := a.insertNth (α := fun _ => ℝ) 0
            let W' : Set (Fin k' → ℝ) := insA ⁻¹' W
            let φ : (Fin k' → ℝ) → (Fin (m' + 1) → ℝ) := fun s => f (g (insA s))
            have hinsA_smooth : ContDiff ℝ (⊤ : ℕ∞) insA := by
              rw [contDiff_pi]
              intro i
              by_cases hia : i = a
              · subst hia; simpa [insA] using contDiff_const
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hia
                simpa [insA] using contDiff_apply ℝ ℝ j
            have hW'_open : IsOpen W' := hWopen.preimage hinsA_smooth.continuous
            have hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ W' :=
              hf.comp (hg_smooth.comp hinsA_smooth.contDiffOn fun _ hs => hs)
                fun _ hs => hVU (hgf _ hs).1
            have hsub : f '' (V ∩ Cr r) ⊆ φ '' {s ∈ W' | ¬ 𝒦                   (fderiv ℝ φ s)} := by
              rintro _ ⟨z, ⟨hzV, hzCr⟩, rfl⟩
              have hwz : w z = 0 := by simp [w, hzCr.2 r hr le_rfl]
              have hhz_a : h z a = 0 := by simp [h, hwz]
              let s : Fin k' → ℝ := fun j => h z (a.succAbove j)
              have hins_s : insA s = h z := by
                ext i
                by_cases hia : i = a
                · subst hia; simp [insA, hhz_a]
                · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hia
                  simp [insA, s]
              have hsW' : s ∈ W' := by simpa [W', hins_s] using (hfg z hzV).1
              have hg_ins : g (insA s) = z := by rw [hins_s]; exact (hfg z hzV).2
              refine ⟨s, ⟨hsW', ?_⟩, by simp [φ, hg_ins]⟩
              have hfd_z : fderiv ℝ f z = 0 := by
                ext u
                have h1 := hzCr.2 1 le_rfl hr
                have h2 : iteratedFDeriv ℝ 1 f z (fun _ => u) = fderiv ℝ f z u :=
                  iteratedFDeriv_one_apply _
                rw [← h2, h1]; rfl
              have hdiff_gins : DifferentiableAt ℝ (fun t => g (insA t)) s :=
                ((hg_smooth.comp hinsA_smooth.contDiffOn fun _ ht => ht).contDiffAt
                  (hW'_open.mem_nhds hsW')).differentiableAt (by simp)
              have hdiff_f : DifferentiableAt ℝ f (g (insA s)) :=
                (hf.contDiffAt (hU.mem_nhds (by rw [hg_ins]; exact hzCr.1))).differentiableAt (by simp)
              have hfd_φ : fderiv ℝ φ s = 0 := by
                change fderiv ℝ (f ∘ fun t => g (insA t)) s = 0
                rw [(hdiff_f.hasFDerivAt.comp s hdiff_gins.hasFDerivAt).fderiv, hg_ins, hfd_z,
                    ContinuousLinearMap.zero_comp]
              intro hsurj
              obtain ⟨u, hu⟩ := hsurj (fun _ => (1 : ℝ))
              rw [hfd_φ] at hu
              have h01 := congr_fun hu 0
              norm_num at h01
            exact ⟨V, hVopen, hxV, measure_mono_null hsub (ih (m' + 1) W' φ hW'_open hφ_smooth)⟩
          choose V hVopen hxV hVvol using hloc
          let ι := {x // x ∈ Cr r \ Cr (r + 1)}
          obtain ⟨T, hTcount, hTcov⟩ :=
            TopologicalSpace.isOpen_iUnion_countable (fun p : ι => V p.1 p.2) (fun p => hVopen p.1 p.2)
          have hsub : f '' (Cr r \ Cr (r + 1)) ⊆ ⋃ p ∈ T, f '' (V p.1 p.2 ∩ Cr r) := by
            rintro _ ⟨x, hx, rfl⟩
            have hxU : x ∈ ⋃ p : ι, V p.1 p.2 := 𝒪.mpr              ⟨⟨x, hx⟩, hxV x hx⟩
            rw [← hTcov] at hxU
            obtain ⟨p, hpT, hxp⟩ := Set.mem_iUnion₂.mp hxU
            exact Set.mem_iUnion₂.mpr ⟨p, hpT, x, ⟨hxp, hx.1⟩, rfl⟩
          exact measure_mono_null hsub (measure_biUnion_null_iff hTcount |>.mpr fun p _ => hVvol p.1 p.2)
        -- Step C: `volume (f '' Cr (k' + 1)) = 0` via countable cube cover of `U`.
        have hStepC : volume (f '' Cr (k' + 1)) = 0 := by
          obtain ⟨ι, hcount, c, L, hL, hQsub, hUeq⟩ := exists_countable_cube_cover hU
          have : Countable ι := hcount
          have hsub : f '' Cr (k' + 1) ⊆ ⋃ t : ι,
              f '' (𝒬.pi        (fun i => Set.Icc (c t i) (c t i + L t)) ∩ Cr (k' + 1)) := by
            rintro _ ⟨x, hx, rfl⟩
            have hxU : x ∈ U := hx.1
            rw [hUeq] at hxU
            obtain ⟨t, ht⟩ := 𝒪.mp              hxU
            exact 𝒪.mpr              ⟨t, x, ⟨ht, hx⟩, rfl⟩
          exact measure_mono_null hsub (measure_iUnion_null fun t =>
            volume_image_cube_inter_Ck (𝕸            m') hU hf (c t) (hL t) (hQsub t))
        -- Combine Steps A, B, C:
        have hdecomp : C ⊆ (C \ Cr 1) ∪ (⋃ r ∈ 𝔩          1 (k' + 1), Cr r \ Cr (r + 1)) ∪ Cr (k' + 1) := by
          intro x hxC
          by_cases h1 : x ∈ Cr 1
          · by_cases hk : x ∈ Cr (k' + 1)
            · exact Or.inr hk
            · left; right
              have hex : ∃ r, 1 ≤ r ∧ r < k' + 1 ∧ x ∈ Cr r ∧ x ∉ Cr (r + 1) := by
                by_contra hnone
                push Not at hnone
                have hall : ∀ r, 1 ≤ r → r ≤ k' + 1 → x ∈ Cr r := by
                  intro r hr1 hrk
                  induction r with
                  | zero => omega
                  | succ r' ihr =>
                    rcases Nat.eq_or_lt_of_le hr1 with h1eq | hgt
                    · rw [← h1eq]; exact h1
                    · exact hnone r' (by omega) (by omega) (ihr (by omega) (by omega))
                exact hk (hall (k' + 1) (𝕸            k') le_rfl)
              obtain ⟨r, hr1, hrk, hxr, hxr1⟩ := hex
              exact Set.mem_iUnion₂.mpr ⟨r, 𝕯.mpr              ⟨hr1, hrk⟩, hxr, hxr1⟩
          · left; left; exact ⟨hxC, h1⟩
        have himg_decomp : f '' C ⊆
            f '' (C \ Cr 1) ∪ (⋃ r ∈ 𝔩          1 (k' + 1), f '' (Cr r \ Cr (r + 1))) ∪ f '' Cr (k' + 1) := by
          rintro _ ⟨x, hx, rfl⟩
          rcases hdecomp hx with (hA | hB) | hC
          · exact Or.inl (Or.inl ⟨x, hA, rfl⟩)
          · obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp hB
            exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨r, hr, x, hxr, rfl⟩))
          · exact Or.inr ⟨x, hC, rfl⟩
        have hB_null : volume (⋃ r ∈ 𝔩          1 (k' + 1), f '' (Cr r \ Cr (r + 1))) = 0 :=
          (measure_biUnion_null_iff (ı                      _)).mpr fun r hr =>
            hStepB r (𝕯.mp              hr).1
        have htotal : volume (f '' (C \ Cr 1) ∪
            (⋃ r ∈ 𝔩          1 (k' + 1), f '' (Cr r \ Cr (r + 1))) ∪ f '' Cr (k' + 1)) = 0 :=
          measure_union_null (measure_union_null hStepA hB_null) hStepC
        exact measure_mono_null himg_decomp htotal

/-! ### Helper 5: Polynomial smoothness and simultaneous regular values -/

/-- Evaluation of a multivariate real polynomial is `C^∞`. -/
lemma contDiff_mvPolynomial_eval {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin k → ℝ => 𝒜                 x p) := by
  induction p using 𝓳                         with
  | C r =>
    simpa [𝓈                  ] using contDiff_const
  | add p q hp hq =>
    simpa [map_add] using hp.add hq
  | mul_X p i hp =>
    have hX : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin k → ℝ => 𝒜                 x (𝓚              i)) := by
      simpa [𝓠                  ] using contDiff_apply ℝ ℝ i
    simpa [map_mul] using hp.mul hX

/-- Given `n` real polynomials `f : Fin n → MvPolynomial (Fin k) ℝ` and `δ > 0`, there exists
`ε : Fin n → ℝ` with `0 < ε i < δ` for all `i` such that for EVERY subset `I : Finset (Fin n)`
and EVERY sign assignment `σ : Fin n → Bool`, the signed vector `(± ε i)_{i ∈ I}` is a regular
value of `x ↦ (f i x)_{i ∈ I}`. -/
theorem exists_simultaneous_regular_eps {k n : ℕ}
    (f : Fin n → MvPolynomial (Fin k) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : Fin n → ℝ,
      (∀ i, 0 < ε i ∧ ε i < δ) ∧
      ∀ (I : Finset (Fin n)) (σ : Fin n → Bool) (x : Fin k → ℝ),
        (∀ i ∈ I, 𝒜                 x (f i) = (if σ i then (1 : ℝ) else -1) * ε i) →
        𝒦                   (fderiv ℝ (fun z (i : {j : Fin n // j ∈ I}) => 𝒜                 z (f i.1)) x) := by
  let Box : Set (Fin n → ℝ) := 𝒬.pi        (fun _ => Set.Ioo (0 : ℝ) δ)
  let Bad : Finset (Fin n) → (Fin n → Bool) → Set (Fin n → ℝ) := fun I σ =>
    {ε | ∃ x : Fin k → ℝ,
      (∀ i ∈ I, 𝒜                 x (f i) = (if σ i then (1 : ℝ) else -1) * ε i) ∧
      ¬ 𝒦                   (fderiv ℝ (fun z (i : {j : Fin n // j ∈ I}) => 𝒜                 z (f i.1)) x)}
  have hBad_null : ∀ (I : Finset (Fin n)) (σ : Fin n → Bool), volume (Bad I σ) = 0 := by
    intro I σ
    let S_I := {j : Fin n // j ∈ I}
    let eI : S_I ≃ Fin (𝒷            S_I) := 𝕕                S_I
    let fI : (Fin k → ℝ) → (Fin (𝒷            S_I) → ℝ) :=
      fun z j => 𝒜                 z (f (eI.symm j).1)
    have hfI_smooth : ContDiffOn ℝ (⊤ : ℕ∞) fI 𝒬        :=
      (contDiff_pi.mpr fun j => contDiff_mvPolynomial_eval (f (eI.symm j).1)).contDiffOn
    let CV : Set (Fin (𝒷            S_I) → ℝ) :=
      fI '' {x ∈ 𝒬        | ¬ 𝒦                   (fderiv ℝ fI x)}
    have hCV_null : volume CV = 0 :=
      sard_theorem k (𝒷            S_I) 𝒬        fI isOpen_univ hfI_smooth
    let linE : (S_I → ℝ) ≃L[ℝ] (Fin (𝒷            S_I) → ℝ) :=
      (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) eI).toContinuousLinearEquiv
    let signFlip : (Fin (𝒷            S_I) → ℝ) ≃ᵐ (Fin (𝒷            S_I) → ℝ) :=
      MeasurableEquiv.piCongrRight fun j =>
        if σ (eI.symm j).1 then MeasurableEquiv.refl ℝ else MeasurableEquiv.neg ℝ
    have hsign_mp : MeasurePreserving signFlip volume volume := by
      rw [𝒥                      ]
      refine 𝕿                                  _ _ fun j => ?_
      by_cases hσ : σ (eI.symm j).1
      · simp [hσ]; exact MeasurePreserving.id _
      · simp [hσ]; exact Measure.measurePreserving_neg volume
    let CV_signed : Set (Fin (𝒷            S_I) → ℝ) := signFlip ⁻¹' CV
    have hCV_signed_null : volume CV_signed = 0 := by
      have h1 := hsign_mp.measure_preimage_emb signFlip.measurableEmbedding CV
      rw [h1, hCV_null]
    let eSplit : (Fin n → ℝ) ≃ᵐ (S_I → ℝ) × ({i : Fin n // ¬ (i ∈ I)} → ℝ) :=
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun i => i ∈ I)
    let eFin : (S_I → ℝ) ≃ᵐ (Fin (𝒷            S_I) → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin (𝒷            S_I) => ℝ) eI
    let eTot : (Fin n → ℝ) ≃ᵐ (Fin (𝒷            S_I) → ℝ) × ({i : Fin n // ¬ (i ∈ I)} → ℝ) :=
      eSplit.trans (eFin.prodCongr (MeasurableEquiv.refl _))
    have heSplit_mp : MeasurePreserving eSplit volume (volume.prod volume) := by
      have hFintype : (𝔢                      I) = (Subtype.fintype fun i : Fin n => i ∈ I) :=
        Subsingleton.elim _ _
      rw [𝒥                      , 𝒥                      , 𝒥                      ]
      have hpi_eq : @Measure.pi S_I (fun _ => ℝ) (𝔢                      I) _ (fun _ => volume) =
          @Measure.pi S_I (fun _ => ℝ) (Subtype.fintype fun i : Fin n => i ∈ I) _ (fun _ => volume) :=
        congrArg (fun inst => @Measure.pi S_I (fun _ => ℝ) inst _ (fun _ => volume)) hFintype
      rw [hpi_eq]
      exact 𝕽                                                   
        (fun _ : Fin n => (volume : Measure ℝ)) (fun i => i ∈ I)
    have heFin_mp : MeasurePreserving eFin volume volume := by
      rw [𝒥                      , 𝒥                      ]
      exact 𝕾                                          
        (fun _ : Fin (𝒷            S_I) => (volume : Measure ℝ)) eI
    have heTot_mp : MeasurePreserving eTot volume (volume.prod volume) :=
      (heFin_mp.prod (MeasurePreserving.id _)).comp heSplit_mp
    have hBad_sub : Bad I σ ⊆ eTot ⁻¹' (CV_signed ×ˢ 𝒬       ) := by
      intro ε ⟨x, hx_eq, hx_ns⟩
      refine ⟨?_, trivial⟩
      change signFlip (eTot ε).1 ∈ CV
      refine ⟨x, ⟨𝒵            x, ?_⟩, ?_⟩
      · intro hsurj
        apply hx_ns
        have hf_eq : fI = fun z => linE (fun i : S_I => 𝒜                 z (f i.1)) := by
          ext z j; rfl
        have hdiff : DifferentiableAt ℝ (fun z (i : S_I) => 𝒜                 z (f i.1)) x :=
          (contDiff_pi.mpr fun i : S_I => contDiff_mvPolynomial_eval (f i.1)).differentiable (by simp) x
        have hfd : fderiv ℝ fI x = linE.toContinuousLinearMap.comp
            (fderiv ℝ (fun z (i : S_I) => 𝒜                 z (f i.1)) x) := by
          rw [hf_eq]
          exact (linE.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
        rw [hfd] at hsurj
        intro y
        obtain ⟨v, hv⟩ := hsurj (linE y)
        exact ⟨v, linE.injective hv⟩
      · ext j
        have hjI : (eI.symm j).1 ∈ I := (eI.symm j).2
        have heq_j := hx_eq (eI.symm j).1 hjI
        have htot_j : (eTot ε).1 j = ε (eI.symm j).1 := by
          change (Equiv.piCongrLeft (fun _ => ℝ) eI) (fun i : S_I => ε i.1) j = ε (eI.symm j).1
          simpa using Equiv.piCongrLeft_apply_apply (fun _ => ℝ) eI (fun i : S_I => ε i.1) (eI.symm j)
        have hsf_j : signFlip (eTot ε).1 j =
            (if σ (eI.symm j).1 then (1 : ℝ) else -1) * (eTot ε).1 j := by
          change (if σ (eI.symm j).1 then MeasurableEquiv.refl ℝ else MeasurableEquiv.neg ℝ)
            ((eTot ε).1 j) = _
          by_cases hσ : σ (eI.symm j).1 <;> simp [hσ]
        rw [hsf_j, htot_j]
        exact heq_j
    have hprod_null : (volume.prod volume)
        (CV_signed ×ˢ (𝒬        : Set ({i : Fin n // ¬ (i ∈ I)} → ℝ))) = 0 := by
      rw [Measure.prod_prod, hCV_signed_null, zero_mul]
    have hpre_null : volume (eTot ⁻¹'
        (CV_signed ×ˢ (𝒬        : Set ({i : Fin n // ¬ (i ∈ I)} → ℝ)))) = 0 := by
      rw [heTot_mp.measure_preimage_emb eTot.measurableEmbedding, hprod_null]
    exact measure_mono_null hBad_sub hpre_null
  have hunion_null : volume (⋃ (I : Finset (Fin n)) (σ : Fin n → Bool), Bad I σ) = 0 :=
    measure_iUnion_null fun I => measure_iUnion_null fun σ => hBad_null I σ
  have hBox_pos : 0 < volume Box := by
    rw [𝒥                      , 𝓆                          ]
    simp only [𝕲              , sub_zero, 𝔛                , 𝓖               , 𝓓               ]
    exact 𝕠               (𝕌.mpr                  hδ) n
  have hne : (Box \ ⋃ (I : Finset (Fin n)) (σ : Fin n → Bool), Bad I σ).Nonempty := by
    by_contra hemp
    rw [𝔬                            , 𝕤                 ] at hemp
    have h0 : volume Box = 0 := measure_mono_null hemp hunion_null
    exact hBox_pos.ne' h0
  obtain ⟨ε, hεBox, hεGood⟩ := hne
  refine ⟨ε, fun i => hεBox i (𝒵            i), fun I σ x hx => ?_⟩
  by_contra hns
  exact hεGood (𝒪.mpr              ⟨I, 𝒪.mpr              ⟨σ, x, hx, hns⟩⟩)

end -- Sard.lean

section -- Degree.lean

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Part 0: Small utility lemmas -/

private lemma contDiff_finsetProd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} (s : Finset ι) {n : WithTop ℕ∞} (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using 𝔒                   with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact 𝕓                  ha
    rw [heq]
    exact (hf a (𝓯                      a s)).mul
      (ih fun i hi => hf i (𝓀                        hi))

private lemma differentiableAt_finsetProd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using 𝔒                   with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact 𝕓                  ha
    rw [heq]
    exact (hf a (𝓯                      a s)).mul
      (ih fun i hi => hf i (𝓀                        hi))

private lemma matrix_det_eq_sum_row {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin N, M i (σ i) := by
  rw [← Ė                   , 𝔟               ]
  refine 𝒢                rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

private lemma matrix_adjugate_eq_sum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (j i : Fin N) :
    M.adjugate j i =
      ∑ σ : Equiv.Perm (Fin N),
        if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r ∈ 𝒞.erase           i, M r (σ r) else 0 := by
  rw [ę                    , matrix_det_eq_sum_row]
  refine 𝒢                rfl fun σ _ => ?_
  rw [← Ĭ                     𝒞           _ (𝒰               i)]
  have hi_val : M.updateRow i (Pi.single j 1) i (σ i) = if σ i = j then 1 else 0 := by
    simp [Ĉ                    , Pi.single_apply]
  have hrest : ∏ r ∈ 𝒞.erase           i, M.updateRow i (Pi.single j 1) r (σ r) =
      ∏ r ∈ 𝒞.erase           i, M r (σ r) :=
    𝔜                 rfl fun r hr => by rw [ĉ                   (𝓙                      hr)]
  rw [hi_val, hrest]
  split_ifs <;> ring

private lemma hasFDerivAt_prodMk_const {N : ℕ} (t : ℝ) (x : Fin N → ℝ) :
    HasFDerivAt (fun y : Fin N → ℝ => (t, y)) (ContinuousLinearMap.inr ℝ ℝ (Fin N → ℝ)) x := by
  have h1 : HasFDerivAt (fun _ : Fin N → ℝ => t) (0 : (Fin N → ℝ) →L[ℝ] ℝ) x :=
    hasFDerivAt_const t x
  have h2 : HasFDerivAt (fun y : Fin N → ℝ => y) (ContinuousLinearMap.id ℝ (Fin N → ℝ)) x :=
    hasFDerivAt_id x
  have hprod := h1.prodMk h2
  have heq : (0 : (Fin N → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin N → ℝ)) =
      ContinuousLinearMap.inr ℝ ℝ (Fin N → ℝ) := by
    ext v <;> simp
  rwa [heq] at hprod

/-! ### Part 1: Realification of complex spaces and `det_realify = ‖det_ℂ‖²` -/

/-- Canonical equivalence `Fin k ⊕ Fin k ≃ Fin (2 * k)` placing real parts in `[0, k)` and
imaginary parts in `[k, 2k)`. -/
def e2k (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- View `x : Fin (2 * k) → ℝ` as a complex vector `Fin k → ℂ`. -/
def toComplex {k : ℕ} (x : Fin (2 * k) → ℝ) : Fin k → ℂ :=
  fun i => ⟨x (e2k k (Sum.inl i)), x (e2k k (Sum.inr i))⟩

/-- View `z : Fin k → ℂ` as a real vector `Fin (2 * k) → ℝ`. -/
def fromComplex {k : ℕ} (z : Fin k → ℂ) : Fin (2 * k) → ℝ :=
  fun j => match (e2k k).symm j with
    | Sum.inl i => (z i).re
    | Sum.inr i => (z i).im

lemma toComplex_fromComplex {k : ℕ} (z : Fin k → ℂ) : toComplex (fromComplex z) = z := by
  ext i
  simp [toComplex, fromComplex]

lemma fromComplex_toComplex {k : ℕ} (x : Fin (2 * k) → ℝ) : fromComplex (toComplex x) = x := by
  ext j
  dsimp only [fromComplex]
  cases h : (e2k k).symm j with
  | inl i =>
    have hj : e2k k (Sum.inl i) = j := by rw [← h, Equiv.apply_symm_apply]
    simp [toComplex, hj]
  | inr i =>
    have hj : e2k k (Sum.inr i) = j := by rw [← h, Equiv.apply_symm_apply]
    simp [toComplex, hj]

/-- Real continuous linear equivalence `(Fin (2 * k) → ℝ) ≃L[ℝ] (Fin k → ℂ)`. -/
noncomputable def toComplexEquiv (k : ℕ) : (Fin (2 * k) → ℝ) ≃L[ℝ] (Fin k → ℂ) :=
  (LinearEquiv.mk
    { toFun := toComplex
      map_add' := fun x y => by ext i; exact 𝓬           (by simp [toComplex]) (by simp [toComplex])
      map_smul' := fun c x => by ext i; exact 𝓬           (by simp [toComplex]) (by simp [toComplex]) }
    fromComplex
    fromComplex_toComplex
    toComplex_fromComplex).toContinuousLinearEquiv

lemma norm_le_norm_toComplex {k : ℕ} (x : Fin (2 * k) → ℝ) : ‖x‖ ≤ ‖toComplex x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  cases h : (e2k k).symm j with
  | inl i =>
    have hj : e2k k (Sum.inl i) = j := by rw [← h, Equiv.apply_symm_apply]
    have h1 : ‖x j‖ = |(toComplex x i).re| := by simp [toComplex, hj, 𝒯               ]
    rw [h1]
    exact (𝔀                      (toComplex x i)).trans (norm_le_pi_norm (toComplex x) i)
  | inr i =>
    have hj : e2k k (Sum.inr i) = j := by rw [← h, Equiv.apply_symm_apply]
    have h1 : ‖x j‖ = |(toComplex x i).im| := by simp [toComplex, hj, 𝒯               ]
    rw [h1]
    exact (𝔁                      (toComplex x i)).trans (norm_le_pi_norm (toComplex x) i)

lemma norm_toComplex_le {k : ℕ} (x : Fin (2 * k) → ℝ) : ‖toComplex x‖ ≤ 2 * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hre : |(toComplex x i).re| ≤ ‖x‖ := by
    simpa [toComplex, 𝒯               ] using norm_le_pi_norm x (e2k k (Sum.inl i))
  have him : |(toComplex x i).im| ≤ ‖x‖ := by
    simpa [toComplex, 𝒯               ] using norm_le_pi_norm x (e2k k (Sum.inr i))
  have hnorm : ‖toComplex x i‖ ≤ |(toComplex x i).re| + |(toComplex x i).im| := by
    simpa [𝒯               ] using 𝖞                                 (toComplex x i)
  linarith

lemma norm_fromComplex_ge {k : ℕ} (z : Fin k → ℂ) : ‖z‖ ≤ 2 * ‖fromComplex z‖ := by
  simpa [toComplex_fromComplex] using norm_toComplex_le (fromComplex z)

lemma norm_fromComplex_le {k : ℕ} (z : Fin k → ℂ) : ‖fromComplex z‖ ≤ ‖z‖ := by
  simpa [toComplex_fromComplex] using norm_le_norm_toComplex (fromComplex z)

/-- The `2k × 2k` real matrix corresponding to a `k × k` complex matrix `M`. -/
def realifyMatrix {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Ď              (e2k k) (e2k k)
    (𝓅                 (M.map 𝔔         ) (-(M.map 𝓱         )) (M.map 𝓱         ) (M.map 𝔔         ))

/-- Real determinant of a complex matrix equals `‖det_ℂ M‖² = Complex.normSq M.det`. -/
theorem det_realifyMatrix {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) :
    (realifyMatrix M).det = 𝔨              M.det := by
  let B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    𝓅                 (M.map 𝔔         ) (-(M.map 𝓱         )) (M.map 𝓱         ) (M.map 𝔔         )
  have hreidx : (realifyMatrix M).det = B.det := ė                       (e2k k) B
  rw [hreidx]
  let I_k : Matrix (Fin k) (Fin k) ℂ := 1
  let P : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
    𝓅                 I_k I_k ((-Complex.I) • I_k) (Complex.I • I_k)
  let Q : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
    ((2 : ℂ)⁻¹) • 𝓅                 I_k (Complex.I • I_k) I_k ((-Complex.I) • I_k)
  have hQP : Q * P = 1 := by
    simp only [Q, P, 𝕦              , 𝔭                         , I_k, 𝕭             ,
      𝕧              , smul_smul]
    have h1 : (1 : Matrix (Fin k) (Fin k) ℂ) + (Complex.I * -Complex.I) • (1 : Matrix (Fin k) (Fin k) ℂ) =
        (2 : ℂ) • 1 := by
      rw [mul_neg, 𝔃              , neg_neg, one_smul, two_smul]
    have h2 : (1 : Matrix (Fin k) (Fin k) ℂ) + (Complex.I * Complex.I) • (1 : Matrix (Fin k) (Fin k) ℂ) = 0 := by
      rw [𝔃              , neg_one_smul, add_neg_cancel]
    have h3 : (1 : Matrix (Fin k) (Fin k) ℂ) + (-Complex.I * -Complex.I) • (1 : Matrix (Fin k) (Fin k) ℂ) = 0 := by
      rw [neg_mul_neg, 𝔃              , neg_one_smul, add_neg_cancel]
    have h4 : (1 : Matrix (Fin k) (Fin k) ℂ) + (-Complex.I * Complex.I) • (1 : Matrix (Fin k) (Fin k) ℂ) =
        (2 : ℂ) • 1 := by
      rw [neg_mul, 𝔃              , neg_neg, one_smul, two_smul]
    rw [h1, h2, h3, h4]
    ext a b
    cases a <;> cases b <;> simp [𝓅                , 𝕚               ]
  let Bc : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := B.map 𝒻                
  let Mre : Matrix (Fin k) (Fin k) ℂ := (M.map 𝔔         ).map 𝒻                
  let Mim : Matrix (Fin k) (Fin k) ℂ := (M.map 𝓱         ).map 𝒻                
  have hBc_eq : Bc = 𝓅                 Mre (-Mim) Mim Mre := by
    ext a b
    cases a <;> cases b <;> simp [Bc, B, Mre, Mim]
  have hBP : Bc * P = P * 𝓅                 M 0 0 (M.map star) := by
    rw [hBc_eq]
    simp only [P, I_k, 𝔭                         , 𝕭             , 𝕬             ,
      Ē              , add_zero, zero_add, 𝕧              , 𝕦              ,
      Đ             , Ĕ             , smul_neg, neg_smul, neg_neg]
    ext a b
    cases a <;> cases b <;>
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Ě               , đ               , Č                ,
          𝕞               , Mre, Mim, smul_eq_mul, 𝖝                       , RCLike.star_def]
        apply 𝓬           <;> simp
  have hconj : Q * Bc * P = 𝓅                 M 0 0 (M.map star) := by
    rw [𝕛               , hBP, ← 𝕛               , hQP, 𝕬             ]
  have hdet_C : (B.det : ℂ) = M.det * (M.map star).det := by
    have hmap_det : (B.det : ℂ) = Bc.det := by
      simpa [Bc] using RingHom.map_det 𝒻                 B
    have hdet_QP : Q.det * P.det = 1 := by
      rw [← 𝔪             , hQP, Ę             ]
    have h1 : Q.det * Bc.det * P.det = (𝓅                 M 0 0 (M.map star)).det := by
      rw [← 𝔪             , ← 𝔪             , hconj]
    rw [Matrix.det_fromBlocks_zero₁₂] at h1
    rw [hmap_det]
    calc Bc.det = (Q.det * P.det) * Bc.det := by rw [hdet_QP, one_mul]
      _ = Q.det * Bc.det * P.det := by ring
      _ = M.det * (M.map star).det := h1
  have hdet_star : (M.map star).det = star M.det := by
    simpa using (RingHom.map_det (starRingEnd ℂ) M).symm
  rw [hdet_star] at hdet_C
  have hnormSq : M.det * star M.det = (𝔨              M.det : ℂ) := by
    rw [RCLike.star_def, Ā               ]
  rw [hnormSq] at hdet_C
  exact 𝔱                        hdet_C

private lemma toComplex_single_inl {k : ℕ} (j : Fin k) :
    toComplex (Pi.single (e2k k (Sum.inl j)) (1 : ℝ)) = Pi.single j (1 : ℂ) := by
  ext t
  by_cases htj : t = j
  · subst htj
    apply 𝓬          
    · simp [toComplex]
    · simp [toComplex]
  · have h1 : e2k k (Sum.inl t) ≠ e2k k (Sum.inl j) := fun heq =>
      htj (Sum.inl.inj ((e2k k).injective heq))
    apply 𝓬          
    · simp [toComplex, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne htj]
    · simp [toComplex, Pi.single_eq_of_ne htj]

private lemma toComplex_single_inr {k : ℕ} (j : Fin k) :
    toComplex (Pi.single (e2k k (Sum.inr j)) (1 : ℝ)) = Complex.I • Pi.single j (1 : ℂ) := by
  ext t
  by_cases htj : t = j
  · subst htj
    apply 𝓬          
    · simp [toComplex]
    · simp [toComplex]
  · have h2 : e2k k (Sum.inr t) ≠ e2k k (Sum.inr j) := fun heq =>
      htj (Sum.inr.inj ((e2k k).injective heq))
    apply 𝓬          
    · simp [toComplex, Pi.single_eq_of_ne htj]
    · simp [toComplex, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne htj]

/-- If `H : (Fin k → ℂ) → (Fin k → ℂ)` has complex derivative `L` at `toComplex x`, then the real
derivative of `fromComplex ∘ H ∘ toComplex` at `x` has determinant `Complex.normSq (toMatrix' L).det`. -/
lemma det_fderiv_realify_of_hasFDerivAt_C {k : ℕ}
    {H : (Fin k → ℂ) → (Fin k → ℂ)} {L : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ)}
    {x : Fin (2 * k) → ℝ} (hH : HasFDerivAt H L (toComplex x)) :
    (fderiv ℝ (fun y => fromComplex (H (toComplex y))) x).det =
      𝔨              (LinearMap.toMatrix' L.toLinearMap).det := by
  let Hℝ : (Fin (2 * k) → ℝ) → (Fin (2 * k) → ℝ) := fun y => fromComplex (H (toComplex y))
  let Lℝ : (Fin (2 * k) → ℝ) →L[ℝ] (Fin (2 * k) → ℝ) :=
    (toComplexEquiv k).symm.toContinuousLinearMap.comp
      ((L.restrictScalars ℝ).comp (toComplexEquiv k).toContinuousLinearMap)
  have hderiv : HasFDerivAt Hℝ Lℝ x := by
    have h1 : HasFDerivAt (fun y => H (toComplex y))
        ((L.restrictScalars ℝ).comp (toComplexEquiv k).toContinuousLinearMap) x :=
      (hH.restrictScalars ℝ).comp x (toComplexEquiv k).hasFDerivAt
    exact (toComplexEquiv k).symm.hasFDerivAt.comp x h1
  rw [hderiv.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  have hmat : LinearMap.toMatrix' Lℝ.toLinearMap = realifyMatrix (LinearMap.toMatrix' L.toLinearMap) := by
    ext r c
    rw [LinearMap.toMatrix'_apply]
    change fromComplex (L (toComplex (Pi.single c 1))) r =
      realifyMatrix (LinearMap.toMatrix' L.toLinearMap) r c
    dsimp only [realifyMatrix, č                   , ċ                     , fromComplex]
    cases hr : (e2k k).symm r with
    | inl i =>
      cases hc : (e2k k).symm c with
      | inl j =>
        have hcj : c = e2k k (Sum.inl j) := by rw [← hc, Equiv.apply_symm_apply]
        rw [hcj, toComplex_single_inl]
        simp [LinearMap.toMatrix'_apply]
      | inr j =>
        have hcj : c = e2k k (Sum.inr j) := by rw [← hc, Equiv.apply_symm_apply]
        rw [hcj, toComplex_single_inr, map_smul]
        simp [LinearMap.toMatrix'_apply]
    | inr i =>
      cases hc : (e2k k).symm c with
      | inl j =>
        have hcj : c = e2k k (Sum.inl j) := by rw [← hc, Equiv.apply_symm_apply]
        rw [hcj, toComplex_single_inl]
        simp [LinearMap.toMatrix'_apply]
      | inr j =>
        have hcj : c = e2k k (Sum.inr j) := by rw [← hc, Equiv.apply_symm_apply]
        rw [hcj, toComplex_single_inr, map_smul]
        simp [LinearMap.toMatrix'_apply]
  rw [hmat]
  exact det_realifyMatrix _

/-! ### Part 2: Explicit `C¹` bump function on `ℝ^N` with integral `1` -/

/-- 1D `C¹` bump function supported on `(-ρ, ρ)` with integral `1`. -/
noncomputable def phi1 (ρ : ℝ) (u : ℝ) : ℝ :=
  if |u| < ρ then (15 / (16 * ρ)) * (1 - (u / ρ) ^ 2) ^ 2 else 0

/-- Derivative of `phi1 ρ`. -/
noncomputable def phi1' (ρ : ℝ) (u : ℝ) : ℝ :=
  if |u| < ρ then (15 / (16 * ρ)) * (2 * (1 - (u / ρ) ^ 2) * (-2 * u / ρ ^ 2)) else 0

lemma phi1_nonneg {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) : 0 ≤ phi1 ρ u := by
  unfold phi1
  split_ifs
  · positivity
  · exact le_rfl

lemma phi1_eq_zero_of_le {ρ u : ℝ} (h : ρ ≤ |u|) : phi1 ρ u = 0 := by
  unfold phi1
  rw [if_neg (not_lt.mpr h)]

lemma hasDerivAt_phi1 {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) : HasDerivAt (phi1 ρ) (phi1' ρ u) u := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (15 / (16 * ρ)) * (1 - (t / ρ) ^ 2) ^ 2)
      ((15 / (16 * ρ)) * (2 * (1 - (x / ρ) ^ 2) * (-2 * x / ρ ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t / ρ) (1 / ρ) x := (hasDerivAt_id x).div_const ρ
    have h2 : HasDerivAt (fun t : ℝ => (t / ρ) ^ 2) (2 * (x / ρ) ^ (2 - 1) * (1 / ρ)) x :=
      h1.pow 2
    have h3 : HasDerivAt (fun t : ℝ => 1 - (t / ρ) ^ 2) (-(2 * (x / ρ) ^ (2 - 1) * (1 / ρ))) x :=
      (hasDerivAt_const x (1 : ℝ)).sub h2 |>.congr_deriv (by ring)
    have h4 : HasDerivAt (fun t : ℝ => (1 - (t / ρ) ^ 2) ^ 2)
        (2 * (1 - (x / ρ) ^ 2) ^ (2 - 1) * (-(2 * (x / ρ) ^ (2 - 1) * (1 / ρ)))) x :=
      h3.pow 2
    refine (h4.const_mul (15 / (16 * ρ))).congr_deriv ?_
    have hρ0 : ρ ≠ 0 := hρ.ne'
    simp only [𝕶            , pow_one]
    field_simp
  rcases lt_trichotomy |u| ρ with hlt | heq | hgt
  · have hev : phi1 ρ =ᶠ[𝓝 u] (fun t => (15 / (16 * ρ)) * (1 - (t / ρ) ^ 2) ^ 2) := by
      have hopen : IsOpen {t : ℝ | |t| < ρ} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with t ht
      simp [phi1, ht]
    simpa [phi1', hlt] using (hpoly u).congr_of_eventuallyEq hev
  · have h0 : phi1 ρ u = 0 := by simp [phi1, heq]
    have h0' : phi1' ρ u = 0 := by simp [phi1', heq]
    rw [h0', hasDerivAt_iff_tendsto_slope_zero]
    have hle : ∀ t : ℝ, t ≠ 0 → ‖t⁻¹ • (phi1 ρ (u + t) - phi1 ρ u)‖ ≤
        (15 / (16 * ρ ^ 5)) * (|t| * (2 * ρ + |t|) ^ 2) := by
      intro t ht
      rw [h0, sub_zero, smul_eq_mul, 𝒯               , abs_mul, abs_inv]
      unfold phi1
      split_ifs with hlt
      · have hsq : |1 - ((u + t) / ρ) ^ 2| ≤ |t| * (2 * ρ + |t|) / ρ ^ 2 := by
          have hu2 : u ^ 2 = ρ ^ 2 := by rw [← sq_abs, heq]
          have hfact : 1 - ((u + t) / ρ) ^ 2 = -(t * (2 * u + t)) / ρ ^ 2 := by
            have hρ0 : ρ ≠ 0 := hρ.ne'
            field_simp
            nlinarith [hu2]
          rw [hfact, abs_div, abs_neg, abs_mul, abs_pow, abs_of_pos hρ]
          gcongr
          calc |2 * u + t| ≤ |2 * u| + |t| := abs_add_le _ _
            _ = 2 * |u| + |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ = 2 * ρ + |t| := by rw [heq]
        have hpos1 : 0 ≤ (15 / (16 * ρ)) * (1 - ((u + t) / ρ) ^ 2) ^ 2 := by positivity
        rw [abs_of_nonneg hpos1, ← sq_abs (1 - ((u + t) / ρ) ^ 2)]
        have hsq2 : |1 - ((u + t) / ρ) ^ 2| ^ 2 ≤ (|t| * (2 * ρ + |t|) / ρ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hsq 2
        calc |t|⁻¹ * ((15 / (16 * ρ)) * |1 - ((u + t) / ρ) ^ 2| ^ 2)
            ≤ |t|⁻¹ * ((15 / (16 * ρ)) * (|t| * (2 * ρ + |t|) / ρ ^ 2) ^ 2) := by
              gcongr
          _ = (15 / (16 * ρ ^ 5)) * (|t| * (2 * ρ + |t|) ^ 2) := by
              have ht0 : |t| ≠ 0 := abs_ne_zero.mpr ht
              have hρ0 : ρ ≠ 0 := hρ.ne'
              field_simp
      · simp only [abs_zero, mul_zero]
        positivity
    refine squeeze_zero_norm' (a := fun t => (15 / (16 * ρ ^ 5)) * (|t| * (2 * ρ + |t|) ^ 2)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hle t ht
    · have hcont : Continuous (fun t : ℝ => (15 / (16 * ρ ^ 5)) * (|t| * (2 * ρ + |t|) ^ 2)) := by
        fun_prop
      have hlim := hcont.continuousAt.tendsto (x := (0 : ℝ))
      simp only [abs_zero, zero_mul, mul_zero] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
  · have hev : phi1 ρ =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {t : ℝ | ρ < |t|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hgt] with t ht
      simp [phi1, not_lt.mpr ht.le]
    simpa [phi1', not_lt.mpr hgt.le] using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

lemma continuous_phi1' {ρ : ℝ} (hρ : 0 < ρ) : Continuous (phi1' ρ) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy |u| ρ with hlt | heq | hgt
  · have hev : phi1' ρ =ᶠ[𝓝 u] fun t =>
        (15 / (16 * ρ)) * (2 * (1 - (t / ρ) ^ 2) * (-2 * t / ρ ^ 2)) := by
      have hopen : IsOpen {t : ℝ | |t| < ρ} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with t ht
      simp [phi1', ht]
    have hcont : ContinuousAt (fun t =>
        (15 / (16 * ρ)) * (2 * (1 - (t / ρ) ^ 2) * (-2 * t / ρ ^ 2))) u := by fun_prop
    exact hcont.congr hev.symm
  · have hval : phi1' ρ u = 0 := by simp [phi1', heq]
    rw [ContinuousAt, hval]
    have hbound : ∀ t : ℝ, ‖phi1' ρ t‖ ≤
        (15 / (16 * ρ)) * (2 * |1 - (t / ρ) ^ 2| * (2 * |t| / ρ ^ 2)) := by
      intro t
      unfold phi1'
      split_ifs
      · simp [𝒯               , abs_of_pos hρ]
      · rw [norm_zero]; positivity
    have hcont : Continuous (fun t : ℝ => (15 / (16 * ρ)) * (2 * |1 - (t / ρ) ^ 2| * (2 * |t| / ρ ^ 2))) := by
      fun_prop
    have hlim := hcont.continuousAt.tendsto (x := u)
    have hu2 : (u / ρ) ^ 2 = 1 := by
      rw [div_pow, ← sq_abs, heq, div_self (pow_ne_zero 2 hρ.ne')]
    simp only [hu2, sub_self, abs_zero, mul_zero, zero_mul] at hlim
    exact squeeze_zero_norm hbound hlim
  · have hev : phi1' ρ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {t : ℝ | ρ < |t|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hgt] with t ht
      simp [phi1', not_lt.mpr ht.le]
    exact continuousAt_const.congr hev.symm

lemma contDiff_phi1 {ρ : ℝ} (hρ : 0 < ρ) : ContDiff ℝ 1 (phi1 ρ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (hasDerivAt_phi1 hρ u).differentiableAt, ?_⟩
  have heq : deriv (phi1 ρ) = phi1' ρ := funext fun u => (hasDerivAt_phi1 hρ u).deriv
  rw [heq]
  exact continuous_phi1' hρ

lemma setIntegral_phi1 {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ u in Set.Ioo (-ρ) ρ, phi1 ρ u = 1 := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  let Φ : ℝ → ℝ := fun t => (15 / (16 * ρ)) * (t - 2 * t ^ 3 / (3 * ρ ^ 2) + t ^ 5 / (5 * ρ ^ 4))
  have hΦ : ∀ t : ℝ, HasDerivAt Φ ((15 / (16 * ρ)) * (1 - (t / ρ) ^ 2) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ => 2 * s ^ 3 / (3 * ρ ^ 2))
        (2 * (3 * t ^ 2) / (3 * ρ ^ 2)) t := by
      simpa using (((hasDerivAt_pow 3 t).const_mul 2).div_const (3 * ρ ^ 2))
    have h3 : HasDerivAt (fun s : ℝ => s ^ 5 / (5 * ρ ^ 4))
        (5 * t ^ 4 / (5 * ρ ^ 4)) t := by
      simpa using ((hasDerivAt_pow 5 t).div_const (5 * ρ ^ 4))
    refine (((h1.sub h2).add h3).const_mul (15 / (16 * ρ))).congr_deriv ?_
    field_simp
    ring
  have hcont_poly : Continuous (fun t : ℝ => (15 / (16 * ρ)) * (1 - (t / ρ) ^ 2) ^ 2) := by
    fun_prop
  have hint_eq : ∫ u in Set.Ioo (-ρ) ρ, phi1 ρ u =
      ∫ u in Set.Ioc (-ρ) ρ, (15 / (16 * ρ)) * (1 - (u / ρ) ^ 2) ^ 2 := by
    rw [𝖃                                         ]
    refine 𝒳                                   measurableSet_Ioo fun u hu => ?_
    have habs : |u| < ρ := abs_lt.mpr hu
    simp [phi1, habs]
  rw [hint_eq, ← intervalIntegral.integral_of_le (by linarith : -ρ ≤ ρ)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hΦ t)
    (hcont_poly.intervalIntegrable _ _)]
  simp only [Φ]
  field_simp
  ring

/-- Product `C¹` bump function on `Fin N → ℝ` supported in `(-ρ, ρ)^N` with integral `1`. -/
noncomputable def psiBump (N : ℕ) (ρ : ℝ) (y : Fin N → ℝ) : ℝ :=
  ∏ j : Fin N, phi1 ρ (y j)

lemma psiBump_nonneg {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (y : Fin N → ℝ) :
    0 ≤ psiBump N ρ y :=
  Ĩ                  fun j _ => phi1_nonneg hρ (y j)

lemma psiBump_eq_zero_of_exists_ge {N : ℕ} {ρ : ℝ} {y : Fin N → ℝ}
    (h : ∃ j : Fin N, ρ ≤ |y j|) : psiBump N ρ y = 0 := by
  obtain ⟨j, hj⟩ := h
  exact Ī                   (𝒰               j) (phi1_eq_zero_of_le hj)

lemma psiBump_eq_zero_of_norm_ge {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {y : Fin N → ℝ}
    (h : ρ ≤ ‖y‖) : psiBump N ρ y = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hy0 : ‖y‖ = 0 := by simp [Pi.norm_def]
    linarith
  · have hex : ∃ j : Fin N, ρ ≤ |y j| := by
      by_contra hall
      push Not at hall
      have hlt : ‖y‖ < ρ := (pi_norm_lt_iff hρ).mpr fun j => by simpa [𝒯               ] using hall j
      linarith
    exact psiBump_eq_zero_of_exists_ge hex

lemma contDiff_psiBump {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) : ContDiff ℝ 1 (psiBump N ρ) :=
  contDiff_finsetProd 𝒞           (fun j (y : Fin N → ℝ) => phi1 ρ (y j)) fun j _ =>
    (contDiff_phi1 hρ).comp (contDiff_apply ℝ ℝ j)

lemma setIntegral_psiBump_box (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ y in 𝒬.pi        (fun _ : Fin N => Set.Ioo (-ρ) ρ), psiBump N ρ y = 1 := by
  induction N with
  | zero =>
    have huniv : 𝒬.pi        (fun _ : Fin 0 => Set.Ioo (-ρ) ρ) = 𝒬        := by
      ext y; simp
    rw [huniv]
    simp only [psiBump, ě                   , ī                ,
      𝖂                           , smul_eq_mul, mul_one]
    have hvol : (volume : Measure (Fin 0 → ℝ)) 𝒬        = 1 := by
      have huniv2 : (𝒬        : Set (Fin 0 → ℝ)) = 𝒬.pi        (fun _ => 𝒬       ) := by
        ext y; simp
      rw [huniv2, 𝒥                      , 𝓆                          ]
      simp
    simp [Measure.real, hvol]
  | succ N' ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N' + 1) => ℝ) (0 : Fin (N' + 1))
    have hmp : MeasurePreserving e volume (volume.prod volume) := by
      rw [𝒥                      , 𝒥                      ]
      exact 𝓍                                              (fun _ : Fin (N' + 1) => (volume : Measure ℝ)) 0
    let boxN : Set (Fin (N' + 1) → ℝ) := 𝒬.pi        (fun _ => Set.Ioo (-ρ) ρ)
    let box' : Set (Fin N' → ℝ) := 𝒬.pi        (fun _ => Set.Ioo (-ρ) ρ)
    have hpre : boxN = e ⁻¹' (Set.Ioo (-ρ) ρ ×ˢ box') := by
      ext y
      simp only [boxN, box', 𝔮              , 𝕰               , 𝕷           ]
      constructor
      · intro hy
        exact ⟨hy 0, fun j => hy j.succ⟩
      · rintro ⟨h0, hs⟩ j
        refine Fin.cases h0 hs j
    let g : ℝ × (Fin N' → ℝ) → ℝ := fun p => phi1 ρ p.1 * psiBump N' ρ p.2
    have hcomp : ∀ y : Fin (N' + 1) → ℝ, psiBump (N' + 1) ρ y = g (e y) := by
      intro y
      simp only [psiBump, g, Fin.prod_univ_succ]
      rfl
    have hint_g : IntegrableOn g (Set.Ioo (-ρ) ρ ×ˢ box') (volume.prod volume) := by
      have hcont : Continuous g :=
        ((contDiff_phi1 hρ).continuous.comp continuous_fst).mul
          ((contDiff_psiBump hρ).continuous.comp continuous_snd)
      have hcomp_cl : IsCompact (Set.Icc (-ρ) ρ ×ˢ 𝒬.pi        (fun _ : Fin N' => Set.Icc (-ρ) ρ)) :=
        isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
      have hsub : Set.Ioo (-ρ) ρ ×ˢ box' ⊆
          Set.Icc (-ρ) ρ ×ˢ 𝒬.pi        (fun _ : Fin N' => Set.Icc (-ρ) ρ) :=
        Set.prod_mono 𝔊                       (𝕔           fun _ _ => 𝔊                      )
      exact (hcont.continuousOn.integrableOn_compact hcomp_cl).mono_set hsub
    calc ∫ y in boxN, psiBump (N' + 1) ρ y
        = ∫ y in e ⁻¹' (Set.Ioo (-ρ) ρ ×ˢ box'), g (e y) := by
          rw [hpre]; exact 𝒳                                  
            (e.measurableSet_preimage.mpr (measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)))
            fun y _ => hcomp y
      _ = ∫ p in Set.Ioo (-ρ) ρ ×ˢ box', g p ∂(volume.prod volume) :=
          hmp.setIntegral_preimage_emb e.measurableEmbedding g _
      _ = ∫ u in Set.Ioo (-ρ) ρ, ∫ v in box', phi1 ρ u * psiBump N' ρ v :=
          𝔐                              g hint_g
      _ = ∫ u in Set.Ioo (-ρ) ρ, phi1 ρ u * (∫ v in box', psiBump N' ρ v) := by
          refine 𝒳                                   measurableSet_Ioo fun u _ =>
            𝖁                                _ _
      _ = 1 := by
          rw [ih]
          simp only [mul_one]
          exact setIntegral_phi1 hρ

lemma setIntegral_psiBump_of_box_subset {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {W : Set (Fin N → ℝ)}
    (hWmeas : MeasurableSet W)
    (hsub : 𝒬.pi        (fun _ : Fin N => Set.Ioo (-ρ) ρ) ⊆ W) :
    ∫ y in W, psiBump N ρ y = 1 := by
  let box : Set (Fin N → ℝ) := 𝒬.pi        (fun _ : Fin N => Set.Ioo (-ρ) ρ)
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hzero_out : ∀ y ∈ W \ box, psiBump N ρ y = 0 := by
    intro y ⟨_, hynot⟩
    simp only [box, 𝔮              , Set.mem_Ioo, not_forall] at hynot
    obtain ⟨j, hj⟩ := hynot
    exact psiBump_eq_zero_of_exists_ge ⟨j, by
      rw [le_abs]
      by_contra hlt
      push Not at hlt
      exact hj ⟨by linarith [hlt.2], hlt.1⟩⟩
  have hsplit : W = box ∪ (W \ box) := (𝕃                      hsub).symm
  have hint_box : IntegrableOn (psiBump N ρ) box := by
    have hcl : IsCompact (𝒬.pi        (fun _ : Fin N => Set.Icc (-ρ) ρ)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    exact ((contDiff_psiBump hρ).continuous.continuousOn.integrableOn_compact hcl).mono_set
      (𝕔           fun _ _ => 𝔊                      )
  have hint_diff : IntegrableOn (psiBump N ρ) (W \ box) :=
    (integrableOn_zero (μ := volume) (s := W \ box)).congr_fun
      (fun y hy => (hzero_out y hy).symm) (hWmeas.diff hbox_meas)
  rw [hsplit, 𝓪                               disjoint_sdiff_self_right (hWmeas.diff hbox_meas)
      hint_box hint_diff]
  have h0 : ∫ y in W \ box, psiBump N ρ y = 0 := by
    rw [𝒳                                   (hWmeas.diff hbox_meas) hzero_out,
        𝔙                          ]
  rw [h0, add_zero]
  exact setIntegral_psiBump_box N hρ

/-! ### Part 3: Piola identity, Jacobi derivative formula, and homotopy invariance -/

/-- Partial derivative of `f : (Fin N → ℝ) → ℝ` along coordinate `j`. -/
noncomputable def partialDeriv {N : ℕ} (f : (Fin N → ℝ) → ℝ) (j : Fin N) (x : Fin N → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single j 1)

lemma hasDerivAt_update_coord {N : ℕ} (f : (Fin N → ℝ) → ℝ) (j : Fin N) (x : Fin N → ℝ)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun u => f (𝒶               x j u)) (partialDeriv f j x) (x j) := by
  have hupd : HasDerivAt (fun u : ℝ => 𝒶               x j u) (Pi.single j (1 : ℝ)) (x j) := by
    have heq : (fun u : ℝ => 𝒶               x j u) =
        fun u => x + (u - x j) • Pi.single j (1 : ℝ) := by
      ext u i
      by_cases hij : i = j
      · subst hij; simp
      · simp [𝔇                     hij, Pi.single_eq_of_ne hij]
    rw [heq]
    have h1 : HasDerivAt (fun u : ℝ => (u - x j) • Pi.single (M := fun _ => ℝ) j (1 : ℝ))
        ((1 : ℝ) • Pi.single (M := fun _ => ℝ) j (1 : ℝ)) (x j) :=
      ((hasDerivAt_id' (x j)).sub_const (x j)).smul_const (Pi.single (M := fun _ => ℝ) j (1 : ℝ))
    have h2 : HasDerivAt (fun u : ℝ => x + (u - x j) • Pi.single (M := fun _ => ℝ) j (1 : ℝ))
        (0 + (1 : ℝ) • Pi.single (M := fun _ => ℝ) j (1 : ℝ)) (x j) :=
      (hasDerivAt_const (x j) x).fun_add h1
    simpa only [zero_add, one_smul] using h2
  have hf' : HasFDerivAt f (fderiv ℝ f x) (𝒶               x j (x j)) := by
    simpa [𝓩                      ] using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (x j) hupd

/-- Schwarz symmetry of mixed partial derivatives for `C^∞` functions on `E`. -/
lemma fderiv_partial_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (p v w : E) :
    fderiv ℝ (fun q => fderiv ℝ g q v) p w = fderiv ℝ (fun q => fderiv ℝ g q w) p v := by
  have hsymm : IsSymmSndFDerivAt ℝ g p :=
    (hg.contDiffAt).isSymmSndFDerivAt (by
      have h2 : minSmoothness ℝ 2 ≤ ((2 : ℕ) : WithTop ℕ∞) := by simp
      exact h2.trans (WithTop.coe_le_coe.mpr le_top))
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) p :=
    ((hg.contDiffAt).fderiv_right (m := (1 : ℕ)) (by
      have : ((1 : ℕ) : WithTop ℕ∞) + 1 = ((2 : ℕ) : WithTop ℕ∞) := by norm_cast
      rw [this]; exact WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
  have hv : fderiv ℝ (fun q => fderiv ℝ g q v) p =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) p) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hdiff.hasFDerivAt).fderiv
  have hw : fderiv ℝ (fun q => fderiv ℝ g q w) p =
      (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ g) p) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p hdiff.hasFDerivAt).fderiv
  rw [hv, hw]
  exact hsymm.eq w v

/-- **Piola identity**: for any `C^∞` map `h : (Fin N → ℝ) → (Fin N → ℝ)` with Jacobian matrix
`J x i j = ∂_j h_i (x)`, for every row `i : Fin N`, `∑ j, ∂_j (adjugate (J x) j i) = 0`. -/
lemma piola_identity {N : ℕ} (h : (Fin N → ℝ) → (Fin N → ℝ))
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : Fin N → ℝ) (i : Fin N) :
    ∑ j : Fin N, partialDeriv (fun y => (LinearMap.toMatrix' (fderiv ℝ h y).toLinearMap).adjugate j i) j x = 0 := by
  let J : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
    fun y => LinearMap.toMatrix' (fderiv ℝ h y).toLinearMap
  have hJ_entry : ∀ y r c, J y r c = partialDeriv (fun z => h z r) c y := by
    intro y r c
    dsimp only [J]
    rw [LinearMap.toMatrix'_apply]
    change fderiv ℝ h y (Pi.single c 1) r = fderiv ℝ (fun z => h z r) y (Pi.single c 1)
    have hdiff : DifferentiableAt ℝ h y := (hh.differentiable (by simp)) y
    have hproj : HasFDerivAt (fun z => h z r)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) r).comp (fderiv ℝ h y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) r).hasFDerivAt.comp y hdiff.hasFDerivAt
    rw [hproj.fderiv]; rfl
  have hJ_smooth : ∀ r c, ContDiff ℝ (⊤ : ℕ∞) (fun y => J y r c) := by
    intro r c
    let eval_rc : ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) r).comp
        (ContinuousLinearMap.apply ℝ (Fin N → ℝ) (Pi.single c 1))
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y => eval_rc (fderiv ℝ h y)) :=
      eval_rc.contDiff.comp (hh.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast))
    have heq : (fun y => J y r c) = fun y => eval_rc (fderiv ℝ h y) := by
      ext y; simp [J, eval_rc, LinearMap.toMatrix'_apply]
    rwa [heq]
  have hJ_diff : ∀ y r c, DifferentiableAt ℝ (fun z => J z r c) y :=
    fun y r c => (hJ_smooth r c).differentiable (by simp) y
  have hderiv_adj : ∀ j : Fin N,
      partialDeriv (fun y => (J y).adjugate j i) j x =
      ∑ σ : Equiv.Perm (Fin N),
        if σ i = j then
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ s ∈ 𝒞.erase           i,
              partialDeriv (fun y => J y s (σ s)) j x *
                ∏ r ∈ (𝒞.erase           i).erase s, J x r (σ r)
        else 0 := by
    intro j
    have hfun : (fun y => (J y).adjugate j i) =
        fun y => ∑ σ : Equiv.Perm (Fin N),
          if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r ∈ 𝒞.erase           i, J y r (σ r) else 0 :=
      funext fun y => matrix_adjugate_eq_sum (J y) j i
    have hterm_deriv : ∀ σ : Equiv.Perm (Fin N),
        HasDerivAt (fun u =>
          if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ r ∈ 𝒞.erase           i, J (𝒶               x j u) r (σ r) else 0)
          (if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ s ∈ 𝒞.erase           i,
              partialDeriv (fun y => J y s (σ s)) j x *
                ∏ r ∈ (𝒞.erase           i).erase s, J x r (σ r) else 0) (x j) := by
      intro σ
      by_cases hσ : σ i = j
      · simp only [hσ, ↓reduceIte]
        have hprod := HasDerivAt.finsetProd (u := 𝒞.erase           i)
          (f := fun r u => J (𝒶               x j u) r (σ r))
          (f' := fun r => partialDeriv (fun y => J y r (σ r)) j x)
          (fun r _ => hasDerivAt_update_coord (fun y => J y r (σ r)) j x (hJ_diff x r (σ r)))
        simpa [𝓩                      , mul_comm] using
          (hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))
      · simp only [hσ, ↓reduceIte]
        exact hasDerivAt_const (x j) 0
    have hsum_deriv : HasDerivAt (fun u => (J (𝒶               x j u)).adjugate j i)
        (∑ σ : Equiv.Perm (Fin N),
          if σ i = j then
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∑ s ∈ 𝒞.erase           i,
                partialDeriv (fun y => J y s (σ s)) j x *
                  ∏ r ∈ (𝒞.erase           i).erase s, J x r (σ r)
          else 0) (x j) := by
      have h1 := HasDerivAt.fun_sum (u := 𝒞          ) fun σ _ => hterm_deriv σ
      simpa [← matrix_adjugate_eq_sum] using h1
    have hdiff_adj : DifferentiableAt ℝ (fun y => (J y).adjugate j i) x := by
      rw [hfun]
      refine DifferentiableAt.fun_sum fun σ _ => ?_
      split_ifs
      · exact (differentiableAt_finsetProd (𝒞.erase           i) (fun r y => J y r (σ r)) x
          fun r _ => hJ_diff x r (σ r)).const_mul _
      · exact differentiableAt_const 0
    exact (hasDerivAt_update_coord _ j x hdiff_adj).unique hsum_deriv
  change ∑ j : Fin N, partialDeriv (fun y => (J y).adjugate j i) j x = 0
  simp_rw [hderiv_adj]
  rw [𝓐              ]
  have hcollapse : ∀ σ : Equiv.Perm (Fin N),
      (∑ j : Fin N, if σ i = j then
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ s ∈ 𝒞.erase           i,
              partialDeriv (fun y => J y s (σ s)) j x *
                ∏ r ∈ (𝒞.erase           i).erase s, J x r (σ r)
        else 0) =
      ∑ s ∈ 𝒞.erase           i,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          partialDeriv (fun y => J y s (σ s)) (σ i) x *
            ∏ r ∈ (𝒞.erase           i).erase s, J x r (σ r) := by
    intro σ
    rw [𝕗                 𝒞           (σ i), if_pos (𝒰               _), 𝓔             ]
    refine 𝒢                rfl fun s _ => by ring
  simp_rw [hcollapse]
  rw [𝓐              ]
  refine 𝔗                  fun s hs => ?_
  have hsi : s ≠ i := 𝓙                      hs
  let F : Equiv.Perm (Fin N) → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      partialDeriv (fun y => J y s (σ s)) (σ i) x *
        ∏ r ∈ (𝒞.erase           i).erase s, J x r (σ r)
  have hF_swap : ∀ σ : Equiv.Perm (Fin N), F (σ * Equiv.swap i s) = -F σ := by
    intro σ
    have hsign : ((Equiv.Perm.sign (σ * Equiv.swap i s) : ℤ) : ℝ) = -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hsi.symm]
      push_cast
      ring
    have hsw_i : (σ * Equiv.swap i s) i = σ s := by simp
    have hsw_s : (σ * Equiv.swap i s) s = σ i := by simp
    have hsw_r : ∀ r ∈ (𝒞.erase           i).erase s, (σ * Equiv.swap i s) r = σ r := by
      intro r hr
      have hrs : r ≠ s := 𝓙                      hr
      have hri : r ≠ i := 𝓙                      (𝓽                       hr)
      simp [Equiv.swap_apply_of_ne_of_ne hri hrs]
    have hprod_eq : ∏ r ∈ (𝒞.erase           i).erase s, J x r ((σ * Equiv.swap i s) r) =
        ∏ r ∈ (𝒞.erase           i).erase s, J x r (σ r) :=
      𝔜                 rfl fun r hr => by rw [hsw_r r hr]
    have hcomm : partialDeriv (fun y => J y s (σ i)) (σ s) x =
        partialDeriv (fun y => J y s (σ s)) (σ i) x := by
      have hs_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => h y s) :=
        (contDiff_apply ℝ ℝ s).comp hh
      have heq1 : (fun y => J y s (σ i)) = fun y => fderiv ℝ (fun z => h z s) y (Pi.single (σ i) 1) :=
        funext fun y => hJ_entry y s (σ i)
      have heq2 : (fun y => J y s (σ s)) = fun y => fderiv ℝ (fun z => h z s) y (Pi.single (σ s) 1) :=
        funext fun y => hJ_entry y s (σ s)
      dsimp only [partialDeriv]
      rw [heq1, heq2]
      exact fderiv_partial_comm hs_smooth x (Pi.single (σ i) 1) (Pi.single (σ s) 1)
    dsimp only [F]
    rw [hsign, hsw_i, hsw_s, hprod_eq, hcomm]
    ring
  have hsum_eq : ∑ σ : Equiv.Perm (Fin N), F σ = ∑ σ : Equiv.Perm (Fin N), F (σ * Equiv.swap i s) := by
    refine 𝕒                 (Equiv.mulRight (Equiv.swap i s)) _ _ fun σ => ?_
    simp
  have hneg : ∑ σ : Equiv.Perm (Fin N), F σ = -(∑ σ : Equiv.Perm (Fin N), F σ) := by
    calc ∑ σ : Equiv.Perm (Fin N), F σ
        = ∑ σ : Equiv.Perm (Fin N), F (σ * Equiv.swap i s) := hsum_eq
      _ = ∑ σ : Equiv.Perm (Fin N), -F σ := 𝒢                rfl fun σ _ => hF_swap σ
      _ = -(∑ σ : Equiv.Perm (Fin N), F σ) := ĝ                      F
  linarith

/-- **Jacobi's derivative formula** for a smooth matrix family `M : ℝ → Matrix (Fin N) (Fin N) ℝ`:
`HasDerivAt (fun s => (M s).det) (∑ i, ∑ j, (M t).adjugate j i * M' i j) t`. -/
lemma hasDerivAt_det_matrix {N : ℕ} {M : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {M' : Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) :
    HasDerivAt (fun s => (M s).det) (∑ i : Fin N, ∑ j : Fin N, (M t).adjugate j i * M' i j) t := by
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      HasDerivAt (fun s => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin N, M s i (σ i))
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin N, M' i (σ i) * ∏ r ∈ 𝒞.erase           i, M t r (σ r)) t := by
    intro σ
    have hprod := HasDerivAt.finsetProd (u := 𝒞          )
      (f := fun i s => M s i (σ i)) (f' := fun i => M' i (σ i)) (fun i _ => hM i (σ i))
    simpa [mul_comm] using hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hsum := HasDerivAt.fun_sum (u := 𝒞          ) fun σ _ => hterm σ
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s => matrix_det_eq_sum_row (M s))).congr_deriv ?_
  symm
  calc ∑ i : Fin N, ∑ j : Fin N, (M t).adjugate j i * M' i j
      = ∑ i : Fin N, ∑ j : Fin N,
          (∑ σ : Equiv.Perm (Fin N),
            if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (M' i j * ∏ r ∈ 𝒞.erase           i, M t r (σ r)) else 0) := by
        refine 𝒢                rfl fun i _ => 𝒢                rfl fun j _ => ?_
        rw [matrix_adjugate_eq_sum (M t) j i, 𝓶             ]
        refine 𝒢                rfl fun σ _ => ?_
        split_ifs <;> ring
    _ = ∑ i : Fin N, ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (M' i (σ i) * ∏ r ∈ 𝒞.erase           i, M t r (σ r)) := by
        refine 𝒢                rfl fun i _ => ?_
        rw [𝓐              ]
        refine 𝒢                rfl fun σ _ => ?_
        rw [𝕗                 𝒞           (σ i), if_pos (𝒰               _)]
    _ = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin N, M' i (σ i) * ∏ r ∈ 𝒞.erase           i, M t r (σ r) := by
        rw [𝓐              ]
        refine 𝒢                rfl fun σ _ => by rw [𝓔             ]

/-- **Homotopy invariance of the Brouwer degree integral** on a cube `Q = [-R, R]^N`:
If `H : ℝ × (Fin N → ℝ) → (Fin N → ℝ)` is `C^∞` and `ρ ≤ ‖H (t, x)‖` for every `t ∈ [0, 1]`
and every boundary point `x ∈ Q` (where `∃ j, |x j| = R`), then
`∫ x in Q, psiBump N ρ (H (0, x)) * det (D_x H (0, x)) = ∫ x in Q, psiBump N ρ (H (1, x)) * det (D_x H (1, x))`. -/
theorem degree_homotopy_invariant {N : ℕ} (hN : 1 ≤ N) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (H : ℝ × (Fin N → ℝ) → (Fin N → ℝ)) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hbdy : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ 𝒬.pi        (fun _ : Fin N => Set.Icc (-R) R),
        (∃ j : Fin N, |x j| = R) → ρ ≤ ‖H (t, x)‖) :
    (∫ x in 𝒬.pi        (fun _ : Fin N => Set.Icc (-R) R),
        psiBump N ρ (H (0, x)) * (fderiv ℝ (fun y => H (0, y)) x).det) =
    (∫ x in 𝒬.pi        (fun _ : Fin N => Set.Icc (-R) R),
        psiBump N ρ (H (1, x)) * (fderiv ℝ (fun y => H (1, y)) x).det) := by
  let Q : Set (Fin N → ℝ) := 𝒬.pi        (fun _ : Fin N => Set.Icc (-R) R)
  have hQ_compact : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hHt_smooth : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun y => H (t, y)) := fun t =>
    hH.comp (contDiff_const.prodMk contDiff_id)
  let J : ℝ → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
    fun t x => LinearMap.toMatrix' (fderiv ℝ (fun y => H (t, y)) x).toLinearMap
  have hJ_det : ∀ t x, (fderiv ℝ (fun y => H (t, y)) x).det = (J t x).det := fun t x => by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  have hJ_eq_fderiv : ∀ t x i j,
      J t x i j = fderiv ℝ (fun p : ℝ × (Fin N → ℝ) => H p i) (t, x) (0, Pi.single j 1) := by
    intro t x i j
    dsimp only [J]
    rw [LinearMap.toMatrix'_apply]
    change fderiv ℝ (fun y => H (t, y)) x (Pi.single j 1) i = _
    have hHdiff : DifferentiableAt ℝ H (t, x) := hH.differentiable (by simp) (t, x)
    have hcomp : HasFDerivAt (fun y => H (t, y))
        ((fderiv ℝ H (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin N → ℝ))) x :=
      hHdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_const t x)
    have hcomp_i : HasFDerivAt (fun p : ℝ × (Fin N → ℝ) => H p i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).comp (fderiv ℝ H (t, x))) (t, x) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasFDerivAt.comp (t, x) hHdiff.hasFDerivAt
    rw [hcomp.fderiv, hcomp_i.fderiv]
    rfl
  let dtH : ℝ → (Fin N → ℝ) → Fin N → ℝ :=
    fun t x i => fderiv ℝ (fun p : ℝ × (Fin N → ℝ) => H p i) (t, x) (1, 0)
  have hdtH_deriv : ∀ t x i, HasDerivAt (fun s => H (s, x) i) (dtH t x i) t := by
    intro t x i
    have hHi : DifferentiableAt ℝ (fun p : ℝ × (Fin N → ℝ) => H p i) (t, x) :=
      ((contDiff_apply ℝ ℝ i).comp hH).differentiable (by simp) (t, x)
    have hins : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Fin N → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact hHi.hasFDerivAt.comp_hasDerivAt t hins
  have hJ_smooth_pair : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin N → ℝ) => J p.1 p.2 i j) := by
    intro i j
    have heq : (fun p : ℝ × (Fin N → ℝ) => J p.1 p.2 i j) =
        fun p => fderiv ℝ (fun q : ℝ × (Fin N → ℝ) => H q i) p (0, Pi.single j 1) :=
      funext fun p => hJ_eq_fderiv p.1 p.2 i j
    rw [heq]
    have hHi : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin N → ℝ) => H q i) :=
      (contDiff_apply ℝ ℝ i).comp hH
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single j (1 : ℝ))).contDiff.comp
      (hHi.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast))
  have hdtH_smooth_pair : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin N → ℝ) => dtH p.1 p.2 i) := by
    intro i
    have hHi : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin N → ℝ) => H q i) :=
      (contDiff_apply ℝ ℝ i).comp hH
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin N → ℝ))).contDiff.comp
      (hHi.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast))
  let dtJ : ℝ → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
    fun t x i j => fderiv ℝ (fun p : ℝ × (Fin N → ℝ) => J p.1 p.2 i j) (t, x) (1, 0)
  have hdtJ_deriv : ∀ t x i j, HasDerivAt (fun s => J s x i j) (dtJ t x i j) t := by
    intro t x i j
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × (Fin N → ℝ) => J p.1 p.2 i j) (t, x) :=
      (hJ_smooth_pair i j).differentiable (by simp) (t, x)
    have hins : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Fin N → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact hdiff.hasFDerivAt.comp_hasDerivAt t hins
  have hdtJ_eq_dx_dtH : ∀ t x i j, dtJ t x i j = partialDeriv (fun y => dtH t y i) j x := by
    intro t x i j
    have hHi : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin N → ℝ) => H q i) :=
      (contDiff_apply ℝ ℝ i).comp hH
    have h1 : dtJ t x i j =
        fderiv ℝ (fun p => fderiv ℝ (fun q => H q i) p (0, Pi.single j 1)) (t, x) (1, 0) := by
      dsimp only [dtJ]
      have hfn : (fun p : ℝ × (Fin N → ℝ) => J p.1 p.2 i j) =
          fun p => fderiv ℝ (fun q : ℝ × (Fin N → ℝ) => H q i) p (0, Pi.single j 1) :=
        funext fun p => hJ_eq_fderiv p.1 p.2 i j
      rw [hfn]
    have h2 : partialDeriv (fun y => dtH t y i) j x =
        fderiv ℝ (fun p => fderiv ℝ (fun q => H q i) p (1, 0)) (t, x) (0, Pi.single j 1) := by
      dsimp only [partialDeriv, dtH]
      have hdiff : DifferentiableAt ℝ (fun p => fderiv ℝ (fun q => H q i) p (1, 0)) (t, x) :=
        (hdtH_smooth_pair i).differentiable (by simp) (t, x)
      have hcomp := hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_const t x)
      change fderiv ℝ ((fun p => fderiv ℝ (fun q => H q i) p (1, 0)) ∘ fun y => (t, y)) x
        (Pi.single j 1) = _
      rw [hcomp.fderiv]
      rfl
    rw [h1, h2]
    exact fderiv_partial_comm hHi (t, x) (0, Pi.single j 1) (1, 0)
  let V : Fin N → ℝ → (Fin N → ℝ) → ℝ :=
    fun j t x => psiBump N ρ (H (t, x)) * ∑ i : Fin N, (J t x).adjugate j i * dtH t x i
  let F : ℝ → (Fin N → ℝ) → ℝ := fun t x => psiBump N ρ (H (t, x)) * (J t x).det
  let F' : ℝ → (Fin N → ℝ) → ℝ := fun t x =>
    ∑ j : Fin N, partialDeriv (fun y => V j t y) j x
  have hadj_smooth_pair : ∀ j i, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin N → ℝ) => (J p.1 p.2).adjugate j i) := by
    intro j i
    have heq : (fun p : ℝ × (Fin N → ℝ) => (J p.1 p.2).adjugate j i) =
        fun p => ∑ σ : Equiv.Perm (Fin N),
          if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ r ∈ 𝒞.erase           i, J p.1 p.2 r (σ r) else 0 :=
      funext fun (p : ℝ × (Fin N → ℝ)) => matrix_adjugate_eq_sum (J p.1 p.2) j i
    rw [heq]
    refine ContDiff.sum fun σ _ => ?_
    split_ifs
    · exact contDiff_const.mul (contDiff_finsetProd (𝒞.erase           i)
        (fun r (p : ℝ × (Fin N → ℝ)) => J p.1 p.2 r (σ r)) fun r _ => hJ_smooth_pair r (σ r))
    · exact contDiff_const
  have hV_c1_pair : ∀ j, ContDiff ℝ 1 (fun p : ℝ × (Fin N → ℝ) => V j p.1 p.2) := by
    intro j
    have hpsi : ContDiff ℝ 1 (fun p : ℝ × (Fin N → ℝ) => psiBump N ρ (H p)) :=
      (contDiff_psiBump hρ).comp (hH.of_le (by simp))
    have hsum : ContDiff ℝ 1 (fun p : ℝ × (Fin N → ℝ) => ∑ i : Fin N, (J p.1 p.2).adjugate j i * dtH p.1 p.2 i) :=
      ContDiff.sum fun i _ =>
        ((hadj_smooth_pair j i).of_le (by simp)).mul ((hdtH_smooth_pair i).of_le (by simp))
    exact hpsi.mul hsum
  have hV_diff_x : ∀ j t x, DifferentiableAt ℝ (fun y => V j t y) x := fun j t x =>
    ((hV_c1_pair j).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
  have hF_deriv : ∀ t x, HasDerivAt (fun s => F s x) (F' t x) t := by
    intro t x
    have hpsi_diff : DifferentiableAt ℝ (psiBump N ρ) (H (t, x)) :=
      (contDiff_psiBump hρ).differentiable (by simp) _
    have hHs_deriv : HasDerivAt (fun s => H (s, x)) (dtH t x) t :=
      hasDerivAt_pi.mpr fun i => hdtH_deriv t x i
    have hpsi_t : HasDerivAt (fun s => psiBump N ρ (H (s, x)))
        (fderiv ℝ (psiBump N ρ) (H (t, x)) (dtH t x)) t := by
      change HasDerivAt (psiBump N ρ ∘ fun s => H (s, x)) _ t
      exact hpsi_diff.hasFDerivAt.comp_hasDerivAt t hHs_deriv
    have hdet_t : HasDerivAt (fun s => (J s x).det)
        (∑ i : Fin N, ∑ j : Fin N, (J t x).adjugate j i * dtJ t x i j) t :=
      hasDerivAt_det_matrix fun i j => hdtJ_deriv t x i j
    have hprod := hpsi_t.mul hdet_t
    refine hprod.congr_deriv ?_
    have hVj_deriv : ∀ j : Fin N,
        partialDeriv (fun y => V j t y) j x =
        partialDeriv (fun y => psiBump N ρ (H (t, y))) j x *
            (∑ i : Fin N, (J t x).adjugate j i * dtH t x i) +
          psiBump N ρ (H (t, x)) *
            (∑ i : Fin N, partialDeriv (fun y => (J t y).adjugate j i) j x * dtH t x i +
              ∑ i : Fin N, (J t x).adjugate j i * partialDeriv (fun y => dtH t y i) j x) := by
      intro j
      have hpsi_x : DifferentiableAt ℝ (fun y => psiBump N ρ (H (t, y))) x :=
        ((contDiff_psiBump hρ).comp ((hHt_smooth t).of_le (by simp))).differentiable (by simp) x
      have hadj_x : ∀ i, DifferentiableAt ℝ (fun y => (J t y).adjugate j i) x := fun i =>
        ((hadj_smooth_pair j i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
      have hdtH_x : ∀ i, DifferentiableAt ℝ (fun y => dtH t y i) x := fun i =>
        ((hdtH_smooth_pair i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
      have hsum_d : HasDerivAt
          (fun u => ∑ i : Fin N, (J t (𝒶               x j u)).adjugate j i * dtH t (𝒶               x j u) i)
          (∑ i : Fin N, (partialDeriv (fun y => (J t y).adjugate j i) j x * dtH t x i +
            (J t x).adjugate j i * partialDeriv (fun y => dtH t y i) j x)) (x j) := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have h1 := hasDerivAt_update_coord (fun y => (J t y).adjugate j i) j x (hadj_x i)
        have h2 := hasDerivAt_update_coord (fun y => dtH t y i) j x (hdtH_x i)
        simpa [𝓩                      ] using h1.fun_mul h2
      have hV_d := (hasDerivAt_update_coord (fun y => psiBump N ρ (H (t, y))) j x hpsi_x).fun_mul hsum_d
      have hV_d' := hasDerivAt_update_coord (fun y => V j t y) j x (hV_diff_x j t x)
      have heq := hV_d'.unique (by simpa [V, 𝓩                      ] using hV_d)
      rw [heq, 𝔈                     ]
    have hpsi_x_j : ∀ j : Fin N,
        partialDeriv (fun y => psiBump N ρ (H (t, y))) j x =
        ∑ r : Fin N, fderiv ℝ (psiBump N ρ) (H (t, x)) (Pi.single r 1) * J t x r j := by
      intro j
      have hHt_diff : DifferentiableAt ℝ (fun y => H (t, y)) x :=
        (hHt_smooth t).differentiable (by simp) x
      have hcomp := hpsi_diff.hasFDerivAt.comp x hHt_diff.hasFDerivAt
      dsimp only [partialDeriv]
      change fderiv ℝ (psiBump N ρ ∘ fun y => H (t, y)) x (Pi.single j 1) = _
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      have hvec : fderiv ℝ (fun y => H (t, y)) x (Pi.single j 1) =
          ∑ r : Fin N, J t x r j • Pi.single r (1 : ℝ) := by
        ext r
        simp [J, LinearMap.toMatrix'_apply, 𝓧               , Pi.single_apply]
      rw [hvec, map_sum]
      refine 𝒢                rfl fun r _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hTerm1 : (∑ j : Fin N, partialDeriv (fun y => psiBump N ρ (H (t, y))) j x *
        ∑ i : Fin N, (J t x).adjugate j i * dtH t x i) =
        fderiv ℝ (psiBump N ρ) (H (t, x)) (dtH t x) * (J t x).det := by
      have hdtH_exp : fderiv ℝ (psiBump N ρ) (H (t, x)) (dtH t x) =
          ∑ r : Fin N, fderiv ℝ (psiBump N ρ) (H (t, x)) (Pi.single r 1) * dtH t x r := by
        have hvec : dtH t x = ∑ r : Fin N, dtH t x r • Pi.single r (1 : ℝ) := by
          ext r; simp [𝓧               , Pi.single_apply]
        conv_lhs => rw [hvec]
        rw [map_sum]
        refine 𝒢                rfl fun r _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have hJadj : ∀ r i : Fin N, ∑ j : Fin N, J t x r j * (J t x).adjugate j i =
          if r = i then (J t x).det else 0 := by
        intro r i
        have hmul := congr_fun (congr_fun (ĕ                   (J t x)) r) i
        simpa [𝕝               , 𝕚               ] using hmul
      calc ∑ j : Fin N, partialDeriv (fun y => psiBump N ρ (H (t, y))) j x *
              ∑ i : Fin N, (J t x).adjugate j i * dtH t x i
          = ∑ j : Fin N, ∑ r : Fin N, ∑ i : Fin N,
              fderiv ℝ (psiBump N ρ) (H (t, x)) (Pi.single r 1) * dtH t x i *
                (J t x r j * (J t x).adjugate j i) := by
            refine 𝒢                rfl fun j _ => ?_
            rw [hpsi_x_j j, 𝓶             ]
            refine 𝒢                rfl fun r _ => ?_
            rw [𝓔             ]
            refine 𝒢                rfl fun i _ => by ring
        _ = ∑ r : Fin N, ∑ i : Fin N,
              fderiv ℝ (psiBump N ρ) (H (t, x)) (Pi.single r 1) * dtH t x i *
                (∑ j : Fin N, J t x r j * (J t x).adjugate j i) := by
            rw [𝓐              ]
            refine 𝒢                rfl fun r _ => ?_
            rw [𝓐              ]
            refine 𝒢                rfl fun i _ => by rw [𝓔             ]
        _ = ∑ r : Fin N, fderiv ℝ (psiBump N ρ) (H (t, x)) (Pi.single r 1) * dtH t x r * (J t x).det := by
            refine 𝒢                rfl fun r _ => ?_
            simp [hJadj r]
        _ = fderiv ℝ (psiBump N ρ) (H (t, x)) (dtH t x) * (J t x).det := by
            rw [hdtH_exp, 𝓶             ]
    have hTerm2 : (∑ j : Fin N, ∑ i : Fin N,
        partialDeriv (fun y => (J t y).adjugate j i) j x * dtH t x i) = 0 := by
      rw [𝓐              ]
      refine 𝔗                  fun i _ => ?_
      rw [← 𝓶             , piola_identity (fun y => H (t, y)) (hHt_smooth t) x i, zero_mul]
    have hTerm3 : (∑ j : Fin N, ∑ i : Fin N,
        (J t x).adjugate j i * partialDeriv (fun y => dtH t y i) j x) =
        ∑ i : Fin N, ∑ j : Fin N, (J t x).adjugate j i * dtJ t x i j := by
      rw [𝓐              ]
      refine 𝒢                rfl fun i _ => 𝒢                rfl fun j _ => ?_
      rw [hdtJ_eq_dx_dtH t x i j]
    symm
    calc F' t x
        = (∑ j : Fin N, partialDeriv (fun y => psiBump N ρ (H (t, y))) j x *
            ∑ i : Fin N, (J t x).adjugate j i * dtH t x i) +
          psiBump N ρ (H (t, x)) *
            ((∑ j : Fin N, ∑ i : Fin N, partialDeriv (fun y => (J t y).adjugate j i) j x * dtH t x i) +
              (∑ j : Fin N, ∑ i : Fin N, (J t x).adjugate j i * partialDeriv (fun y => dtH t y i) j x)) := by
          dsimp only [F']
          simp_rw [hVj_deriv, 𝔈                     , ← 𝓔             , 𝔈                     ]
      _ = fderiv ℝ (psiBump N ρ) (H (t, x)) (dtH t x) * (J t x).det +
          psiBump N ρ (H (t, x)) * ∑ i : Fin N, ∑ j : Fin N, (J t x).adjugate j i * dtJ t x i j := by
          rw [hTerm1, hTerm2, zero_add, hTerm3]
  have hF'_cont : Continuous (fun p : ℝ × (Fin N → ℝ) => F' p.1 p.2) := by
    have hterm_cont : ∀ j : Fin N,
        Continuous (fun p : ℝ × (Fin N → ℝ) => partialDeriv (fun y => V j p.1 y) j p.2) := by
      intro j
      have heq : (fun p : ℝ × (Fin N → ℝ) => partialDeriv (fun y => V j p.1 y) j p.2) =
          fun p => fderiv ℝ (fun q : ℝ × (Fin N → ℝ) => V j q.1 q.2) p (0, Pi.single j 1) := by
        ext p
        dsimp only [partialDeriv]
        have hdiff : DifferentiableAt ℝ (fun q : ℝ × (Fin N → ℝ) => V j q.1 q.2) p :=
          (hV_c1_pair j).differentiable (by simp) p
        have hcomp := hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_const p.1 p.2)
        change fderiv ℝ ((fun q : ℝ × (Fin N → ℝ) => V j q.1 q.2) ∘ fun y => (p.1, y)) p.2
          (Pi.single j 1) = _
        rw [hcomp.fderiv]
        rfl
      rw [heq]
      have hfd_cont : Continuous (fderiv ℝ (fun q : ℝ × (Fin N → ℝ) => V j q.1 q.2)) :=
        (hV_c1_pair j).continuous_fderiv (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single j (1 : ℝ))).continuous.comp hfd_cont
    exact continuous_finsetSum _ fun j _ => hterm_cont j
  have hint_F'_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ x in Q, F' t x = 0 := by
    intro t ht
    have hcont_j : ∀ j : Fin N, Continuous (fun x => partialDeriv (fun y => V j t y) j x) := by
      intro j
      have hdiff_cont : Continuous (fderiv ℝ (fun y => V j t y)) :=
        ((hV_c1_pair j).comp (contDiff_const.prodMk contDiff_id)).continuous_fderiv (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).continuous.comp hdiff_cont
    have hint_j : ∀ j : Fin N, IntegrableOn (fun x => partialDeriv (fun y => V j t y) j x) Q :=
      fun j => (hcont_j j).continuousOn.integrableOn_compact hQ_compact
    rw [𝖀                                _ fun j _ => hint_j j]
    refine 𝔗                  fun j _ => ?_
    cases N with
    | zero => omega
    | succ N' =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N' + 1) => ℝ) j
      have hmp : MeasurePreserving e volume (volume.prod volume) := by
        rw [𝒥                      , 𝒥                      ]
        exact 𝓍                                             
          (fun _ : Fin (N' + 1) => (volume : Measure ℝ)) j
      let Q' : Set (Fin N' → ℝ) := 𝒬.pi        (fun _ => Set.Icc (-R) R)
      have hpre : Q = e ⁻¹' (Set.Icc (-R) R ×ˢ Q') := by
        ext x
        simp only [Q, Q', 𝔮              , 𝕰               , 𝕷           ]
        constructor
        · intro hx
          exact ⟨hx j, fun r => hx (j.succAbove r)⟩
        · rintro ⟨hj, hr⟩ i
          by_cases hij : i = j
          · subst hij; exact hj
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
            exact hr r
      let g : ℝ × (Fin N' → ℝ) → ℝ :=
        fun p => partialDeriv (fun y => V j t y) j (j.insertNth (α := fun _ => ℝ) p.1 p.2)
      have hcomp_eq : ∀ x : Fin (N' + 1) → ℝ,
          partialDeriv (fun y => V j t y) j x = g (e x) := by
        intro x
        have hsymm : e.symm (e x) = x := e.symm_apply_apply x
        change partialDeriv (fun y => V j t y) j x = partialDeriv (fun y => V j t y) j (e.symm (e x))
        rw [hsymm]
      have hcont_ins : Continuous (fun p : ℝ × (Fin N' → ℝ) =>
          j.insertNth (α := fun _ => ℝ) p.1 p.2) := by
        rw [continuous_pi_iff]
        intro i
        by_cases hij : i = j
        · rw [hij]
          have heq : (fun p : ℝ × (Fin N' → ℝ) => j.insertNth (α := fun _ => ℝ) p.1 p.2 j) = Prod.fst := by
            ext p; simp
          rw [heq]; exact continuous_fst
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
          have heq : (fun p : ℝ × (Fin N' → ℝ) => j.insertNth (α := fun _ => ℝ) p.1 p.2 (j.succAbove r)) =
              (fun v : Fin N' → ℝ => v r) ∘ Prod.snd := by
            ext p; simp
          rw [heq]; exact (continuous_apply r).comp continuous_snd
      calc ∫ x in Q, partialDeriv (fun y => V j t y) j x
          = ∫ x in e ⁻¹' (Set.Icc (-R) R ×ˢ Q'), g (e x) := by
            rw [hpre]
            exact 𝒳                                  
              (e.measurableSet_preimage.mpr (measurableSet_Icc.prod
                (MeasurableSet.univ_pi fun _ => measurableSet_Icc)))
              fun x _ => hcomp_eq x
        _ = ∫ p in Set.Icc (-R) R ×ˢ Q', g p ∂(volume.prod volume) :=
            hmp.setIntegral_preimage_emb e.measurableEmbedding g _
        _ = ∫ p in Q' ×ˢ Set.Icc (-R) R, g (p.2, p.1) ∂(volume.prod volume) := by
            have hswap := 𝕙                                           
              (μ := (volume : Measure (Fin N' → ℝ))) (ν := (volume : Measure ℝ))
            have hpre_swap : (Prod.swap : (Fin N' → ℝ) × ℝ → ℝ × (Fin N' → ℝ)) ⁻¹'
                (Set.Icc (-R) R ×ˢ Q') = Q' ×ˢ Set.Icc (-R) R := by
              ext ⟨v, u⟩; simp [and_comm]
            have h1 := hswap.setIntegral_preimage_emb (MeasurableEquiv.prodComm).measurableEmbedding g
              (Set.Icc (-R) R ×ˢ Q')
            rw [hpre_swap] at h1
            exact h1.symm
        _ = ∫ v in Q', ∫ u in Set.Icc (-R) R, g (u, v) := by
            have hint_swap : IntegrableOn (fun p : (Fin N' → ℝ) × ℝ => g (p.2, p.1))
                (Q' ×ˢ Set.Icc (-R) R) (volume.prod volume) :=
              (((hcont_j j).comp hcont_ins).comp continuous_swap).continuousOn.integrableOn_compact
                ((isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc)
            exact 𝔐                              _ hint_swap
        _ = 0 := by
            refine 𝕼                                                   fun v hv => ?_
            rw [𝖄                                         ,
                ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
            have hftc : ∀ u ∈ Set.uIcc (-R) R,
                HasDerivAt (fun s => V j t (j.insertNth (α := fun _ => ℝ) s v)) (g (u, v)) u := by
              intro u _
              have h1 := hasDerivAt_update_coord (fun y => V j t y) j
                (j.insertNth (α := fun _ => ℝ) u v) (hV_diff_x j t _)
              have hupd2 : (fun s => 𝒶               (j.insertNth (α := fun _ => ℝ) u v) j s) =
                  fun s => j.insertNth (α := fun _ => ℝ) s v := by
                ext s i
                by_cases hij : i = j
                · subst hij; simp
                · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
                  simp
              simpa [hupd2, g] using h1
            have hint_u : IntervalIntegrable (fun u => g (u, v)) volume (-R) R :=
              (((hcont_j j).comp hcont_ins).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_u]
            have hmemR : j.insertNth (α := fun _ => ℝ) R v ∈ Q := by
              intro i _
              by_cases hij : i = j
              · subst hij; simp [neg_le_self hR.le]
              · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
                simpa using hv r (𝒵            r)
            have hmemNegR : j.insertNth (α := fun _ => ℝ) (-R) v ∈ Q := by
              intro i _
              by_cases hij : i = j
              · subst hij; simp [neg_le_self hR.le]
              · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
                simpa using hv r (𝒵            r)
            have hVR : V j t (j.insertNth (α := fun _ => ℝ) R v) = 0 := by
              have hnorm := hbdy t ht _ hmemR ⟨j, by simp [abs_of_pos hR]⟩
              simp [V, psiBump_eq_zero_of_norm_ge hρ hnorm]
            have hVNegR : V j t (j.insertNth (α := fun _ => ℝ) (-R) v) = 0 := by
              have hnorm := hbdy t ht _ hmemNegR ⟨j, by simp [abs_of_pos hR]⟩
              simp [V, psiBump_eq_zero_of_norm_ge hρ hnorm]
            rw [hVR, hVNegR, sub_self]
  let I : ℝ → ℝ := fun t => ∫ x in Q, F t x
  have hF_cont : Continuous (fun p : ℝ × (Fin N → ℝ) => F p.1 p.2) := by
    have hpsi : Continuous (fun p : ℝ × (Fin N → ℝ) => psiBump N ρ (H p)) :=
      (contDiff_psiBump hρ).continuous.comp hH.continuous
    have hdet : Continuous (fun p : ℝ × (Fin N → ℝ) => (J p.1 p.2).det) := by
      have heq : (fun p : ℝ × (Fin N → ℝ) => (J p.1 p.2).det) =
          fun p => ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ i : Fin N, J p.1 p.2 (σ i) i := by
        ext p; simp [𝔟               ]
      rw [heq]
      exact continuous_finsetSum _ fun σ _ =>
        continuous_const.smul (continuous_finsetProd _ fun i _ => (hJ_smooth_pair (σ i) i).continuous)
    exact hpsi.mul hdet
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ p ∈ Set.Icc (-1 : ℝ) 2 ×ˢ Q, ‖F' p.1 p.2‖ ≤ B := by
    have hcomp : IsCompact (Set.Icc (-1 : ℝ) 2 ×ˢ Q) := isCompact_Icc.prod hQ_compact
    have hne : (Set.Icc (-1 : ℝ) 2 ×ˢ Q).Nonempty :=
      ⟨(0, 0), ⟨by norm_num, by norm_num⟩, fun _ _ => ⟨neg_nonpos.mpr hR.le, hR.le⟩⟩
    obtain ⟨p₀, _, hp₀⟩ := hcomp.exists_isMaxOn hne hF'_cont.norm.continuousOn
    exact ⟨‖F' p₀.1 p₀.2‖, fun p hp => hp₀ hp⟩
  have hI_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt I 0 t := by
    intro t ht
    have hmem_nhds : Set.Ioo (-1 : ℝ) 2 ∈ 𝓝 t :=
      isOpen_Ioo.mem_nhds ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict Q) (F := F) (F' := F') (bound := fun _ => max B 0) (s := Set.Ioo (-1 : ℝ) 2)
      hmem_nhds
      (Eventually.of_forall fun s => (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hQ_compact)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((ae_restrict_iff' hQ_meas).mpr (Eventually.of_forall fun x hx s hs =>
        (hB (s, x) ⟨⟨hs.1.le, hs.2.le⟩, hx⟩).trans (le_max_left _ _)))
      (integrableOn_const (hs := hQ_compact.measure_lt_top.ne))
      (Eventually.of_forall fun x s _ => hF_deriv s x)
    simpa [I, hint_F'_zero t ht] using h1.2
  have hI_eq : I 1 - I 0 = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := I) (f' := fun _ => (0 : ℝ)) (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun t ht => hI_deriv t (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht))
      (continuous_const.intervalIntegrable 0 1)
    simpa using hftc.symm
  have hI01 : I 0 = I 1 := by linarith
  simpa only [I, F, hJ_det] using hI01

end -- Degree.lean

section -- Bezout.lean

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Part 1: Complex polynomial smoothness, derivatives, and growth bound -/

lemma contDiff_mvPolynomial_eval_C {k : ℕ} (p : MvPolynomial (Fin k) ℂ) :
    ContDiff ℂ (⊤ : ℕ∞) (fun z : Fin k → ℂ => 𝒜                 z p) := by
  induction p using 𝓳                         with
  | C c =>
    simpa [𝓈                  ] using contDiff_const
  | add p q hp hq =>
    simpa [map_add] using hp.add hq
  | mul_X p i hp =>
    have hX : ContDiff ℂ (⊤ : ℕ∞) (fun z : Fin k → ℂ => 𝒜                 z (𝓚              i)) := by
      simpa [𝓠                  ] using contDiff_apply ℂ ℂ i
    simpa [map_mul] using hp.mul hX

lemma mvPolynomial_eval_norm_le {k m : ℕ} (p : MvPolynomial (Fin k) ℂ)
    (hdeg : p.totalDegree ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin k → ℂ, 1 ≤ ‖z‖ → ‖𝒜                 z p‖ ≤ C * ‖z‖ ^ m := by
  refine ⟨∑ d ∈ p.support, ‖p.coeff d‖, 𝓹                 fun _ _ => norm_nonneg _, ?_⟩
  intro z hz
  rw [𝖎                    , 𝓶             ]
  refine (norm_sum_le _ _).trans (𝓛                 fun d hd => ?_)
  rw [norm_mul, norm_prod]
  have hprod : ∏ i : Fin k, ‖z i ^ d i‖ ≤ ‖z‖ ^ m := by
    calc ∏ i : Fin k, ‖z i ^ d i‖
        = ∏ i : Fin k, ‖z i‖ ^ d i := 𝔜                 rfl fun i _ => norm_pow _ _
      _ ≤ ∏ i : Fin k, ‖z‖ ^ d i :=
          ĩ                   (fun i _ => pow_nonneg (norm_nonneg _) _)
            fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _
      _ = ‖z‖ ^ (∑ i : Fin k, d i) := by rw [ħ                         ]
      _ ≤ ‖z‖ ^ m := by
          refine pow_le_pow_right₀ hz ?_
          have hsum_eq : ∑ i : Fin k, d i = d.sum fun _ e => e := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          have htd : d.sum (fun _ e => e) ≤ p.totalDegree := by
            rw [𝓎                       ]
            exact 𝔳             (f := fun s : Fin k →₀ ℕ => s.sum fun _ e => e) hd
          omega
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-! ### Part 2: Finite disjoint union helper for set integrals -/

private lemma setIntegral_biUnion_finset_real {α : Type} [MeasurableSpace α] {μ : Measure α}
    {ι : Type} [DecidableEq ι] (s : Finset ι) {t : ι → Set α} {f : α → ℝ}
    (ht : ∀ i ∈ s, MeasurableSet (t i))
    (hdisj : (s : Set ι).PairwiseDisjoint t)
    (hint : ∀ i ∈ s, IntegrableOn f (t i) μ) :
    ∫ x in ⋃ i ∈ s, t i, f x ∂μ = ∑ i ∈ s, ∫ x in t i, f x ∂μ := by
  induction s using 𝔒                   with
  | empty => simp
  | insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, t i) = t a ∪ ⋃ i ∈ s, t i := by
      ext x; simp
    have hdisj_a : Disjoint (t a) (⋃ i ∈ s, t i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (𝓯                      a s) (𝓀                        hi)
        (fun heq => ha (heq ▸ hi))
    have hmeas_rest : MeasurableSet (⋃ i ∈ s, t i) :=
      𝔧                            s fun i hi => ht i (𝓀                        hi)
    have hint_rest : IntegrableOn f (⋃ i ∈ s, t i) μ := by
      rw [integrableOn_finset_iUnion]
      intro i hi
      exact hint i (𝓀                        hi)
    rw [hunion, 𝓪                               hdisj_a hmeas_rest
        (hint a (𝓯                      a s)) hint_rest,
        ġ                 ha, ih]
    · intro i hi; exact ht i (𝓀                        hi)
    · exact hdisj.subset (Ĳ.mpr                 (ĥ                    a s))
    · intro i hi; exact hint i (𝓀                        hi)

/-! ### Part 3: Persistence of simple complex zeros under degree-D perturbation -/

/-- Given a complex polynomial map `G : Fin k → MvPolynomial (Fin k) ℂ`, `D : ℕ`, and a finite
set `S` of simple zeros of `G`, there exists `ε > 0` such that `Gt(z)_i = G_i(z) + ε z_i^D`
admits an injection `qt : S → (Fin k → ℂ)` into simple zeros of `Gt`. -/
lemma persist_simple_zeros {k D : ℕ} (G : Fin k → MvPolynomial (Fin k) ℂ)
    (S : Finset (Fin k → ℂ))
    (hzero : ∀ q ∈ S, ∀ i, 𝒜                 q (G i) = 0)
    (hnondeg : ∀ q ∈ S,
      (LinearMap.toMatrix' (fderiv ℂ (fun z i => 𝒜                 z (G i)) q).toLinearMap).det ≠ 0) :
    ∃ (ε : ℝ) (qt : (Fin k → ℂ) → (Fin k → ℂ)),
      0 < ε ∧
      𝔖         qt (S : Set (Fin k → ℂ)) ∧
      (∀ q ∈ S, ∀ i, 𝒜                 (qt q) (G i) + (ε : ℂ) * (qt q i) ^ D = 0) ∧
      (∀ q ∈ S,
        (fderiv ℝ (fun y => fromComplex (fun i =>
          𝒜                 (toComplex y) (G i) + (ε : ℂ) * (toComplex y i) ^ D))
          (fromComplex (qt q))).det ≠ 0) := by
  classical
  let Gt_C : ℝ → (Fin k → ℂ) → (Fin k → ℂ) :=
    fun ε z i => 𝒜                 z (G i) + (ε : ℂ) * (z i) ^ D
  let Gt_R : ℝ → (Fin (2 * k) → ℝ) → (Fin (2 * k) → ℝ) :=
    fun ε x => fromComplex (Gt_C ε (toComplex x))
  let Φ : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ) :=
    fun u => Fin.cons (u 0) (Gt_R (u 0) (fun j => u j.succ))
  have hGt_C_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin (2 * k) → ℝ) => Gt_R p.1 p.2) := by
    have hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin (2 * k) → ℝ) => Gt_C p.1 (toComplex p.2)) := by
      rw [contDiff_pi]
      intro i
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin (2 * k) → ℝ) => 𝒜                 (toComplex p.2) (G i)) :=
        ((contDiff_mvPolynomial_eval_C (G i)).restrict_scalars ℝ).comp
          ((toComplexEquiv k).contDiff.comp contDiff_snd)
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin (2 * k) → ℝ) => (p.1 : ℂ)) :=
        𝓸.contDiff.comp                 contDiff_fst
      have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin (2 * k) → ℝ) => (toComplex p.2 i) ^ D) :=
        (((contDiff_apply ℂ ℂ i).restrict_scalars ℝ).comp
          ((toComplexEquiv k).contDiff.comp contDiff_snd)).pow D
      exact h1.add (h2.mul h3)
    exact (toComplexEquiv k).symm.contDiff.comp hC
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    rw [contDiff_pi]
    intro r
    refine Fin.cases ?_ ?_ r
    · simpa [Φ] using contDiff_apply ℝ ℝ (0 : Fin (2 * k + 1))
    · intro j
      have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin (2 * k + 1) → ℝ =>
          (u 0, (fun t : Fin (2 * k) => u t.succ))) :=
        (contDiff_apply ℝ ℝ 0).prodMk (contDiff_pi.mpr fun t => contDiff_apply ℝ ℝ t.succ)
      have heq : (fun u : Fin (2 * k + 1) → ℝ => Φ u j.succ) =
          ((fun f : Fin (2 * k) → ℝ => f j) ∘ fun p : ℝ × (Fin (2 * k) → ℝ) => Gt_R p.1 p.2) ∘
            fun u => (u 0, fun t => u t.succ) := by
        ext u; simp [Φ]
      rw [heq]
      exact ((contDiff_apply ℝ ℝ j).comp hGt_C_smooth).comp hpair
  have hdet_cont : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) =>
      (fderiv ℝ (Gt_R p.1) p.2).det) := by
    have hfd_eq : ∀ p : ℝ × (Fin (2 * k) → ℝ),
        fderiv ℝ (Gt_R p.1) p.2 =
          (fderiv ℝ (fun q : ℝ × (Fin (2 * k) → ℝ) => Gt_R q.1 q.2) p).comp
            (ContinuousLinearMap.inr ℝ ℝ (Fin (2 * k) → ℝ)) := by
      intro p
      have hdiff : DifferentiableAt ℝ (fun q : ℝ × (Fin (2 * k) → ℝ) => Gt_R q.1 q.2) p :=
        hGt_C_smooth.differentiable (by simp) p
      have hins : HasFDerivAt (fun y : Fin (2 * k) → ℝ => (p.1, y))
          (ContinuousLinearMap.inr ℝ ℝ (Fin (2 * k) → ℝ)) p.2 := by
        have h1 : HasFDerivAt (fun _ : Fin (2 * k) → ℝ => p.1) (0 : (Fin (2 * k) → ℝ) →L[ℝ] ℝ) p.2 :=
          hasFDerivAt_const p.1 p.2
        have h2 : HasFDerivAt (fun y : Fin (2 * k) → ℝ => y) (ContinuousLinearMap.id ℝ _) p.2 :=
          hasFDerivAt_id p.2
        have heq : (0 : (Fin (2 * k) → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin (2 * k) → ℝ)) =
            ContinuousLinearMap.inr ℝ ℝ (Fin (2 * k) → ℝ) := by ext v <;> simp
        simpa [heq] using h1.prodMk h2
      exact (hdiff.hasFDerivAt.comp p.2 hins).fderiv
    have hfd_pair_cont : Continuous (fderiv ℝ (fun q : ℝ × (Fin (2 * k) → ℝ) => Gt_R q.1 q.2)) :=
      hGt_C_smooth.continuous_fderiv (by simp)
    have hcomp_cont : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) => fderiv ℝ (Gt_R p.1) p.2) := by
      simp_rw [hfd_eq]
      exact (ContinuousLinearMap.compL ℝ (Fin (2 * k) → ℝ) (ℝ × (Fin (2 * k) → ℝ)) (Fin (2 * k) → ℝ)
        |>.flip (ContinuousLinearMap.inr ℝ ℝ (Fin (2 * k) → ℝ))).continuous.comp hfd_pair_cont
    exact ContinuousLinearMap.continuous_det.comp hcomp_cont
  have hsep : ∃ r_sep : ℝ, 0 < r_sep ∧
      ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ → 2 * r_sep < ‖fromComplex q₁ - fromComplex q₂‖ := by
    let pairs := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
    rcases pairs.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, zero_lt_one, fun q₁ hq₁ q₂ hq₂ hne' => ?_⟩
      have hmem : (q₁, q₂) ∈ pairs := 𝒴.mpr                 ⟨𝓌.mpr                  ⟨hq₁, hq₂⟩, hne'⟩
      rw [hemp] at hmem; exact (𝓴                   _ hmem).elim
    · obtain ⟨p₀, hp₀, hmin⟩ := pairs.exists_min_image (fun p => ‖fromComplex p.1 - fromComplex p.2‖) hne
      have hp₀_ne : p₀.1 ≠ p₀.2 := (𝒴.mp                 hp₀).2
      have hpos : 0 < ‖fromComplex p₀.1 - fromComplex p₀.2‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro h
        exact hp₀_ne (by simpa [toComplex_fromComplex] using congrArg toComplex h)
      refine ⟨‖fromComplex p₀.1 - fromComplex p₀.2‖ / 4, by positivity, fun q₁ hq₁ q₂ hq₂ hne' => ?_⟩
      have hmem : (q₁, q₂) ∈ pairs := 𝒴.mpr                 ⟨𝓌.mpr                  ⟨hq₁, hq₂⟩, hne'⟩
      have hle := hmin (q₁, q₂) hmem
      linarith
  obtain ⟨r_sep, hr_sep, hsep_dist⟩ := hsep
  have hloc : ∀ q ∈ S, ∃ (δq : ℝ) (γ : ℝ → Fin k → ℂ),
      0 < δq ∧
      ∀ ε : ℝ, 0 < ε → ε < δq →
        ‖fromComplex (γ ε) - fromComplex q‖ < r_sep ∧
        (∀ i, Gt_C ε (γ ε) i = 0) ∧
        (fderiv ℝ (Gt_R ε) (fromComplex (γ ε))).det ≠ 0 := by
    intro q hq
    let xq : Fin (2 * k) → ℝ := fromComplex q
    let uq : Fin (2 * k + 1) → ℝ := Fin.cons 0 xq
    have hG_C_diff : DifferentiableAt ℂ (fun z i => 𝒜                 z (G i)) q :=
      (contDiff_pi.mpr fun i => contDiff_mvPolynomial_eval_C (G i)).differentiable (by simp) q
    have hdet_G0 : (fderiv ℝ (Gt_R 0) xq).det ≠ 0 := by
      have heq : Gt_R 0 = fun y => fromComplex ((fun z i => 𝒜                 z (G i)) (toComplex y)) := by
        ext y j; simp [Gt_R, Gt_C]
      have hH : HasFDerivAt (fun z i => 𝒜                 z (G i))
          (fderiv ℂ (fun z i => 𝒜                 z (G i)) q) (toComplex xq) := by
        have htx : toComplex xq = q := toComplex_fromComplex q
        rw [htx]; exact hG_C_diff.hasFDerivAt
      rw [heq, det_fderiv_realify_of_hasFDerivAt_C hH]
      exact (𝖟.mpr                  (hnondeg q hq)).ne'
    have hΦ_bij : 𝒹                  (fderiv ℝ Φ uq) := by
      have hinj : 𝒿                  (fderiv ℝ Φ uq) := by
        intro v₁ v₂ hv
        let v := v₁ - v₂
        have hv0 : fderiv ℝ Φ uq v = 0 := by rw [map_sub, hv, sub_self]
        have hv_zero : v 0 = 0 := by
          have hdiffΦ : DifferentiableAt ℝ Φ uq := hΦ_smooth.differentiable (by simp) uq
          have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * k + 1) => ℝ) 0).hasFDerivAt.comp uq
            hdiffΦ.hasFDerivAt
          have h2 : HasFDerivAt (fun u : Fin (2 * k + 1) → ℝ => u 0)
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * k + 1) => ℝ) 0) uq :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * k + 1) => ℝ) 0).hasFDerivAt
          have hfun : (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * k + 1) => ℝ) 0) ∘ Φ) =
              fun u => u 0 := by ext u; simp [Φ]
          rw [hfun] at h1
          have heq := congr_arg (fun L => L v) (h1.unique h2)
          have hv0_0 := congr_fun hv0 0
          simpa [hv0_0] using heq.symm
        let w : Fin (2 * k) → ℝ := fun j => v j.succ
        have hv_eq : v = Fin.cons (α := fun _ => ℝ) 0 w := by
          ext r; refine Fin.cases ?_ ?_ r
          · simp [hv_zero]
          · intro j; simp [w]
        let cons0 : (Fin (2 * k) → ℝ) →L[ℝ] (Fin (2 * k + 1) → ℝ) :=
          LinearMap.toContinuousLinearMap
            { toFun := Fin.cons (α := fun _ => ℝ) (0 : ℝ)
              map_add' := fun a b => by ext r; refine Fin.cases (by simp) (fun j => by simp) r
              map_smul' := fun c a => by ext r; refine Fin.cases (by simp) (fun j => by simp) r }
        have hG0_fd : fderiv ℝ (Gt_R 0) xq =
            (ContinuousLinearMap.pi fun j : Fin (2 * k) =>
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * k + 1) => ℝ) j.succ).comp
              ((fderiv ℝ Φ uq).comp cons0) := by
          let tailProj : (Fin (2 * k + 1) → ℝ) →L[ℝ] (Fin (2 * k) → ℝ) :=
            ContinuousLinearMap.pi fun j : Fin (2 * k) =>
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * k + 1) => ℝ) j.succ
          have hdiffΦ : DifferentiableAt ℝ Φ uq := hΦ_smooth.differentiable (by simp) uq
          have hcomp : HasFDerivAt (fun y : Fin (2 * k) → ℝ => tailProj (Φ (cons0 y)))
              (tailProj.comp ((fderiv ℝ Φ uq).comp cons0)) xq := by
            have h1 : HasFDerivAt (fun y => Φ (cons0 y)) ((fderiv ℝ Φ uq).comp cons0) xq := by
              have hfd : HasFDerivAt Φ (fderiv ℝ Φ uq) (cons0 xq) := hdiffΦ.hasFDerivAt
              exact hfd.comp xq cons0.hasFDerivAt
            exact tailProj.hasFDerivAt.comp xq h1
          have hfun : (fun y : Fin (2 * k) → ℝ => tailProj (Φ (cons0 y))) = Gt_R 0 := by
            ext y j; simp [tailProj, Φ, cons0]
          rw [hfun] at hcomp
          exact hcomp.fderiv
        have hw0 : fderiv ℝ (Gt_R 0) xq w = 0 := by
          rw [hG0_fd]
          ext j
          have hcv : cons0 w = v := hv_eq.symm
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.proj_apply, hcv, hv0, Pi.zero_apply]
        have hM_inj : 𝒿                  (fderiv ℝ (Gt_R 0) xq) := by
          let M := LinearMap.toMatrix' (fderiv ℝ (Gt_R 0) xq).toLinearMap
          have hMdet : M.det ≠ 0 := by
            simpa [M, ContinuousLinearMap.det, LinearMap.det_toMatrix'] using hdet_G0
          have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
          intro a b hab
          have h1 : M.mulVec a = M.mulVec b := by
            simpa [M, LinearMap.toMatrix'_mulVec] using hab
          have h2 : M⁻¹.mulVec (M.mulVec a) = M⁻¹.mulVec (M.mulVec b) := congrArg _ h1
          simpa [𝓑                   , 𝔅                      _ hunit] using h2
        have hw_zero : w = 0 := hM_inj (by rw [hw0, map_zero])
        have hv_is0 : v = 0 := by
          rw [hv_eq, hw_zero]; ext r; refine Fin.cases (by simp) (fun j => by simp) r
        exact sub_eq_zero.mp hv_is0
      exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ Φ uq).toLinearMap) hinj⟩
    obtain ⟨V, W, g, _, huqV, _, hWopen, hΦuqW, hg_smooth, hfg, hgf⟩ :=
      local_diffeo_of_bijective isOpen_univ hΦ_smooth.contDiffOn (𝒵            uq) hΦ_bij
    have hΦuq : Φ uq = 0 := by
      have hG0 : Gt_C 0 q = 0 := by ext i; simp [Gt_C, hzero q hq i]
      have hGR0 : Gt_R 0 xq = 0 := by
        ext j
        dsimp only [Gt_R, xq]
        rw [toComplex_fromComplex, hG0]
        dsimp only [fromComplex]
        cases (e2k k).symm j <;> simp
      ext r; refine Fin.cases ?_ ?_ r
      · simp [Φ, uq]
      · intro j; simp [Φ, uq, hGR0]
    rw [hΦuq] at hΦuqW
    have hg0 : g 0 = uq := by
      have h1 := (hfg uq huqV).2
      rwa [hΦuq] at h1
    let tail : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k) → ℝ) := fun u j => u j.succ
    let line : ℝ → (Fin (2 * k + 1) → ℝ) := fun ε => Fin.cons (α := fun _ => ℝ) ε (0 : Fin (2 * k) → ℝ)
    let γ : ℝ → Fin k → ℂ := fun ε => toComplex (tail (g (line ε)))
    have hcont_g : ContinuousAt g 0 := hg_smooth.continuousOn.continuousAt (hWopen.mem_nhds hΦuqW)
    have hcont_line : ContinuousAt line 0 := by
      refine (continuous_pi fun r => ?_).continuousAt
      refine Fin.cases ?_ ?_ r
      · change Continuous (fun ε : ℝ => ε); exact continuous_id
      · intro j; change Continuous (fun _ : ℝ => (0 : ℝ)); exact continuous_const
    have hline0 : line 0 = 0 := by
      ext r; refine Fin.cases (by simp [line]) (fun j => by simp [line]) r
    have hcont_gline : ContinuousAt (fun ε : ℝ => g (line ε)) 0 := by
      have hcg' : ContinuousAt g (line 0) := by rwa [hline0]
      exact hcg'.comp hcont_line
    have htail_cont : Continuous tail := continuous_pi fun j => continuous_apply j.succ
    have hev_W : ∀ᶠ ε in 𝓝 (0 : ℝ), line ε ∈ W :=
      hcont_line.eventually (by rw [hline0]; exact hWopen.mem_nhds hΦuqW)
    have hev_dist : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖fromComplex (γ ε) - xq‖ < r_sep := by
      have hcont_d : ContinuousAt (fun ε : ℝ => ‖tail (g (line ε)) - xq‖) 0 :=
        ((htail_cont.continuousAt.comp hcont_gline).sub continuousAt_const).norm
      have hd0 : ‖tail (g (line 0)) - xq‖ < r_sep := by
        rw [hline0, hg0]
        have : tail uq = xq := by ext j; simp [tail, uq]
        rw [this, sub_self, norm_zero]
        exact hr_sep
      filter_upwards [hcont_d.eventually (gt_mem_nhds hd0)] with ε hε
      simpa [γ, fromComplex_toComplex] using hε
    have hev_det : ∀ᶠ ε in 𝓝 (0 : ℝ), (fderiv ℝ (Gt_R ε) (fromComplex (γ ε))).det ≠ 0 := by
      let F_det : ℝ × (Fin (2 * k) → ℝ) → ℝ := fun p => (fderiv ℝ (Gt_R p.1) p.2).det
      let pairFn : ℝ → ℝ × (Fin (2 * k) → ℝ) := fun ε => (ε, tail (g (line ε)))
      have hcont_pair : ContinuousAt pairFn 0 :=
        continuousAt_id.prodMk (htail_cont.continuousAt.comp hcont_gline)
      have hcont_det_ε : ContinuousAt (F_det ∘ pairFn) 0 :=
        (hdet_cont.continuousAt (x := pairFn 0)).comp hcont_pair
      have hd0 : (F_det ∘ pairFn) 0 ≠ 0 := by
        dsimp only [𝖓                  , F_det, pairFn]
        rw [hline0, hg0]
        have : tail uq = xq := by ext j; simp [tail, uq]
        rwa [this]
      filter_upwards [hcont_det_ε.eventually (isOpen_ne.mem_nhds hd0)] with ε hε
      change (fderiv ℝ (Gt_R ε) (fromComplex (toComplex (tail (g (line ε)))))).det ≠ 0
      rw [fromComplex_toComplex]
      exact hε
    have hev_all := (hev_W.and hev_dist).and hev_det
    obtain ⟨δq, hδq, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
    refine ⟨δq, γ, hδq, fun ε hε0 hεlt => ?_⟩
    have hmem : dist ε 0 < δq := by simpa [Ł           , abs_of_pos hε0] using hεlt
    obtain ⟨⟨hWε, hdistε⟩, hdetε⟩ := hball hmem
    refine ⟨hdistε, ?_, hdetε⟩
    have hΦg : Φ (g (line ε)) = line ε := (hgf _ hWε).2
    have hcoord0 : g (line ε) 0 = ε := by
      have := congr_fun hΦg 0
      simpa [Φ, line] using this
    have htail_zero : Gt_R ε (tail (g (line ε))) = 0 := by
      ext j
      have := congr_fun hΦg j.succ
      simpa [Φ, line, hcoord0, tail] using this
    have hCzero : Gt_C ε (γ ε) = 0 := by
      have := congrArg toComplex htail_zero
      simp only [Gt_R, toComplex_fromComplex] at this
      have hzero_tc : toComplex (0 : Fin (2 * k) → ℝ) = 0 := by
        ext i; exact 𝓬           (by simp [toComplex]) (by simp [toComplex])
      rw [hzero_tc] at this
      exact this
    intro i
    exact congr_fun hCzero i
  choose δq γ hδq hγ using hloc
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨1, id, zero_lt_one, by simp, by simp, by simp⟩
  · let δmin : ℝ := S.attach.inf' (𝓣.mpr                          hSne) (fun p => δq p.1 p.2)
    have hδmin_pos : 0 < δmin := by
      rw [𝓘                 ]
      intro p _
      exact hδq p.1 p.2
    let ε : ℝ := δmin / 2
    have hε_pos : 0 < ε := by positivity
    let qt : (Fin k → ℂ) → (Fin k → ℂ) := fun q => if hq : q ∈ S then γ q hq ε else q
    have hε_lt : ∀ q (hq : q ∈ S), ε < δq q hq := by
      intro q hq
      have hle : δmin ≤ δq q hq :=
        𝓢              (f := fun p : {x // x ∈ S} => δq p.1 p.2) (𝓮                 S ⟨q, hq⟩)
      dsimp only [ε]
      linarith
    refine ⟨ε, qt, hε_pos, ?_, ?_, ?_⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      by_contra hne
      have h1 := (hγ q₁ hq₁ ε hε_pos (hε_lt q₁ hq₁)).1
      have h2 := (hγ q₂ hq₂ ε hε_pos (hε_lt q₂ hq₂)).1
      have hsep12 := hsep_dist q₁ hq₁ q₂ hq₂ hne
      have heq' : γ q₁ hq₁ ε = γ q₂ hq₂ ε := by
        dsimp only [qt] at heq
        rwa [dif_pos (𝕮.mp              hq₁), dif_pos (𝕮.mp              hq₂)] at heq
      have htri : ‖fromComplex q₁ - fromComplex q₂‖ ≤
          ‖fromComplex (γ q₁ hq₁ ε) - fromComplex q₁‖ + ‖fromComplex (γ q₂ hq₂ ε) - fromComplex q₂‖ := by
        have hsub : fromComplex q₁ - fromComplex q₂ =
            -(fromComplex (γ q₁ hq₁ ε) - fromComplex q₁) +
              (fromComplex (γ q₂ hq₂ ε) - fromComplex q₂) := by
          rw [heq']; abel
        rw [hsub]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      linarith
    · intro q hq i
      simpa [qt, hq, Gt_C] using (hγ q hq ε hε_pos (hε_lt q hq)).2.1 i
    · intro q hq
      simpa [qt, hq, Gt_R, Gt_C] using (hγ q hq ε hε_pos (hε_lt q hq)).2.2

/-! ### Part 4: Sector decomposition for the model map `z ↦ ε (z^D - 1)` -/

/-- `a`-th primitive `D`-th root of unity `exp(2π i a / D)`. -/
noncomputable def rootOfUnity (D : ℕ) (a : Fin D) : ℂ :=
  𝒱           (((2 * Real.pi * (a : ℝ) / (D : ℝ)) : ℝ) * Complex.I)

lemma norm_rootOfUnity (D : ℕ) (a : Fin D) : ‖rootOfUnity D a‖ = 1 := by
  simpa [rootOfUnity] using 𝔣                             (2 * Real.pi * (a : ℝ) / (D : ℝ))

lemma rootOfUnity_ne_zero (D : ℕ) (a : Fin D) : rootOfUnity D a ≠ 0 := by
  intro h; have := norm_rootOfUnity D a; rw [h, norm_zero] at this; norm_num at this

lemma rootOfUnity_pow {D : ℕ} (hD : 1 ≤ D) (a : Fin D) : (rootOfUnity D a) ^ D = 1 := by
  unfold rootOfUnity
  rw [← 𝓒                  ]
  have hD0 : (D : ℂ) ≠ 0 := 𝕳.mpr                (by omega)
  have hexp : (D : ℂ) * (↑(2 * Real.pi * (a : ℝ) / (D : ℝ)) * Complex.I) =
      (a : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hD0]
  rw [hexp, 𝓒                  , ā                       , one_pow]

/-- Open angular sector around `rootOfUnity D a` of half-angle `π / (2 * D)`. -/
def openSector (D : ℕ) (a : Fin D) : Set ℂ :=
  {z : ℂ | 0 < (z / rootOfUnity D a).re ∧
    |(z / rootOfUnity D a).im| < 𝓥        (Real.pi / (2 * D)) * (z / rootOfUnity D a).re}

lemma isOpen_openSector (D : ℕ) (a : Fin D) : IsOpen (openSector D a) := by
  have hdiv : Continuous (fun z : ℂ => z / rootOfUnity D a) :=
    continuous_id.div_const _
  have h1 : IsOpen {z : ℂ | 0 < (z / rootOfUnity D a).re} :=
    isOpen_lt continuous_const (𝔹.comp                     hdiv)
  have h2 : IsOpen {z : ℂ | |(z / rootOfUnity D a).im| < 𝓥        (Real.pi / (2 * D)) * (z / rootOfUnity D a).re} :=
    isOpen_lt (continuous_abs.comp (Ć.comp                     hdiv))
      (continuous_const.mul (𝔹.comp                     hdiv))
  exact h1.inter h2

private lemma abs_arg_lt_iff {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) (w : ℂ) :
    (w ≠ 0 ∧ |w.arg| < θ) ↔ (0 < w.re ∧ |w.im| < 𝓥        θ * w.re) := by
  constructor
  · rintro ⟨hw0, harg⟩
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hcos_pos : 0 < 𝔑        w.arg :=
      𝕀                       ⟨by linarith [(abs_lt.mp harg).1], by linarith [(abs_lt.mp harg).2]⟩
    have hre : w.re = ‖w‖ * 𝔑        w.arg := by
      have h := 𝔥               hw0
      rw [eq_div_iff hnorm_pos.ne'] at h
      linarith
    have him : w.im = ‖w‖ * 𝔂        w.arg := by
      have h := 𝕢               w
      rw [eq_div_iff hnorm_pos.ne'] at h
      linarith
    have hre_pos : 0 < w.re := by rw [hre]; positivity
    refine ⟨hre_pos, ?_⟩
    have htan_lt : 𝓥        |w.arg| < 𝓥        θ :=
      𝔎                    
        ⟨by linarith [abs_nonneg w.arg, 𝒸          ], by linarith⟩
        ⟨by linarith [𝒸          ], hθpi⟩
        harg
    have htan_eq : 𝓥        |w.arg| = |w.im| / w.re := by
      rw [𝔄                      ]
      have hsin_abs : 𝔂        |w.arg| = |𝔂        w.arg| := by
        rcases le_total 0 w.arg with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg
            (𝒾                                  h0 (by linarith [(abs_lt.mp harg).2, 𝒸          ]))]
        · rw [abs_of_nonpos h0, 𝓵           , abs_of_nonpos
            (by have := 𝒾                                  (neg_nonneg.mpr h0)
                  (by linarith [(abs_lt.mp harg).1, 𝒸          ]);
                rw [𝓵           ] at this; linarith)]
      rw [hsin_abs, 𝕁           , him, hre, abs_mul, abs_of_pos hnorm_pos]
      field_simp [hnorm_pos.ne', hcos_pos.ne']
    rw [htan_eq, div_lt_iff₀ hre_pos] at htan_lt
    exact htan_lt
  · rintro ⟨hre_pos, him_lt⟩
    have hw0 : w ≠ 0 := by intro h; rw [h, 𝕡              ] at hre_pos; exact lt_irrefl 0 hre_pos
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hcos_pos : 0 < 𝔑        w.arg := by
      rw [𝔥               hw0]; exact div_pos hre_pos hnorm_pos
    have harg_lt_pi2 : |w.arg| < Real.pi / 2 := by
      have hmem := ć                   w
      rw [abs_lt]
      constructor
      · by_contra hle; push Not at hle
        have hcos_le : 𝔑        w.arg ≤ 0 := by
          have := 𝔓                                      (x := -w.arg)
            (by linarith) (by linarith [hmem.1, 𝒸          ])
          simpa [ł           ] using this
        linarith
      · by_contra hle; push Not at hle
        have hcos_le : 𝔑        w.arg ≤ 0 :=
          𝔓                                      hle (by linarith [hmem.2, 𝒸          ])
        linarith
    refine ⟨hw0, ?_⟩
    by_contra hge; push Not at hge
    have htan_le : 𝓥        θ ≤ 𝓥        |w.arg| :=
      𝔎.monotoneOn                    
        ⟨by linarith [𝒸          ], hθpi⟩
        ⟨by linarith [abs_nonneg w.arg, 𝒸          ], harg_lt_pi2⟩
        hge
    have htan_eq : 𝓥        |w.arg| = |w.im| / w.re := by
      rw [𝔄                      , 𝕁           ]
      have hsin_abs : 𝔂        |w.arg| = |𝔂        w.arg| := by
        rcases le_total 0 w.arg with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg
            (𝒾                                  h0 (by linarith [(abs_lt.mp harg_lt_pi2).2, 𝒸          ]))]
        · rw [abs_of_nonpos h0, 𝓵           , abs_of_nonpos
            (by have := 𝒾                                  (neg_nonneg.mpr h0)
                  (by linarith [(abs_lt.mp harg_lt_pi2).1, 𝒸          ]);
                rw [𝓵           ] at this; linarith)]
      rw [hsin_abs, 𝕢              , 𝔥               hw0, abs_div, abs_of_pos hnorm_pos]
      field_simp [hnorm_pos.ne', hre_pos.ne']
    rw [htan_eq, le_div_iff₀ hre_pos] at htan_le
    linarith

lemma mem_openSector_iff {D : ℕ} (hD : 2 ≤ D) (a : Fin D) (z : ℂ) :
    z ∈ openSector D a ↔ z / rootOfUnity D a ≠ 0 ∧ |(z / rootOfUnity D a).arg| < Real.pi / (2 * D) := by
  have hθ0 : 0 < Real.pi / (2 * (D : ℝ)) := by positivity
  have hθpi : Real.pi / (2 * (D : ℝ)) < Real.pi / 2 := by
    have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
    have hpi : 0 < Real.pi := 𝒸          
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact (abs_arg_lt_iff hθ0 hθpi (z / rootOfUnity D a)).symm

private lemma mem_openSector_of_polar {D : ℕ} (hD : 2 ≤ D) (a : Fin D) {z : ℂ} {r θ : ℝ}
    (hr : 0 < r) (hθ : |θ| < Real.pi / (2 * D))
    (hpol : z / rootOfUnity D a = (r : ℂ) * 𝒱           ((θ : ℝ) * Complex.I)) :
    z ∈ openSector D a := by
  have hθpi : Real.pi / (2 * (D : ℝ)) < Real.pi / 2 := by
    have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [𝒸          ]
  have hcos_pos : 0 < 𝔑        θ :=
    𝕀                       ⟨by linarith [(abs_lt.mp hθ).1], by linarith [(abs_lt.mp hθ).2]⟩
  have hre : (z / rootOfUnity D a).re = r * 𝔑        θ := by
    rw [hpol]; simp [Ă                          ]
  have him : (z / rootOfUnity D a).im = r * 𝔂        θ := by
    rw [hpol]; simp [ă                          ]
  refine ⟨by rw [hre]; positivity, ?_⟩
  rw [hre, him, abs_mul, abs_of_pos hr]
  have htan_lt : 𝓥        |θ| < 𝓥        (Real.pi / (2 * D)) :=
    𝔎                    
      ⟨by linarith [abs_nonneg θ, 𝒸          ], by linarith⟩
      ⟨by have hpos : 0 < Real.pi / (2 * (D : ℝ)) := by positivity
          linarith [𝒸          ], hθpi⟩
      hθ
  have hsin_abs : 𝔂        |θ| = |𝔂        θ| := by
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg
        (𝒾                                  h0 (by linarith [(abs_lt.mp hθ).2, 𝒸          ]))]
    · rw [abs_of_nonpos h0, 𝓵           , abs_of_nonpos
        (by have := 𝒾                                  (neg_nonneg.mpr h0)
              (by linarith [(abs_lt.mp hθ).1, 𝒸          ]);
            rw [𝓵           ] at this; linarith)]
  rw [𝔄                      , hsin_abs, 𝕁           , div_lt_iff₀ hcos_pos] at htan_lt
  nlinarith

lemma pairwiseDisjoint_openSector {D : ℕ} (hD : 2 ≤ D) :
    Pairwise (fun a b : Fin D => Disjoint (openSector D a) (openSector D b)) := by
  intro a b hab
  rw [𝒽                ]
  intro z hza hzb
  obtain ⟨hwa0, hwa⟩ := (mem_openSector_iff hD a z).mp hza
  obtain ⟨hwb0, hwb⟩ := (mem_openSector_iff hD b z).mp hzb
  let wa := z / rootOfUnity D a
  let wb := z / rootOfUnity D b
  have hnorm_eq : ‖wa‖ = ‖wb‖ := by
    simp [wa, wb, norm_rootOfUnity]
  have hnorm_pos : (‖wa‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwa0)
  have hratio : rootOfUnity D b / rootOfUnity D a = wa / wb := by
    dsimp only [wa, wb]
    have ha0 := rootOfUnity_ne_zero D a
    have hb0 := rootOfUnity_ne_zero D b
    have hz0 : z ≠ 0 := by intro h; rw [h, zero_div] at hwa0; exact hwa0 rfl
    field_simp [ha0, hb0, hz0]
  have hexp_ratio : 𝒱           (((2 * Real.pi * ((b : ℝ) - (a : ℝ)) / D - (wa.arg - wb.arg)) : ℝ) * Complex.I) = 1 := by
    have h1 : rootOfUnity D b / rootOfUnity D a =
        𝒱           (((2 * Real.pi * ((b : ℝ) - (a : ℝ)) / D) : ℝ) * Complex.I) := by
      unfold rootOfUnity
      rw [← 𝓨              ]
      congr 1; push_cast; ring
    have h2 : wa / wb = 𝒱           (((wa.arg - wb.arg) : ℝ) * Complex.I) := by
      have hwa_pol := 𝒲                              wa
      have hwb_pol := 𝒲                              wb
      calc wa / wb
          = (↑‖wa‖ * 𝒱           (↑wa.arg * Complex.I)) / (↑‖wb‖ * 𝒱           (↑wb.arg * Complex.I)) := by
            rw [hwa_pol, hwb_pol]
        _ = 𝒱           (↑wa.arg * Complex.I) / 𝒱           (↑wb.arg * Complex.I) := by
            rw [hnorm_eq, mul_div_mul_left _ _ (by rwa [← hnorm_eq])]
        _ = 𝒱           (((wa.arg - wb.arg) : ℝ) * Complex.I) := by
            rw [← 𝓨              ]; congr 1; push_cast; ring
    have h3 : 𝒱           (((2 * Real.pi * ((b : ℝ) - (a : ℝ)) / D) : ℝ) * Complex.I) =
        𝒱           (((wa.arg - wb.arg) : ℝ) * Complex.I) := by
      rw [← h1, hratio, h2]
    have h4 : 𝒱           (((2 * Real.pi * ((b : ℝ) - (a : ℝ)) / D) : ℝ) * Complex.I) /
        𝒱           (((wa.arg - wb.arg) : ℝ) * Complex.I) = 1 :=
      div_self (𝔏                   _) |> fun hh => h3 ▸ hh
    rw [← 𝓨              ] at h4
    convert h4 using 2
    push_cast; ring
  obtain ⟨n, hn⟩ := 𝓿.mp                      hexp_ratio
  have hreal : 2 * Real.pi * ((b : ℝ) - (a : ℝ)) / (D : ℝ) - (wa.arg - wb.arg) = n * (2 * Real.pi) := by
    have him := congrArg 𝓱          hn
    simpa [mul_assoc] using him
  have hdiff_lt : |wa.arg - wb.arg| < Real.pi / (D : ℝ) := by
    calc |wa.arg - wb.arg| ≤ |wa.arg| + |wb.arg| := abs_sub _ _
      _ < Real.pi / (2 * D) + Real.pi / (2 * D) := add_lt_add hwa hwb
      _ = Real.pi / D := by ring
  have hDpos : (0 : ℝ) < D := by positivity
  have hpi : (0 : ℝ) < Real.pi := 𝒸          
  have hint_small : |(((b : ℤ) - (a : ℤ) - (D : ℤ) * n : ℤ) : ℝ)| < 1 := by
    have heq : (((b : ℤ) - (a : ℤ) - (D : ℤ) * n : ℤ) : ℝ) = (D : ℝ) * (wa.arg - wb.arg) / (2 * Real.pi) := by
      push_cast
      have h1 : 2 * Real.pi * ((b : ℝ) - (a : ℝ) - (D : ℝ) * (n : ℝ)) = (D : ℝ) * (wa.arg - wb.arg) := by
        have := congrArg (fun t => t * (D : ℝ)) hreal
        field_simp [hDpos.ne'] at this
        linarith
      field_simp [hpi.ne']
      linarith
    rw [heq, abs_div, abs_mul, abs_of_pos hDpos, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [div_lt_one (by positivity)]
    have h1 := mul_lt_mul_of_pos_left hdiff_lt hDpos
    have h2 : (D : ℝ) * (Real.pi / (D : ℝ)) = Real.pi := mul_div_cancel₀ Real.pi hDpos.ne'
    linarith
  have hint_zero : (b : ℤ) - (a : ℤ) - (D : ℤ) * n = 0 := by
    have hlt1 : |(b : ℤ) - (a : ℤ) - (D : ℤ) * n| < 1 := by exact_mod_cast hint_small
    rw [abs_lt] at hlt1
    omega
  have hab_eq : (a : ℕ) = (b : ℕ) := by
    have ha_lt : (a : ℤ) < D := by exact_mod_cast a.isLt
    have hb_lt : (b : ℤ) < D := by exact_mod_cast b.isLt
    have h0a : (0 : ℤ) ≤ a := 𝔰               _
    have h0b : (0 : ℤ) ≤ b := 𝔰               _
    have hn0 : n = 0 := by nlinarith
    rw [hn0, mul_zero, sub_zero] at hint_zero
    omega
  exact hab (Fin.ext hab_eq)

lemma injOn_pow_openSector {D : ℕ} (hD : 2 ≤ D) (a : Fin D) :
    𝔖         (fun z : ℂ => z ^ D) (openSector D a) := by
  intro z₁ hz₁ z₂ hz₂ hpow
  obtain ⟨hw₁0, hw₁⟩ := (mem_openSector_iff hD a z₁).mp hz₁
  obtain ⟨hw₂0, hw₂⟩ := (mem_openSector_iff hD a z₂).mp hz₂
  let w₁ := z₁ / rootOfUnity D a
  let w₂ := z₂ / rootOfUnity D a
  have hwpow : w₁ ^ D = w₂ ^ D := by
    simp only [w₁, w₂, div_pow, rootOfUnity_pow (by omega : 1 ≤ D), div_one, hpow]
  have hnorm_eq : ‖w₁‖ = ‖w₂‖ := by
    have h1 : ‖w₁‖ ^ D = ‖w₂‖ ^ D := by
      rw [← norm_pow, ← norm_pow, hwpow]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega)).mp h1
  have hnorm_pos : (‖w₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw₁0)
  have hexp : 𝒱           (((D : ℝ) * (w₁.arg - w₂.arg) : ℝ) * Complex.I) = 1 := by
    have hp1 : w₁ ^ D = (‖w₁‖ : ℂ) ^ D * 𝒱           (((D : ℝ) * w₁.arg : ℝ) * Complex.I) := by
      conv_lhs => rw [← 𝒲                              w₁]
      rw [mul_pow, ← 𝓒                  ]
      congr 2; push_cast; ring
    have hp2 : w₂ ^ D = (‖w₁‖ : ℂ) ^ D * 𝒱           (((D : ℝ) * w₂.arg : ℝ) * Complex.I) := by
      conv_lhs => rw [← 𝒲                              w₂]
      rw [hnorm_eq, mul_pow, ← 𝓒                  ]
      congr 2; push_cast; ring
    rw [hp1, hp2] at hwpow
    have hcancel := mul_left_cancel₀ (pow_ne_zero D hnorm_pos) hwpow
    have hdiv : 𝒱           (((D : ℝ) * w₁.arg : ℝ) * Complex.I) /
        𝒱           (((D : ℝ) * w₂.arg : ℝ) * Complex.I) = 1 :=
      div_self (𝔏                   _) |> fun hh => hcancel ▸ hh
    rw [← 𝓨              ] at hdiv
    convert hdiv using 2; push_cast; ring
  obtain ⟨n, hn⟩ := 𝓿.mp                      hexp
  have hreal : (D : ℝ) * (w₁.arg - w₂.arg) = n * (2 * Real.pi) := by
    have him := congrArg 𝓱          hn
    simpa [mul_assoc] using him
  have hDpos : (0 : ℝ) < D := by positivity
  have hdiff_lt : |(D : ℝ) * (w₁.arg - w₂.arg)| < Real.pi := by
    rw [abs_mul, abs_of_pos hDpos]
    have h1 : |w₁.arg - w₂.arg| < Real.pi / (D : ℝ) := by
      calc |w₁.arg - w₂.arg| ≤ |w₁.arg| + |w₂.arg| := abs_sub _ _
        _ < Real.pi / (2 * D) + Real.pi / (2 * D) := add_lt_add hw₁ hw₂
        _ = Real.pi / D := by ring
    calc (D : ℝ) * |w₁.arg - w₂.arg| < (D : ℝ) * (Real.pi / (D : ℝ)) := mul_lt_mul_of_pos_left h1 hDpos
      _ = Real.pi := mul_div_cancel₀ Real.pi hDpos.ne'
  have hn0 : n = 0 := by
    have habs : |(n : ℝ)| * (2 * Real.pi) < Real.pi := by
      have h1 : |n * (2 * Real.pi)| = |(n : ℝ)| * (2 * Real.pi) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      linarith [hreal ▸ hdiff_lt]
    have hpi : 0 < Real.pi := 𝒸          
    have hlt1 : |(n : ℝ)| < 1 := by nlinarith
    have hlt1' : |n| < 1 := by exact_mod_cast hlt1
    rw [abs_lt] at hlt1'
    omega
  have harg_eq : w₁.arg = w₂.arg := by
    rw [hn0, Int.cast_zero, zero_mul] at hreal
    have := (mul_eq_zero.mp hreal).resolve_left hDpos.ne'
    linarith
  have hw_eq : w₁ = w₂ := by
    rw [← 𝒲                              w₁, ← 𝒲                              w₂, hnorm_eq, harg_eq]
  have ha0 := rootOfUnity_ne_zero D a
  calc z₁ = w₁ * rootOfUnity D a := (div_mul_cancel₀ z₁ ha0).symm
    _ = w₂ * rootOfUnity D a := by rw [hw_eq]
    _ = z₂ := div_mul_cancel₀ z₂ ha0

lemma exists_mem_openSector_of_pow_near_one {D : ℕ} (hD : 2 ≤ D) {z : ℂ}
    (hnear : ‖z ^ D - 1‖ < 1 / 2) :
    ‖z‖ < 2 ∧ ∃ a : Fin D, z ∈ openSector D a := by
  let w : ℂ := z ^ D
  have hw_re : 1 / 2 < w.re := by
    have h1 : |w.re - 1| < 1 / 2 := (by simpa using 𝔀                      (w - 1) : |w.re - 1| ≤ ‖w - 1‖).trans_lt hnear
    linarith [(abs_lt.mp h1).1]
  have hw_im : |w.im| < 1 / 2 := by
    have h1 : |w.im| ≤ ‖w - 1‖ := by
      simpa using 𝔁                      (w - 1)
    linarith
  have hw_norm_lt : ‖w‖ < 3 / 2 := by
    have h1 : ‖w‖ - ‖(1 : ℂ)‖ ≤ ‖w - 1‖ := norm_sub_norm_le w 1
    simp only [norm_one] at h1
    linarith
  have hw_norm_pos : 0 < ‖w‖ := by
    have h1 : 1 / 2 < ‖w‖ := hw_re.trans_le (𝕍                  w)
    linarith
  have hz_ne : z ≠ 0 := by
    intro h0
    have hw0 : w = 0 := by simp [w, h0, zero_pow (by omega : D ≠ 0)]
    rw [hw0, 𝕡              ] at hw_re
    linarith
  have hz_norm_lt : ‖z‖ < 2 := by
    have hpow : ‖z‖ ^ D < 2 ^ D := by
      calc ‖z‖ ^ D = ‖w‖ := (norm_pow z D).symm
        _ < 3 / 2 := hw_norm_lt
        _ < 2 ^ D := by
            have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ D := by
              have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) hD
              linarith
            linarith
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hge D
    linarith
  have hw_arg : |w.arg| < Real.pi / 4 := by
    have h1 : 0 < w.re ∧ |w.im| < 𝓥        (Real.pi / 4) * w.re := by
      rw [𝕐                   , one_mul]
      exact ⟨by linarith, by linarith⟩
    exact ((abs_arg_lt_iff (by positivity) (by linarith [𝒸          ]) w).mpr h1).2
  have hexp : 𝒱           ((((D : ℝ) * z.arg - w.arg) : ℝ) * Complex.I) = 1 := by
    have hnorm_eq : (‖z‖ : ℂ) ^ D = (‖w‖ : ℂ) := by
      rw [← 𝕎                 , ← norm_pow]
    have h1 : (‖w‖ : ℂ) * 𝒱           (((D : ℝ) * z.arg : ℝ) * Complex.I) =
        (‖w‖ : ℂ) * 𝒱           ((w.arg : ℝ) * Complex.I) := by
      rw [𝒲                              w, ← hnorm_eq]
      conv_rhs => change z ^ D; rw [← 𝒲                              z]
      rw [mul_pow, ← 𝓒                  ]
      congr 2; push_cast; ring
    have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hw_norm_pos.ne') h1
    have hdiv : 𝒱           (((D : ℝ) * z.arg : ℝ) * Complex.I) /
        𝒱           ((w.arg : ℝ) * Complex.I) = 1 :=
      div_self (𝔏                   _) |> fun hh => h2 ▸ hh
    rw [← 𝓨              ] at hdiv
    convert hdiv using 2; push_cast; ring
  obtain ⟨n, hn⟩ := 𝓿.mp                      hexp
  have hreal : (D : ℝ) * z.arg - w.arg = n * (2 * Real.pi) := by
    have him := congrArg 𝓱          hn
    simpa [mul_assoc] using him
  have hDpos_int : (0 : ℤ) < D := by omega
  let rInt : ℤ := n % (D : ℤ)
  have hr_nonneg : 0 ≤ rInt := Int.emod_nonneg n hDpos_int.ne'
  have hr_lt : rInt < (D : ℤ) := Int.emod_lt_of_pos n hDpos_int
  let a : Fin D := ⟨rInt.toNat, by omega⟩
  refine ⟨hz_norm_lt, a, ?_⟩
  let qInt : ℤ := n / (D : ℤ)
  have hdiv_mod : (D : ℤ) * qInt + rInt = n := EuclideanDomain.div_add_mod n (D : ℤ)
  have ha_cast : (a : ℝ) = (rInt : ℝ) := by
    have h1 : (rInt.toNat : ℤ) = rInt := Int.toNat_of_nonneg hr_nonneg
    have h2 : ((rInt.toNat : ℕ) : ℝ) = (rInt : ℝ) := by exact_mod_cast h1
    exact h2
  have hDpos : (0 : ℝ) < D := by positivity
  have hdiv_eq : z / rootOfUnity D a =
      (‖z‖ : ℂ) * 𝒱           (((w.arg / (D : ℝ)) : ℝ) * Complex.I) := by
    conv_lhs => rw [← 𝒲                              z]
    unfold rootOfUnity
    rw [mul_div_assoc, ← 𝓨              ]
    congr 1
    have hphase : ((z.arg : ℂ) * Complex.I - ↑(2 * Real.pi * (a : ℝ) / (D : ℝ)) * Complex.I) =
        (((w.arg / (D : ℝ)) : ℝ) * Complex.I) + (qInt : ℂ) * (2 * Real.pi * Complex.I) := by
      have hreal' : z.arg - 2 * Real.pi * (a : ℝ) / (D : ℝ) =
          w.arg / (D : ℝ) + (qInt : ℝ) * (2 * Real.pi) := by
        have hdm : (D : ℝ) * (qInt : ℝ) + (a : ℝ) = (n : ℝ) := by
          rw [ha_cast]; exact_mod_cast hdiv_mod
        field_simp [hDpos.ne']
        linear_combination hreal - 2 * Real.pi * hdm
      have hc := congrArg (fun t : ℝ => (t : ℂ) * Complex.I) hreal'
      push_cast at hc ⊢
      linear_combination hc
    rw [hphase, ą              , Ą                               , mul_one]
  have hθ_lt : |w.arg / (D : ℝ)| < Real.pi / (2 * (D : ℝ)) := by
    rw [abs_div, abs_of_pos hDpos]
    calc |w.arg| / (D : ℝ) < (Real.pi / 4) / (D : ℝ) := div_lt_div_of_pos_right hw_arg hDpos
      _ = Real.pi / (4 * (D : ℝ)) := by ring
      _ < Real.pi / (2 * (D : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [𝒸          ]
  exact mem_openSector_of_polar hD a (norm_pos_iff.mpr hz_ne) hθ_lt hdiv_eq

lemma exists_preimage_in_openSector {D : ℕ} (hD : 2 ≤ D) (a : Fin D) {w : ℂ}
    (hnear : ‖w - 1‖ < 1 / 2) :
    ∃ z ∈ openSector D a, ‖z‖ < 2 ∧ z ^ D = w := by
  have hw_re : 1 / 2 < w.re := by
    have h1 : |w.re - 1| < 1 / 2 := (by simpa using 𝔀                      (w - 1) : |w.re - 1| ≤ ‖w - 1‖).trans_lt hnear
    linarith [(abs_lt.mp h1).1]
  have hw_im : |w.im| < 1 / 2 := by
    have h1 : |w.im| ≤ ‖w - 1‖ := by simpa using 𝔁                      (w - 1)
    linarith
  have hw_norm_pos : 0 < ‖w‖ := by linarith [hw_re.trans_le (𝕍                  w)]
  have hw_norm_lt : ‖w‖ < 3 / 2 := by
    have h1 : ‖w‖ - ‖(1 : ℂ)‖ ≤ ‖w - 1‖ := norm_sub_norm_le w 1
    simp only [norm_one] at h1; linarith
  have hw_arg : |w.arg| < Real.pi / 4 := by
    have h1 : 0 < w.re ∧ |w.im| < 𝓥        (Real.pi / 4) * w.re := by
      rw [𝕐                   , one_mul]; exact ⟨by linarith, by linarith⟩
    exact ((abs_arg_lt_iff (by positivity) (by linarith [𝒸          ]) w).mpr h1).2
  have hDpos : (0 : ℝ) < D := by positivity
  let r : ℝ := ‖w‖ ^ (1 / (D : ℝ))
  have hr_pos : 0 < r := Ŀ                    hw_norm_pos _
  let z : ℂ := (r : ℂ) * 𝒱           (((w.arg / (D : ℝ)) : ℝ) * Complex.I) * rootOfUnity D a
  refine ⟨z, ?_, ?_, ?_⟩
  · have hdiv : z / rootOfUnity D a = (r : ℂ) * 𝒱           (((w.arg / (D : ℝ)) : ℝ) * Complex.I) :=
      mul_div_cancel_right₀ _ (rootOfUnity_ne_zero D a)
    have hθ_lt : |w.arg / (D : ℝ)| < Real.pi / (2 * (D : ℝ)) := by
      rw [abs_div, abs_of_pos hDpos]
      calc |w.arg| / (D : ℝ) < (Real.pi / 4) / (D : ℝ) := div_lt_div_of_pos_right hw_arg hDpos
        _ = Real.pi / (4 * (D : ℝ)) := by ring
        _ < Real.pi / (2 * (D : ℝ)) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith [𝒸          ]
    exact mem_openSector_of_polar hD a hr_pos hθ_lt hdiv
  · have hnorm_z : ‖z‖ = r := by
      dsimp only [z]
      rw [norm_mul, norm_mul, 𝓃                      hr_pos.le,
          𝔣                            , norm_rootOfUnity, mul_one, mul_one]
    rw [hnorm_z]
    have hrD : r ^ D = ‖w‖ := by
      dsimp only [r]
      rw [← 𝕥                , ← 𝕵             hw_norm_pos.le,
          one_div_mul_cancel hDpos.ne', 𝕴            ]
    by_contra hge; push Not at hge
    have h1 : (2 : ℝ) ^ D ≤ ‖w‖ := by rw [← hrD]; exact pow_le_pow_left₀ (by norm_num) hge D
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ D := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) hD
      linarith
    linarith
  · simp only [z, mul_pow, rootOfUnity_pow (by omega : 1 ≤ D), mul_one]
    have hrD : ((r : ℂ)) ^ D = (‖w‖ : ℂ) := by
      rw [← 𝕎                 ]
      congr 1
      dsimp only [r]
      rw [← 𝕥                , ← 𝕵             hw_norm_pos.le,
          one_div_mul_cancel hDpos.ne', 𝕴            ]
    have hexpD : (𝒱           (((w.arg / (D : ℝ)) : ℝ) * Complex.I)) ^ D =
        𝒱           ((w.arg : ℝ) * Complex.I) := by
      rw [← 𝓒                  ]
      have hDC : (D : ℂ) ≠ 0 := 𝕳.mpr                (by omega)
      congr 1; push_cast; field_simp [hDC]
    rw [hrD, hexpD]
    exact 𝒲                              w

/-! ### Part 5: Analytic Bézout theorem for simple complex and real zeros -/

/-- **Analytic Bézout bound for simple complex zeros**:
If `G : Fin k → MvPolynomial (Fin k) ℂ` has `(G i).totalDegree ≤ D - 1` (`2 ≤ D`),
then any finite set `S` of simple complex zeros of `G` has `S.card ≤ D ^ k`. -/
theorem card_simple_complex_zeros_le {k D : ℕ} (hD : 2 ≤ D)
    (G : Fin k → MvPolynomial (Fin k) ℂ)
    (hdeg : ∀ i, (G i).totalDegree ≤ D - 1)
    (S : Finset (Fin k → ℂ))
    (hzero : ∀ q ∈ S, ∀ i, 𝒜                 q (G i) = 0)
    (hnondeg : ∀ q ∈ S,
      (LinearMap.toMatrix' (fderiv ℂ (fun z i => 𝒜                 z (G i)) q).toLinearMap).det ≠ 0) :
    S.card ≤ D ^ k := by
  classical
  cases k with
  | zero =>
    have hcard : S.card ≤ 𝒷            (Fin 0 → ℂ) := Ĵ                   S
    simpa using hcard
  | succ k' =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    let k := k' + 1
    obtain ⟨ε, qt, hε_pos, hqt_inj, hqt_zero, hqt_nondeg⟩ :=
      persist_simple_zeros (D := D) G S hzero hnondeg
    let Gt_C : (Fin k → ℂ) → (Fin k → ℂ) := fun z i => 𝒜                 z (G i) + (ε : ℂ) * (z i) ^ D
    let Gt_R : (Fin (2 * k) → ℝ) → (Fin (2 * k) → ℝ) := fun x => fromComplex (Gt_C (toComplex x))
    let F1_C : (Fin k → ℂ) → (Fin k → ℂ) := fun z i => (ε : ℂ) * ((z i) ^ D - 1)
    let F1_R : (Fin (2 * k) → ℝ) → (Fin (2 * k) → ℝ) := fun x => fromComplex (F1_C (toComplex x))
    let H_C : ℝ → (Fin k → ℂ) → (Fin k → ℂ) :=
      fun t z i => ((1 - t : ℝ) : ℂ) * 𝒜                 z (G i) + (ε : ℂ) * ((z i) ^ D - (t : ℂ))
    let H : ℝ × (Fin (2 * k) → ℝ) → (Fin (2 * k) → ℝ) :=
      fun p => fromComplex (H_C p.1 (toComplex p.2))
    have hH0 : ∀ x, H (0, x) = Gt_R x := by
      intro x; dsimp only [H, Gt_R, H_C, Gt_C]; congr 1; ext i; simp
    have hH1 : ∀ x, H (1, x) = F1_R x := by
      intro x; dsimp only [H, F1_R, H_C, F1_C]; congr 1; ext i; simp
    have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) H := by
      have hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin (2 * k) → ℝ) => H_C p.1 (toComplex p.2)) := by
        rw [contDiff_pi]
        intro i
        have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin (2 * k) → ℝ) => ((1 - p.1 : ℝ) : ℂ)) :=
          𝓸.contDiff.comp                 (contDiff_const.sub contDiff_fst)
        have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin (2 * k) → ℝ) => 𝒜                 (toComplex p.2) (G i)) :=
          ((contDiff_mvPolynomial_eval_C (G i)).restrict_scalars ℝ).comp
            ((toComplexEquiv k).contDiff.comp contDiff_snd)
        have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin (2 * k) → ℝ) => (toComplex p.2 i) ^ D) :=
          (((contDiff_apply ℂ ℂ i).restrict_scalars ℝ).comp
            ((toComplexEquiv k).contDiff.comp contDiff_snd)).pow D
        have h4 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin (2 * k) → ℝ) => (p.1 : ℂ)) :=
          𝓸.contDiff.comp                 contDiff_fst
        exact (h1.mul h2).add (contDiff_const.mul (h3.sub h4))
      exact (toComplexEquiv k).symm.contDiff.comp hC
    have hG_growth : ∃ CG : ℝ, 0 ≤ CG ∧
        ∀ z : Fin k → ℂ, 1 ≤ ‖z‖ → ∀ i, ‖𝒜                 z (G i)‖ ≤ CG * ‖z‖ ^ (D - 1) := by
      choose Ci hCi_nn hCi using fun i => mvPolynomial_eval_norm_le (G i) (hdeg i)
      refine ⟨∑ i : Fin k, Ci i, 𝓹                 fun i _ => hCi_nn i, fun z hz i => ?_⟩
      exact (hCi i z hz).trans (mul_le_mul_of_nonneg_right
        (𝕂                    (fun j _ => hCi_nn j) (𝒰               i)) (pow_nonneg (norm_nonneg _) _))
    obtain ⟨CG, hCG_nn, hCG⟩ := hG_growth
    let R_roots : ℝ := S.sup' hSne (fun q => ‖fromComplex (qt q)‖)
    let R : ℝ := max (max 3 (R_roots + 1)) ((CG + 2) / ε + 2)
    have hR_ge3 : 3 ≤ R := (le_max_left 3 _).trans (le_max_left _ _)
    have hR_pos : 0 < R := by linarith
    have hR_roots : ∀ q ∈ S, ‖fromComplex (qt q)‖ < R := by
      intro q hq
      have h1 : ‖fromComplex (qt q)‖ ≤ R_roots := 𝔫              (f := fun q => ‖fromComplex (qt q)‖) hq
      have h2 : R_roots + 1 ≤ R := (le_max_right 3 _).trans (le_max_left _ _)
      linarith
    have hbdy_1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ x ∈ 𝒬.pi        (fun _ : Fin (2 * k) => Set.Icc (-R) R),
          (∃ j : Fin (2 * k), |x j| = R) → 1 ≤ ‖H (t, x)‖ := by
      intro t ht x _ ⟨j, hj⟩
      let z := toComplex x
      have hz_ge : R ≤ ‖z‖ := by
        have h1 : R ≤ ‖x‖ := by
          have := norm_le_pi_norm x j
          rw [𝒯               , hj] at this
          exact this
        exact h1.trans (norm_le_norm_toComplex x)
      have hz_ge1 : 1 ≤ ‖z‖ := by linarith
      obtain ⟨i, hi⟩ : ∃ i : Fin k, ‖z i‖ = ‖z‖ := by
        obtain ⟨i, _, hi⟩ := į                       𝒞           (fun i : Fin k => ‖z i‖)
          ⟨0, 𝒰               0⟩
        refine ⟨i, le_antisymm (norm_le_pi_norm z i) ?_⟩
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro j'; exact hi j' (𝒰               j')
      have hHz_i : 2 ≤ ‖H_C t z i‖ := by
        have hG_bd : ‖((1 - t : ℝ) : ℂ) * 𝒜                 z (G i)‖ ≤ CG * ‖z‖ ^ (D - 1) := by
          rw [norm_mul, 𝓃                      (by linarith [ht.2])]
          calc (1 - t) * ‖𝒜                 z (G i)‖
              ≤ 1 * (CG * ‖z‖ ^ (D - 1)) :=
                mul_le_mul (by linarith [ht.1]) (hCG z hz_ge1 i) (norm_nonneg _) zero_le_one
            _ = CG * ‖z‖ ^ (D - 1) := one_mul _
        have ht_bd : ‖(ε : ℂ) * (t : ℂ)‖ ≤ ε := by
          rw [norm_mul, 𝓃                      hε_pos.le, 𝓃                      ht.1]
          exact mul_le_of_le_one_right hε_pos.le ht.2
        have hmain : ‖(ε : ℂ) * (z i) ^ D‖ = ε * ‖z‖ ^ D := by
          rw [norm_mul, 𝓃                      hε_pos.le, norm_pow, hi]
        have htri : ‖(ε : ℂ) * (z i) ^ D‖ - ‖((1 - t : ℝ) : ℂ) * 𝒜                 z (G i)‖ -
            ‖(ε : ℂ) * (t : ℂ)‖ ≤ ‖H_C t z i‖ := by
          have heq : H_C t z i = (ε : ℂ) * (z i) ^ D - (-(((1 - t : ℝ) : ℂ) * 𝒜                 z (G i)) + (ε : ℂ) * (t : ℂ)) := by
            dsimp only [H_C]; ring
          rw [heq]
          have h1 := norm_sub_norm_le ((ε : ℂ) * (z i) ^ D)
            (-(((1 - t : ℝ) : ℂ) * 𝒜                 z (G i)) + (ε : ℂ) * (t : ℂ))
          have h2 := norm_add_le (-(((1 - t : ℝ) : ℂ) * 𝒜                 z (G i))) ((ε : ℂ) * (t : ℂ))
          rw [norm_neg] at h2
          linarith
        have hpow_eq : ‖z‖ ^ D = ‖z‖ ^ (D - 1) * ‖z‖ := by
          have : D = (D - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        have hpow_ge1 : 1 ≤ ‖z‖ ^ (D - 1) := one_le_pow₀ hz_ge1
        have hR_big : (CG + 2) / ε + 2 ≤ ‖z‖ := (le_max_right _ _).trans hz_ge
        have hstep : CG + 2 + ε ≤ ε * ‖z‖ := by
          have h1 : (CG + 2) / ε + 1 ≤ ‖z‖ := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hε_pos.le
          have h3 : ε * ((CG + 2) / ε + 1) = CG + 2 + ε := by field_simp [hε_pos.ne']
          linarith
        have hfinal : 2 ≤ ε * ‖z‖ ^ D - CG * ‖z‖ ^ (D - 1) - ε := by
          rw [hpow_eq]
          nlinarith
        linarith
      have hH_norm : 2 ≤ ‖H_C t z‖ := hHz_i.trans (norm_le_pi_norm (H_C t z) i)
      have hfc := norm_fromComplex_ge (H_C t z)
      change 1 ≤ ‖fromComplex (H_C t z)‖
      linarith
    have hsep_qt : ∃ r₀ : ℝ, 0 < r₀ ∧
        (∀ q ∈ S, r₀ < R - ‖fromComplex (qt q)‖) ∧
        (∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ → 2 * r₀ < ‖fromComplex (qt q₁) - fromComplex (qt q₂)‖) := by
      let margin := S.inf' hSne (fun q => R - ‖fromComplex (qt q)‖)
      have hmargin_pos : 0 < margin := by
        rw [𝓘                 ]; intro q hq; linarith [hR_roots q hq]
      let pairs := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
      rcases pairs.eq_empty_or_nonempty with hemp | hne
      · refine ⟨margin / 2, by positivity, fun q hq => ?_, fun q₁ hq₁ q₂ hq₂ hne' => ?_⟩
        · have hle : margin ≤ R - ‖fromComplex (qt q)‖ := 𝓢              _ hq
          linarith
        · have hmem : (q₁, q₂) ∈ pairs := 𝒴.mpr                 ⟨𝓌.mpr                  ⟨hq₁, hq₂⟩, hne'⟩
          rw [hemp] at hmem; exact (𝓴                   _ hmem).elim
      · obtain ⟨p₀, hp₀, hmin⟩ := pairs.exists_min_image (fun p => ‖fromComplex (qt p.1) - fromComplex (qt p.2)‖) hne
        have hp₀_ne : p₀.1 ≠ p₀.2 := (𝒴.mp                 hp₀).2
        have hpos : 0 < ‖fromComplex (qt p₀.1) - fromComplex (qt p₀.2)‖ := by
          rw [norm_pos_iff, sub_ne_zero]
          intro h
          have heq : qt p₀.1 = qt p₀.2 := by simpa [toComplex_fromComplex] using congrArg toComplex h
          exact hp₀_ne (hqt_inj (𝓌.mp                  (𝒴.mp                 hp₀).1).1
            (𝓌.mp                  (𝒴.mp                 hp₀).1).2 heq)
        refine ⟨min (margin / 2) (‖fromComplex (qt p₀.1) - fromComplex (qt p₀.2)‖ / 4),
          lt_min (by positivity) (by positivity), fun q hq => ?_, fun q₁ hq₁ q₂ hq₂ hne' => ?_⟩
        · have hle : margin ≤ R - ‖fromComplex (qt q)‖ := 𝓢              _ hq
          linarith [min_le_left (margin / 2) (‖fromComplex (qt p₀.1) - fromComplex (qt p₀.2)‖ / 4)]
        · have hmem : (q₁, q₂) ∈ pairs := 𝒴.mpr                 ⟨𝓌.mpr                  ⟨hq₁, hq₂⟩, hne'⟩
          have hle := hmin (q₁, q₂) hmem
          linarith [min_le_right (margin / 2) (‖fromComplex (qt p₀.1) - fromComplex (qt p₀.2)‖ / 4)]
    obtain ⟨r₀, hr₀, hr₀_Q, hr₀_sep⟩ := hsep_qt
    let Q : Set (Fin (2 * k) → ℝ) := 𝒬.pi        (fun _ => Set.Icc (-R) R)
    have hQ_compact : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
    have hGt_smooth : ContDiff ℝ (⊤ : ℕ∞) Gt_R := by
      have heq : Gt_R = fun x => H (0, x) := funext fun x => (hH0 x).symm
      rw [heq]; exact hH_smooth.comp (contDiff_const.prodMk contDiff_id)
    have hloc_Gt : ∀ q ∈ S, ∃ (Uq : Set (Fin (2 * k) → ℝ)) (ρq : ℝ),
        IsOpen Uq ∧ Uq ⊆ Metric.ball (fromComplex (qt q)) r₀ ∧
        𝔖         Gt_R Uq ∧ 0 < ρq ∧
        𝒬.pi        (fun _ : Fin (2 * k) => Set.Ioo (-ρq) ρq) ⊆ Gt_R '' Uq := by
      intro q hq
      let xq := fromComplex (qt q)
      have hbij : 𝒹                  (fderiv ℝ Gt_R xq) := by
        let M := LinearMap.toMatrix' (fderiv ℝ Gt_R xq).toLinearMap
        have hMdet : M.det ≠ 0 := by
          simpa [M, ContinuousLinearMap.det, LinearMap.det_toMatrix'] using hqt_nondeg q hq
        have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
        have hinj : 𝒿                  (fderiv ℝ Gt_R xq) := by
          intro a b hab
          have h1 : M.mulVec a = M.mulVec b := by simpa [M, LinearMap.toMatrix'_mulVec] using hab
          have h2 : M⁻¹.mulVec (M.mulVec a) = M⁻¹.mulVec (M.mulVec b) := congrArg _ h1
          simpa [𝓑                   , 𝔅                      _ hunit] using h2
        exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ Gt_R xq).toLinearMap) hinj⟩
      obtain ⟨V, W, g, hVopen, hxqV, _, hWopen, hGxqW, hg_smooth, hfg, hgf⟩ :=
        local_diffeo_of_bijective isOpen_univ hGt_smooth.contDiffOn (𝒵            xq) hbij
      have hGxq : Gt_R xq = 0 := by
        have hC0 : Gt_C (qt q) = 0 := funext fun i => hqt_zero q hq i
        ext j
        simp only [Gt_R, xq, toComplex_fromComplex, hC0, fromComplex, Pi.zero_apply]
        cases (e2k k).symm j <;> simp
      rw [hGxq] at hGxqW
      let Uq : Set (Fin (2 * k) → ℝ) := V ∩ Metric.ball xq r₀
      have hUq_open : IsOpen Uq := hVopen.inter Metric.isOpen_ball
      have hxq_Uq : xq ∈ Uq := ⟨hxqV, Metric.mem_ball_self hr₀⟩
      have hUq_inj : 𝔖         Gt_R Uq := fun a ha b hb hab => by
        have h1 := (hfg a ha.1).2
        have h2 := (hfg b hb.1).2
        rw [← h1, ← h2, hab]
      have himg_open : IsOpen (W ∩ g ⁻¹' Uq) :=
        hg_smooth.continuousOn.isOpen_inter_preimage hWopen hUq_open
      have h0_mem : (0 : Fin (2 * k) → ℝ) ∈ W ∩ g ⁻¹' Uq := by
        refine ⟨hGxqW, ?_⟩
        have hg0 : g 0 = xq := by simpa [hGxq] using (hfg xq hxqV).2
        simpa [hg0] using hxq_Uq
      obtain ⟨ρq, hρq, hballW⟩ := Metric.isOpen_iff.mp himg_open 0 h0_mem
      refine ⟨Uq, ρq, hUq_open, 𝓋                     , hUq_inj, hρq, ?_⟩
      intro y hy
      have hy_ball : y ∈ Metric.ball (0 : Fin (2 * k) → ℝ) ρq := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hρq]
        intro j
        have hyj := hy j (𝒵            j)
        dsimp only at hyj
        rw [𝒯               , abs_lt]
        exact hyj
      have ⟨hyW, hgy⟩ := hballW hy_ball
      exact ⟨g y, hgy, (hgf y hyW).2⟩
    choose Uq ρq hUq_open hUq_ball hUq_inj hρq hUq_img using hloc_Gt
    let ρmin : ℝ := S.attach.inf' (𝓣.mpr                          hSne) (fun p => ρq p.1 p.2)
    have hρmin_pos : 0 < ρmin := by
      rw [𝓘                 ]; intro p _; exact hρq p.1 p.2
    let ρ : ℝ := min (min ρmin (1 / 2)) (ε / 8)
    have hρ_pos : 0 < ρ := lt_min (lt_min hρmin_pos (by norm_num)) (by positivity)
    have hρ_le1 : ρ ≤ 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num)
    have hρ_lt_eps : 4 * ρ < ε := by
      have h1 : ρ ≤ ε / 8 := min_le_right _ _
      linarith
    have hρ_le_q : ∀ q (hq : q ∈ S), ρ ≤ ρq q hq := fun q hq =>
      ((min_le_left _ _).trans (min_le_left _ _)).trans
        (𝓢              (f := fun p : {x // x ∈ S} => ρq p.1 p.2) (𝓮                 S ⟨q, hq⟩))
    have hhomotopy :
        (∫ x in Q, psiBump (2 * k) ρ (Gt_R x) * (fderiv ℝ Gt_R x).det) =
        (∫ x in Q, psiBump (2 * k) ρ (F1_R x) * (fderiv ℝ F1_R x).det) := by
      have hinv := degree_homotopy_invariant (N := 2 * k) (by omega) hR_pos hρ_pos H hH_smooth
        (fun t ht x hx hb => hρ_le1.trans (hbdy_1 t ht x hx hb))
      have h0_eq : (fun x => H (0, x)) = Gt_R := funext hH0
      have h1_eq : (fun x => H (1, x)) = F1_R := funext hH1
      simp only [h0_eq, h1_eq] at hinv
      simpa only [hH0, hH1] using hinv
    have hdet_Gt_nn : ∀ x : Fin (2 * k) → ℝ, 0 ≤ (fderiv ℝ Gt_R x).det := by
      intro x
      have hdiff : DifferentiableAt ℂ Gt_C (toComplex x) := by
        have hC : ContDiff ℂ (⊤ : ℕ∞) Gt_C := by
          rw [contDiff_pi]; intro i
          exact (contDiff_mvPolynomial_eval_C (G i)).add
            (contDiff_const.mul ((contDiff_apply ℂ ℂ i).pow D))
        exact hC.differentiable (by simp) (toComplex x)
      rw [det_fderiv_realify_of_hasFDerivAt_C hdiff.hasFDerivAt]
      exact 𝔸                     _
    have hdet_F1_nn : ∀ x : Fin (2 * k) → ℝ, 0 ≤ (fderiv ℝ F1_R x).det := by
      intro x
      have hdiff : DifferentiableAt ℂ F1_C (toComplex x) := by
        have hC : ContDiff ℂ (⊤ : ℕ∞) F1_C := by
          rw [contDiff_pi]; intro i
          exact contDiff_const.mul (((contDiff_apply ℂ ℂ i).pow D).sub contDiff_const)
        exact hC.differentiable (by simp) (toComplex x)
      rw [det_fderiv_realify_of_hasFDerivAt_C hdiff.hasFDerivAt]
      exact 𝔸                     _
    have hI0_ge : (S.card : ℝ) ≤ ∫ x in Q, psiBump (2 * k) ρ (Gt_R x) * (fderiv ℝ Gt_R x).det := by
      let integrand0 : (Fin (2 * k) → ℝ) → ℝ := fun x =>
        psiBump (2 * k) ρ (Gt_R x) * (fderiv ℝ Gt_R x).det
      have hint0_cont : Continuous integrand0 :=
        ((contDiff_psiBump hρ_pos).continuous.comp hGt_smooth.continuous).mul
          (ContinuousLinearMap.continuous_det.comp (hGt_smooth.continuous_fderiv (by simp)))
      have hint0_Q : IntegrableOn integrand0 Q :=
        hint0_cont.continuousOn.integrableOn_compact hQ_compact
      have hUq_sub_Q : ∀ q (hq : q ∈ S), Uq q hq ⊆ Q := by
        intro q hq x hx
        have hxball : ‖x - fromComplex (qt q)‖ < r₀ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hUq_ball q hq hx
        have hx_norm : ‖x‖ ≤ R := by
          have htri : ‖x‖ ≤ ‖x - fromComplex (qt q)‖ + ‖fromComplex (qt q)‖ := by
            simpa using norm_add_le (x - fromComplex (qt q)) (fromComplex (qt q))
          linarith [hr₀_Q q hq]
        intro j _
        have hj := (norm_le_pi_norm x j).trans hx_norm
        rw [𝒯               , abs_le] at hj
        exact hj
      have hdisj_Uq : (S.attach : Set {q // q ∈ S}).PairwiseDisjoint (fun p => Uq p.1 p.2) := by
        intro p₁ _ p₂ _ hne
        change Disjoint (Uq p₁.1 p₁.2) (Uq p₂.1 p₂.2)
        rw [𝒽                ]
        intro x hx₁ hx₂
        have hne12 : p₁.1 ≠ p₂.1 := fun heq => hne (Subtype.ext heq)
        have h1 : ‖x - fromComplex (qt p₁.1)‖ < r₀ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hUq_ball p₁.1 p₁.2 hx₁
        have h2 : ‖x - fromComplex (qt p₂.1)‖ < r₀ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hUq_ball p₂.1 p₂.2 hx₂
        have hsep12 := hr₀_sep p₁.1 p₁.2 p₂.1 p₂.2 hne12
        have htri : ‖fromComplex (qt p₁.1) - fromComplex (qt p₂.1)‖ ≤
            ‖x - fromComplex (qt p₁.1)‖ + ‖x - fromComplex (qt p₂.1)‖ := by
          have : fromComplex (qt p₁.1) - fromComplex (qt p₂.1) =
              -(x - fromComplex (qt p₁.1)) + (x - fromComplex (qt p₂.1)) := by abel
          rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
        linarith
      have hmono : (∫ x in ⋃ p ∈ S.attach, Uq p.1 p.2, integrand0 x) ≤ ∫ x in Q, integrand0 x := by
        refine 𝕻                                  hint0_Q ?_ ?_
        · exact Eventually.of_forall fun x => mul_nonneg (psiBump_nonneg hρ_pos _) (hdet_Gt_nn x)
        · exact LE.le.eventuallyLE (Set.iUnion₂_subset fun p _ => hUq_sub_Q p.1 p.2)
      have hsum_eq : (∫ x in ⋃ p ∈ S.attach, Uq p.1 p.2, integrand0 x) =
          ∑ p ∈ S.attach, ∫ x in Uq p.1 p.2, integrand0 x :=
        setIntegral_biUnion_finset_real S.attach
          (fun p _ => (hUq_open p.1 p.2).measurableSet)
          hdisj_Uq
          (fun p _ => hint0_Q.mono_set (hUq_sub_Q p.1 p.2))
      have heach_one : ∀ p : {q // q ∈ S}, ∫ x in Uq p.1 p.2, integrand0 x = 1 := by
        intro p
        have hmeas_U : MeasurableSet (Uq p.1 p.2) := (hUq_open p.1 p.2).measurableSet
        have hcov := 𝓫                                                            volume hmeas_U
          (f := Gt_R) (f' := fderiv ℝ Gt_R)
          (fun x _ => (hGt_smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
          (hUq_inj p.1 p.2) (psiBump (2 * k) ρ)
        have hrew : ∫ x in Uq p.1 p.2, integrand0 x =
            ∫ x in Uq p.1 p.2, |(fderiv ℝ Gt_R x).det| • psiBump (2 * k) ρ (Gt_R x) := by
          refine 𝒳                                   hmeas_U fun x _ => ?_
          rw [smul_eq_mul, abs_of_nonneg (hdet_Gt_nn x), mul_comm]
        rw [hrew, ← hcov]
        have himg_meas : MeasurableSet (Gt_R '' Uq p.1 p.2) := by
          obtain ⟨ι, hcnt, c, L, _, _, heq⟩ := exists_countable_cube_cover (hUq_open p.1 p.2)
          have : Countable ι := hcnt
          rw [heq, 𝕱               ]
          exact MeasurableSet.iUnion fun t =>
            ((isCompact_univ_pi fun _ => isCompact_Icc).image hGt_smooth.continuous).isClosed.measurableSet
        have hbox_sub : 𝒬.pi        (fun _ : Fin (2 * k) => Set.Ioo (-ρ) ρ) ⊆ Gt_R '' Uq p.1 p.2 := by
          have hle := hρ_le_q p.1 p.2
          exact (𝕔           fun _ _ => Set.Ioo_subset_Ioo (by linarith) hle).trans (hUq_img p.1 p.2)
        exact setIntegral_psiBump_of_box_subset hρ_pos himg_meas hbox_sub
      calc (S.card : ℝ)
          = ∑ _p ∈ S.attach, (1 : ℝ) := by simp
        _ = ∑ p ∈ S.attach, ∫ x in Uq p.1 p.2, integrand0 x :=
            𝒢                rfl fun p _ => (heach_one p).symm
        _ = ∫ x in ⋃ p ∈ S.attach, Uq p.1 p.2, integrand0 x := hsum_eq.symm
        _ ≤ ∫ x in Q, integrand0 x := hmono
    have hI1_eq : (∫ x in Q, psiBump (2 * k) ρ (F1_R x) * (fderiv ℝ F1_R x).det) = (D : ℝ) ^ k := by
      let integrand1 : (Fin (2 * k) → ℝ) → ℝ := fun x =>
        psiBump (2 * k) ρ (F1_R x) * (fderiv ℝ F1_R x).det
      have hF1_smooth : ContDiff ℝ (⊤ : ℕ∞) F1_R := by
        have heq : F1_R = fun x => H (1, x) := funext fun x => (hH1 x).symm
        rw [heq]; exact hH_smooth.comp (contDiff_const.prodMk contDiff_id)
      have hint1_cont : Continuous integrand1 :=
        ((contDiff_psiBump hρ_pos).continuous.comp hF1_smooth.continuous).mul
          (ContinuousLinearMap.continuous_det.comp (hF1_smooth.continuous_fderiv (by simp)))
      have hint1_Q : IntegrableOn integrand1 Q :=
        hint1_cont.continuousOn.integrableOn_compact hQ_compact
      let Um : (Fin k → Fin D) → Set (Fin (2 * k) → ℝ) := fun m =>
        {x | ∀ i : Fin k, toComplex x i ∈ openSector D (m i) ∧ ‖toComplex x i‖ < 2}
      have hUm_open : ∀ m, IsOpen (Um m) := by
        intro m
        have heq : Um m = ⋂ i : Fin k,
            ((fun x => toComplex x i) ⁻¹' openSector D (m i)) ∩
            ((fun x => ‖toComplex x i‖) ⁻¹' Set.Iio 2) := by
          ext x; simp [Um]
        rw [heq]
        refine isOpen_iInter_of_finite fun i => ?_
        have hci : Continuous (fun x : Fin (2 * k) → ℝ => toComplex x i) :=
          (continuous_apply i).comp (toComplexEquiv k).continuous
        exact ((isOpen_openSector D (m i)).preimage hci).inter (isOpen_Iio.preimage hci.norm)
      have hUm_sub_Q : ∀ m, Um m ⊆ Q := by
        intro m x hx j _
        have hx_norm : ‖x‖ ≤ 2 := by
          have hz_le : ‖toComplex x‖ ≤ 2 :=
            (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => (hx i).2.le
          exact (norm_le_norm_toComplex x).trans hz_le
        have hj := (norm_le_pi_norm x j).trans (hx_norm.trans (by linarith [hR_ge3] : (2 : ℝ) ≤ R))
        rw [𝒯               , abs_le] at hj
        exact hj
      have hUm_disj : ((𝒞           : Finset (Fin k → Fin D)) : Set (Fin k → Fin D)).PairwiseDisjoint Um := by
        intro m₁ _ m₂ _ hne
        change Disjoint (Um m₁) (Um m₂)
        have ⟨i, hi⟩ : ∃ i : Fin k, m₁ i ≠ m₂ i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rw [𝒽                ]
        intro x hx₁ hx₂
        exact 𝒽.mp                 (pairwiseDisjoint_openSector hD hi) (hx₁ i).1 (hx₂ i).1
      have hUm_inj : ∀ m, 𝔖         F1_R (Um m) := by
        intro m x₁ hx₁ x₂ hx₂ heq
        have hC : F1_C (toComplex x₁) = F1_C (toComplex x₂) := by
          simpa [F1_R, toComplex_fromComplex] using congrArg toComplex heq
        have htc : toComplex x₁ = toComplex x₂ := by
          ext i
          have hi := congr_fun hC i
          have hpow : (toComplex x₁ i) ^ D = (toComplex x₂ i) ^ D := by
            have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
            have h1 := mul_left_cancel₀ hεC hi
            exact sub_left_inj.mp h1
          exact injOn_pow_openSector hD (m i) (hx₁ i).1 (hx₂ i).1 hpow
        simpa [fromComplex_toComplex] using congrArg fromComplex htc
      have hUm_img_box : ∀ m,
          𝒬.pi        (fun _ : Fin (2 * k) => Set.Ioo (-ρ) ρ) ⊆ F1_R '' Um m := by
        intro m y hy
        have hy_norm : ‖y‖ < ρ := (pi_norm_lt_iff hρ_pos).mpr fun j => by
          have hyj := hy j (𝒵            j); dsimp only at hyj; rwa [𝒯               , abs_lt]
        have hw_near : ∀ i : Fin k, ‖(1 + toComplex y i / (ε : ℂ)) - 1‖ < 1 / 2 := by
          intro i
          rw [add_sub_cancel_left, norm_div, 𝓃                      hε_pos.le]
          have h1 : ‖toComplex y i‖ ≤ 2 * ‖y‖ :=
            (norm_le_pi_norm (toComplex y) i).trans (norm_toComplex_le y)
          rw [div_lt_iff₀ hε_pos]
          linarith
        choose z hz_sec hz_norm hz_pow using fun i => exists_preimage_in_openSector hD (m i) (hw_near i)
        refine ⟨fromComplex z, fun i => ?_, ?_⟩
        · simpa [toComplex_fromComplex] using ⟨hz_sec i, hz_norm i⟩
        · have hF1z : F1_C z = toComplex y := by
            ext i
            dsimp only [F1_C]
            rw [hz_pow i, add_sub_cancel_left, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hε_pos.ne')]
          simp [F1_R, toComplex_fromComplex, hF1z, fromComplex_toComplex]
      let Uall : Set (Fin (2 * k) → ℝ) := ⋃ m ∈ (𝒞           : Finset (Fin k → Fin D)), Um m
      have hUall_meas : MeasurableSet Uall :=
        𝔧                            _ fun m _ => (hUm_open m).measurableSet
      have hUall_sub : Uall ⊆ Q := Set.iUnion₂_subset fun m _ => hUm_sub_Q m
      have hzero_out : ∀ x ∈ Q \ Uall, integrand1 x = 0 := by
        intro x ⟨_, hxnot⟩
        suffices hpsi0 : psiBump (2 * k) ρ (F1_R x) = 0 by simp [integrand1, hpsi0]
        by_contra hne0
        have hlt_ρ : ‖F1_R x‖ < ρ := by
          by_contra hge; push Not at hge
          exact hne0 (psiBump_eq_zero_of_norm_ge hρ_pos hge)
        have hnear : ∀ i : Fin k, ‖(toComplex x i) ^ D - 1‖ < 1 / 2 := by
          intro i
          have h1 : ‖F1_C (toComplex x) i‖ ≤ 2 * ‖F1_R x‖ :=
            (norm_le_pi_norm (F1_C (toComplex x)) i).trans (norm_fromComplex_ge (F1_C (toComplex x)))
          have h2 : ε * ‖(toComplex x i) ^ D - 1‖ = ‖F1_C (toComplex x) i‖ := by
            dsimp only [F1_C]
            rw [norm_mul, 𝓃                      hε_pos.le]
          nlinarith
        choose hnorm_i hm_i using fun i => exists_mem_openSector_of_pow_near_one hD (hnear i)
        choose m hm using hm_i
        exact hxnot (Set.mem_iUnion₂.mpr ⟨m, 𝒰               m, fun i => ⟨hm i, hnorm_i i⟩⟩)
      have hQ_split : Q = Uall ∪ (Q \ Uall) := (𝕃                      hUall_sub).symm
      have hint_diff : IntegrableOn integrand1 (Q \ Uall) :=
        hint1_Q.mono_set Set.sdiff_subset
      have hQ_eq_Uall : ∫ x in Q, integrand1 x = ∫ x in Uall, integrand1 x := by
        conv_lhs => rw [hQ_split]
        rw [𝓪                               disjoint_sdiff_self_right
            (hQ_compact.measurableSet.diff hUall_meas) (hint1_Q.mono_set hUall_sub) hint_diff]
        have h0 : ∫ x in Q \ Uall, integrand1 x = 0 := by
          rw [𝒳                                   (hQ_compact.measurableSet.diff hUall_meas) hzero_out,
              𝔙                          ]
        rw [h0, add_zero]
      have hsum_eq : ∫ x in Uall, integrand1 x =
          ∑ m : Fin k → Fin D, ∫ x in Um m, integrand1 x :=
        setIntegral_biUnion_finset_real 𝒞          
          (fun m _ => (hUm_open m).measurableSet)
          hUm_disj
          (fun m _ => hint1_Q.mono_set (hUm_sub_Q m))
      have heach_one : ∀ m : Fin k → Fin D, ∫ x in Um m, integrand1 x = 1 := by
        intro m
        have hmeas_U : MeasurableSet (Um m) := (hUm_open m).measurableSet
        have hcov := 𝓫                                                            volume hmeas_U
          (f := F1_R) (f' := fderiv ℝ F1_R)
          (fun x _ => (hF1_smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
          (hUm_inj m) (psiBump (2 * k) ρ)
        have hrew : ∫ x in Um m, integrand1 x =
            ∫ x in Um m, |(fderiv ℝ F1_R x).det| • psiBump (2 * k) ρ (F1_R x) := by
          refine 𝒳                                   hmeas_U fun x _ => ?_
          rw [smul_eq_mul, abs_of_nonneg (hdet_F1_nn x), mul_comm]
        rw [hrew, ← hcov]
        have himg_meas : MeasurableSet (F1_R '' Um m) := by
          obtain ⟨ι, hcnt, c, L, _, _, heq⟩ := exists_countable_cube_cover (hUm_open m)
          have : Countable ι := hcnt
          rw [heq, 𝕱               ]
          exact MeasurableSet.iUnion fun t =>
            ((isCompact_univ_pi fun _ => isCompact_Icc).image hF1_smooth.continuous).isClosed.measurableSet
        exact setIntegral_psiBump_of_box_subset hρ_pos himg_meas (hUm_img_box m)
      calc ∫ x in Q, integrand1 x
          = ∫ x in Uall, integrand1 x := hQ_eq_Uall
        _ = ∑ m : Fin k → Fin D, ∫ x in Um m, integrand1 x := hsum_eq
        _ = ∑ _m : Fin k → Fin D, (1 : ℝ) := 𝒢                rfl fun m _ => heach_one m
        _ = (D : ℝ) ^ k := by simp [𝓓               ]
    have hle_real : (S.card : ℝ) ≤ (D : ℝ) ^ k := by linarith
    exact_mod_cast hle_real

/-! ### Part 6: Real corollary via complexification -/

private lemma mvPolynomial_eval_map_ofReal {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (x : Fin k → ℝ) :
    𝒜                 (fun j => (x j : ℂ)) (𝓷                𝒻                 p) =
      (𝒜                 x p : ℂ) := by
  rw [𝖍                    ]
  simpa using (MvPolynomial.hom_eval₂ p (RingHom.id ℝ) 𝒻                 x).symm

private lemma totalDegree_map_ofReal_le {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    (𝓷                𝒻                 p).totalDegree ≤ p.totalDegree := by
  rw [𝓎                       , 𝔚                ]
  intro s hs
  have hne : 𝔴                  s (𝓷                𝒻                 p) ≠ 0 :=
    𝓗.mp                            hs
  rw [𝖐                     ] at hne
  have hps : s ∈ p.support := 𝓗.mpr                            fun h0 => by simp [h0] at hne
  rw [𝓎                       ]
  exact 𝔳             (f := fun d : Fin k →₀ ℕ => d.sum fun _ e => e) hps

/-- **Analytic Bézout bound for non-degenerate real zeros of a real polynomial system**:
If `G : Fin k → MvPolynomial (Fin k) ℝ` has `(G i).totalDegree ≤ D - 1` (`2 ≤ D`),
then any finite set `S : Finset (Fin k → ℝ)` of non-degenerate zeros of `G` has `S.card ≤ D ^ k`. -/
theorem card_simple_real_zeros_le {k D : ℕ} (hD : 2 ≤ D)
    (G : Fin k → MvPolynomial (Fin k) ℝ)
    (hdeg : ∀ i, (G i).totalDegree ≤ D - 1)
    (S : Finset (Fin k → ℝ))
    (hzero : ∀ x ∈ S, ∀ i, 𝒜                 x (G i) = 0)
    (hnondeg : ∀ x ∈ S, (fderiv ℝ (fun z i => 𝒜                 z (G i)) x).det ≠ 0) :
    S.card ≤ D ^ k := by
  classical
  let G_C : Fin k → MvPolynomial (Fin k) ℂ := fun i => 𝓷                𝒻                 (G i)
  let emb : (Fin k → ℝ) → (Fin k → ℂ) := fun x j => (x j : ℂ)
  have hemb_inj : 𝒿                  emb := fun x₁ x₂ h =>
    funext fun j => 𝔱                        (congr_fun h j)
  let S_C : Finset (Fin k → ℂ) := S.image emb
  have hcard_eq : S_C.card = S.card := ķ                              S hemb_inj
  rw [← hcard_eq]
  refine card_simple_complex_zeros_le hD G_C ?_ S_C ?_ ?_
  · intro i
    exact (totalDegree_map_ofReal_le (G i)).trans (hdeg i)
  · intro q hq i
    obtain ⟨x, hxS, rfl⟩ := 𝓼.mp                hq
    rw [mvPolynomial_eval_map_ofReal, hzero x hxS i, 𝖜                  ]
  · intro q hq
    obtain ⟨x, hxS, rfl⟩ := 𝓼.mp                hq
    let M_R : Matrix (Fin k) (Fin k) ℝ :=
      LinearMap.toMatrix' (fderiv ℝ (fun z i => 𝒜                 z (G i)) x).toLinearMap
    let M_C : Matrix (Fin k) (Fin k) ℂ :=
      LinearMap.toMatrix' (fderiv ℂ (fun z i => 𝒜                 z (G_C i)) (emb x)).toLinearMap
    have hM_eq : M_C = M_R.map 𝒻                 := by
      ext i j
      rw [𝕞               ]
      dsimp only [M_C, M_R]
      rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
      change fderiv ℂ (fun z r => 𝒜                 z (G_C r)) (emb x) (Pi.single j 1) i =
        (fderiv ℝ (fun z r => 𝒜                 z (G r)) x (Pi.single j 1) i : ℂ)
      have hdiff_R : DifferentiableAt ℝ (fun z r => 𝒜                 z (G r)) x :=
        (contDiff_pi.mpr fun r => contDiff_mvPolynomial_eval (G r)).differentiable (by simp) x
      have hdiff_C : DifferentiableAt ℂ (fun z r => 𝒜                 z (G_C r)) (emb x) :=
        (contDiff_pi.mpr fun r => contDiff_mvPolynomial_eval_C (G_C r)).differentiable (by simp) (emb x)
      let γR : ℝ → (Fin k → ℝ) := fun t => x + t • Pi.single j 1
      let γC : ℝ → (Fin k → ℂ) := fun t => emb x + (t : ℂ) • Pi.single j 1
      have hγR : HasDerivAt γR (Pi.single j (1 : ℝ)) (0 : ℝ) := by
        have h1 := (hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single (M := fun _ => ℝ) j (1 : ℝ))
        have h2 := (hasDerivAt_const (0 : ℝ) x).fun_add h1
        simpa only [zero_add, one_smul] using h2
      have hγC : HasDerivAt γC (Pi.single j (1 : ℂ)) (0 : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) (0 : ℝ) := by
          simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
        have h2 := h1.smul_const (Pi.single (M := fun _ => ℂ) j (1 : ℂ))
        have h3 := (hasDerivAt_const (0 : ℝ) (emb x)).fun_add h2
        simpa only [zero_add, one_smul] using h3
      have hγ_eq : ∀ t : ℝ, γC t = emb (γR t) := by
        intro t; ext r
        by_cases hrj : r = j
        · subst hrj; simp [γC, γR, emb]
        · simp [γC, γR, emb, Pi.single_eq_of_ne hrj]
      have hγR0 : γR 0 = x := by simp [γR]
      have hγC0 : γC 0 = emb x := by simp [γC]
      have hdR : HasDerivAt (fun t : ℝ => (𝒜                 (γR t) (G i) : ℂ))
          ((fderiv ℝ (fun z r => 𝒜                 z (G r)) x (Pi.single j 1) i : ℂ)) (0 : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ => 𝒜                 (γR t) (G i))
            (fderiv ℝ (fun z r => 𝒜                 z (G r)) x (Pi.single j 1) i) (0 : ℝ) := by
          have hproj : HasFDerivAt (fun z => 𝒜                 z (G i))
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).comp
                (fderiv ℝ (fun z r => 𝒜                 z (G r)) x)) (γR 0) := by
            rw [hγR0]
            exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).hasFDerivAt.comp x
              hdiff_R.hasFDerivAt
          exact hproj.comp_hasDerivAt (0 : ℝ) hγR
        exact 𝓸.hasFDerivAt.comp_hasDerivAt                 (0 : ℝ) h1
      have hdC : HasDerivAt (fun t : ℝ => 𝒜                 (γC t) (G_C i))
          (fderiv ℂ (fun z r => 𝒜                 z (G_C r)) (emb x) (Pi.single j 1) i) (0 : ℝ) := by
        have hproj : HasFDerivAt (fun z => 𝒜                 z (G_C i))
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).comp
              (fderiv ℂ (fun z r => 𝒜                 z (G_C r)) (emb x))).restrictScalars ℝ) (γC 0) := by
          rw [hγC0]
          exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).hasFDerivAt.comp (emb x)
            hdiff_C.hasFDerivAt).restrictScalars ℝ
        exact hproj.comp_hasDerivAt (0 : ℝ) hγC
      have hfun_eq : (fun t : ℝ => 𝒜                 (γC t) (G_C i)) =
          fun t => (𝒜                 (γR t) (G i) : ℂ) := by
        ext t; rw [hγ_eq t, mvPolynomial_eval_map_ofReal]
      rw [hfun_eq] at hdC
      exact hdC.unique hdR
    change M_C.det ≠ 0
    have hdet_map : (M_R.map 𝒻                ).det = (M_R.det : ℂ) := by
      simpa using (RingHom.map_det 𝒻                 M_R).symm
    rw [hM_eq, hdet_map]
    have hM_R_det : M_R.det ≠ 0 := by
      simpa [M_R, ContinuousLinearMap.det, LinearMap.det_toMatrix'] using hnondeg x hxS
    exact Complex.ofReal_ne_zero.mpr hM_R_det

end -- Bezout.lean

section -- MilnorComponents.lean

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Part 1: Formal partial derivative `MvPolynomial.pderiv` matches `fderiv` and degree bound -/

lemma totalDegree_pderiv_le {k : ℕ} (i : Fin k) (p : MvPolynomial (Fin k) ℝ) :
    (𝓜                   i p).totalDegree ≤ p.totalDegree - 1 := by
  rw [𝓎                       , 𝔚                ]
  intro d hd
  have hne : 𝔴                  d (𝓜                   i p) ≠ 0 := 𝓗.mp                            hd
  rw [𝖏                        ] at hne
  have hmem : d + Finsupp.single i 1 ∈ p.support := by
    rw [𝓗                           ]
    intro h0
    simp [h0] at hne
  have hle : (d + Finsupp.single i 1).sum (fun _ e => e) ≤ p.totalDegree := by
    rw [𝓎                       ]
    exact 𝔳             (f := fun s : Fin k →₀ ℕ => s.sum fun _ e => e) hmem
  have hsum : (d + Finsupp.single i 1).sum (fun _ e => e) = d.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

lemma eval_pderiv_eq_fderiv {k : ℕ} (i : Fin k) (p : MvPolynomial (Fin k) ℝ) (x : Fin k → ℝ) :
    𝒜                 x (𝓜                   i p) =
      fderiv ℝ (fun z => 𝒜                 z p) x (Pi.single i 1) := by
  induction p using 𝓳                         with
  | C r =>
    simp [𝓈                  ]
  | add p q hp hq =>
    have hdp : DifferentiableAt ℝ (fun z => 𝒜                 z p) x :=
      (contDiff_mvPolynomial_eval p).differentiable (by simp) x
    have hdq : DifferentiableAt ℝ (fun z => 𝒜                 z q) x :=
      (contDiff_mvPolynomial_eval q).differentiable (by simp) x
    have hsum : (fun z => 𝒜                 z (p + q)) =
        (fun z => 𝒜                 z p) + (fun z => 𝒜                 z q) := by
      ext z; simp [map_add]
    rw [map_add, map_add, hp, hq, hsum, fderiv_add hdp hdq, add_apply]
  | mul_X p j hp =>
    have hdp : DifferentiableAt ℝ (fun z => 𝒜                 z p) x :=
      (contDiff_mvPolynomial_eval p).differentiable (by simp) x
    have hmul : (fun z => 𝒜                 z (p * 𝓚              j)) =
        fun z => 𝒜                 z p * (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) z := by
      ext z; simp [map_mul, 𝓠                  ]
    have hfd_mul := hdp.hasFDerivAt.fun_mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).hasFDerivAt
    rw [hmul, hfd_mul.fderiv, add_apply, smul_apply, smul_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.proj_apply, 𝖋                      , 𝖌                    , map_add,
        map_mul, map_mul, 𝓠                  , hp]
    by_cases hji : j = i
    · subst hji; simp [smul_eq_mul]; ring
    · simp [hji, smul_eq_mul, mul_comm]

/-! ### Part 2: Finite cardinality from uniform bound on Finsets -/

private lemma finite_and_natCard_le_of_finset_card_le {α : Type*} {N : ℕ}
    (h : ∀ T : Finset α, T.card ≤ N) : Finite α ∧ 𝔶        α ≤ N := by
  have hfin : Finite α := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    have : Infinite α := hinf
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq α (N + 1)
    have := h T
    omega
  refine ⟨hfin, ?_⟩
  let _ : Fintype α := 𝔞                α
  rw [𝓾                       ]
  exact h 𝒞          

/-! ### Part 3: Compact Šura-Bura separation + Milnor perturbation -/

/-- **Milnor-Thom component bound for the zero set of a nonnegative polynomial**:
If `P : MvPolynomial (Fin k) ℝ` has `P.totalDegree ≤ 2 * d` (`1 ≤ d`) and
`∀ x : Fin k → ℝ, 0 ≤ MvPolynomial.eval x P`, then the zero set
`{x : Fin k → ℝ // MvPolynomial.eval x P = 0}` has finitely many connected components,
and their cardinality is at most `(2 * d) ^ k`. -/
theorem connectedComponents_zeroSet_card_le {k d : ℕ} (hd : 1 ≤ d)
    (P : MvPolynomial (Fin k) ℝ)
    (hdeg : P.totalDegree ≤ 2 * d)
    (hnn : ∀ x : Fin k → ℝ, 0 ≤ 𝒜                 x P) :
    Finite (ConnectedComponents {x : Fin k → ℝ // 𝒜                 x P = 0}) ∧
    𝔶        (ConnectedComponents {x : Fin k → ℝ // 𝒜                 x P = 0}) ≤ (2 * d) ^ k := by
  classical
  let V := {x : Fin k → ℝ // 𝒜                 x P = 0}
  apply finite_and_natCard_le_of_finset_card_le
  intro T
  cases k with
  | zero =>
    have hsubV : Subsingleton V := ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have hsubCC : Subsingleton (ConnectedComponents V) :=
      ⟨fun c₁ c₂ => by
        obtain ⟨x₁, rfl⟩ := Quotient.exists_rep c₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep c₂
        rw [Subsingleton.elim x₁ x₂]⟩
    have hcard : T.card ≤ 1 := ĵ.mpr                  fun a _ b _ => Subsingleton.elim a b
    simpa using hcard
  | succ k' =>
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp
    let k := k' + 1
    -- Pick a representative `a c : V` for each component `c ∈ T`.
    have hrep : ∀ c : ConnectedComponents V, ∃ x : V, ConnectedComponents.mk x = c :=
      fun c => Quotient.exists_rep c
    choose a ha using hrep
    -- Define Euclidean squared norm `sqNorm x = ∑ i, (x i)^2`.
    let sqNorm : (Fin k → ℝ) → ℝ := fun x => ∑ i : Fin k, (x i) ^ 2
    have hsqNorm_cont : Continuous sqNorm :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
    have hsqNorm_nn : ∀ x, 0 ≤ sqNorm x := fun x => 𝓹                 fun i _ => sq_nonneg _
    -- Pick `R₀` bounding `sqNorm (a c)` for all `c ∈ T`, and set `R_sq := 4 * R₀ + 4`.
    let R₀ : ℝ := T.sup' hTne (fun c => sqNorm (a c).1)
    have hR₀_nn : 0 ≤ R₀ := (hsqNorm_nn (a hTne.choose).1).trans
      (𝔫              (f := fun c => sqNorm (a c).1) hTne.choose_spec)
    let R_sq : ℝ := 4 * R₀ + 4
    have hR_sq_pos : 0 < R_sq := by linarith
    -- Closed Euclidean ball `D := {x | sqNorm x ≤ R_sq}` is compact!
    let D : Set (Fin k → ℝ) := {x | sqNorm x ≤ R_sq}
    have hD_closed : IsClosed D := isClosed_le hsqNorm_cont continuous_const
    have hD_sub_ball : D ⊆ Metric.closedBall 0 (𝕩         R_sq) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (𝔦                _)]
      intro i
      have hi : (x i) ^ 2 ≤ R_sq :=
        (𝕂                    (fun j _ => sq_nonneg (x j)) (𝒰               i)).trans hx
      rw [𝒯               , ← ļ                  ]
      exact ľ                 hi
    have hD_compact : IsCompact D := (isCompact_closedBall 0 (𝕩         R_sq)).of_isClosed_subset hD_closed hD_sub_ball
    -- Compact intersection `K := {x : Fin k → ℝ // eval x P = 0 ∧ sqNorm x ≤ R_sq}`.
    have hP_cont : Continuous (fun x : Fin k → ℝ => 𝒜                 x P) :=
      (contDiff_mvPolynomial_eval P).continuous
    have hKset_compact : IsCompact {x : Fin k → ℝ | 𝒜                 x P = 0 ∧ sqNorm x ≤ R_sq} := by
      have hclosed : IsClosed {x : Fin k → ℝ | 𝒜                 x P = 0 ∧ sqNorm x ≤ R_sq} :=
        (isClosed_eq hP_cont continuous_const).inter hD_closed
      exact hD_compact.of_isClosed_subset hclosed fun x hx => hx.2
    let K := {x : Fin k → ℝ // 𝒜                 x P = 0 ∧ sqNorm x ≤ R_sq}
    have : CompactSpace K := isCompact_iff_compactSpace.mp hKset_compact
    -- Embed each `a c` (`c ∈ T`) into `K`.
    have ha_sq : ∀ c ∈ T, sqNorm (a c).1 ≤ R₀ := fun c hc =>
      𝔫              (f := fun c => sqNorm (a c).1) hc
    let aK : ∀ c ∈ T, K := fun c hc => ⟨(a c).1, (a c).2, by linarith [ha_sq c hc]⟩
    -- Distinct `c₁, c₂ ∈ T` give points in different connected components of `K`.
    have hdiff_comp : ∀ c₁ (hc₁ : c₁ ∈ T), ∀ c₂ (hc₂ : c₂ ∈ T), c₁ ≠ c₂ →
        aK c₂ hc₂ ∉ connectedComponent (aK c₁ hc₁) := by
      intro c₁ hc₁ c₂ hc₂ hne hmem
      let incl : K → V := fun x => ⟨x.1, x.2.1⟩
      have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
      have himg_conn : IsConnected (incl '' connectedComponent (aK c₁ hc₁)) :=
        isConnected_connectedComponent.image incl hincl_cont.continuousOn
      have hsub : incl '' connectedComponent (aK c₁ hc₁) ⊆ connectedComponent (a c₁) :=
        himg_conn.isPreconnected.subset_connectedComponent ⟨aK c₁ hc₁, mem_connectedComponent, rfl⟩
      have ha2_mem : a c₂ ∈ connectedComponent (a c₁) :=
        hsub ⟨aK c₂ hc₂, hmem, rfl⟩
      have heq : ConnectedComponents.mk (a c₁) = ConnectedComponents.mk (a c₂) :=
        Quotient.sound (connectedComponent_eq ha2_mem)
      rw [ha c₁, ha c₂] at heq
      exact hne heq
    -- By Šura-Bura (`connectedComponent_eq_iInter_isClopen`), separate every pair `c₁ ≠ c₂ ∈ T` by a clopen set `S`.
    have hsep_pair : ∀ (c₁ c₂ : ConnectedComponents V),
        ∃ S : Set K, IsClopen S ∧
          (∀ (hc₁ : c₁ ∈ T) (hc₂ : c₂ ∈ T), c₁ ≠ c₂ → aK c₁ hc₁ ∈ S ∧ aK c₂ hc₂ ∉ S) := by
      intro c₁ c₂
      by_cases hcond : ∃ (hc₁ : c₁ ∈ T) (hc₂ : c₂ ∈ T), c₁ ≠ c₂
      · obtain ⟨hc₁, hc₂, hne⟩ := hcond
        have hnot := hdiff_comp c₁ hc₁ c₂ hc₂ hne
        rw [connectedComponent_eq_iInter_isClopen (aK c₁ hc₁)] at hnot
        simp only [𝓏             , not_forall] at hnot
        obtain ⟨⟨S, hScl, hSin⟩, hSout⟩ := hnot
        exact ⟨S, hScl, fun _ _ _ => ⟨hSin, hSout⟩⟩
      · refine ⟨𝒬       , isClopen_univ, fun hc₁ hc₂ hne => (hcond ⟨hc₁, hc₂, hne⟩).elim⟩
    choose S_sep hS_clopen hS_sep using hsep_pair
    -- Build pairwise disjoint clopen subsets `W c` of `K` with `aK c hc ∈ W c`!
    let W : ConnectedComponents V → Set K := fun c =>
      if hc : c ∈ T then
        ⋂ c₁ ∈ T, ⋂ c₂ ∈ T, if aK c hc ∈ S_sep c₁ c₂ then S_sep c₁ c₂ else (S_sep c₁ c₂)ᶜ
      else ∅
    have hW_mem : ∀ c (hc : c ∈ T), aK c hc ∈ W c := by
      intro c hc
      simp only [W, dif_pos hc, 𝓏             ]
      intro c₁ _ c₂ _
      split_ifs with h
      · exact h
      · exact h
    have hW_clopen : ∀ c ∈ T, IsClopen (W c) := by
      intro c hc
      simp only [W, dif_pos hc]
      refine isClopen_biInter_finset fun c₁ _ => isClopen_biInter_finset fun c₂ _ => ?_
      split_ifs
      · exact hS_clopen c₁ c₂
      · exact (hS_clopen c₁ c₂).compl
    have hW_disj : ∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → Disjoint (W c₁) (W c₂) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [𝒽                ]
      intro x hx₁ hx₂
      simp only [W, dif_pos hc₁, 𝓏             ] at hx₁
      simp only [W, dif_pos hc₂, 𝓏             ] at hx₂
      have h1 := hx₁ c₁ hc₁ c₂ hc₂
      have h2 := hx₂ c₁ hc₁ c₂ hc₂
      obtain ⟨hin, hout⟩ := hS_sep c₁ c₂ hc₁ hc₂ hne
      rw [if_pos hin] at h1
      rw [if_neg hout] at h2
      exact h2 h1
    -- Project `W c` and the remaining part of `K` into `ℝ^k` as compact sets!
    let Kc : ConnectedComponents V → Set (Fin k → ℝ) := fun c => Subtype.val '' (W c)
    let Krest : Set (Fin k → ℝ) := Subtype.val '' (𝒬        \ ⋃ c ∈ T, W c)
    have hKc_compact : ∀ c ∈ T, IsCompact (Kc c) := fun c hc =>
      ((hW_clopen c hc).isClosed.isCompact).image continuous_subtype_val
    have hKrest_compact : IsCompact Krest := by
      have hunion_open : IsOpen (⋃ c ∈ T, W c) := isOpen_biUnion fun c hc => (hW_clopen c hc).isOpen
      have hcl : IsClosed (𝒬        \ ⋃ c ∈ T, W c) := isClosed_univ.sdiff hunion_open
      exact hcl.isCompact.image continuous_subtype_val
    -- For each `c ∈ T`, `Kc c` is disjoint from the compact set `Fc c := (⋃ c' ∈ T.erase c, Kc c') ∪ Krest`.
    let Fc : ConnectedComponents V → Set (Fin k → ℝ) :=
      fun c => (⋃ c' ∈ T.erase c, Kc c') ∪ Krest
    have hFc_compact : ∀ c ∈ T, IsCompact (Fc c) := fun c _ =>
      (T.erase c).isCompact_biUnion (fun c' hc' => hKc_compact c' (𝓽                       hc'))
        |>.union hKrest_compact
    have hKc_disj_Fc : ∀ c ∈ T, Disjoint (Kc c) (Fc c) := by
      intro c hc
      rw [𝒽                ]
      rintro x ⟨y₁, hy₁, rfl⟩ hxF
      rcases hxF with hxU | ⟨y₂, hy₂, hval⟩
      · obtain ⟨c', hc', y₂, hy₂, hval⟩ := Set.mem_iUnion₂.mp hxU
        have hyeq : y₂ = y₁ := Subtype.ext hval
        rw [hyeq] at hy₂
        exact 𝒽.mp                
          (hW_disj c hc c' (𝓽                       hc') (𝓙                      hc').symm) hy₁ hy₂
      · have hyeq : y₂ = y₁ := Subtype.ext hval
        rw [hyeq] at hy₂
        exact hy₂.2 (Set.mem_iUnion₂.mpr ⟨c, hc, hy₁⟩)
    -- Choose a uniform separation radius `r > 0` separating every `Kc c` from `Fc c`!
    have hex_r : ∃ r : ℝ, 0 < r ∧
        ∀ c ∈ T, ∀ x ∈ Kc c, ∀ y ∈ Fc c, 3 * r ≤ ‖x - y‖ := by
      have hpair_r : ∀ c ∈ T, ∃ rc : ℝ, 0 < rc ∧ ∀ x ∈ Kc c, ∀ y ∈ Fc c, 3 * rc ≤ ‖x - y‖ := by
        intro c hc
        rcases (Fc c).eq_empty_or_nonempty with hemp | hFne
        · exact ⟨1, zero_lt_one, fun _ _ y hy => by rw [hemp] at hy; exact hy.elim⟩
        · have hKne : (Kc c).Nonempty := ⟨(a c).1, aK c hc, hW_mem c hc, rfl⟩
          have hprod_comp : IsCompact (Kc c ×ˢ Fc c) := (hKc_compact c hc).prod (hFc_compact c hc)
          have hcont_dist : Continuous (fun p : (Fin k → ℝ) × (Fin k → ℝ) => ‖p.1 - p.2‖) :=
            (continuous_fst.sub continuous_snd).norm
          obtain ⟨p₀, hp₀, hmin⟩ := hprod_comp.exists_isMinOn (hKne.prod hFne) hcont_dist.continuousOn
          have hpos : 0 < ‖p₀.1 - p₀.2‖ := by
            rw [norm_pos_iff, sub_ne_zero]
            intro heq
            exact 𝒽.mp                 (hKc_disj_Fc c hc) hp₀.1 (heq ▸ hp₀.2)
          refine ⟨‖p₀.1 - p₀.2‖ / 4, by positivity, fun x hx y hy => ?_⟩
          have hle : ‖p₀.1 - p₀.2‖ ≤ ‖x - y‖ := hmin (show (x, y) ∈ Kc c ×ˢ Fc c from ⟨hx, hy⟩)
          linarith
      choose rc hrc_pos hrc using hpair_r
      let r : ℝ := T.attach.inf' (𝓣.mpr                          hTne) (fun p => rc p.1 p.2)
      have hr_pos : 0 < r := by
        rw [𝓘                 ]; intro p _; exact hrc_pos p.1 p.2
      refine ⟨r, hr_pos, fun c hc x hx y hy => ?_⟩
      have hle : r ≤ rc c hc :=
        𝓢              (f := fun p : {c // c ∈ T} => rc p.1 p.2) (𝓮                 T ⟨c, hc⟩)
      linarith [hrc c hc x hx y hy]
    obtain ⟨r, hr_pos, hr_sep⟩ := hex_r
    -- Define pairwise disjoint open neighborhoods `Uc c := ⋃ y ∈ Kc c, Metric.ball y r`.
    let Uc : ConnectedComponents V → Set (Fin k → ℝ) := fun c => ⋃ y ∈ Kc c, Metric.ball y r
    have hUc_open : ∀ c, IsOpen (Uc c) := fun _ => isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hKc_sub_Uc : ∀ c, Kc c ⊆ Uc c := fun c x hx =>
      Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hr_pos⟩
    have hUc_disj : ∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → Disjoint (Uc c₁) (Uc c₂) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [𝒽                ]
      intro x hx₁ hx₂
      obtain ⟨y₁, hy₁, hxy₁⟩ := Set.mem_iUnion₂.mp hx₁
      obtain ⟨y₂, hy₂, hxy₂⟩ := Set.mem_iUnion₂.mp hx₂
      have hy₂F : y₂ ∈ Fc c₁ :=
        Or.inl (Set.mem_iUnion₂.mpr ⟨c₂, 𝕟.mpr                ⟨hne.symm, hc₂⟩, hy₂⟩)
      have hsep := hr_sep c₁ hc₁ y₁ hy₁ y₂ hy₂F
      rw [Metric.mem_ball, dist_eq_norm] at hxy₁ hxy₂
      have htri : ‖y₁ - y₂‖ ≤ ‖x - y₁‖ + ‖x - y₂‖ := by
        have : y₁ - y₂ = -(x - y₁) + (x - y₂) := by abel
        rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
      linarith
    -- On `frontier (Uc c) ∩ D`, `P(x) > 0` everywhere!
    have hP_pos_frontier : ∀ c ∈ T, ∀ x ∈ frontier (Uc c) ∩ D, 0 < 𝒜                 x P := by
      intro c hc x ⟨hxfr, hxD⟩
      have hge0 := hnn x
      by_contra hle; push Not at hle
      have hP0 : 𝒜                 x P = 0 := le_antisymm hle hge0
      let xK : K := ⟨x, hP0, hxD⟩
      by_cases hxW : xK ∈ W c
      · have hxKc : x ∈ Kc c := ⟨xK, hxW, rfl⟩
        exact hxfr.2 (interior_maximal (Subset.refl _) (hUc_open c) (hKc_sub_Uc c hxKc))
      · -- Then `x ∈ Fc c`, so `dist(x, Kc c) ≥ 3r`, contradicting `x ∈ closure (Uc c)`!
        have hxF : x ∈ Fc c := by
          by_cases hxU : xK ∈ ⋃ c' ∈ T, W c'
          · obtain ⟨c', hc', hxW'⟩ := Set.mem_iUnion₂.mp hxU
            have hne : c' ≠ c := fun h => hxW (h ▸ hxW')
            exact Or.inl (Set.mem_iUnion₂.mpr ⟨c', 𝕟.mpr                ⟨hne, hc'⟩, xK, hxW', rfl⟩)
          · exact Or.inr ⟨xK, ⟨𝒵            xK, hxU⟩, rfl⟩
        have hball_disj : Metric.ball x r ∩ Uc c = ∅ := by
          ext z; simp only [Set.mem_inter_iff, 𝔉                      , iff_false, not_and]
          intro hzx hzu
          obtain ⟨y, hyKc, hzy⟩ := Set.mem_iUnion₂.mp hzu
          rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
          have hsep := hr_sep c hc y hyKc x hxF
          have htri : ‖y - x‖ ≤ ‖z - y‖ + ‖z - x‖ := by
            have : y - x = -(z - y) + (z - x) := by abel
            rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
          linarith
        have hmem_cl := Metric.mem_closure_iff.mp hxfr.1 r hr_pos
        obtain ⟨z, hzU, hxz⟩ := hmem_cl
        have hzx : z ∈ Metric.ball x r := by rwa [Metric.mem_ball, dist_comm]
        have : z ∈ Metric.ball x r ∩ Uc c := ⟨hzx, hzU⟩
        rw [hball_disj] at this
        exact this
    -- Find a uniform lower bound `mP > 0` for `P(x)` on `frontier (Uc c) ∩ D` across all `c ∈ T`.
    have hex_mP : ∃ mP : ℝ, 0 < mP ∧
        ∀ c ∈ T, ∀ x ∈ frontier (Uc c) ∩ D, mP ≤ 𝒜                 x P := by
      have hloc_m : ∀ c ∈ T, ∃ mc : ℝ, 0 < mc ∧ ∀ x ∈ frontier (Uc c) ∩ D, mc ≤ 𝒜                 x P := by
        intro c hc
        have hcomp : IsCompact (frontier (Uc c) ∩ D) :=
          hD_compact.of_isClosed_subset (isClosed_frontier.inter hD_closed) 𝓋                     
        rcases (frontier (Uc c) ∩ D).eq_empty_or_nonempty with hemp | hne
        · exact ⟨1, zero_lt_one, fun x hx => by rw [hemp] at hx; exact hx.elim⟩
        · obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne hP_cont.continuousOn
          exact ⟨𝒜                 x₀ P, hP_pos_frontier c hc x₀ hx₀, fun x hx => hmin hx⟩
      choose mc hmc_pos hmc using hloc_m
      let mP : ℝ := T.attach.inf' (𝓣.mpr                          hTne) (fun p => mc p.1 p.2)
      have hmP_pos : 0 < mP := by
        rw [𝓘                 ]; intro p _; exact hmc_pos p.1 p.2
      refine ⟨mP, hmP_pos, fun c hc x hx => ?_⟩
      have hle : mP ≤ mc c hc :=
        𝓢              (f := fun p : {c // c ∈ T} => mc p.1 p.2) (𝓮                 T ⟨c, hc⟩)
      exact hle.trans (hmc c hc x hx)
    obtain ⟨mP, hmP_pos, hmP⟩ := hex_mP
    -- Choose `η > 0` so small that `η * R_sq < mP / 4`!
    let η : ℝ := mP / (4 * R_sq)
    have hη_pos : 0 < η := by positivity
    have hη_Rsq : η * R_sq = mP / 4 := by
      dsimp only [η]; field_simp [hR_sq_pos.ne']
    -- Define the gradient map `G_poly i := pderiv i P + C (2 * η) * X i`.
    let G_poly : Fin k → MvPolynomial (Fin k) ℝ :=
      fun i => 𝓜                   i P + 𝓇              (2 * η) * 𝓚              i
    let G_fn : (Fin k → ℝ) → (Fin k → ℝ) := fun x i => 𝒜                 x (G_poly i)
    have hG_smooth : ContDiffOn ℝ (⊤ : ℕ∞) G_fn 𝒬        :=
      (contDiff_pi.mpr fun i => contDiff_mvPolynomial_eval (G_poly i)).contDiffOn
    -- Pick a tiny regular value `b` of `G_fn` so `|∑ i, b i * (x i - y i)| < η` on `D × D`!
    let B_rad : ℝ := 𝕩         R_sq
    let δb : ℝ := η / (2 * (k : ℝ) * (B_rad + 1))
    have hδb_pos : 0 < δb := by positivity
    have hex_b : ∃ b : Fin k → ℝ,
        (∀ i, |b i| < δb) ∧
        ∀ x : Fin k → ℝ, G_fn x = b → (fderiv ℝ G_fn x).det ≠ 0 := by
      let CV : Set (Fin k → ℝ) := G_fn '' {x ∈ 𝒬        | ¬ 𝒦                   (fderiv ℝ G_fn x)}
      have hCV_null : volume CV = 0 := sard_theorem k k 𝒬        G_fn isOpen_univ hG_smooth
      let box : Set (Fin k → ℝ) := 𝒬.pi        (fun _ => Set.Ioo (-δb) δb)
      have hbox_pos : 0 < volume box := by
        rw [𝒥                      , 𝓆                          ]
        simp only [𝕲              , sub_neg_eq_add, 𝔛                , 𝓖               , 𝓓               ]
        exact 𝕠               (𝕌.mpr                  (by linarith)) k
      have hne : (box \ CV).Nonempty := by
        by_contra hemp
        rw [𝔬                            , 𝕤                 ] at hemp
        exact hbox_pos.ne' (measure_mono_null hemp hCV_null)
      obtain ⟨b, hb_box, hb_reg⟩ := hne
      refine ⟨b, fun i => abs_lt.mpr (hb_box i (𝒵            i)), fun x hGx hdet0 => ?_⟩
      apply hb_reg
      refine ⟨x, ⟨𝒵            x, ?_⟩, hGx⟩
      intro hsurj
      have hinj : 𝒿                  (fderiv ℝ G_fn x).toLinearMap :=
        LinearMap.injective_iff_surjective.mpr hsurj
      have hbij : 𝒹                  (fderiv ℝ G_fn x).toLinearMap := ⟨hinj, hsurj⟩
      -- Bijective linear map has nonzero determinant!
      let e := LinearEquiv.ofBijective (fderiv ℝ G_fn x).toLinearMap hbij
      have h1 : LinearMap.det ((fderiv ℝ G_fn x).toLinearMap.comp e.symm.toLinearMap) = 1 := by
        have hcomp : (fderiv ℝ G_fn x).toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext fun v => e.apply_symm_apply v
        rw [hcomp, LinearMap.det_id]
      rw [LinearMap.det_comp] at h1
      have hdet_eq : LinearMap.det (fderiv ℝ G_fn x).toLinearMap = (fderiv ℝ G_fn x).det := rfl
      rw [hdet_eq, hdet0, zero_mul] at h1
      exact zero_ne_one h1
    obtain ⟨b, hb_small, hb_reg⟩ := hex_b
    -- Minimize `Qb x := eval x P + η * sqNorm x - ∑ i, b i * x i` on `closure (Uc c) ∩ D`!
    let Qb : (Fin k → ℝ) → ℝ := fun x => 𝒜                 x P + η * sqNorm x - ∑ i : Fin k, b i * x i
    have hQb_cont : Continuous Qb :=
      (hP_cont.add (continuous_const.mul hsqNorm_cont)).sub
        (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
    have hlin_diff : ∀ x ∈ D, ∀ y ∈ D, |∑ i : Fin k, b i * x i - ∑ i : Fin k, b i * y i| < η := by
      intro x hx y hy
      rw [← Ĝ                     ]
      have hle : |∑ i : Fin k, (b i * x i - b i * y i)| ≤ ∑ i : Fin k, |b i * (x i - y i)| := by
        calc |∑ i : Fin k, (b i * x i - b i * y i)|
            = |∑ i : Fin k, b i * (x i - y i)| := by congr 1; exact 𝒢                rfl fun i _ => by ring
          _ ≤ ∑ i : Fin k, |b i * (x i - y i)| := ĺ                         _ _
      have hterm : ∀ i : Fin k, |b i * (x i - y i)| < δb * (2 * B_rad) := by
        intro i
        have hxi : |x i| ≤ B_rad := by
          have := norm_le_pi_norm x i
          rw [𝒯               ] at this
          exact this.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hD_sub_ball hx)
        have hyi : |y i| ≤ B_rad := by
          have := norm_le_pi_norm y i
          rw [𝒯               ] at this
          exact this.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hD_sub_ball hy)
        have hsub : |x i - y i| ≤ 2 * B_rad := by
          calc |x i - y i| ≤ |x i| + |y i| := abs_sub _ _
            _ ≤ B_rad + B_rad := add_le_add hxi hyi
            _ = 2 * B_rad := by ring
        rw [abs_mul]
        calc |b i| * |x i - y i| ≤ |b i| * (2 * B_rad) := mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
          _ < δb * (2 * B_rad) := by
              rcases eq_or_lt_of_le (𝔦                R_sq) with h0 | hpos
              · exfalso
                have : 0 < B_rad := Ľ.mpr             hR_sq_pos
                linarith
              · exact mul_lt_mul_of_pos_right (hb_small i) (by linarith)
      have hsum_lt : ∑ i : Fin k, |b i * (x i - y i)| < (k : ℝ) * (δb * (2 * B_rad)) := by
        have hne_univ : (𝒞           : Finset (Fin k)).Nonempty := ⟨0, 𝒰               0⟩
        have h1 := Ğ                             hne_univ fun i _ => hterm i
        simpa [𝓻               , 𝓖               , 𝓓               , nsmul_eq_mul] using h1
      have hbound : (k : ℝ) * (δb * (2 * B_rad)) ≤ η := by
        dsimp only [δb]
        have hkpos : (0 : ℝ) < k := by positivity
        have hBpos : 0 < B_rad + 1 := by positivity
        field_simp [hkpos.ne', hBpos.ne']
        nlinarith [𝔦                R_sq]
      linarith
    -- For each `c ∈ T`, find an interior minimizer `q c ∈ Uc c` of `Qb` where `G_fn (q c) = b`!
    have hex_min : ∀ c ∈ T, ∃ q ∈ Uc c, G_fn q = b := by
      intro c hc
      have hcomp_c : IsCompact (closure (Uc c) ∩ D) :=
        hD_compact.of_isClosed_subset (isClosed_closure.inter hD_closed) 𝓋                     
      have ha_mem_Uc : (a c).1 ∈ Uc c := hKc_sub_Uc c ⟨aK c hc, hW_mem c hc, rfl⟩
      have ha_mem_D : (a c).1 ∈ D := by
        show sqNorm (a c).1 ≤ R_sq
        linarith [ha_sq c hc]
      have hne_c : (closure (Uc c) ∩ D).Nonempty := ⟨(a c).1, subset_closure ha_mem_Uc, ha_mem_D⟩
      obtain ⟨q, hq_mem, hq_min⟩ := hcomp_c.exists_isMinOn hne_c hQb_cont.continuousOn
      have hQb_le : Qb q ≤ Qb (a c).1 := hq_min ⟨subset_closure ha_mem_Uc, ha_mem_D⟩
      -- Show `q ∈ Uc c` (cannot lie in `frontier (Uc c)`!).
      have hq_in_Uc : q ∈ Uc c := by
        by_contra hnot
        have hfr : q ∈ frontier (Uc c) ∩ D := by
          refine ⟨⟨hq_mem.1, ?_⟩, hq_mem.2⟩
          rw [(hUc_open c).interior_eq]
          exact hnot
        have hPq : mP ≤ 𝒜                 q P := hmP c hc q hfr
        have hPa : 𝒜                 (a c).1 P = 0 := (a c).2
        have hdiff := hlin_diff q hq_mem.2 (a c).1 ha_mem_D
        have hsqa : η * sqNorm (a c).1 ≤ mP / 4 := by
          have h1 : sqNorm (a c).1 ≤ R_sq := ha_mem_D
          have := mul_le_mul_of_nonneg_left h1 hη_pos.le
          linarith [hη_Rsq]
        have hη_lt : η ≤ mP / 4 := by
          have : 1 ≤ R_sq := by linarith
          nlinarith
        have hQb_gt : Qb (a c).1 < Qb q := by
          dsimp only [Qb]
          rw [hPa, zero_add]
          have hsqq : 0 ≤ η * sqNorm q := mul_nonneg hη_pos.le (hsqNorm_nn q)
          linarith [(abs_lt.mp hdiff).2]
        linarith
      -- Show `sqNorm q < R_sq` (cannot lie on the sphere `sqNorm q = R_sq`!).
      have hq_in_intD : sqNorm q < R_sq := by
        by_contra hge; push Not at hge
        have hsqq : sqNorm q = R_sq := le_antisymm hq_mem.2 hge
        have hPa : 𝒜                 (a c).1 P = 0 := (a c).2
        have hPq : 0 ≤ 𝒜                 q P := hnn q
        have hdiff := hlin_diff q hq_mem.2 (a c).1 ha_mem_D
        have hgap : η * sqNorm q - η * sqNorm (a c).1 ≥ 4 * η := by
          rw [hsqq]
          have h1 : R_sq - sqNorm (a c).1 ≥ 4 := by linarith [ha_sq c hc]
          nlinarith
        have hQb_gt : Qb (a c).1 < Qb q := by
          dsimp only [Qb]
          rw [hPa, zero_add]
          linarith [(abs_lt.mp hdiff).2]
        linarith
      -- Therefore `q` is in the OPEN set `Uc c ∩ {x | sqNorm x < R_sq} ⊆ closure (Uc c) ∩ D`,
      -- so `q` is a local minimum of `Qb`, hence `fderiv ℝ Qb q = 0`, i.e., `G_fn q = b`!
      have hloc_min : IsLocalMin Qb q := by
        have hopen : IsOpen (Uc c ∩ {x | sqNorm x < R_sq}) :=
          (hUc_open c).inter (isOpen_lt hsqNorm_cont continuous_const)
        have hmem_nhds : Uc c ∩ {x | sqNorm x < R_sq} ∈ 𝓝 q := hopen.mem_nhds ⟨hq_in_Uc, hq_in_intD⟩
        filter_upwards [hmem_nhds] with y ⟨hyU, hyD⟩
        exact hq_min ⟨subset_closure hyU, show sqNorm y ≤ R_sq from le_of_lt hyD⟩
      have hfd_Qb : fderiv ℝ Qb q = 0 := hloc_min.fderiv_eq_zero
      refine ⟨q, hq_in_Uc, ?_⟩
      ext i
      have hdiffP : DifferentiableAt ℝ (fun z => 𝒜                 z P) q :=
        (contDiff_mvPolynomial_eval P).differentiable (by simp) q
      have hdiffSq : HasFDerivAt (fun z => η * sqNorm z)
          (∑ j : Fin k, (2 * η * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) q := by
        have hsum : HasFDerivAt sqNorm
            (∑ j : Fin k, (2 * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) q := by
          refine HasFDerivAt.fun_sum fun j _ => ?_
          have h1 : HasFDerivAt (fun z : Fin k → ℝ => z j)
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) q :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).hasFDerivAt
          have h2 := h1.pow 2
          simpa [𝕶            , pow_one, mul_smul] using h2
        have hmul := hsum.const_mul η
        refine hmul.congr_fderiv ?_
        ext v
        simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, 𝓔             ]
        refine 𝒢                rfl fun j _ => by ring
      have hdiffLin : HasFDerivAt (fun z : Fin k → ℝ => ∑ j : Fin k, b j * z j)
          (∑ j : Fin k, b j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) q := by
        refine HasFDerivAt.fun_sum fun j _ => ?_
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).hasFDerivAt.const_mul (b j)
      have hQb_fd : HasFDerivAt Qb
          (fderiv ℝ (fun z => 𝒜                 z P) q +
            (∑ j : Fin k, (2 * η * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) -
            (∑ j : Fin k, b j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j)) q :=
        (hdiffP.hasFDerivAt.add hdiffSq).sub hdiffLin
      have hval0 : (fderiv ℝ (fun z => 𝒜                 z P) q +
            (∑ j : Fin k, (2 * η * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) -
            (∑ j : Fin k, b j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j))
          (Pi.single i 1) = 0 := by
        rw [← hQb_fd.fderiv, hfd_Qb]; rfl
      simp only [sub_apply, add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Ġ                 ,
        𝒰              , ↓reduceIte] at hval0
      have hGval : G_fn q i = fderiv ℝ (fun z => 𝒜                 z P) q (Pi.single i 1) + 2 * η * q i := by
        dsimp only [G_fn, G_poly]
        rw [map_add, map_mul, 𝓈                  , 𝓠                  , eval_pderiv_eq_fderiv]
      linarith
    choose q hq_in hq_eq using hex_min
    let G_b : Fin k → MvPolynomial (Fin k) ℝ := fun i => G_poly i - 𝓇              (b i)
    let S_zeros : Finset (Fin k → ℝ) := T.attach.image (fun p => q p.1 p.2)
    have hq_inj : 𝔖         (fun p : {c // c ∈ T} => q p.1 p.2) (T.attach : Set {c // c ∈ T}) := by
      intro p₁ _ p₂ _ heq
      dsimp only at heq
      by_contra hne
      have hne12 : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
      have h1 := hq_in p₁.1 p₁.2
      have h2 := hq_in p₂.1 p₂.2
      rw [heq] at h1
      exact 𝒽.mp                 (hUc_disj p₁.1 p₁.2 p₂.1 p₂.2 hne12) h1 h2
    have hcard_eq : S_zeros.card = T.card := by
      rw [ĸ                          hq_inj, Ĺ                 ]
    rw [← hcard_eq]
    refine card_simple_real_zeros_le (D := 2 * d) (by omega) G_b ?_ S_zeros ?_ ?_
    · intro i
      have h1 : (𝓜                   i P).totalDegree ≤ 2 * d - 1 :=
        (totalDegree_pderiv_le i P).trans (Nat.sub_le_sub_right hdeg 1)
      have h2 : (𝓇              (2 * η) * 𝓚              i : MvPolynomial (Fin k) ℝ).totalDegree ≤ 1 := by
        calc (𝓇              (2 * η) * 𝓚              i : MvPolynomial (Fin k) ℝ).totalDegree
            ≤ (𝓇              (2 * η) : MvPolynomial (Fin k) ℝ).totalDegree +
                (𝓚              i : MvPolynomial (Fin k) ℝ).totalDegree := 𝖇                            _ _
          _ = 0 + 1 := by rw [𝓲                         , 𝖊                         ]
          _ = 1 := zero_add 1
      have h3 : (𝓇              (b i) : MvPolynomial (Fin k) ℝ).totalDegree = 0 := 𝓲                          _
      have h4 : (G_poly i).totalDegree ≤ 2 * d - 1 :=
        (𝖉                            _ _).trans (max_le h1 (by omega))
      exact (𝔘                            _ _).trans (max_le h4 (by omega))
    · intro x hx i
      obtain ⟨p, _, rfl⟩ := 𝓼.mp                hx
      dsimp only [G_b]
      rw [map_sub, 𝓈                  ]
      have := congr_fun (hq_eq p.1 p.2) i
      dsimp only [G_fn] at this
      linarith
    · intro x hx
      obtain ⟨p, _, rfl⟩ := 𝓼.mp                hx
      have hfn_eq : (fun z i => 𝒜                 z (G_b i)) = fun z => G_fn z - b := by
        ext z i; simp [G_b, G_fn, map_sub, 𝓈                  ]
      rw [hfn_eq]
      have hdiff : DifferentiableAt ℝ G_fn (q p.1 p.2) :=
        (hG_smooth.contDiffAt (isOpen_univ.mem_nhds (𝒵            _))).differentiableAt (by simp)
      have hsub_fd : fderiv ℝ (fun z => G_fn z - b) (q p.1 p.2) = fderiv ℝ G_fn (q p.1 p.2) := by
        have h1 := hdiff.hasFDerivAt.fun_sub (hasFDerivAt_const b (q p.1 p.2))
        simpa only [sub_zero] using h1.fderiv
      rw [hsub_fd]
      exact hb_reg (q p.1 p.2) (hq_eq p.1 p.2)

end -- MilnorComponents.lean

section -- Main.lean

open Set Filter Topology

/-! ### Part 1: Combinatorial bound `∑_{m=0}^k C(n, m) * 2^m * (2d)^k ≤ (4 e d n / k)^k` -/

lemma warren_comb_bound {k n d : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hd : 1 ≤ d) :
    ((∑ m ∈ 𝓁            (k + 1), (n.choose m) * 2 ^ m * (2 * d) ^ k : ℕ) : ℝ) ≤
      (4 * 𝓦        1 * d * n / k) ^ k := by
  have hkpos : (0 : ℝ) < k := 𝔤.mpr            hk
  have hnpos : (0 : ℝ) < n := 𝔤.mpr            (hk.trans hkn)
  let x : ℝ := (k : ℝ) / (n : ℝ)
  have hxpos : 0 < x := div_pos hkpos hnpos
  have hxle1 : x ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hkn)
  -- Step 1: `x^k * ∑_{m ≤ k} C(n, m) ≤ (1 + x)^n ≤ exp(k)`.
  have hbinom : x ^ k * (∑ m ∈ 𝓁            (k + 1), (n.choose m : ℝ)) ≤ (𝓦        1) ^ k := by
    have h1 : x ^ k * (∑ m ∈ 𝓁            (k + 1), (n.choose m : ℝ)) ≤
        ∑ m ∈ 𝓁            (k + 1), (n.choose m : ℝ) * x ^ m := by
      rw [𝓔             ]
      refine 𝓛                 fun m hm => ?_
      have hmk : m ≤ k := 𝔍.mp               (𝔡.mp                hm)
      have hpow : x ^ k ≤ x ^ m := pow_le_pow_of_le_one hxpos.le hxle1 hmk
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hpow (𝔰               _)
    have h2 : ∑ m ∈ 𝓁            (k + 1), (n.choose m : ℝ) * x ^ m ≤
        ∑ m ∈ 𝓁            (n + 1), (n.choose m : ℝ) * x ^ m := by
      refine ğ                                     (Ħ                 (by omega)) fun m _ _ => ?_
      positivity
    have h3 : ∑ m ∈ 𝓁            (n + 1), (n.choose m : ℝ) * x ^ m = (1 + x) ^ n := by
      rw [add_comm (1 : ℝ) x, add_pow]
      refine 𝒢                rfl fun m _ => ?_
      simp [mul_comm]
    have h4 : (1 + x) ^ n ≤ (𝓦        1) ^ k := by
      calc (1 + x) ^ n ≤ (𝓦        x) ^ n :=
            pow_le_pow_left₀ (by linarith) (by linarith [Ń                   x]) n
        _ = 𝓦        ((n : ℝ) * x) := by rw [← 𝕫               ]
        _ = 𝓦        (k : ℝ) := by
            congr 1; dsimp only [x]; exact mul_div_cancel₀ (k : ℝ) hnpos.ne'
        _ = (𝓦        1) ^ k := by rw [← 𝕫               , mul_one]
    linarith
  have hsum_choose : (∑ m ∈ 𝓁            (k + 1), (n.choose m : ℝ)) ≤ (𝓦        1 * n / k) ^ k := by
    have hxpow_pos : 0 < x ^ k := pow_pos hxpos k
    have hdiv := (le_div_iff₀' hxpow_pos).mpr hbinom
    have hrhs : (𝓦        1) ^ k / x ^ k = (𝓦        1 * n / k) ^ k := by
      rw [← div_pow]
      congr 1
      dsimp only [x]
      field_simp [hkpos.ne', hnpos.ne']
    rwa [hrhs] at hdiv
  -- Step 2: Pull out `2^m ≤ 2^k` and multiply by `(2d)^k`.
  have hstep : ((∑ m ∈ 𝓁            (k + 1), (n.choose m) * 2 ^ m * (2 * d) ^ k : ℕ) : ℝ) ≤
      (4 * (d : ℝ)) ^ k * (∑ m ∈ 𝓁            (k + 1), (n.choose m : ℝ)) := by
    push_cast
    rw [𝓔             ]
    refine 𝓛                 fun m hm => ?_
    have hmk : m ≤ k := 𝔍.mp               (𝔡.mp                hm)
    have h2le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hmk
    have h4eq : (4 * (d : ℝ)) ^ k = (2 : ℝ) ^ k * (2 * (d : ℝ)) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [h4eq]
    have hnn : 0 ≤ (n.choose m : ℝ) * (2 * (d : ℝ)) ^ k := by positivity
    nlinarith
  calc ((∑ m ∈ 𝓁            (k + 1), (n.choose m) * 2 ^ m * (2 * d) ^ k : ℕ) : ℝ)
      ≤ (4 * (d : ℝ)) ^ k * (∑ m ∈ 𝓁            (k + 1), (n.choose m : ℝ)) := hstep
    _ ≤ (4 * (d : ℝ)) ^ k * (𝓦        1 * n / k) ^ k :=
        mul_le_mul_of_nonneg_left hsum_choose (by positivity)
    _ = (4 * 𝓦        1 * d * n / k) ^ k := by
        rw [← mul_pow]; congr 1; ring

/-! ### Part 2: Local single-orthant lemma via the Inverse Function Theorem -/

/-- At a regular point `q` of the active polynomials `{f_i = σ_i ε_i}_{i ∈ I}` where all
inactive polynomials satisfy `|f_i(q)| > ε_i`, there is an open neighborhood `B ∋ q` such that:
1. `|f_i(x)| > ε_i` for all `x ∈ B` and `i ∉ I`,
2. `B ∩ W_ε` is nonempty and preconnected,
3. every point `q' ∈ B` on the active locus lies in `closure (B ∩ W_ε)`. -/
lemma local_single_orthant {k n : ℕ}
    (f : Fin n → MvPolynomial (Fin k) ℝ) (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i)
    (I : Finset (Fin n)) (σ : Fin n → Bool) (q : Fin k → ℝ)
    (hact : ∀ i ∈ I, 𝒜                 q (f i) = (if σ i then (1 : ℝ) else -1) * ε i)
    (hinact : ∀ i, i ∉ I → ε i < |𝒜                 q (f i)|)
    (hsurj : 𝒦                  
      (fderiv ℝ (fun z (i : {j : Fin n // j ∈ I}) => 𝒜                 z (f i.1)) q)) :
    I.card ≤ k ∧
    ∃ B : Set (Fin k → ℝ),
      IsOpen B ∧ q ∈ B ∧
      (∀ x ∈ B, ∀ i, i ∉ I → ε i < |𝒜                 x (f i)|) ∧
      (B ∩ {x | ∀ i, ε i < |𝒜                 x (f i)|}).Nonempty ∧
      IsPreconnected (B ∩ {x | ∀ i, ε i < |𝒜                 x (f i)|}) ∧
      (∀ q' ∈ B, (∀ i ∈ I, 𝒜                 q' (f i) = (if σ i then (1 : ℝ) else -1) * ε i) →
        q' ∈ closure (B ∩ {x | ∀ i, ε i < |𝒜                 x (f i)|})) := by
  classical
  let S_I := {j : Fin n // j ∈ I}
  let m : ℕ := I.card
  let eI : S_I ≃ Fin m := (𝕕                S_I).trans (finCongr (𝓺                I))
  let gI : (Fin k → ℝ) → (Fin m → ℝ) :=
    fun x r => (if σ (eI.symm r).1 then (1 : ℝ) else -1) * 𝒜                 x (f (eI.symm r).1) - ε (eI.symm r).1
  have hgI_smooth : ContDiff ℝ (⊤ : ℕ∞) gI := by
    rw [contDiff_pi]; intro r
    exact (contDiff_const.mul (contDiff_mvPolynomial_eval (f (eI.symm r).1))).sub contDiff_const
  have hgI_q : gI q = 0 := by
    ext r
    dsimp only [gI]
    rw [hact (eI.symm r).1 (eI.symm r).2]
    by_cases hσ : σ (eI.symm r).1 <;> simp [hσ]
  -- `L := fderiv ℝ gI q` is surjective onto `Fin m → ℝ`!
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) := (fderiv ℝ gI q).toLinearMap
  have hL_surj : 𝒦                   L := by
    -- Relate `gI` to `fI := fun z (i : S_I) => eval z (f i.1)` via an invertible linear map + constant!
    let signLin : (S_I → ℝ) →L[ℝ] (Fin m → ℝ) :=
      ContinuousLinearMap.pi fun r =>
        ((if σ (eI.symm r).1 then (1 : ℝ) else -1) : ℝ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S_I => ℝ) (eI.symm r)
    have hsign_surj : 𝒦                   signLin := by
      intro y
      refine ⟨fun i : S_I => (if σ i.1 then (1 : ℝ) else -1) * y (eI i), ?_⟩
      ext r
      simp only [signLin, ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Equiv.apply_symm_apply, smul_eq_mul]
      by_cases hσ : σ (eI.symm r).1 <;> simp [hσ]
    have hfI_diff : DifferentiableAt ℝ (fun z (i : S_I) => 𝒜                 z (f i.1)) q :=
      (contDiff_pi.mpr fun i : S_I => contDiff_mvPolynomial_eval (f i.1)).differentiable (by simp) q
    have hgI_eq : gI = fun z => signLin (fun i : S_I => 𝒜                 z (f i.1)) - fun r => ε (eI.symm r).1 := by
      ext z r
      simp only [gI, signLin, Pi.sub_apply, ContinuousLinearMap.pi_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hfd : fderiv ℝ gI q = signLin.comp (fderiv ℝ (fun z (i : S_I) => 𝒜                 z (f i.1)) q) := by
      rw [hgI_eq]
      have h1 := (signLin.hasFDerivAt.comp q hfI_diff.hasFDerivAt).fun_sub
        (hasFDerivAt_const (fun r => ε (eI.symm r).1) q)
      simpa only [𝕄                , sub_zero] using h1.fderiv
    change 𝒦                   (fderiv ℝ gI q)
    rw [hfd]
    exact hsign_surj.comp hsurj
  -- Rank-nullity gives `m ≤ k` and `finrank ℝ (ker L) = k - m`.
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hL_surj
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  have hmk : m ≤ k := by omega
  refine ⟨hmk, ?_⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker L) = k - m := by omega
  -- Complete `gI` to a smooth map `Φ : (Fin k → ℝ) → (Fin k → ℝ)` with bijective derivative at `q`.
  obtain ⟨K', hcompl⟩ := Submodule.exists_isCompl (LinearMap.ker L)
  let πK : (Fin k → ℝ) →ₗ[ℝ] (LinearMap.ker L) := (LinearMap.ker L).projectionOnto K' hcompl
  let eK : (LinearMap.ker L) ≃ₗ[ℝ] (Fin (k - m) → ℝ) :=
    (Module.finBasisOfFinrankEq ℝ (LinearMap.ker L) hker_dim).equivFun
  let tailLin : (Fin k → ℝ) →L[ℝ] (Fin (k - m) → ℝ) := (eK.toLinearMap.comp πK).toContinuousLinearMap
  let e_mk : Fin m ⊕ Fin (k - m) ≃ Fin k := finSumFinEquiv.trans (finCongr (by omega))
  let Φ : (Fin k → ℝ) → (Fin k → ℝ) := fun x j =>
    match e_mk.symm j with
    | Sum.inl r => gI x r
    | Sum.inr s => tailLin (x - q) s
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    rw [contDiff_pi]; intro j
    dsimp only [Φ]
    cases e_mk.symm j with
    | inl r => exact (contDiff_apply ℝ ℝ r).comp hgI_smooth
    | inr s => exact ((contDiff_apply ℝ ℝ s).comp tailLin.contDiff).comp (contDiff_id.sub contDiff_const)
  have hΦ_q : Φ q = 0 := by
    ext j; dsimp only [Φ]
    cases e_mk.symm j with
    | inl r => simp [hgI_q]
    | inr s => simp
  have hΦ_bij : 𝒹                  (fderiv ℝ Φ q) := by
    have hΦ_fd : HasFDerivAt Φ
        (ContinuousLinearMap.pi fun j =>
          match e_mk.symm j with
          | Sum.inl r => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).comp (fderiv ℝ gI q)
          | Sum.inr s => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k - m) => ℝ) s).comp tailLin) q := by
      rw [hasFDerivAt_pi]; intro j
      cases e_mk.symm j with
      | inl r =>
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).hasFDerivAt.comp q
          (hgI_smooth.differentiable (by simp) q).hasFDerivAt
      | inr s =>
        have hsub : HasFDerivAt (fun x : Fin k → ℝ => x - q) (ContinuousLinearMap.id ℝ (Fin k → ℝ)) q :=
          (hasFDerivAt_id (𝕜 := ℝ) q).sub_const q
        have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k - m) => ℝ) s).comp tailLin).hasFDerivAt.comp q hsub
        simpa only [𝕄                , ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.comp_id] using h1
    have hinj : 𝒿                  (fderiv ℝ Φ q) := by
      intro v₁ v₂ hv
      let v := v₁ - v₂
      have hv0 : fderiv ℝ Φ q v = 0 := by rw [map_sub, hv, sub_self]
      rw [hΦ_fd.fderiv] at hv0
      have hLv : L v = 0 := by
        ext r
        have hj := congr_fun hv0 (e_mk (Sum.inl r))
        change (fderiv ℝ gI q) v r = 0
        simpa using hj
      have hv_ker : v ∈ LinearMap.ker L := hLv
      have htail0 : tailLin v = 0 := by
        ext s
        have hj := congr_fun hv0 (e_mk (Sum.inr s))
        simpa using hj
      have hπv : πK v = ⟨v, hv_ker⟩ := Submodule.projectionOnto_apply_left hcompl ⟨v, hv_ker⟩
      have heK0 : eK (πK v) = 0 := htail0
      have hπ0 : πK v = 0 := eK.injective (by simpa using heK0)
      rw [hπv] at hπ0
      have hv_eq0 : v = 0 := congrArg Subtype.val hπ0
      exact sub_eq_zero.mp hv_eq0
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ Φ q).toLinearMap) hinj⟩
  -- Apply `local_diffeo_of_bijective` to `Φ` at `q`.
  obtain ⟨V, W, ψ, hVopen, hqV, _, hWopen, hΦqW, hψ_smooth, hfg, hgf⟩ :=
    local_diffeo_of_bijective isOpen_univ hΦ_smooth.contDiffOn (𝒵            q) hΦ_bij
  rw [hΦ_q] at hΦqW
  -- Shrink `V` so that on `V₁`:
  -- (a) `|f_i(x)| > ε_i` for all `i ∉ I`, and
  -- (b) `(if σ i then 1 else -1) * f_i(x) > 0` for all `i ∈ I`.
  let V₁ : Set (Fin k → ℝ) :=
    V ∩ (⋂ i ∈ (𝒞.filter           (· ∉ I)), {x | ε i < |𝒜                 x (f i)|}) ∩
      (⋂ i ∈ I, {x | 0 < (if σ i then (1 : ℝ) else -1) * 𝒜                 x (f i)})
  have hV₁_open : IsOpen V₁ := by
    have h1 : IsOpen (⋂ i ∈ 𝒞.filter           (· ∉ I), {x : Fin k → ℝ | ε i < |𝒜                 x (f i)|}) :=
      isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (contDiff_mvPolynomial_eval (f i)).continuous.abs
    have h2 : IsOpen (⋂ i ∈ I, {x : Fin k → ℝ | 0 < (if σ i then (1 : ℝ) else -1) * 𝒜                 x (f i)}) :=
      isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_const.mul (contDiff_mvPolynomial_eval (f i)).continuous)
    exact (hVopen.inter h1).inter h2
  have hqV₁ : q ∈ V₁ := by
    refine ⟨⟨hqV, ?_⟩, ?_⟩
    · simp only [𝓏             , 𝒴                , 𝒰              , true_and]
      intro i hi; exact hinact i hi
    · simp only [𝓏             ]
      intro i hi
      change 0 < (if σ i then (1 : ℝ) else -1) * 𝒜                 q (f i)
      rw [hact i hi]
      by_cases hσ : σ i <;> simp [hσ, hε i]
  let W₁ : Set (Fin k → ℝ) := W ∩ ψ ⁻¹' V₁
  have hW₁_open : IsOpen W₁ := hψ_smooth.continuousOn.isOpen_inter_preimage hWopen hV₁_open
  have h0W₁ : (0 : Fin k → ℝ) ∈ W₁ := by
    refine ⟨hΦqW, ?_⟩
    have hψ0 : ψ 0 = q := by simpa [hΦ_q] using (hfg q hqV).2
    simpa [hψ0] using hqV₁
  obtain ⟨δ, hδ, hball_W₁⟩ := Metric.isOpen_iff.mp hW₁_open 0 h0W₁
  let Cube : Set (Fin k → ℝ) := 𝒬.pi        (fun _ => Set.Ioo (-δ) δ)
  have hCube_open : IsOpen Cube := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hCube_sub_W₁ : Cube ⊆ W₁ := fun y hy => by
    apply hball_W₁
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
    intro j
    have hyj := hy j (𝒵            j); dsimp only at hyj
    rwa [𝒯               , abs_lt]
  let B : Set (Fin k → ℝ) := V₁ ∩ Φ ⁻¹' Cube
  have hB_open : IsOpen B := hV₁_open.inter (hCube_open.preimage hΦ_smooth.continuous)
  have hqB : q ∈ B := ⟨hqV₁, fun j _ => by simp [hΦ_q, hδ]⟩
  have hB_eq_img : B = ψ '' Cube := by
    ext x
    constructor
    · rintro ⟨hxV₁, hxC⟩
      exact ⟨Φ x, hxC, (hfg x hxV₁.1.1).2⟩
    · rintro ⟨y, hyC, rfl⟩
      have hyW₁ := hCube_sub_W₁ hyC
      exact ⟨hyW₁.2, by simpa [(hgf y hyW₁.1).2] using hyC⟩
  -- Define the single open orthant inside `Cube`.
  let Orth : Set (Fin k → ℝ) :=
    𝒬.pi        fun j =>
      match e_mk.symm j with
      | Sum.inl _ => Set.Ioo (0 : ℝ) δ
      | Sum.inr _ => Set.Ioo (-δ) δ
  have hOrth_sub_Cube : Orth ⊆ Cube := by
    intro y hy j _
    have hyj := hy j (𝒵            j); dsimp only at hyj
    cases he : e_mk.symm j with
    | inl r =>
      rw [he] at hyj
      exact ⟨by linarith [hyj.1, hδ], hyj.2⟩
    | inr s =>
      rw [he] at hyj
      exact hyj
  have hOrth_ne : Orth.Nonempty := by
    refine ⟨fun j => match e_mk.symm j with | Sum.inl _ => δ / 2 | Sum.inr _ => 0, fun j _ => ?_⟩
    dsimp only
    cases he : e_mk.symm j with
    | inl r => exact ⟨by positivity, half_lt_self hδ⟩
    | inr s => exact ⟨by linarith, hδ⟩
  have hOrth_preconn : IsPreconnected Orth := by
    have hconv : Convex ℝ Orth := convex_pi fun j _ => by
      cases e_mk.symm j <;> exact convex_Ioo _ _
    exact hconv.isPreconnected
  -- Characterize `B ∩ W_ε = ψ '' Orth`!
  let W_eps : Set (Fin k → ℝ) := {x | ∀ i, ε i < |𝒜                 x (f i)|}
  have hBW_eq : B ∩ W_eps = ψ '' Orth := by
    ext x
    constructor
    · rintro ⟨hxB, hxW⟩
      refine ⟨Φ x, fun j _ => ?_, (hfg x hxB.1.1.1).2⟩
      have hxC := hxB.2 j (𝒵            j); dsimp only at hxC
      cases he : e_mk.symm j with
      | inl r =>
        dsimp only; rw [he]
        have hiI : (eI.symm r).1 ∈ I := (eI.symm r).2
        have hpos_i : 0 < (if σ (eI.symm r).1 then (1 : ℝ) else -1) * 𝒜                 x (f (eI.symm r).1) := by
          have := hxB.1.2
          simp only [𝓏             ] at this
          exact this (eI.symm r).1 hiI
        have habs_eq : |𝒜                 x (f (eI.symm r).1)| =
            (if σ (eI.symm r).1 then (1 : ℝ) else -1) * 𝒜                 x (f (eI.symm r).1) := by
          by_cases hσ : σ (eI.symm r).1
          · simp only [hσ, ↓reduceIte, one_mul] at hpos_i ⊢
            exact abs_of_pos hpos_i
          · simp only [hσ, 𝕣                 , ↓reduceIte, neg_mul, one_mul] at hpos_i ⊢
            exact abs_of_neg (by linarith)
        have hgt : 0 < gI x r := by
          dsimp only [gI]; rw [← habs_eq]; linarith [hxW (eI.symm r).1]
        have hΦj : Φ x j = gI x r := by dsimp only [Φ]; rw [he]
        rw [hΦj] at hxC ⊢
        exact ⟨hgt, hxC.2⟩
      | inr s =>
        dsimp only; rw [he]
        exact hxC
    · rintro ⟨y, hyO, rfl⟩
      have hyC := hOrth_sub_Cube hyO
      have hyW₁ := hCube_sub_W₁ hyC
      have hψyB : ψ y ∈ B := by rw [hB_eq_img]; exact ⟨y, hyC, rfl⟩
      refine ⟨hψyB, fun i => ?_⟩
      by_cases hiI : i ∈ I
      · let r : Fin m := eI ⟨i, hiI⟩
        have hy_r := hyO (e_mk (Sum.inl r)) (𝒵            _)
        dsimp only at hy_r
        rw [Equiv.symm_apply_apply] at hy_r
        have hΦr : Φ (ψ y) (e_mk (Sum.inl r)) = gI (ψ y) r := by
          dsimp only [Φ]; rw [Equiv.symm_apply_apply]
        have hΦψ : Φ (ψ y) = y := (hgf y hyW₁.1).2
        have hgI_pos : 0 < gI (ψ y) r := by rw [← hΦr, hΦψ]; exact hy_r.1
        have heI_eq : (eI.symm r).1 = i := by simp [r]
        have hgt : ε i < (if σ i then (1 : ℝ) else -1) * 𝒜                 (ψ y) (f i) := by
          dsimp only [gI] at hgI_pos
          rw [heI_eq] at hgI_pos
          linarith
        have habs_ge : (if σ i then (1 : ℝ) else -1) * 𝒜                 (ψ y) (f i) ≤
            |𝒜                 (ψ y) (f i)| := by
          by_cases hσ : σ i
          · simp only [hσ, ↓reduceIte, one_mul]; exact le_abs_self _
          · simp only [hσ, 𝕣                 , ↓reduceIte, neg_mul, one_mul]; exact neg_le_abs _
        linarith
      · have := hψyB.1.1.2
        simp only [𝓏             , 𝒴                , 𝒰              , true_and] at this
        exact this i hiI
  refine ⟨B, hB_open, hqB, ?_, ?_, ?_, ?_⟩
  · intro x hxB i hiI
    have := hxB.1.1.2
    simp only [𝓏             , 𝒴                , 𝒰              , true_and] at this
    exact this i hiI
  · rw [hBW_eq]; exact hOrth_ne.image ψ
  · rw [hBW_eq]
    have hψ_cont : ContinuousOn ψ Orth :=
      hψ_smooth.continuousOn.mono (hOrth_sub_Cube.trans (hCube_sub_W₁.trans 𝕏                    ))
    exact hOrth_preconn.image ψ hψ_cont
  · intro q' hq'B hq'act
    rw [hBW_eq]
    let y' : Fin k → ℝ := Φ q'
    have hy'C : y' ∈ Cube := hq'B.2
    have hψy' : ψ y' = q' := (hfg q' hq'B.1.1.1).2
    have hy'_inl : ∀ r : Fin m, y' (e_mk (Sum.inl r)) = 0 := by
      intro r
      have h1 : y' (e_mk (Sum.inl r)) = gI q' r := by dsimp only [y', Φ]; rw [Equiv.symm_apply_apply]
      rw [h1]
      dsimp only [gI]
      rw [hq'act (eI.symm r).1 (eI.symm r).2]
      by_cases hσ : σ (eI.symm r).1 <;> simp [hσ]
    -- Approach `y'` from inside `Orth` along `t ↦ y_t` as `t → 0⁺`!
    let γ : ℝ → (Fin k → ℝ) := fun t j =>
      match e_mk.symm j with
      | Sum.inl _ => t
      | Sum.inr _ => y' j
    have hγ_mem : ∀ t : ℝ, 0 < t → t < δ → γ t ∈ Orth := by
      intro t ht0 htδ j _
      dsimp only [γ]
      cases e_mk.symm j with
      | inl r => exact ⟨ht0, htδ⟩
      | inr s =>
        have h := hy'C j (𝒵            j); dsimp only at h
        exact h
    have hγ_tendsto : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 y') := by
      rw [tendsto_pi_nhds]
      intro j
      dsimp only [γ]
      cases he : e_mk.symm j with
      | inl r =>
        have hj : j = e_mk (Sum.inl r) := by rw [← he, Equiv.apply_symm_apply]
        rw [hj, hy'_inl r]
        exact tendsto_id.mono_left nhdsWithin_le_nhds
      | inr s => exact tendsto_const_nhds
    have hψ_cont_y' : ContinuousAt ψ y' :=
      hψ_smooth.continuousOn.continuousAt (hWopen.mem_nhds (hCube_sub_W₁ hy'C).1)
    have hψγ_tendsto : Tendsto (fun t => ψ (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 q') := by
      rw [← hψy']
      exact hψ_cont_y'.tendsto.comp hγ_tendsto
    have hmem_cl : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ (γ t) ∈ ψ '' Orth := by
      have hIoo : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
      filter_upwards [hIoo] with t ht
      exact ⟨γ t, hγ_mem t ht.1 ht.2, rfl⟩
    exact mem_closure_of_tendsto hψγ_tendsto hmem_cl

/-! ### Part 3: Warren's theorem via maximal-active-set injection -/

theorem warren_theorem (k n d : ℕ) (f : Fin n → MvPolynomial (Fin k) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hd : 1 ≤ d) (hdeg : ∀ i, (f i).totalDegree ≤ d) :
    Finite (ConnectedComponents (OMA.S_mo_454133.Regions f)) ∧
      (𝔶        (ConnectedComponents (OMA.S_mo_454133.Regions f)) : ℝ) ≤
        (4 * 𝓦        1 * d * n / k) ^ k := by
  classical
  let N_bound : ℕ := ∑ m ∈ 𝓁            (k + 1), (n.choose m) * 2 ^ m * (2 * d) ^ k
  -- Prove that EVERY finite set `T` of connected components of `Regions f` has `T.card ≤ N_bound`.
  have hfinset_le : ∀ T : Finset (ConnectedComponents (OMA.S_mo_454133.Regions f)),
      T.card ≤ N_bound := by
    intro T
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp
    -- Step 1: Pick representatives `x c : Regions f` and a positive `δ < min |f_i(x c)|`.
    have hrep : ∀ c : ConnectedComponents (OMA.S_mo_454133.Regions f),
        ∃ p : OMA.S_mo_454133.Regions f, ConnectedComponents.mk p = c :=
      fun c => Quotient.exists_rep c
    choose x hx using hrep
    have hn_pos : 0 < n := lt_of_lt_of_le hk hkn
    have hne_pairs : (T ×ˢ (𝒞           : Finset (Fin n))).Nonempty :=
      hTne.product ⟨⟨0, hn_pos⟩, 𝒰               _⟩
    let valFn : ConnectedComponents (OMA.S_mo_454133.Regions f) × Fin n → ℝ :=
      fun p => |𝒜                 (x p.1).1 (f p.2)|
    let minVal : ℝ := (T ×ˢ (𝒞           : Finset (Fin n))).inf' hne_pairs valFn
    have hminVal_pos : 0 < minVal := by
      rw [𝓘                 ]
      intro p _
      exact abs_pos.mpr ((x p.1).2 p.2)
    let δ : ℝ := minVal / 2
    have hδ : 0 < δ := by positivity
    -- Step 2: Obtain simultaneous regular values `ε ∈ (0, δ)^n` via Sard's theorem!
    obtain ⟨ε, hε_bounds, hε_reg⟩ := exists_simultaneous_regular_eps f hδ
    have hε_pos : ∀ i, 0 < ε i := fun i => (hε_bounds i).1
    let W_eps : Set (Fin k → ℝ) := {z | ∀ i, ε i < |𝒜                 z (f i)|}
    have hx_in_W : ∀ c ∈ T, (x c).1 ∈ W_eps := by
      intro c hc i
      have h1 : minVal ≤ valFn (c, i) :=
        𝓢              valFn (𝓌.mpr                  ⟨hc, 𝒰               i⟩)
      have h2 := (hε_bounds i).2
      dsimp only [δ, valFn] at h1 h2
      linarith
    -- Define the connected component `U c := connectedComponentIn W_eps (x c).1` inside `W_eps`.
    let U : ConnectedComponents (OMA.S_mo_454133.Regions f) → Set (Fin k → ℝ) :=
      fun c => connectedComponentIn W_eps (x c).1
    have hU_sub_W : ∀ c, U c ⊆ W_eps := fun c => connectedComponentIn_subset W_eps (x c).1
    have hU_disj : ∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → Disjoint (U c₁) (U c₂) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [𝒽                ]
      intro z hz₁ hz₂
      -- `U c₁ ∪ U c₂` is a connected subset of `W_eps ⊆ Regions f` containing `x c₁` and `x c₂`!
      have hconn₁ : IsPreconnected (U c₁) := isPreconnected_connectedComponentIn
      have hconn₂ : IsPreconnected (U c₂) := isPreconnected_connectedComponentIn
      have hU_conn : IsPreconnected (U c₁ ∪ U c₂) := hconn₁.union' ⟨z, hz₁, hz₂⟩ hconn₂
      have hsub_reg : U c₁ ∪ U c₂ ⊆ {y : Fin k → ℝ | ∀ i, 𝒜                 y (f i) ≠ 0} := by
        rintro y (hy | hy) i
        · have h1 := hU_sub_W c₁ hy i; exact abs_pos.mp (lt_trans (hε_pos i) h1)
        · have h1 := hU_sub_W c₂ hy i; exact abs_pos.mp (lt_trans (hε_pos i) h1)
      let liftSet : Set (OMA.S_mo_454133.Regions f) := Subtype.val ⁻¹' (U c₁ ∪ U c₂)
      have hlift_conn : IsPreconnected liftSet := by
        have hval_img : (Subtype.val : OMA.S_mo_454133.Regions f → Fin k → ℝ) '' liftSet = U c₁ ∪ U c₂ := by
          ext y; constructor
          · rintro ⟨⟨y', _⟩, hy', rfl⟩; exact hy'
          · intro hy; exact ⟨⟨y, hsub_reg hy⟩, hy, rfl⟩
        have h_ind : Topology.IsInducing (Subtype.val : OMA.S_mo_454133.Regions f → Fin k → ℝ) :=
          Topology.IsInducing.subtypeVal
        exact (h_ind.isPreconnected_image (s := liftSet)).mp (hval_img.symm ▸ hU_conn)
      have hx₁_mem : x c₁ ∈ liftSet := Or.inl (mem_connectedComponentIn (hx_in_W c₁ hc₁))
      have hx₂_mem : x c₂ ∈ liftSet := Or.inr (mem_connectedComponentIn (hx_in_W c₂ hc₂))
      have hx₂_cc : x c₂ ∈ connectedComponent (x c₁) :=
        hlift_conn.subset_connectedComponent hx₁_mem hx₂_mem
      have heq : ConnectedComponents.mk (x c₁) = ConnectedComponents.mk (x c₂) :=
        Quotient.sound (connectedComponent_eq hx₂_cc)
      rw [hx c₁, hx c₂] at heq
      exact hne heq
    -- Step 3: Define the sum-of-squares polynomial `P_Iσ I σ` and its zero set `V_Iσ I σ`.
    let P_Iσ : (I : Finset (Fin n)) → (I → Bool) → MvPolynomial (Fin k) ℝ := fun I σ =>
      ∑ i ∈ I.attach, (f i.1 - 𝓇              ((if σ i then (1 : ℝ) else -1) * ε i.1)) ^ 2
    have hP_nn : ∀ I σ z, 0 ≤ 𝒜                 z (P_Iσ I σ) := by
      intro I σ z
      simp only [P_Iσ, map_sum, map_pow]
      exact 𝓹                 fun i _ => sq_nonneg _
    have hP_zero_iff : ∀ I σ z, 𝒜                 z (P_Iσ I σ) = 0 ↔
        ∀ (i : Fin n) (hi : i ∈ I), 𝒜                 z (f i) = (if σ ⟨i, hi⟩ then (1 : ℝ) else -1) * ε i := by
      intro I σ z
      simp only [P_Iσ, map_sum, map_pow, map_sub, 𝓈                  ]
      rw [𝓰                                (fun i _ => sq_nonneg _)]
      constructor
      · intro h i hi
        have h1 := h ⟨i, hi⟩ (𝓮                 I ⟨i, hi⟩)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
      · intro h i _
        rw [h i.1 i.2, sub_self, zero_pow (by norm_num)]
    have hP_deg : ∀ I σ, (P_Iσ I σ).totalDegree ≤ 2 * d := by
      intro I σ
      refine (𝖈                                  _ _).trans ?_
      rw [𝔚                ]
      intro i _
      have hsub_deg : (f i.1 - 𝓇              ((if σ i then (1 : ℝ) else -1) * ε i.1)).totalDegree ≤ d :=
        (𝔘                            _ _).trans (max_le (hdeg i.1) (by rw [𝓲                         ]; omega))
      calc ((f i.1 - 𝓇              ((if σ i then (1 : ℝ) else -1) * ε i.1)) ^ 2).totalDegree
          ≤ 2 * (f i.1 - 𝓇              ((if σ i then (1 : ℝ) else -1) * ε i.1)).totalDegree :=
            𝖆                            _ 2
        _ ≤ 2 * d := Nat.mul_le_mul_left 2 hsub_deg
    -- Define the finite target label type `Label`!
    let V_Iσ : (I : Finset (Fin n)) → (I → Bool) → Type := fun I σ =>
      {z : Fin k → ℝ // 𝒜                 z (P_Iσ I σ) = 0}
    let Label := Σ (I : {I : Finset (Fin n) // I.card ≤ k}), Σ (σ : I.1 → Bool), ConnectedComponents (V_Iσ I.1 σ)
    have hfin_comp : ∀ (I : Finset (Fin n)) (σ : I → Bool),
        Finite (ConnectedComponents (V_Iσ I σ)) ∧ 𝔶        (ConnectedComponents (V_Iσ I σ)) ≤ (2 * d) ^ k :=
      fun I σ => connectedComponents_zeroSet_card_le hd (P_Iσ I σ) (hP_deg I σ) (hP_nn I σ)
    let _ : ∀ (I : Finset (Fin n)) (σ : I → Bool), Fintype (ConnectedComponents (V_Iσ I σ)) :=
      fun I σ => @𝔞                _ (hfin_comp I σ).1
    let _ : Fintype Label := inferInstance
    -- Bound `Fintype.card Label ≤ N_bound`!
    have hLabel_card : 𝒷            Label ≤ N_bound := by
      have hcard1 : 𝒷            Label =
          ∑ I : {I : Finset (Fin n) // I.card ≤ k},
            ∑ σ : I.1 → Bool, 𝒷            (ConnectedComponents (V_Iσ I.1 σ)) := by
        simp [Label, 𝖔                 ]
      have hle1 : 𝒷            Label ≤
          ∑ I : {I : Finset (Fin n) // I.card ≤ k}, 2 ^ I.1.card * (2 * d) ^ k := by
        rw [hcard1]
        refine 𝓛                 fun I _ => ?_
        calc ∑ σ : I.1 → Bool, 𝒷            (ConnectedComponents (V_Iσ I.1 σ))
            ≤ ∑ _σ : I.1 → Bool, (2 * d) ^ k := 𝓛                 fun σ _ => by
                rw [← 𝓾                       ]; exact (hfin_comp I.1 σ).2
          _ = 2 ^ I.1.card * (2 * d) ^ k := by
                simp only [𝓻               , 𝓖               , 𝕖               , 𝖖                ,
                  𝓺               , smul_eq_mul]
      -- Group `{I : Finset (Fin n) // I.card ≤ k}` by `m = I.card ∈ range (k + 1)`!
      let S_sub : Finset (Finset (Fin n)) := 𝒞.filter           (fun I => I.card ≤ k)
      have hsum_sub : (∑ I : {I : Finset (Fin n) // I.card ≤ k}, 2 ^ I.1.card * (2 * d) ^ k) =
          ∑ I ∈ S_sub, 2 ^ I.card * (2 * d) ^ k := by
        rw [← Ģ                   S_sub]
        refine 𝕒                 (Equiv.subtypeEquivRight fun I => by simp [S_sub]) _ _ fun I => rfl
      have hfiber : ∑ I ∈ S_sub, 2 ^ I.card * (2 * d) ^ k = N_bound := by
        have hpart : S_sub = (𝓁            (k + 1)).biUnion (fun m => 𝕆                   m (𝒞           : Finset (Fin n))) := by
          ext I
          simp only [S_sub, 𝒴                , 𝒰              , true_and, Į                 ,
            𝔡               , 𝓭                      , Ĥ                 , 𝔍              ]
          exact ⟨fun h => ⟨I.card, h, rfl⟩, fun ⟨m, hm, hcard⟩ => hcard ▸ hm⟩
        rw [hpart, ģ                 ]
        · refine 𝒢                rfl fun m _ => ?_
          have hconst : ∀ I ∈ 𝕆                   m (𝒞           : Finset (Fin n)),
              2 ^ I.card * (2 * d) ^ k = 2 ^ m * (2 * d) ^ k := fun I hI => by
            rw [(𝓭.mp                       hI).2]
          rw [𝒢                rfl hconst, 𝓻               , ĳ                       ,
              𝓖               , 𝓓               , smul_eq_mul, mul_assoc]
        · intro m₁ _ m₂ _ hne
          dsimp only [𝖒             ]
          rw [İ                   ]
          intro I h1 h2
          exact hne ((𝓭.mp                       h1).2.symm.trans (𝓭.mp                       h2).2)
      omega
    -- Step 4: For each `c ∈ T`, pick a maximal active pair `(I_c, σ_c)` touching `closure (U c)`.
    let AllPairs : Finset (Σ I : Finset (Fin n), I → Bool) := 𝒞          
    let Act : ConnectedComponents (OMA.S_mo_454133.Regions f) →
        Finset (Σ I : Finset (Fin n), I → Bool) := fun c =>
      AllPairs.filter fun p => (closure (U c) ∩ {z | 𝒜                 z (P_Iσ p.1 p.2) = 0}).Nonempty
    have hAct_ne : ∀ c ∈ T, (Act c).Nonempty := by
      intro c hc
      refine ⟨⟨∅, fun i => False.elim (𝓴                   i.1 i.2)⟩, ?_⟩
      simp only [Act, AllPairs, 𝒴                , 𝒰              , true_and]
      refine ⟨(x c).1, subset_closure (mem_connectedComponentIn (hx_in_W c hc)), ?_⟩
      change 𝒜                 (x c).1 (P_Iσ ∅ _) = 0
      rw [hP_zero_iff]
      intro i hi; exact (𝓴                   i hi).elim
    have hchoose_max : ∀ c ∈ T,
        ∃ (I : Finset (Fin n)) (hIk : I.card ≤ k) (σ : I → Bool) (p : V_Iσ I σ),
          p.1 ∈ closure (U c) ∧
          (∀ (I' : Finset (Fin n)) (σ' : I' → Bool),
            (closure (U c) ∩ {z | 𝒜                 z (P_Iσ I' σ') = 0}).Nonempty → I'.card ≤ I.card) := by
      intro c hc
      obtain ⟨pair, hpair_mem, hpair_max⟩ := (Act c).exists_max_image (fun p => p.1.card) (hAct_ne c hc)
      have hne_inter : (closure (U c) ∩ {z | 𝒜                 z (P_Iσ pair.1 pair.2) = 0}).Nonempty :=
        (𝒴.mp                 hpair_mem).2
      obtain ⟨z, hz_cl, hz_V⟩ := hne_inter
      -- Deduce `pair.1.card ≤ k` from regularity of `ε` at `z`!
      let σext : Fin n → Bool := fun i => if h : i ∈ pair.1 then pair.2 ⟨i, h⟩ else false
      have hact_z : ∀ i ∈ pair.1, 𝒜                 z (f i) = (if σext i then (1 : ℝ) else -1) * ε i := by
        intro i hi
        have h1 := (hP_zero_iff pair.1 pair.2 z).mp hz_V i hi
        simpa [σext, hi] using h1
      have hsurj_z := hε_reg pair.1 σext z hact_z
      have hrange_z : LinearMap.range
          (fderiv ℝ (fun w (i : {j : Fin n // j ∈ pair.1}) => 𝒜                 w (f i.1)) z).toLinearMap = ⊤ :=
        LinearMap.range_eq_top.mpr hsurj_z
      have hrn := LinearMap.finrank_range_add_finrank_ker
        (fderiv ℝ (fun w (i : {j : Fin n // j ∈ pair.1}) => 𝒜                 w (f i.1)) z).toLinearMap
      rw [hrange_z, finrank_top, Module.finrank_fin_fun] at hrn
      have hdim_sub : Module.finrank ℝ ({j : Fin n // j ∈ pair.1} → ℝ) = pair.1.card := by
        rw [Module.finrank_fintype_fun_eq_card, 𝓺               ]
      rw [hdim_sub] at hrn
      have hIk : pair.1.card ≤ k := by omega
      refine ⟨pair.1, hIk, pair.2, ⟨z, hz_V⟩, hz_cl, fun I' σ' hne' => ?_⟩
      exact hpair_max ⟨I', σ'⟩ (𝒴.mpr                 ⟨𝒰               _, hne'⟩)
    choose Ic hIc_le σc pc hpc_cl hpc_max using hchoose_max
    -- Define the map `φ : {c // c ∈ T} → Label`!
    let φ : {c // c ∈ T} → Label := fun c =>
      ⟨⟨Ic c.1 c.2, hIc_le c.1 c.2⟩, σc c.1 c.2, ConnectedComponents.mk (pc c.1 c.2)⟩
    -- Prove `φ` is INJECTIVE!
    have hφ_inj : 𝒿                  φ := by
      have hunpack : ∀ (I₁ I₂ : {I : Finset (Fin n) // I.card ≤ k})
          (σ₁ : I₁.1 → Bool) (σ₂ : I₂.1 → Bool)
          (p₁ : V_Iσ I₁.1 σ₁) (p₂ : V_Iσ I₂.1 σ₂),
          (⟨I₁, σ₁, ConnectedComponents.mk p₁⟩ : Label) = ⟨I₂, σ₂, ConnectedComponents.mk p₂⟩ →
          I₁.1 = I₂.1 ∧ ∃ p₂' : V_Iσ I₁.1 σ₁, p₂'.1 = p₂.1 ∧ ConnectedComponents.mk p₁ = ConnectedComponents.mk p₂' := by
        rintro ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ σ₁ σ₂ p₁ p₂ h
        have h1 : I₁ = I₂ := congrArg (fun l : Label => l.1.1) h
        subst h1
        have h2 : (⟨σ₁, ConnectedComponents.mk p₁⟩ : Σ (σ : I₁ → Bool), ConnectedComponents (V_Iσ I₁ σ)) =
            ⟨σ₂, ConnectedComponents.mk p₂⟩ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        have h3 : σ₁ = σ₂ := congrArg Sigma.fst h2
        subst h3
        have h4 : ConnectedComponents.mk p₁ = ConnectedComponents.mk p₂ := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
        exact ⟨rfl, p₂, rfl, h4⟩
      intro c₁ c₂ heq
      -- Unpack equality of sigma tuples: `I`, `σ`, and `ConnectedComponents.mk` all agree!
      let I : Finset (Fin n) := Ic c₁.1 c₁.2
      let σ : I → Bool := σc c₁.1 c₁.2
      let σext : Fin n → Bool := fun i => if h : i ∈ I then σ ⟨i, h⟩ else false
      obtain ⟨hI_eq, p₂', hp₂'_val, hcc_eq⟩ :=
        hunpack ⟨Ic c₁.1 c₁.2, hIc_le c₁.1 c₁.2⟩ ⟨Ic c₂.1 c₂.2, hIc_le c₂.1 c₂.2⟩
          (σc c₁.1 c₁.2) (σc c₂.1 c₂.2) (pc c₁.1 c₁.2) (pc c₂.1 c₂.2) heq
      have hmax_both : ∀ (c : {c // c ∈ T}), Ic c.1 c.2 = I →
          ∀ q : V_Iσ I σ, q.1 ∈ closure (U c.1) →
            ∀ i, i ∉ I → ε i < |𝒜                 q.1 (f i)| := by
        intro c hIc q hq_cl i hiI
        have hge : ε i ≤ |𝒜                 q.1 (f i)| := by
          have hcont : Continuous (fun z : Fin k → ℝ => |𝒜                 z (f i)|) :=
            (contDiff_mvPolynomial_eval (f i)).continuous.abs
          have hclosed : IsClosed {z : Fin k → ℝ | ε i ≤ |𝒜                 z (f i)|} :=
            isClosed_le continuous_const hcont
          have hsub : U c.1 ⊆ {z : Fin k → ℝ | ε i ≤ |𝒜                 z (f i)|} :=
            fun z hz => (hU_sub_W c.1 hz i).le
          exact closure_minimal hsub hclosed hq_cl
        by_contra hle; push Not at hle
        have heq_abs : |𝒜                 q.1 (f i)| = ε i := le_antisymm hle hge
        let b_i : Bool := decide (0 ≤ 𝒜                 q.1 (f i))
        have hval_i : 𝒜                 q.1 (f i) = (if b_i then (1 : ℝ) else -1) * ε i := by
          by_cases h0 : 0 ≤ 𝒜                 q.1 (f i)
          · simp only [b_i, decide_eq_true_eq, h0, ↓reduceIte, one_mul]
            rw [← abs_of_nonneg h0, heq_abs]
          · simp only [b_i, decide_eq_true_eq, h0, ↓reduceIte, neg_mul, one_mul]
            have hneg : 𝒜                 q.1 (f i) < 0 := not_le.mp h0
            rw [abs_of_neg hneg] at heq_abs
            linarith
        let I' : Finset (Fin n) := insert i I
        let σ' : I' → Bool := fun j => if hj : j.1 ∈ I then σ ⟨j.1, hj⟩ else b_i
        have hq_V' : 𝒜                 q.1 (P_Iσ I' σ') = 0 := by
          rw [hP_zero_iff]
          intro j hj
          rcases ĭ.mp                 hj with rfl | hjI
          · simp only [σ', dif_neg hiI]; exact hval_i
          · simp only [σ', dif_pos hjI]; exact (hP_zero_iff I σ q.1).mp q.2 j hjI
        have hcard_le := hpc_max c.1 c.2 I' σ' ⟨q.1, hq_cl, hq_V'⟩
        rw [hIc] at hcard_le
        have hcard_gt : I'.card = I.card + 1 := Ķ                            hiI
        omega
      -- For `c ∈ {c₁, c₂}`, `S c := {q : V_Iσ I σ | q.1 ∈ closure (U c.1) ∧ ∀ i ∉ I, ε i < |f_i(q)|}` is CLOPEN!
      have hclopen_S : ∀ (c : {c // c ∈ T}), Ic c.1 c.2 = I →
          IsClopen {q : V_Iσ I σ | q.1 ∈ closure (U c.1) ∧ ∀ i, i ∉ I → ε i < |𝒜                 q.1 (f i)|} := by
        intro c hIc
        let Sc : Set (V_Iσ I σ) :=
          {q | q.1 ∈ closure (U c.1) ∧ ∀ i, i ∉ I → ε i < |𝒜                 q.1 (f i)|}
        refine ⟨?_, ?_⟩
        · -- Closed in `V_Iσ I σ`: equals `{q | q.1 ∈ closure (U c.1)}` by maximality!
          have heq_cl : Sc = Subtype.val ⁻¹' closure (U c.1) := by
            ext q
            exact ⟨fun h => h.1, fun h => ⟨h, hmax_both c hIc q h⟩⟩
          change IsClosed Sc
          rw [heq_cl]
          exact isClosed_closure.preimage continuous_subtype_val
        · -- Open in `V_Iσ I σ` by `local_single_orthant`!
          rw [isOpen_iff_forall_mem_open]
          intro q ⟨hq_cl, hq_inact⟩
          have hq_act : ∀ i ∈ I, 𝒜                 q.1 (f i) = (if σext i then (1 : ℝ) else -1) * ε i := by
            intro i hi
            simpa [σext, hi] using (hP_zero_iff I σ q.1).mp q.2 i hi
          obtain ⟨_, B, hBopen, hqB, hB_inact, hBW_ne, hBW_preconn, hB_cl⟩ :=
            local_single_orthant f ε hε_pos I σext q.1 hq_act hq_inact (hε_reg I σext q.1 hq_act)
          -- Since `q.1 ∈ closure (U c.1)` and `B` is open around `q.1`, `B ∩ U c.1` is nonempty!
          have hBU_ne : (B ∩ U c.1).Nonempty := by
            have := mem_closure_iff.mp hq_cl B hBopen hqB
            exact this
          obtain ⟨z, hzB, hzU⟩ := hBU_ne
          have hBW_sub_U : B ∩ W_eps ⊆ U c.1 := by
            have hzBW : z ∈ B ∩ W_eps := ⟨hzB, hU_sub_W c.1 hzU⟩
            have hcc_eq_z : U c.1 = connectedComponentIn W_eps z :=
              connectedComponentIn_eq hzU
            rw [hcc_eq_z]
            exact hBW_preconn.subset_connectedComponentIn hzBW 𝓋                     
          refine ⟨Subtype.val ⁻¹' B, ?_, hBopen.preimage continuous_subtype_val, hqB⟩
          intro q' hq'B
          have hq'_act : ∀ i ∈ I, 𝒜                 q'.1 (f i) = (if σext i then (1 : ℝ) else -1) * ε i := by
            intro i hi
            simpa [σext, hi] using (hP_zero_iff I σ q'.1).mp q'.2 i hi
          have hq'_cl : q'.1 ∈ closure (U c.1) :=
            closure_mono hBW_sub_U (hB_cl q'.1 hq'B hq'_act)
          exact ⟨hq'_cl, hB_inact q'.1 hq'B⟩
      -- Both `S c₁` and `S c₂` are clopen and meet the connected set `connectedComponent (pc c₁.1 c₁.2)`!
      let S₁ : Set (V_Iσ I σ) :=
        {q | q.1 ∈ closure (U c₁.1) ∧ ∀ i, i ∉ I → ε i < |𝒜                 q.1 (f i)|}
      let S₂ : Set (V_Iσ I σ) :=
        {q | q.1 ∈ closure (U c₂.1) ∧ ∀ i, i ∉ I → ε i < |𝒜                 q.1 (f i)|}
      have hS₂_clopen : IsClopen S₂ := hclopen_S c₂ hI_eq.symm
      have hp₂_in_S₂ : p₂' ∈ S₂ := by
        have hcl : p₂'.1 ∈ closure (U c₂.1) := by rw [hp₂'_val]; exact hpc_cl c₂.1 c₂.2
        exact ⟨hcl, hmax_both c₂ hI_eq.symm p₂' hcl⟩
      have hp₂_in_cc : p₂' ∈ connectedComponent (pc c₁.1 c₁.2) := by
        have hsetoid : connectedComponent (pc c₁.1 c₁.2) = connectedComponent p₂' :=
          Quotient.exact hcc_eq
        rw [hsetoid]
        exact mem_connectedComponent
      -- Since `S₂` is clopen and intersects `connectedComponent (pc c₁.1 c₁.2)` at `p₂'`, `pc c₁.1 c₁.2 ∈ S₂`!
      have hp₁_in_S₂ : pc c₁.1 c₁.2 ∈ S₂ := by
        have hsub : connectedComponent (pc c₁.1 c₁.2) ⊆ S₂ :=
          isPreconnected_connectedComponent.subset_left_of_subset_union hS₂_clopen.isOpen
            hS₂_clopen.isClosed.isOpen_compl disjoint_compl_right
            (by intro y _; exact em (y ∈ S₂)) ⟨p₂', hp₂_in_cc, hp₂_in_S₂⟩
        exact hsub mem_connectedComponent
      -- Now `q := pc c₁.1 c₁.2` lies in BOTH `S₁` and `S₂`!
      let q := pc c₁.1 c₁.2
      have hq_cl₁ : q.1 ∈ closure (U c₁.1) := hpc_cl c₁.1 c₁.2
      have hq_cl₂ : q.1 ∈ closure (U c₂.1) := hp₁_in_S₂.1
      have hq_inact : ∀ i, i ∉ I → ε i < |𝒜                 q.1 (f i)| := hp₁_in_S₂.2
      have hq_act : ∀ i ∈ I, 𝒜                 q.1 (f i) = (if σext i then (1 : ℝ) else -1) * ε i := by
        intro i hi
        simpa [σext, hi] using (hP_zero_iff I σ q.1).mp q.2 i hi
      obtain ⟨_, B, hBopen, hqB, _, hBW_ne, hBW_preconn, _⟩ :=
        local_single_orthant f ε hε_pos I σext q.1 hq_act hq_inact (hε_reg I σext q.1 hq_act)
      obtain ⟨z₁, hz₁B, hz₁U⟩ := mem_closure_iff.mp hq_cl₁ B hBopen hqB
      obtain ⟨z₂, hz₂B, hz₂U⟩ := mem_closure_iff.mp hq_cl₂ B hBopen hqB
      have hsub₁ : B ∩ W_eps ⊆ U c₁.1 := by
        dsimp only [U]
        rw [connectedComponentIn_eq hz₁U]
        exact hBW_preconn.subset_connectedComponentIn ⟨hz₁B, hU_sub_W c₁.1 hz₁U⟩ 𝓋                     
      have hsub₂ : B ∩ W_eps ⊆ U c₂.1 := by
        dsimp only [U]
        rw [connectedComponentIn_eq hz₂U]
        exact hBW_preconn.subset_connectedComponentIn ⟨hz₂B, hU_sub_W c₂.1 hz₂U⟩ 𝓋                     
      obtain ⟨w, hw⟩ := hBW_ne
      by_contra hne_sub
      have hne : c₁.1 ≠ c₂.1 := fun h => hne_sub (Subtype.ext h)
      exact 𝒽.mp                 (hU_disj c₁.1 c₁.2 c₂.1 c₂.2 hne) (hsub₁ hw) (hsub₂ hw)
    -- Step 5: Conclude `T.card ≤ Fintype.card Label ≤ N_bound`!
    calc T.card = 𝒷            {c // c ∈ T} := (𝓺                T).symm
      _ ≤ 𝒷            Label := 𝖕                            φ hφ_inj
      _ ≤ N_bound := hLabel_card
  -- Deduce `Finite` and the real upper bound from `hfinset_le` + `warren_comb_bound`!
  have hfin : Finite (ConnectedComponents (OMA.S_mo_454133.Regions f)) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    have : Infinite (ConnectedComponents (OMA.S_mo_454133.Regions f)) := hinf
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq (ConnectedComponents (OMA.S_mo_454133.Regions f)) (N_bound + 1)
    have := hfinset_le T
    omega
  refine ⟨hfin, ?_⟩
  let _ : Fintype (ConnectedComponents (OMA.S_mo_454133.Regions f)) := 𝔞                _
  have hnat : 𝔶        (ConnectedComponents (OMA.S_mo_454133.Regions f)) ≤ N_bound := by
    rw [𝓾                       ]
    exact hfinset_le 𝒞          
  exact (Nat.cast_le.mpr hnat).trans (warren_comb_bound hk hkn hd)

end -- Main.lean

end MO454133

theorem OMA.solution : type_of% @OMA.S_mo_454133.main :=
  fun k n d f hk hkn hd hdeg => MO454133.warren_theorem k n d f hk hkn hd hdeg
