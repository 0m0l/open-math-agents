import OMAStatements.S_mo_464506
open Complex renaming polarCoord → 𝒢,ofRealCLM → 𝒥,normSq_apply → 𝒦,conjCLE → 𝒩,ext → 𝒪,sq_norm → 𝒯,polarCoord_symm_apply → 𝒰,I_re → 𝒱,I_im → 𝒲,ofReal_im → 𝒳,ofReal_re → 𝒷,mul_re → 𝒸,mul_im → 𝒹,ofRealCLM_apply → 𝒻,lintegral_comp_polarCoord_symm → 𝓃,star_def → 𝓅,reCLM → 𝓈,imCLM → 𝓉,norm_polarCoord_symm → 𝓍,norm_real → 𝓐,add_re → 𝓗,add_im → 𝓘,norm_mul_cos_add_sin_mul_I → 𝓛,real_smul → 𝓜,measurableEquivRealProd → 𝓠,one_re → 𝓦,one_im → 𝓧,normSq_eq_norm_sq → 𝓫,measurableEquivPi → 𝓬,abs_re_le_norm → 𝓯,abs_im_le_norm → 𝓰,neg_pi_lt_arg → 𝓱,re → 𝓵,im → 𝓶,arg_le_pi → 𝓷,mul_conj → 𝓻,conj_re → 𝓼,conj_im → 𝓽,conj_I → 𝓿,arg → 𝔂,zero_im → 𝔫,volume_preserving_equiv_real_prod → 𝔬,volume_preserving_equiv_pi → 𝔭,volume_ball → 𝔮,taylorSeries_eq_of_entire' → 𝔯,sub_re → 𝔰,sub_im → 𝔱,ofReal_zero → 𝔲,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le → 𝔳,norm_def → 𝔴,norm_I → 𝔵,exp_two_pi_mul_I → 𝔶,exp_mul_I → 𝔷,exp_add → 𝔸,coe_basisOneI_repr → 𝔹,coe_basisOneI → 𝔾,basisOneI → 𝕀
open ENNReal renaming ofReal → 𝒜,continuous_ofReal → 𝒬,ofReal_mul → 𝒴,ofReal_le_ofReal → 𝒾,ofReal_le_ofReal_iff → 𝓌,tsum_mul_right → 𝔥,toReal_nonneg → 𝔦,ofReal_toReal → 𝔧,ofReal_pow → 𝔨,ofReal_natCast → 𝔩,ofReal_eq_ofReal_iff → 𝔪
open Filter renaming inter_mem → 𝓀,eventually_of_mem → 𝓭,frequently_iff → 𝓲,image_mem_map → 𝓴,eventually_gt_atTop → 𝕓
open Finset renaming range → 𝓎,mem_range → 𝓢,sup_le → 𝕄,sum_nonneg → 𝕆,sum_mul → 𝕊,sum_le_sum → 𝕌,prod_ne_zero_iff → 𝕍,prod_eq_zero_iff → 𝕎,ne_of_mem_erase → 𝕏,mul_prod_erase → 𝕐,mem_coe → 𝕒
open Function renaming comp_apply → 𝓋,onFun → 𝔣,Periodic → 𝔤
open MeasureTheory renaming integral_Ioc_eq_integral_Ioo → 𝓏,ae_eq_set → 𝓣,measurable_image_of_fderivWithin → 𝔇,lintegral_image_eq_lintegral_abs_det_fderiv_mul → 𝔈
open Polynomial renaming derivative → 𝓊,coeff_eq_zero_of_natDegree_lt → 𝓑,mem_roots → 𝓓,eval_sub → 𝓔,eval_mul → 𝓖,C → 𝓙,eval_C → 𝓚,derivative_mul → 𝓥,X → 𝓨,coeff_C_mul → 𝓪,splits_iff_card_roots → 𝔉,natDegree_sum_le → 𝔊,natDegree_le_iff_coeff_eq_zero → 𝔍,natDegree_C_mul_X_pow_le → 𝔎,monic_prod_of_monic → 𝔏,monic_X_sub_C → 𝔐,le_rootMultiplicity_iff → 𝔑,le_natDegree_of_ne_zero → 𝔒,eval_prod → 𝔓,eval_finsetSum → 𝔔,eval_eq_sum_range → 𝔖,derivative_sub → 𝔗,derivative_pow → 𝔘,derivative_C → 𝔙,count_roots → 𝔚,coeff_zero → 𝔛,coeff_sub → 𝔜,IsRoot → 𝔞
open Real renaming sin → 𝒵,cos → 𝒶,norm_of_nonneg → 𝒽,exp → 𝓂,pi_pos → 𝓆,sqrt → 𝓒,sq_sqrt → 𝓳,continuous_sin → 𝓹,continuous_cos → 𝓺,sqrt_le_sqrt → 𝓾,volume_Ioo → 𝕕,sqrt_pos → 𝕖,sin_sq_add_cos_sq → 𝕗,pi_gt_three → 𝕘,norm_eq_abs → 𝕙,log_exp → 𝕚,le_sqrt_of_sq_le → 𝕛,hasDerivAt_sin → 𝕝,hasDerivAt_cos → 𝕞,enorm_eq_ofReal → 𝕟,dist_eq → 𝕠,circleAverage_def → 𝕡,circleAverage → 𝕢,add_one_lt_exp → 𝕣
open Set renaming disjoint_left → 𝒿,indicator_of_notMem → 𝓁,indicator_of_mem → 𝓇,not_nonempty_iff_eq_empty → 𝓩,image_comp → 𝓮,univ → 𝓸,not_subset → 𝔃,indicator → 𝔄


namespace OMA.P_mo_464506

open OMA.S_mo_464506 MeasureTheory Metric Set Filter
open scoped Topology RealInnerProductSpace ENNReal

/-! ### Section 1: Equivalence `ℂ ≃ₗᵢ[ℝ] R2` and partial derivatives -/

/-- Linear isometry equivalence between `ℂ` and `R2 = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def eC2 : ℂ ≃ₗᵢ[ℝ] R2 where
  toFun z := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]
  invFun x := ⟨x 0, x 1⟩
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  left_inv z := by apply 𝒪           <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, 𝔴               ]
    simp [Fin.sum_univ_two, 𝒦                   , sq]

lemma eC2_one : eC2 1 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [eC2]

lemma eC2_I : eC2 Complex.I = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [eC2]

lemma eC2_measurePreserving : MeasurePreserving eC2 volume volume := by
  have h1 : MeasurePreserving 𝓬                         volume volume :=
    𝔭                                 
  have h2 : MeasurePreserving (@WithLp.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have hcomp := h2.comp h1
  convert hcomp using 1
  funext z
  ext i; fin_cases i <;> simp [eC2, 𝓬                        ]

/-- Helper: Cauchy-Riemann condition implies complex differentiability at `z`. -/
lemma hasDerivAt_of_fderiv_I {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z)
    (hCR : fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1) :
    HasDerivAt f (fderiv ℝ f z 1) z := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have h1 := hf.hasFDerivAt
  let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.toSpanSingleton ℂ (fderiv ℝ f z 1)
  have heq : L.restrictScalars ℝ = fderiv ℝ f z := by
    ext h
    have hh : h = h.re • (1 : ℂ) + h.im • Complex.I := by
      apply 𝒪           <;> simp
    conv_rhs => rw [hh]
    rw [map_add, map_smul, map_smul, hCR]
    show h • fderiv ℝ f z 1 = h.re • fderiv ℝ f z 1 + h.im • (Complex.I * fderiv ℝ f z 1)
    simp only [smul_eq_mul, 𝓜                ]
    calc h * fderiv ℝ f z 1
        = (↑h.re + ↑h.im * Complex.I) * fderiv ℝ f z 1 := by
          congr 1; apply 𝒪           <;> simp
      _ = ↑h.re * fderiv ℝ f z 1 + ↑h.im * (Complex.I * fderiv ℝ f z 1) := by ring
  rw [hasFDerivAt_iff_isLittleO]
  have h2 := hasFDerivAt_iff_isLittleO.mp h1
  have h3 : ∀ x, L x = fderiv ℝ f z x := fun x => congrFun (congrArg DFunLike.coe heq) x
  have hL1 : L 1 = fderiv ℝ f z 1 := by simp [L]
  change (fun x' => f x' - f z - L (x' - z)) =o[𝓝 z] fun x' => x' - z
  simpa only [h3] using h2

/-- Partial derivatives for `V : ℂ → R3`. -/
noncomputable def Vx (V : ℂ → R3) (z : ℂ) : R3 := fderiv ℝ V z 1
noncomputable def Vy (V : ℂ → R3) (z : ℂ) : R3 := fderiv ℝ V z Complex.I
noncomputable def Vxx (V : ℂ → R3) (z : ℂ) : R3 := fderiv ℝ (Vx V) z 1
noncomputable def Vyy (V : ℂ → R3) (z : ℂ) : R3 := fderiv ℝ (Vy V) z Complex.I
noncomputable def Vxy (V : ℂ → R3) (z : ℂ) : R3 := fderiv ℝ (Vx V) z Complex.I
noncomputable def Vyx (V : ℂ → R3) (z : ℂ) : R3 := fderiv ℝ (Vy V) z 1

lemma Vx_eq_partialDeriv (U : R2 → R3) (hU : ContDiff ℝ (⊤ : ℕ∞) U) (z : ℂ) :
    Vx (U ∘ eC2) z = partialDeriv U 0 (eC2 z) := by
  unfold Vx partialDeriv
  have h1 : HasFDerivAt U (fderiv ℝ U (eC2 z)) (eC2 z) :=
    (hU.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => eC2 w) eC2.toContinuousLinearMap z :=
    eC2.toContinuousLinearMap.hasFDerivAt
  rw [(h1.comp z h2).fderiv]
  simp [eC2_one]

lemma Vy_eq_partialDeriv (U : R2 → R3) (hU : ContDiff ℝ (⊤ : ℕ∞) U) (z : ℂ) :
    Vy (U ∘ eC2) z = partialDeriv U 1 (eC2 z) := by
  unfold Vy partialDeriv
  have h1 : HasFDerivAt U (fderiv ℝ U (eC2 z)) (eC2 z) :=
    (hU.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => eC2 w) eC2.toContinuousLinearMap z :=
    eC2.toContinuousLinearMap.hasFDerivAt
  rw [(h1.comp z h2).fderiv]
  simp [eC2_I]

lemma Vxx_eq_partial (U : R2 → R3) (hU : ContDiff ℝ (⊤ : ℕ∞) U) (z : ℂ) :
    Vxx (U ∘ eC2) z = fderiv ℝ (partialDeriv U 0) (eC2 z) (EuclideanSpace.single 0 1) := by
  unfold Vxx
  have hfun : Vx (U ∘ eC2) = partialDeriv U 0 ∘ eC2 := funext (Vx_eq_partialDeriv U hU)
  rw [hfun]
  have hpd : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv U 0) :=
    (hU.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have h1 : HasFDerivAt (partialDeriv U 0) (fderiv ℝ (partialDeriv U 0) (eC2 z)) (eC2 z) :=
    (hpd.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => eC2 w) eC2.toContinuousLinearMap z :=
    eC2.toContinuousLinearMap.hasFDerivAt
  rw [(h1.comp z h2).fderiv]
  simp [eC2_one]

lemma Vyy_eq_partial (U : R2 → R3) (hU : ContDiff ℝ (⊤ : ℕ∞) U) (z : ℂ) :
    Vyy (U ∘ eC2) z = fderiv ℝ (partialDeriv U 1) (eC2 z) (EuclideanSpace.single 1 1) := by
  unfold Vyy
  have hfun : Vy (U ∘ eC2) = partialDeriv U 1 ∘ eC2 := funext (Vy_eq_partialDeriv U hU)
  rw [hfun]
  have hpd : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv U 1) :=
    (hU.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have h1 : HasFDerivAt (partialDeriv U 1) (fderiv ℝ (partialDeriv U 1) (eC2 z)) (eC2 z) :=
    (hpd.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => eC2 w) eC2.toContinuousLinearMap z :=
    eC2.toContinuousLinearMap.hasFDerivAt
  rw [(h1.comp z h2).fderiv]
  simp [eC2_I]

/-- Symmetry of mixed partials for any `C^2` function `f : ℂ → E`. -/
lemma mixed_fderiv_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (v w : ℂ) :
    fderiv ℝ (fun ζ => fderiv ℝ f ζ v) z w = fderiv ℝ (fun ζ => fderiv ℝ f ζ w) z v := by
  have hsymm := hf.isSymmSndFDerivAt (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun ζ => fderiv ℝ f ζ v) z w = fderiv ℝ (fderiv ℝ f) z w v := by
    have hclm := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv
    simp [hclm]
  have h2 : fderiv ℝ (fun ζ => fderiv ℝ f ζ w) z v = fderiv ℝ (fderiv ℝ f) z v w := by
    have hclm := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w z)).fderiv
    simp [hclm]
  rw [h1, h2]
  exact hsymm.eq w v

lemma Vxy_eq_Vyx {V : ℂ → R3} (hV : ContDiff ℝ (⊤ : ℕ∞) V) (z : ℂ) :
    Vxy V z = Vyx V z :=
  mixed_fderiv_symm (hV.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) 1 Complex.I

/-- Derivative of an inner product `z ↦ ⟪f z, g z⟫` in direction `v`. -/
lemma fderiv_inner_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    fderiv ℝ (fun ζ => ⟪f ζ, g ζ⟫) z v =
      ⟪fderiv ℝ f z v, g z⟫ + ⟪f z, fderiv ℝ g z v⟫ := by
  have h := (hf.hasFDerivAt.inner ℝ hg.hasFDerivAt).fderiv
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply]
  ring

/-- Differentiating `‖V z‖ = 1` gives `⟪V z, fderiv ℝ V z v⟫ = 0`. -/
lemma inner_V_fderiv_eq_zero {V : ℂ → R3} (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hnorm : ∀ z, ‖V z‖ = 1) (z v : ℂ) :
    ⟪V z, fderiv ℝ V z v⟫ = 0 := by
  have hsq : (fun ζ => ⟪V ζ, V ζ⟫) = fun _ => (1 : ℝ) := by
    funext ζ; rw [real_inner_self_eq_norm_sq, hnorm ζ, one_pow]
  have hVd : DifferentiableAt ℝ V z := (hV.differentiable (by simp)).differentiableAt
  have h1 := fderiv_inner_apply hVd hVd v
  rw [hsq, fderiv_const_apply] at h1
  change (0 : ℝ) = _ at h1
  linarith [real_inner_comm (V z) (fderiv ℝ V z v)]

/-! ### Section 2: Vanishing of the Hopf Differential -/

/-- The Hopf differential `Φ(z) = (|V_x|^2 - |V_y|^2) - 2i ⟪V_x, V_y⟫`. -/
noncomputable def hopfDiff (V : ℂ → R3) (z : ℂ) : ℂ :=
  ⟨‖Vx V z‖ ^ 2 - ‖Vy V z‖ ^ 2, -2 * ⟪Vx V z, Vy V z⟫⟩

lemma hopfDiff_differentiable_complex {V : ℂ → R3}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hnorm : ∀ z, ‖V z‖ = 1)
    (hpde : ∀ z, Vxx V z + Vyy V z + (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) • V z = 0) :
    Differentiable ℂ (hopfDiff V) := by
  have hVx : ContDiff ℝ (⊤ : ℕ∞) (Vx V) :=
    (hV.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hVy : ContDiff ℝ (⊤ : ℕ∞) (Vy V) :=
    (hV.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  intro z
  have hdVx : DifferentiableAt ℝ (Vx V) z := (hVx.differentiable (by simp)).differentiableAt
  have hdVy : DifferentiableAt ℝ (Vy V) z := (hVy.differentiable (by simp)).differentiableAt
  let a : ℂ → ℝ := fun ζ => ⟪Vx V ζ, Vx V ζ⟫ - ⟪Vy V ζ, Vy V ζ⟫
  let b : ℂ → ℝ := fun ζ => -2 * ⟪Vx V ζ, Vy V ζ⟫
  have hPhi_eq : hopfDiff V = fun ζ => 𝒥                 (a ζ) + Complex.I • 𝒥                 (b ζ) := by
    funext ζ
    have ha : a ζ = ‖Vx V ζ‖ ^ 2 - ‖Vy V ζ‖ ^ 2 := by
      simp only [a, real_inner_self_eq_norm_sq]
    apply 𝒪          
    · simp only [hopfDiff, 𝓗             , 𝒻                      , 𝒷                ,
        smul_eq_mul, 𝒸             , 𝒱           , 𝒲           , 𝒳                , ha]
      ring
    · simp only [hopfDiff, 𝓘             , 𝒻                      , 𝒳                ,
        smul_eq_mul, 𝒹             , 𝒱           , 𝒲           , 𝒷                , b]
      ring
  have hda : DifferentiableAt ℝ a z := (hdVx.inner ℝ hdVx).sub (hdVy.inner ℝ hdVy)
  have hdb : DifferentiableAt ℝ b z := (hdVx.inner ℝ hdVy).const_mul (-2)
  have hdPhi : DifferentiableAt ℝ (hopfDiff V) z := by
    rw [hPhi_eq]
    exact (𝒥.differentiableAt.comp                 z hda).add
      ((𝒥.differentiableAt.comp                 z hdb).const_smul Complex.I)
  have hfderiv_eq : ∀ v : ℂ, fderiv ℝ (hopfDiff V) z v = ⟨fderiv ℝ a z v, fderiv ℝ b z v⟩ := by
    intro v
    have h1 : HasFDerivAt (fun ζ => 𝒥                 (a ζ) + Complex.I • 𝒥                 (b ζ))
        (𝒥.comp                 (fderiv ℝ a z) + Complex.I • (𝒥.comp                 (fderiv ℝ b z))) z :=
      (𝒥.hasFDerivAt.comp                 z hda.hasFDerivAt).add
        ((𝒥.hasFDerivAt.comp                 z hdb.hasFDerivAt).const_smul Complex.I)
    rw [hPhi_eq, h1.fderiv]
    apply 𝒪           <;> simp
  have hda_v : ∀ v : ℂ, fderiv ℝ a z v =
      2 * ⟪fderiv ℝ (Vx V) z v, Vx V z⟫ - 2 * ⟪fderiv ℝ (Vy V) z v, Vy V z⟫ := by
    intro v
    have h1 : HasFDerivAt a (fderiv ℝ (fun ζ => ⟪Vx V ζ, Vx V ζ⟫) z -
        fderiv ℝ (fun ζ => ⟪Vy V ζ, Vy V ζ⟫) z) z :=
      (hdVx.inner ℝ hdVx).hasFDerivAt.sub (hdVy.inner ℝ hdVy).hasFDerivAt
    rw [h1.fderiv]
    simp only [FunLike.coe_sub, Pi.sub_apply]
    rw [fderiv_inner_apply hdVx hdVx v, fderiv_inner_apply hdVy hdVy v,
      real_inner_comm (Vx V z), real_inner_comm (Vy V z)]
    ring
  have hdb_v : ∀ v : ℂ, fderiv ℝ b z v =
      -2 * (⟪fderiv ℝ (Vx V) z v, Vy V z⟫ + ⟪Vx V z, fderiv ℝ (Vy V) z v⟫) := by
    intro v
    have h1 : HasFDerivAt b ((-2 : ℝ) • fderiv ℝ (fun ζ => ⟪Vx V ζ, Vy V ζ⟫) z) z :=
      (hdVx.inner ℝ hdVy).hasFDerivAt.const_mul (-2)
    rw [h1.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [fderiv_inner_apply hdVx hdVy v]
  have hCR : fderiv ℝ (hopfDiff V) z Complex.I = Complex.I * fderiv ℝ (hopfDiff V) z 1 := by
    rw [hfderiv_eq Complex.I, hfderiv_eq 1]
    have hsymm : Vxy V z = Vyx V z := Vxy_eq_Vyx hV z
    have hlap : Vxx V z + Vyy V z = -(‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) • V z := by
      have := hpde z
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left this
    have hperp_x : ⟪Vxx V z + Vyy V z, Vx V z⟫ = 0 := by
      rw [hlap, inner_smul_left]
      have := inner_V_fderiv_eq_zero hV hnorm z 1
      rw [show fderiv ℝ V z 1 = Vx V z from rfl] at this
      simp [this]
    have hperp_y : ⟪Vxx V z + Vyy V z, Vy V z⟫ = 0 := by
      rw [hlap, inner_smul_left]
      have := inner_V_fderiv_eq_zero hV hnorm z Complex.I
      rw [show fderiv ℝ V z Complex.I = Vy V z from rfl] at this
      simp [this]
    rw [inner_add_left] at hperp_x hperp_y
    apply 𝒪          
    · simp only [𝒸             , 𝒱           , 𝒲           , zero_mul, one_mul, zero_sub]
      rw [hda_v Complex.I, hdb_v 1]
      change 2 * ⟪Vxy V z, Vx V z⟫ - 2 * ⟪Vyy V z, Vy V z⟫ =
        -(-2 * (⟪Vxx V z, Vy V z⟫ + ⟪Vx V z, Vyx V z⟫))
      rw [hsymm, real_inner_comm (Vx V z) (Vyx V z)]
      linarith
    · simp only [𝒹             , 𝒱           , 𝒲           , zero_mul, one_mul, zero_add]
      rw [hdb_v Complex.I, hda_v 1]
      change -2 * (⟪Vxy V z, Vy V z⟫ + ⟪Vx V z, Vyy V z⟫) =
        2 * ⟪Vxx V z, Vx V z⟫ - 2 * ⟪Vyx V z, Vy V z⟫
      rw [hsymm, real_inner_comm (Vyy V z) (Vx V z)]
      linarith
  exact (hasDerivAt_of_fderiv_I hdPhi hCR).differentiableAt

lemma norm_hopfDiff_le {V : ℂ → R3} (z : ℂ) :
    ‖hopfDiff V z‖ ≤ ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2 := by
  have hcs : |⟪Vx V z, Vy V z⟫| ≤ ‖Vx V z‖ * ‖Vy V z‖ := abs_real_inner_le_norm _ _
  have hcs2 : ⟪Vx V z, Vy V z⟫ ^ 2 ≤ ‖Vx V z‖ ^ 2 * ‖Vy V z‖ ^ 2 := by
    calc ⟪Vx V z, Vy V z⟫ ^ 2 = |⟪Vx V z, Vy V z⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖Vx V z‖ * ‖Vy V z‖) ^ 2 := by gcongr
      _ = ‖Vx V z‖ ^ 2 * ‖Vy V z‖ ^ 2 := by ring
  have hsq : ‖hopfDiff V z‖ ^ 2 ≤ (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) ^ 2 := by
    rw [𝒯              , 𝒦                   ]
    simp only [hopfDiff]
    nlinarith
  nlinarith [norm_nonneg (hopfDiff V z), sq_nonneg ‖Vx V z‖, sq_nonneg ‖Vy V z‖]

lemma hopfDiff_eq_zero {V : ℂ → R3}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hnorm : ∀ z, ‖V z‖ = 1)
    (hpde : ∀ z, Vxx V z + Vyy V z + (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) • V z = 0)
    (hint : Integrable (fun z : ℂ => ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) volume) :
    ∀ c : ℂ, hopfDiff V c = 0 := by
  have hdiff : Differentiable ℂ (hopfDiff V) := hopfDiff_differentiable_complex hV hnorm hpde
  have hcont : Continuous (hopfDiff V) := hdiff.continuous
  have hE_fin : ∫⁻ z : ℂ, 𝒜              ‖hopfDiff V z‖ < ⊤ := by
    calc ∫⁻ z : ℂ, 𝒜              ‖hopfDiff V z‖
        ≤ ∫⁻ z : ℂ, 𝒜              (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) :=
          lintegral_mono (fun z => 𝒾                        (norm_hopfDiff_le z))
      _ < ⊤ := by
          have := hint.hasFiniteIntegral
          rw [HasFiniteIntegral] at this
          refine lt_of_le_of_lt (lintegral_mono fun z => ?_) this
          rw [𝕟                    (by positivity)]
  have hpolar_cont : Continuous (fun p : ℝ × ℝ => 𝒢.symm                  p) := by
    have : (fun p : ℝ × ℝ => 𝒢.symm                  p) =
        fun p => (p.1 : ℂ) * (𝒶        p.2 + 𝒵        p.2 * Complex.I) := by
      funext p; exact 𝒰                             p
    rw [this]; fun_prop
  intro c
  have hcircle : ∀ r : ℝ, 0 < r →
      𝒜              (2 * Real.pi * ‖hopfDiff V c‖) ≤
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          𝒜              ‖hopfDiff V (c + 𝒢.symm                  (r, θ))‖ := by
    intro r hr
    have havg : 𝕢                  (hopfDiff V) c r = hopfDiff V c :=
      (hdiff.diffContOnCl (s := ball c |r|)).circleAverage
    rw [𝕡                     ] at havg
    have hnorm_le : ‖hopfDiff V c‖ ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hopfDiff V (circleMap c r θ)‖ := by
      rw [← havg, norm_smul, 𝒽                   (by positivity)]
      gcongr
      exact intervalIntegral.norm_integral_le_integral_norm (by positivity)
    have hper : 𝔤                 (fun θ => ‖hopfDiff V (circleMap c r θ)‖) (2 * Real.pi) := by
      intro θ
      simp [circleMap, add_mul, 𝔸              , 𝔶                       ]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hopfDiff V (circleMap c r θ)‖ =
        ∫ θ in (-Real.pi)..Real.pi, ‖hopfDiff V (circleMap c r θ)‖ := by
      have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using h1.symm
    have hbound : 2 * Real.pi * ‖hopfDiff V c‖ ≤
        ∫ θ in (-Real.pi)..Real.pi, ‖hopfDiff V (circleMap c r θ)‖ := by
      rw [← hshift]
      have hpi : 0 < 2 * Real.pi := by positivity
      calc 2 * Real.pi * ‖hopfDiff V c‖
          ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖hopfDiff V (circleMap c r θ)‖) := by gcongr
        _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hopfDiff V (circleMap c r θ)‖ := by
              field_simp
    have hcmap : ∀ θ : ℝ, circleMap c r θ = c + 𝒢.symm                  (r, θ) := by
      intro θ
      simp [circleMap, 𝒰                            , 𝔷                ]
    have hIoo : ∫ θ in (-Real.pi)..Real.pi, ‖hopfDiff V (circleMap c r θ)‖ =
        ∫ θ in Ioo (-Real.pi) Real.pi, ‖hopfDiff V (c + 𝒢.symm                  (r, θ))‖ := by
      rw [intervalIntegral.integral_of_le (by linarith [𝓆          ]),
        𝓏                                         ]
      simp_rw [hcmap]
    rw [hIoo] at hbound
    have hint_θ : IntegrableOn (fun θ => ‖hopfDiff V (c + 𝒢.symm                  (r, θ))‖)
        (Ioo (-Real.pi) Real.pi) volume := by
      have hcθ : Continuous (fun θ : ℝ => ‖hopfDiff V (c + 𝒢.symm                  (r, θ))‖) :=
        continuous_norm.comp (hcont.comp (continuous_const.add
          (hpolar_cont.comp (continuous_const.prodMk continuous_id))))
      exact hcθ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_θ (ae_of_all _ fun _ => norm_nonneg _)]
    exact 𝒾                        hbound
  have hR_bound : ∀ R : ℝ, 0 < R →
      𝒜              (Real.pi * R ^ 2 * ‖hopfDiff V c‖) ≤
        ∫⁻ z : ℂ, 𝒜              ‖hopfDiff V z‖ := by
    intro R hR
    have hrad : ∫⁻ r in Ioo (0 : ℝ) R, 𝒜              (r * (2 * Real.pi * ‖hopfDiff V c‖)) =
        𝒜              (Real.pi * R ^ 2 * ‖hopfDiff V c‖) := by
      have hint_r : IntegrableOn (fun r : ℝ => r * (2 * Real.pi * ‖hopfDiff V c‖))
          (Ioo 0 R) volume :=
        (continuous_id.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_r
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => by
          have := hr.1; positivity)]
      congr 1
      rw [← 𝓏                                         ,
        ← intervalIntegral.integral_of_le hR.le]
      rw [intervalIntegral.integral_mul_const]
      simp [integral_id]
      ring
    rw [← hrad]
    have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
        𝒜              p.1 * 𝒜              ‖hopfDiff V (c + 𝒢.symm                  p)‖) :=
      (𝒬.comp                         continuous_fst).measurable.mul
        (𝒬.comp                         (continuous_norm.comp (hcont.comp
          (continuous_const.add hpolar_cont)))).measurable
    calc ∫⁻ r in Ioo (0 : ℝ) R, 𝒜              (r * (2 * Real.pi * ‖hopfDiff V c‖))
        = ∫⁻ r in Ioo (0 : ℝ) R, 𝒜              r * 𝒜              (2 * Real.pi * ‖hopfDiff V c‖) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
          rw [𝒴                  hr.1.le]
      _ ≤ ∫⁻ r in Ioo (0 : ℝ) R, 𝒜              r *
            (∫⁻ θ in Ioo (-Real.pi) Real.pi,
              𝒜              ‖hopfDiff V (c + 𝒢.symm                  (r, θ))‖) := by
          refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
          gcongr
          exact hcircle r hr.1
      _ = ∫⁻ r in Ioo (0 : ℝ) R, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            𝒜              r * 𝒜              ‖hopfDiff V (c + 𝒢.symm                  (r, θ))‖ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
          rw [← lintegral_const_mul]
          exact (𝒬.comp                         (continuous_norm.comp (hcont.comp
            (continuous_const.add (hpolar_cont.comp (continuous_const.prodMk continuous_id)))))).measurable
      _ = ∫⁻ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
            𝒜              p.1 * 𝒜              ‖hopfDiff V (c + 𝒢.symm                  p)‖ := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas_prod.aemeasurable]
      _ ≤ ∫⁻ p in polarCoord.target,
            𝒜              p.1 * 𝒜              ‖hopfDiff V (c + 𝒢.symm                  p)‖ := by
          refine lintegral_mono_set ?_
          rw [polarCoord_target]
          exact prod_mono Ioo_subset_Ioi_self Subset.rfl
      _ = ∫⁻ z : ℂ, 𝒜              ‖hopfDiff V (c + z)‖ := by
          simpa only [smul_eq_mul] using
            𝓃                                      (fun z => 𝒜              ‖hopfDiff V (c + z)‖)
      _ = ∫⁻ z : ℂ, 𝒜              ‖hopfDiff V z‖ :=
          lintegral_add_left_eq_self (fun z => 𝒜              ‖hopfDiff V z‖) c
  by_contra hne
  have hpos : 0 < ‖hopfDiff V c‖ := norm_pos_iff.mpr hne
  set E : ℝ := (∫⁻ z : ℂ, 𝒜              ‖hopfDiff V z‖).toReal
  have hE_eq : ∫⁻ z : ℂ, 𝒜              ‖hopfDiff V z‖ = 𝒜              E :=
    (𝔧                     hE_fin.ne).symm
  have hle : ∀ R : ℝ, 0 < R → Real.pi * R ^ 2 * ‖hopfDiff V c‖ ≤ E := by
    intro R hR
    have h1 := hR_bound R hR
    rw [hE_eq] at h1
    exact (𝓌                            (𝔦                    )).mp h1
  set R : ℝ := 𝓒         ((max E 0 + 1) / (Real.pi * ‖hopfDiff V c‖))
  have hR_pos : 0 < R := 𝕖.mpr             (by positivity)
  have hR2 : R ^ 2 = (max E 0 + 1) / (Real.pi * ‖hopfDiff V c‖) :=
    𝓳            (by positivity)
  have hcontra := hle R hR_pos
  rw [hR2] at hcontra
  have hpi_pos : Real.pi * ‖hopfDiff V c‖ ≠ 0 := by positivity
  have hcalc : Real.pi * ((max E 0 + 1) / (Real.pi * ‖hopfDiff V c‖)) * ‖hopfDiff V c‖ = max E 0 + 1 := by
    field_simp
  linarith [le_max_left E 0]

lemma conformal_of_hopfDiff_eq_zero {V : ℂ → R3} (hΦ : ∀ z, hopfDiff V z = 0) (z : ℂ) :
    ‖Vx V z‖ = ‖Vy V z‖ ∧ ⟪Vx V z, Vy V z⟫ = 0 := by
  have h := hΦ z
  have hre : ‖Vx V z‖ ^ 2 - ‖Vy V z‖ ^ 2 = 0 := congrArg 𝓵          h
  have him : -2 * ⟪Vx V z, Vy V z⟫ = 0 := congrArg 𝓶          h
  constructor
  · nlinarith [norm_nonneg (Vx V z), norm_nonneg (Vy V z)]
  · linarith


/-! ### Section 3: Stereographic projections and local (anti)holomorphicity -/

/-- Stereographic projection from the North Pole `(0, 0, 1)`. -/
noncomputable def stereoN (y : R3) : ℂ :=
  ⟨y 0 / (1 - y 2), y 1 / (1 - y 2)⟩

/-- Inverse stereographic projection `ℂ → S² ⊆ R3`. -/
noncomputable def invStereoN (w : ℂ) : R3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![2 * w.re / (1 + ‖w‖ ^ 2), 2 * w.im / (1 + ‖w‖ ^ 2), (‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2)]

lemma invStereoN_0 (w : ℂ) : invStereoN w 0 = 2 * w.re / (1 + ‖w‖ ^ 2) := rfl
lemma invStereoN_1 (w : ℂ) : invStereoN w 1 = 2 * w.im / (1 + ‖w‖ ^ 2) := rfl
lemma invStereoN_2 (w : ℂ) : invStereoN w 2 = (‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2) := rfl

/-- Rotation by π around the x-axis: `(y0, y1, y2) ↦ (y0, -y1, -y2)`. -/
noncomputable def reflectZ : R3 ≃ₗᵢ[ℝ] R3 where
  toFun y := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![y 0, -y 1, -y 2]
  invFun y := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![y 0, -y 1, -y 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    congr 1; simp [sq]

/-- Stereographic projection from the South Pole `(0, 0, -1)`. -/
noncomputable def stereoS (y : R3) : ℂ := stereoN (reflectZ y)

lemma stereoS_apply (y : R3) :
    stereoS y = ⟨y 0 / (1 + y 2), -y 1 / (1 + y 2)⟩ := by
  apply 𝒪           <;> simp [stereoS, stereoN, reflectZ, sub_neg_eq_add]

lemma norm_sq_R3 (y : R3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, 𝓳            (by positivity), Fin.sum_univ_three]
  simp [sq]

lemma inner_R3 (x y : R3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

lemma invStereoN_norm (w : ℂ) : ‖invStereoN w‖ = 1 := by
  have hD : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have hsq : ‖invStereoN w‖ ^ 2 = 1 := by
    rw [norm_sq_R3, invStereoN_0, invStereoN_1, invStereoN_2]
    have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [𝒯              , 𝒦                   ]; ring
    rw [hw] at hD ⊢
    field_simp
    ring
  nlinarith [norm_nonneg (invStereoN w)]

lemma invStereoN_stereoN {y : R3} (hy : ‖y‖ = 1) (h2 : y 2 ≠ 1) :
    invStereoN (stereoN y) = y := by
  have h1m : 1 - y 2 ≠ 0 := sub_ne_zero.mpr h2.symm
  have hsum : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have := norm_sq_R3 y; rw [hy, one_pow] at this; exact this.symm
  have hnw : ‖stereoN y‖ ^ 2 = (1 + y 2) / (1 - y 2) := by
    rw [𝒯              , 𝒦                   ]
    simp only [stereoN]
    field_simp
    nlinarith
  have hD : 1 + ‖stereoN y‖ ^ 2 = 2 / (1 - y 2) := by
    rw [hnw]; field_simp; ring
  ext i; fin_cases i
  · change invStereoN (stereoN y) 0 = y 0
    rw [invStereoN_0, hD]; simp only [stereoN]; field_simp
  · change invStereoN (stereoN y) 1 = y 1
    rw [invStereoN_1, hD]; simp only [stereoN]; field_simp
  · change invStereoN (stereoN y) 2 = y 2
    rw [invStereoN_2, hD, hnw]; field_simp; ring

lemma stereoN_invStereoN (w : ℂ) : stereoN (invStereoN w) = w := by
  have hD : 0 < 1 + ‖w‖ ^ 2 := by positivity
  apply 𝒪          
  · simp only [stereoN, invStereoN_0, invStereoN_2]
    field_simp; ring
  · simp only [stereoN, invStereoN_1, invStereoN_2]
    field_simp; ring

lemma stereoN_mul_stereoS {y : R3} (hy : ‖y‖ = 1) (hN : y 2 ≠ 1) (hS : y 2 ≠ -1) :
    stereoN y * stereoS y = 1 := by
  have h1 : 1 - y 2 ≠ 0 := sub_ne_zero.mpr hN.symm
  have h2 : 1 + y 2 ≠ 0 := by intro h; apply hS; linarith
  have hsum : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have := norm_sq_R3 y; rw [hy, one_pow] at this; exact this.symm
  rw [stereoS_apply]
  apply 𝒪          
  · simp only [𝒸             , stereoN, 𝓦             ]
    field_simp; nlinarith
  · simp only [𝒹             , stereoN, 𝓧             ]
    field_simp; ring

lemma contDiff_invStereoN : ContDiff ℝ (⊤ : ℕ∞) invStereoN := by
  have hD : ∀ w : ℂ, 1 + ‖w‖ ^ 2 ≠ 0 := fun w => by positivity
  have hD_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => 1 + ‖w‖ ^ 2) := by
    have : (fun w : ℂ => 1 + ‖w‖ ^ 2) = fun w => 1 + w.re ^ 2 + w.im ^ 2 := by
      funext w; rw [𝒯              , 𝒦                   ]; ring
    rw [this]
    exact (contDiff_const.add (𝓈.contDiff.pow             2)).add (𝓉.contDiff.pow             2)
  have hcoord : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => invStereoN w i) := by
    intro i; fin_cases i
    · exact (contDiff_const.mul 𝓈.contDiff            ).div hD_smooth hD
    · exact (contDiff_const.mul 𝓉.contDiff            ).div hD_smooth hD
    · have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => ‖w‖ ^ 2 - 1) := by
        have : (fun w : ℂ => ‖w‖ ^ 2 - 1) = fun w => (1 + ‖w‖ ^ 2) - 2 := by funext w; ring
        rw [this]; exact hD_smooth.sub contDiff_const
      exact hnum.div hD_smooth hD
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => fun i : Fin 3 => invStereoN w i) :=
    contDiff_pi.mpr hcoord
  have heq : invStereoN = (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ (fun w i => invStereoN w i) := by
    funext w; ext i; rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

lemma contDiffOn_stereoN : ContDiffOn ℝ (⊤ : ℕ∞) stereoN {y : R3 | y 2 ≠ 1} := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun y : R3 => y i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun y : R3 => 1 - y 2) :=
    contDiff_const.sub (hcoord 2)
  have hne : ∀ y ∈ ({y : R3 | y 2 ≠ 1} : Set R3), 1 - y 2 ≠ 0 :=
    fun y hy => sub_ne_zero.mpr (Ne.symm hy)
  have hre : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : R3 => y 0 / (1 - y 2)) {y : R3 | y 2 ≠ 1} :=
    (hcoord 0).contDiffOn.div hden.contDiffOn hne
  have him : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : R3 => y 1 / (1 - y 2)) {y : R3 | y 2 ≠ 1} :=
    (hcoord 1).contDiffOn.div hden.contDiffOn hne
  have heq : stereoN = fun y => 𝒥                 (y 0 / (1 - y 2)) +
      Complex.I • 𝒥                 (y 1 / (1 - y 2)) := by
    funext y
    apply 𝒪          
    · simp only [stereoN, 𝓗             , 𝒻                      , 𝒷                ,
        smul_eq_mul, 𝒸             , 𝒱           , 𝒲           , 𝒳                ]; ring
    · simp only [stereoN, 𝓘             , 𝒻                      , 𝒳                ,
        smul_eq_mul, 𝒹             , 𝒱           , 𝒲           , 𝒷                ]; ring
  rw [heq]
  exact (𝒥.contDiff.comp_contDiffOn                 hre).add
    ((𝒥.contDiff.comp_contDiffOn                 him).const_smul Complex.I)

/-- Any linear isometry of `R3` preserves smoothness, unit norm, harmonic map PDE, and energy. -/
lemma isometry_comp_preserves {V : ℂ → R3} (R : R3 ≃ₗᵢ[ℝ] R3)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hnorm : ∀ z, ‖V z‖ = 1)
    (hpde : ∀ z, Vxx V z + Vyy V z + (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) • V z = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (R ∘ V) ∧
    (∀ z, ‖(R ∘ V) z‖ = 1) ∧
    (∀ z, Vx (R ∘ V) z = R (Vx V z)) ∧
    (∀ z, Vy (R ∘ V) z = R (Vy V z)) ∧
    (∀ z, Vxx (R ∘ V) z + Vyy (R ∘ V) z +
      (‖Vx (R ∘ V) z‖ ^ 2 + ‖Vy (R ∘ V) z‖ ^ 2) • (R ∘ V) z = 0) := by
  have hRV : ContDiff ℝ (⊤ : ℕ∞) (R ∘ V) := R.toContinuousLinearEquiv.contDiff.comp hV
  have hRn : ∀ z, ‖(R ∘ V) z‖ = 1 := fun z => by simp [hnorm z]
  have hVx : ∀ z, Vx (R ∘ V) z = R (Vx V z) := fun z => by
    unfold Vx
    have h1 := R.toContinuousLinearMap.hasFDerivAt.comp z
      ((hV.differentiable (by simp)).differentiableAt.hasFDerivAt)
    exact congrFun (congrArg DFunLike.coe h1.fderiv) 1
  have hVy : ∀ z, Vy (R ∘ V) z = R (Vy V z) := fun z => by
    unfold Vy
    have h1 := R.toContinuousLinearMap.hasFDerivAt.comp z
      ((hV.differentiable (by simp)).differentiableAt.hasFDerivAt)
    exact congrFun (congrArg DFunLike.coe h1.fderiv) Complex.I
  have hVxx : ∀ z, Vxx (R ∘ V) z = R (Vxx V z) := fun z => by
    unfold Vxx
    rw [show Vx (R ∘ V) = R ∘ Vx V from funext hVx]
    have hVxd : DifferentiableAt ℝ (Vx V) z :=
      (((hV.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable
        (by simp)).differentiableAt
    have h1 := R.toContinuousLinearMap.hasFDerivAt.comp z hVxd.hasFDerivAt
    exact congrFun (congrArg DFunLike.coe h1.fderiv) 1
  have hVyy : ∀ z, Vyy (R ∘ V) z = R (Vyy V z) := fun z => by
    unfold Vyy
    rw [show Vy (R ∘ V) = R ∘ Vy V from funext hVy]
    have hVyd : DifferentiableAt ℝ (Vy V) z :=
      (((hV.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable
        (by simp)).differentiableAt
    have h1 := R.toContinuousLinearMap.hasFDerivAt.comp z hVyd.hasFDerivAt
    exact congrFun (congrArg DFunLike.coe h1.fderiv) Complex.I
  refine ⟨hRV, hRn, hVx, hVy, fun z => ?_⟩
  rw [hVxx z, hVyy z, hVx z, hVy z]
  simp only [𝓋                  , LinearIsometryEquiv.norm_map, ← map_smul, ← map_add]
  rw [hpde z, map_zero]

/-- 1D directional derivative helper for smooth functions `ℂ → E`. -/
lemma hasDerivAt_line_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z d : ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f (z + (t : ℂ) * d)) :
    HasDerivAt (fun s : ℝ => f (z + (s : ℂ) * d)) (fderiv ℝ f (z + (t : ℂ) * d) d) t := by
  have hline : HasDerivAt (fun s : ℝ => z + (s : ℂ) * d) d t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
      𝒥.hasFDerivAt.hasDerivAt                
    simpa using (h1.mul_const d).const_add z
  exact hf.hasFDerivAt.comp_hasDerivAt t hline

lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z d : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + (t : ℂ) * d)) (fderiv ℝ f z d) 0 := by
  simpa using hasDerivAt_line_at (t := (0 : ℝ)) (by simpa using hf)

/-- Pure algebraic 1D tangent projections of the second derivative of `invStereoN`. -/
lemma tangent_u_1d (u v u' v' u'' v'' : ℝ) :
    let D := 1 + u ^ 2 + v ^ 2
    let q0' := 2 * (((-2 * u * u' + 2 * v * v') * u' + (1 - u ^ 2 + v ^ 2) * u'' -
      (2 * u' * v + 2 * u * v') * v' - 2 * u * v * v'') * D ^ 2 -
      ((1 - u ^ 2 + v ^ 2) * u' - 2 * u * v * v') * (4 * D * (u * u' + v * v'))) / D ^ 4
    let q1' := 2 * ((-(2 * u' * v + 2 * u * v') * u' - 2 * u * v * u'' +
      (2 * u * u' - 2 * v * v') * v' + (1 + u ^ 2 - v ^ 2) * v'') * D ^ 2 -
      (-2 * u * v * u' + (1 + u ^ 2 - v ^ 2) * v') * (4 * D * (u * u' + v * v'))) / D ^ 4
    let q2' := 4 * ((u' * u' + u * u'' + v' * v' + v * v'') * D ^ 2 -
      (u * u' + v * v') * (4 * D * (u * u' + v * v'))) / D ^ 4
    (1 - u ^ 2 + v ^ 2) * q0' + (-2 * u * v) * q1' + (2 * u) * q2' =
      2 * u'' - 4 * (u * (u' ^ 2 - v' ^ 2) + 2 * v * u' * v') / D := by
  intro D q0' q1' q2'
  have hD : D ≠ 0 := by positivity
  simp only [q0', q1', q2']
  field_simp
  simp only [D]
  ring

lemma tangent_v_1d (u v u' v' u'' v'' : ℝ) :
    let D := 1 + u ^ 2 + v ^ 2
    let q0' := 2 * (((-2 * u * u' + 2 * v * v') * u' + (1 - u ^ 2 + v ^ 2) * u'' -
      (2 * u' * v + 2 * u * v') * v' - 2 * u * v * v'') * D ^ 2 -
      ((1 - u ^ 2 + v ^ 2) * u' - 2 * u * v * v') * (4 * D * (u * u' + v * v'))) / D ^ 4
    let q1' := 2 * ((-(2 * u' * v + 2 * u * v') * u' - 2 * u * v * u'' +
      (2 * u * u' - 2 * v * v') * v' + (1 + u ^ 2 - v ^ 2) * v'') * D ^ 2 -
      (-2 * u * v * u' + (1 + u ^ 2 - v ^ 2) * v') * (4 * D * (u * u' + v * v'))) / D ^ 4
    let q2' := 4 * ((u' * u' + u * u'' + v' * v' + v * v'') * D ^ 2 -
      (u * u' + v * v') * (4 * D * (u * u' + v * v'))) / D ^ 4
    (-2 * u * v) * q0' + (1 + u ^ 2 - v ^ 2) * q1' + (2 * v) * q2' =
      2 * v'' - 4 * (v * (v' ^ 2 - u' ^ 2) + 2 * u * u' * v') / D := by
  intro D q0' q1' q2'
  have hD : D ≠ 0 := by positivity
  simp only [q0', q1', q2']
  field_simp
  simp only [D]
  ring

/-- Exact 1D tangent-projected second derivative lemma for `invStereoN` along a curve `t ↦ (a t, b t)`. -/
lemma invStereoN_deriv_1d {a b a' b' p0 p1 p2 q0 q1 q2 : ℝ → ℝ} {a'' b'' r0 r1 r2 : ℝ}
    (ha : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt a (a' t) t)
    (hb : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt b (b' t) t)
    (ha' : HasDerivAt a' a'' 0)
    (hb' : HasDerivAt b' b'' 0)
    (hp0 : ∀ᶠ t in 𝓝 (0 : ℝ), p0 t = 2 * a t / (1 + a t ^ 2 + b t ^ 2))
    (hp1 : ∀ᶠ t in 𝓝 (0 : ℝ), p1 t = 2 * b t / (1 + a t ^ 2 + b t ^ 2))
    (hp2 : ∀ᶠ t in 𝓝 (0 : ℝ), p2 t = (a t ^ 2 + b t ^ 2 - 1) / (1 + a t ^ 2 + b t ^ 2))
    (hq0 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt p0 (q0 t) t)
    (hq1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt p1 (q1 t) t)
    (hq2 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt p2 (q2 t) t)
    (hr0 : HasDerivAt q0 r0 0)
    (hr1 : HasDerivAt q1 r1 0)
    (hr2 : HasDerivAt q2 r2 0) :
    q0 0 = 2 * ((1 - a 0 ^ 2 + b 0 ^ 2) * a' 0 - 2 * a 0 * b 0 * b' 0) / (1 + a 0 ^ 2 + b 0 ^ 2) ^ 2 ∧
    q1 0 = 2 * (-2 * a 0 * b 0 * a' 0 + (1 + a 0 ^ 2 - b 0 ^ 2) * b' 0) / (1 + a 0 ^ 2 + b 0 ^ 2) ^ 2 ∧
    q2 0 = 4 * (a 0 * a' 0 + b 0 * b' 0) / (1 + a 0 ^ 2 + b 0 ^ 2) ^ 2 ∧
    (1 - a 0 ^ 2 + b 0 ^ 2) * r0 + (-2 * a 0 * b 0) * r1 + (2 * a 0) * r2 =
      2 * a'' - 4 * (a 0 * (a' 0 ^ 2 - b' 0 ^ 2) + 2 * b 0 * a' 0 * b' 0) / (1 + a 0 ^ 2 + b 0 ^ 2) ∧
    (-2 * a 0 * b 0) * r0 + (1 + a 0 ^ 2 - b 0 ^ 2) * r1 + (2 * b 0) * r2 =
      2 * b'' - 4 * (b 0 * (b' 0 ^ 2 - a' 0 ^ 2) + 2 * a 0 * a' 0 * b' 0) / (1 + a 0 ^ 2 + b 0 ^ 2) := by
  let u := a 0; let v := b 0; let u' := a' 0; let v' := b' 0
  let D := 1 + u ^ 2 + v ^ 2
  let Q0 : ℝ → ℝ := fun t =>
    2 * ((1 - a t ^ 2 + b t ^ 2) * a' t - 2 * a t * b t * b' t) / (1 + a t ^ 2 + b t ^ 2) ^ 2
  let Q1 : ℝ → ℝ := fun t =>
    2 * (-2 * a t * b t * a' t + (1 + a t ^ 2 - b t ^ 2) * b' t) / (1 + a t ^ 2 + b t ^ 2) ^ 2
  let Q2 : ℝ → ℝ := fun t =>
    4 * (a t * a' t + b t * b' t) / (1 + a t ^ 2 + b t ^ 2) ^ 2
  have hq_eq : ∀ᶠ t in 𝓝 (0 : ℝ), q0 t = Q0 t ∧ q1 t = Q1 t ∧ q2 t = Q2 t := by
    filter_upwards [ha, hb, eventually_eventually_nhds.mpr hp0, eventually_eventually_nhds.mpr hp1,
      eventually_eventually_nhds.mpr hp2, hq0, hq1, hq2] with t hat hbt h0e h1e h2e hq0t hq1t hq2t
    have hDt : 1 + a t ^ 2 + b t ^ 2 ≠ 0 := by positivity
    have ha2 : HasDerivAt (fun s => a s ^ 2) (2 * a t * a' t) t :=
      ((hasDerivAt_pow 2 (a t)).comp t hat).congr_deriv (by ring)
    have hb2 : HasDerivAt (fun s => b s ^ 2) (2 * b t * b' t) t :=
      ((hasDerivAt_pow 2 (b t)).comp t hbt).congr_deriv (by ring)
    have hD' : HasDerivAt (fun s => 1 + a s ^ 2 + b s ^ 2) (2 * a t * a' t + 2 * b t * b' t) t :=
      (ha2.const_add 1).add hb2
    have hd0 : HasDerivAt (fun s => 2 * a s / (1 + a s ^ 2 + b s ^ 2)) (Q0 t) t :=
      ((hat.const_mul 2).div hD' hDt).congr_deriv (by simp only [Q0]; field_simp; ring)
    have hd1 : HasDerivAt (fun s => 2 * b s / (1 + a s ^ 2 + b s ^ 2)) (Q1 t) t :=
      ((hbt.const_mul 2).div hD' hDt).congr_deriv (by simp only [Q1]; field_simp; ring)
    have hd2 : HasDerivAt (fun s => (a s ^ 2 + b s ^ 2 - 1) / (1 + a s ^ 2 + b s ^ 2)) (Q2 t) t :=
      (((ha2.add hb2).sub_const 1).div hD' hDt).congr_deriv (by
        simp only [Q2, Pi.add_apply]; field_simp; ring)
    exact ⟨hq0t.unique (hd0.congr_of_eventuallyEq h0e),
      hq1t.unique (hd1.congr_of_eventuallyEq h1e),
      hq2t.unique (hd2.congr_of_eventuallyEq h2e)⟩
  have hq0_at0 := hq_eq.self_of_nhds
  have ha0 : HasDerivAt a u' 0 := ha.self_of_nhds
  have hb0 : HasDerivAt b v' 0 := hb.self_of_nhds
  have hDpos : D ≠ 0 := by positivity
  have hD2pos : D ^ 2 ≠ 0 := pow_ne_zero 2 hDpos
  have ha2_0 : HasDerivAt (fun s => a s ^ 2) (2 * u * u') 0 :=
    ((hasDerivAt_pow 2 (a 0)).comp (0 : ℝ) ha0).congr_deriv (by simp [u, u'])
  have hb2_0 : HasDerivAt (fun s => b s ^ 2) (2 * v * v') 0 :=
    ((hasDerivAt_pow 2 (b 0)).comp (0 : ℝ) hb0).congr_deriv (by simp [v, v'])
  let Df : ℝ → ℝ := fun s => 1 + a s ^ 2 + b s ^ 2
  have hD0 : HasDerivAt Df (2 * u * u' + 2 * v * v') 0 := (ha2_0.const_add 1).add hb2_0
  have hD2_0 : HasDerivAt (fun s => Df s ^ 2) (4 * D * (u * u' + v * v')) 0 :=
    ((hasDerivAt_pow 2 (Df 0)).comp (0 : ℝ) hD0).congr_deriv (by simp only [Df, D, u, v]; ring)
  have hab_0 : HasDerivAt (fun s => 2 * a s * b s) (2 * u' * v + 2 * u * v') 0 :=
    ((ha0.const_mul 2).mul hb0).congr_deriv (by simp [u, v, u', v'])
  have hr0_eq : r0 = 2 * (((-2 * u * u' + 2 * v * v') * u' + (1 - u ^ 2 + v ^ 2) * a'' -
      (2 * u' * v + 2 * u * v') * v' - 2 * u * v * b'') * D ^ 2 -
      ((1 - u ^ 2 + v ^ 2) * u' - 2 * u * v * v') * (4 * D * (u * u' + v * v'))) / D ^ 4 := by
    have hc1 : HasDerivAt (fun s => 1 - a s ^ 2 + b s ^ 2) (-2 * u * u' + 2 * v * v') 0 :=
      ((ha2_0.const_sub 1).add hb2_0).congr_deriv (by ring)
    have hnum0 : HasDerivAt (fun s => 2 * ((1 - a s ^ 2 + b s ^ 2) * a' s - 2 * a s * b s * b' s))
        (2 * ((-2 * u * u' + 2 * v * v') * u' + (1 - u ^ 2 + v ^ 2) * a'' -
          ((2 * u' * v + 2 * u * v') * v' + 2 * u * v * b''))) 0 :=
      (((hc1.mul ha').sub (hab_0.mul hb')).const_mul 2).congr_deriv (by simp [u, v, u', v'])
    have hdQ0 : HasDerivAt Q0
        (2 * (((-2 * u * u' + 2 * v * v') * u' + (1 - u ^ 2 + v ^ 2) * a'' -
          (2 * u' * v + 2 * u * v') * v' - 2 * u * v * b'') * D ^ 2 -
          ((1 - u ^ 2 + v ^ 2) * u' - 2 * u * v * v') * (4 * D * (u * u' + v * v'))) / D ^ 4) 0 :=
      (hnum0.div hD2_0 hD2pos).congr_deriv (by simp only [Df, u, v, u', v', D]; field_simp; ring)
    exact hr0.unique (hdQ0.congr_of_eventuallyEq (hq_eq.mono fun s hs => hs.1))
  have hr1_eq : r1 = 2 * ((-(2 * u' * v + 2 * u * v') * u' - 2 * u * v * a'' +
      (2 * u * u' - 2 * v * v') * v' + (1 + u ^ 2 - v ^ 2) * b'') * D ^ 2 -
      (-2 * u * v * u' + (1 + u ^ 2 - v ^ 2) * v') * (4 * D * (u * u' + v * v'))) / D ^ 4 := by
    have hc2 : HasDerivAt (fun s => 1 + a s ^ 2 - b s ^ 2) (2 * u * u' - 2 * v * v') 0 :=
      (ha2_0.const_add 1).sub hb2_0
    have hneg : HasDerivAt (fun s => -2 * a s * b s * a' s)
        (-(2 * u' * v + 2 * u * v') * u' + -(2 * u * v) * a'') 0 := by
      have h1 : HasDerivAt (fun s => -(2 * a s * b s) * a' s)
          (-(2 * u' * v + 2 * u * v') * u' + -(2 * u * v) * a'') 0 :=
        (hab_0.neg.mul ha').congr_deriv (by simp [u, v, u', v'])
      have heq : (fun s => -(2 * a s * b s) * a' s) = fun s => -2 * a s * b s * a' s := by
        funext s; ring
      rwa [heq] at h1
    have hnum1 : HasDerivAt (fun s => 2 * (-2 * a s * b s * a' s + (1 + a s ^ 2 - b s ^ 2) * b' s))
        (2 * ((-(2 * u' * v + 2 * u * v') * u' + -(2 * u * v) * a'') +
          ((2 * u * u' - 2 * v * v') * v' + (1 + u ^ 2 - v ^ 2) * b''))) 0 :=
      ((hneg.add (hc2.mul hb')).const_mul 2).congr_deriv (by simp [u, v, u', v'])
    have hdQ1 : HasDerivAt Q1
        (2 * ((-(2 * u' * v + 2 * u * v') * u' - 2 * u * v * a'' +
          (2 * u * u' - 2 * v * v') * v' + (1 + u ^ 2 - v ^ 2) * b'') * D ^ 2 -
          (-2 * u * v * u' + (1 + u ^ 2 - v ^ 2) * v') * (4 * D * (u * u' + v * v'))) / D ^ 4) 0 :=
      (hnum1.div hD2_0 hD2pos).congr_deriv (by simp only [Df, u, v, u', v', D]; field_simp; ring)
    exact hr1.unique (hdQ1.congr_of_eventuallyEq (hq_eq.mono fun s hs => hs.2.1))
  have hr2_eq : r2 = 4 * ((u' * u' + u * a'' + v' * v' + v * b'') * D ^ 2 -
      (u * u' + v * v') * (4 * D * (u * u' + v * v'))) / D ^ 4 := by
    have hnum2 : HasDerivAt (fun s => 4 * (a s * a' s + b s * b' s))
        (4 * ((u' * u' + u * a'') + (v' * v' + v * b''))) 0 :=
      (((ha0.mul ha').add (hb0.mul hb')).const_mul 4).congr_deriv (by simp [u, v, u', v'])
    have hdQ2 : HasDerivAt Q2
        (4 * ((u' * u' + u * a'' + v' * v' + v * b'') * D ^ 2 -
          (u * u' + v * v') * (4 * D * (u * u' + v * v'))) / D ^ 4) 0 :=
      (hnum2.div hD2_0 hD2pos).congr_deriv (by simp only [Df, u, v, u', v', D]; field_simp; ring)
    exact hr2.unique (hdQ2.congr_of_eventuallyEq (hq_eq.mono fun s hs => hs.2.2))
  refine ⟨hq0_at0.1, hq0_at0.2.1, hq0_at0.2.2, ?_, ?_⟩
  · rw [hr0_eq, hr1_eq, hr2_eq]; exact tangent_u_1d u v u' v' a'' b''
  · rw [hr0_eq, hr1_eq, hr2_eq]; exact tangent_v_1d u v u' v' a'' b''

lemma conformal_real_or {a b c d : ℝ} (h1 : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2)
    (h2 : a * c + b * d = 0) :
    (a = d ∧ b = -c) ∨ (a = -d ∧ b = c) := by
  have hprod : ((a - d) ^ 2 + (b + c) ^ 2) * ((a + d) ^ 2 + (b - c) ^ 2) = 0 := by
    have hA : (a - d) * (a + d) + (b + c) * (b - c) = 0 := by linarith
    have hB : (a - d) * (b - c) - (b + c) * (a + d) = 0 := by linarith
    have hid : ((a - d) ^ 2 + (b + c) ^ 2) * ((a + d) ^ 2 + (b - c) ^ 2) =
        ((a - d) * (a + d) + (b + c) * (b - c)) ^ 2 +
        ((a - d) * (b - c) - (b + c) * (a + d)) ^ 2 := by ring
    rw [hid, hA, hB]; ring
  rcases mul_eq_zero.mp hprod with h | h
  · left; constructor <;> nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  · right; constructor <;> nlinarith [sq_nonneg (a + d), sq_nonneg (b - c)]

/-- Pointwise energy, Cauchy-Riemann dichotomy, and harmonicity in `V_N = {z | (V z) 2 ≠ 1}`. -/
lemma stereoN_pointwise_pde {V : ℂ → R3}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hnorm : ∀ z, ‖V z‖ = 1)
    (hpde : ∀ z, Vxx V z + Vyy V z + (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) • V z = 0)
    (hconf : ∀ z, ‖Vx V z‖ = ‖Vy V z‖ ∧ ⟪Vx V z, Vy V z⟫ = 0)
    {z : ℂ} (hz : V z 2 ≠ 1) :
    let w : ℂ → ℂ := stereoN ∘ V
    let u : ℂ → ℝ := fun ζ => (w ζ).re
    let v : ℂ → ℝ := fun ζ => (w ζ).im
    let ux : ℂ → ℝ := fun ζ => fderiv ℝ u ζ 1
    let uy : ℂ → ℝ := fun ζ => fderiv ℝ u ζ Complex.I
    let vx : ℂ → ℝ := fun ζ => fderiv ℝ v ζ 1
    let vy : ℂ → ℝ := fun ζ => fderiv ℝ v ζ Complex.I
    ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2 =
      4 * (‖fderiv ℝ w z 1‖ ^ 2 + ‖fderiv ℝ w z Complex.I‖ ^ 2) / (1 + ‖w z‖ ^ 2) ^ 2 ∧
    ((ux z = vy z ∧ vx z = -uy z) ∨ (ux z = -vy z ∧ vx z = uy z)) ∧
    fderiv ℝ ux z 1 + fderiv ℝ uy z Complex.I = 0 ∧
    fderiv ℝ vx z 1 + fderiv ℝ vy z Complex.I = 0 := by
  intro w u v ux uy vx vy
  let VN : Set ℂ := {ζ : ℂ | V ζ 2 ≠ 1}
  have hVN_open : IsOpen VN :=
    isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hV.continuous)
  have hw_smooth : ContDiffOn ℝ (⊤ : ℕ∞) w VN :=
    contDiffOn_stereoN.comp hV.contDiffOn (fun ζ hζ => hζ)
  have hu_smooth : ContDiffOn ℝ (⊤ : ℕ∞) u VN :=
    𝓈.contDiff.comp_contDiffOn             hw_smooth
  have hv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) v VN :=
    𝓉.contDiff.comp_contDiffOn             hw_smooth
  have hnhds : VN ∈ 𝓝 z := hVN_open.mem_nhds hz
  have hux_at : DifferentiableAt ℝ ux z :=
    (((hu_smooth.contDiffAt hnhds).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have huy_at : DifferentiableAt ℝ uy z :=
    (((hu_smooth.contDiffAt hnhds).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hvx_at : DifferentiableAt ℝ vx z :=
    (((hv_smooth.contDiffAt hnhds).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hvy_at : DifferentiableAt ℝ vy z :=
    (((hv_smooth.contDiffAt hnhds).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hx_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z + (t : ℂ) * 1 ∈ VN :=
    (Continuous.tendsto (by fun_prop) 0).eventually (by simpa using hnhds)
  have hy_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z + (t : ℂ) * Complex.I ∈ VN :=
    (Continuous.tendsto (by fun_prop) 0).eventually (by simpa using hnhds)
  have hdx_a : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => u (z + (s : ℂ) * 1)) (ux (z + (t : ℂ) * 1)) t := by
    filter_upwards [hx_nhds] with t ht
    exact hasDerivAt_line_at ((hu_smooth.contDiffAt (hVN_open.mem_nhds ht)).differentiableAt (by simp))
  have hdx_b : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => v (z + (s : ℂ) * 1)) (vx (z + (t : ℂ) * 1)) t := by
    filter_upwards [hx_nhds] with t ht
    exact hasDerivAt_line_at ((hv_smooth.contDiffAt (hVN_open.mem_nhds ht)).differentiableAt (by simp))
  have hdy_a : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => u (z + (s : ℂ) * Complex.I)) (uy (z + (t : ℂ) * Complex.I)) t := by
    filter_upwards [hy_nhds] with t ht
    exact hasDerivAt_line_at ((hu_smooth.contDiffAt (hVN_open.mem_nhds ht)).differentiableAt (by simp))
  have hdy_b : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => v (z + (s : ℂ) * Complex.I)) (vy (z + (t : ℂ) * Complex.I)) t := by
    filter_upwards [hy_nhds] with t ht
    exact hasDerivAt_line_at ((hv_smooth.contDiffAt (hVN_open.mem_nhds ht)).differentiableAt (by simp))
  have hVx_eq : ∀ k : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ => V (z + (s : ℂ) * 1) k) (Vx V (z + (t : ℂ) * 1) k) t := by
    intro k
    filter_upwards with t
    have hd : DifferentiableAt ℝ (fun ζ => V ζ k) (z + (t : ℂ) * 1) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp _ (hV.differentiable (by simp)).differentiableAt)
    have hc := hasDerivAt_line_at (d := 1) hd
    have hproj : fderiv ℝ (fun ζ => V ζ k) (z + (t : ℂ) * 1) 1 = Vx V (z + (t : ℂ) * 1) k := by
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (z + (t : ℂ) * 1)
        ((hV.differentiable (by simp)).differentiableAt.hasFDerivAt)
      exact congrFun (congrArg DFunLike.coe h2.fderiv) 1
    rwa [hproj] at hc
  have hVy_eq : ∀ k : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ => V (z + (s : ℂ) * Complex.I) k) (Vy V (z + (t : ℂ) * Complex.I) k) t := by
    intro k
    filter_upwards with t
    have hd : DifferentiableAt ℝ (fun ζ => V ζ k) (z + (t : ℂ) * Complex.I) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp _ (hV.differentiable (by simp)).differentiableAt)
    have hc := hasDerivAt_line_at (d := Complex.I) hd
    have hproj : fderiv ℝ (fun ζ => V ζ k) (z + (t : ℂ) * Complex.I) Complex.I =
        Vy V (z + (t : ℂ) * Complex.I) k := by
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (z + (t : ℂ) * Complex.I)
        ((hV.differentiable (by simp)).differentiableAt.hasFDerivAt)
      exact congrFun (congrArg DFunLike.coe h2.fderiv) Complex.I
    rwa [hproj] at hc
  have hVxx_eq : ∀ k : Fin 3,
      HasDerivAt (fun s : ℝ => Vx V (z + (s : ℂ) * 1) k) (Vxx V z k) 0 := by
    intro k
    have hVxd : DifferentiableAt ℝ (Vx V) z :=
      (((hV.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable
        (by simp)).differentiableAt
    have hd : DifferentiableAt ℝ (fun ζ => Vx V ζ k) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp z hVxd
    have hc := hasDerivAt_line (d := 1) hd
    have hproj : fderiv ℝ (fun ζ => Vx V ζ k) z 1 = Vxx V z k := by
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hVxd.hasFDerivAt
      exact congrFun (congrArg DFunLike.coe h2.fderiv) 1
    rwa [hproj] at hc
  have hVyy_eq : ∀ k : Fin 3,
      HasDerivAt (fun s : ℝ => Vy V (z + (s : ℂ) * Complex.I) k) (Vyy V z k) 0 := by
    intro k
    have hVyd : DifferentiableAt ℝ (Vy V) z :=
      (((hV.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable
        (by simp)).differentiableAt
    have hd : DifferentiableAt ℝ (fun ζ => Vy V ζ k) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp z hVyd
    have hc := hasDerivAt_line (d := Complex.I) hd
    have hproj : fderiv ℝ (fun ζ => Vy V ζ k) z Complex.I = Vyy V z k := by
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hVyd.hasFDerivAt
      exact congrFun (congrArg DFunLike.coe h2.fderiv) Complex.I
    rwa [hproj] at hc
  have hmatch_x : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      V (z + (t : ℂ) * 1) 0 = 2 * u (z + (t : ℂ) * 1) / (1 + u (z + (t : ℂ) * 1) ^ 2 + v (z + (t : ℂ) * 1) ^ 2) ∧
      V (z + (t : ℂ) * 1) 1 = 2 * v (z + (t : ℂ) * 1) / (1 + u (z + (t : ℂ) * 1) ^ 2 + v (z + (t : ℂ) * 1) ^ 2) ∧
      V (z + (t : ℂ) * 1) 2 = (u (z + (t : ℂ) * 1) ^ 2 + v (z + (t : ℂ) * 1) ^ 2 - 1) /
        (1 + u (z + (t : ℂ) * 1) ^ 2 + v (z + (t : ℂ) * 1) ^ 2) := by
    filter_upwards [hx_nhds] with t ht
    have h := (invStereoN_stereoN (hnorm (z + (t : ℂ) * 1)) ht).symm
    have hnw : ‖stereoN (V (z + (t : ℂ) * 1))‖ ^ 2 = u (z + (t : ℂ) * 1) ^ 2 + v (z + (t : ℂ) * 1) ^ 2 := by
      rw [𝒯              , 𝒦                   ]; simp [u, v, w]; ring
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrArg (fun x : R3 => x 0) h
      rw [invStereoN_0, hnw, ← add_assoc] at h0; exact h0
    · have h1 := congrArg (fun x : R3 => x 1) h
      rw [invStereoN_1, hnw, ← add_assoc] at h1; exact h1
    · have h2 := congrArg (fun x : R3 => x 2) h
      rw [invStereoN_2, hnw, ← add_assoc] at h2; exact h2
  have hmatch_y : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      V (z + (t : ℂ) * Complex.I) 0 = 2 * u (z + (t : ℂ) * Complex.I) / (1 + u (z + (t : ℂ) * Complex.I) ^ 2 + v (z + (t : ℂ) * Complex.I) ^ 2) ∧
      V (z + (t : ℂ) * Complex.I) 1 = 2 * v (z + (t : ℂ) * Complex.I) / (1 + u (z + (t : ℂ) * Complex.I) ^ 2 + v (z + (t : ℂ) * Complex.I) ^ 2) ∧
      V (z + (t : ℂ) * Complex.I) 2 = (u (z + (t : ℂ) * Complex.I) ^ 2 + v (z + (t : ℂ) * Complex.I) ^ 2 - 1) /
        (1 + u (z + (t : ℂ) * Complex.I) ^ 2 + v (z + (t : ℂ) * Complex.I) ^ 2) := by
    filter_upwards [hy_nhds] with t ht
    have h := (invStereoN_stereoN (hnorm (z + (t : ℂ) * Complex.I)) ht).symm
    have hnw : ‖stereoN (V (z + (t : ℂ) * Complex.I))‖ ^ 2 = u (z + (t : ℂ) * Complex.I) ^ 2 + v (z + (t : ℂ) * Complex.I) ^ 2 := by
      rw [𝒯              , 𝒦                   ]; simp [u, v, w]; ring
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrArg (fun x : R3 => x 0) h
      rw [invStereoN_0, hnw, ← add_assoc] at h0; exact h0
    · have h1 := congrArg (fun x : R3 => x 1) h
      rw [invStereoN_1, hnw, ← add_assoc] at h1; exact h1
    · have h2 := congrArg (fun x : R3 => x 2) h
      rw [invStereoN_2, hnw, ← add_assoc] at h2; exact h2
  have h1x := invStereoN_deriv_1d hdx_a hdx_b (hasDerivAt_line hux_at) (hasDerivAt_line hvx_at)
    (hmatch_x.mono fun _ h => h.1) (hmatch_x.mono fun _ h => h.2.1) (hmatch_x.mono fun _ h => h.2.2)
    (hVx_eq 0) (hVx_eq 1) (hVx_eq 2) (hVxx_eq 0) (hVxx_eq 1) (hVxx_eq 2)
  have h1y := invStereoN_deriv_1d hdy_a hdy_b (hasDerivAt_line huy_at) (hasDerivAt_line hvy_at)
    (hmatch_y.mono fun _ h => h.1) (hmatch_y.mono fun _ h => h.2.1) (hmatch_y.mono fun _ h => h.2.2)
    (hVy_eq 0) (hVy_eq 1) (hVy_eq 2) (hVyy_eq 0) (hVyy_eq 1) (hVyy_eq 2)
  simp only [𝔲                  , zero_mul, add_zero] at h1x h1y
  set U0 := u z; set V0 := v z
  set Ux0 := ux z; set Vx0 := vx z
  set Uy0 := uy z; set Vy0 := vy z
  set Uxx0 := fderiv ℝ ux z 1; set Vxx0 := fderiv ℝ vx z 1
  set Uyy0 := fderiv ℝ uy z Complex.I; set Vyy0 := fderiv ℝ vy z Complex.I
  set D0 := 1 + U0 ^ 2 + V0 ^ 2
  have hD0_pos : 0 < D0 := by positivity
  have hD0_ne : D0 ≠ 0 := hD0_pos.ne'
  have hV0_coords : V z 0 = 2 * U0 / D0 ∧ V z 1 = 2 * V0 / D0 ∧ V z 2 = (U0 ^ 2 + V0 ^ 2 - 1) / D0 := by
    simpa [U0, V0, D0] using hmatch_x.self_of_nhds
  have hVx0 : Vx V z 0 = 2 * ((1 - U0 ^ 2 + V0 ^ 2) * Ux0 - 2 * U0 * V0 * Vx0) / D0 ^ 2 ∧
      Vx V z 1 = 2 * (-2 * U0 * V0 * Ux0 + (1 + U0 ^ 2 - V0 ^ 2) * Vx0) / D0 ^ 2 ∧
      Vx V z 2 = 4 * (U0 * Ux0 + V0 * Vx0) / D0 ^ 2 := ⟨h1x.1, h1x.2.1, h1x.2.2.1⟩
  have hVy0 : Vy V z 0 = 2 * ((1 - U0 ^ 2 + V0 ^ 2) * Uy0 - 2 * U0 * V0 * Vy0) / D0 ^ 2 ∧
      Vy V z 1 = 2 * (-2 * U0 * V0 * Uy0 + (1 + U0 ^ 2 - V0 ^ 2) * Vy0) / D0 ^ 2 ∧
      Vy V z 2 = 4 * (U0 * Uy0 + V0 * Vy0) / D0 ^ 2 := ⟨h1y.1, h1y.2.1, h1y.2.2.1⟩
  have hVx_sq : ‖Vx V z‖ ^ 2 = 4 * (Ux0 ^ 2 + Vx0 ^ 2) / D0 ^ 2 := by
    rw [norm_sq_R3, hVx0.1, hVx0.2.1, hVx0.2.2]; field_simp; ring
  have hVy_sq : ‖Vy V z‖ ^ 2 = 4 * (Uy0 ^ 2 + Vy0 ^ 2) / D0 ^ 2 := by
    rw [norm_sq_R3, hVy0.1, hVy0.2.1, hVy0.2.2]; field_simp; ring
  have hVxy_in : ⟪Vx V z, Vy V z⟫ = 4 * (Ux0 * Uy0 + Vx0 * Vy0) / D0 ^ 2 := by
    rw [inner_R3, hVx0.1, hVx0.2.1, hVx0.2.2, hVy0.1, hVy0.2.1, hVy0.2.2]; field_simp; ring
  have hdw_re : ∀ d : ℂ, (fderiv ℝ w z d).re = fderiv ℝ u z d := fun d => by
    have hw_d : DifferentiableAt ℝ w z := (hw_smooth.contDiffAt hnhds).differentiableAt (by simp)
    have h := (𝓈.hasFDerivAt.comp             z hw_d.hasFDerivAt).fderiv
    exact (congrFun (congrArg DFunLike.coe h) d).symm
  have hdw_im : ∀ d : ℂ, (fderiv ℝ w z d).im = fderiv ℝ v z d := fun d => by
    have hw_d : DifferentiableAt ℝ w z := (hw_smooth.contDiffAt hnhds).differentiableAt (by simp)
    have h := (𝓉.hasFDerivAt.comp             z hw_d.hasFDerivAt).fderiv
    exact (congrFun (congrArg DFunLike.coe h) d).symm
  have hnorm_w_eq : 1 + ‖w z‖ ^ 2 = D0 := by
    rw [𝒯              , 𝒦                   ]; simp [D0, U0, V0, u, v]; ring
  have henergy_eq : ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2 =
      4 * (‖fderiv ℝ w z 1‖ ^ 2 + ‖fderiv ℝ w z Complex.I‖ ^ 2) / (1 + ‖w z‖ ^ 2) ^ 2 := by
    rw [hVx_sq, hVy_sq, hnorm_w_eq, 𝒯              , 𝒯              ,
      𝒦                   , 𝒦                   , hdw_re 1, hdw_im 1,
      hdw_re Complex.I, hdw_im Complex.I]
    change 4 * (Ux0 ^ 2 + Vx0 ^ 2) / D0 ^ 2 + 4 * (Uy0 ^ 2 + Vy0 ^ 2) / D0 ^ 2 =
      4 * (Ux0 * Ux0 + Vx0 * Vx0 + (Uy0 * Uy0 + Vy0 * Vy0)) / D0 ^ 2
    ring
  have hconf1 : Ux0 ^ 2 + Vx0 ^ 2 = Uy0 ^ 2 + Vy0 ^ 2 := by
    have h1 : ‖Vx V z‖ ^ 2 = ‖Vy V z‖ ^ 2 := by rw [(hconf z).1]
    rw [hVx_sq, hVy_sq] at h1
    have h2 := (div_left_inj' (pow_ne_zero 2 hD0_ne)).mp h1
    linarith
  have hconf2 : Ux0 * Uy0 + Vx0 * Vy0 = 0 := by
    have h1 : ⟪Vx V z, Vy V z⟫ = 0 := (hconf z).2
    rw [hVxy_in] at h1
    have h2 : 4 * (Ux0 * Uy0 + Vx0 * Vy0) = 0 := (div_eq_zero_iff.mp h1).resolve_right (pow_ne_zero 2 hD0_ne)
    linarith
  have hCR_or : (Ux0 = Vy0 ∧ Vx0 = -Uy0) ∨ (Ux0 = -Vy0 ∧ Vx0 = Uy0) :=
    conformal_real_or hconf1 hconf2
  have hq1 : Ux0 ^ 2 + Uy0 ^ 2 = Vx0 ^ 2 + Vy0 ^ 2 := by
    rcases hCR_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  have hq2 : Ux0 * Vx0 + Uy0 * Vy0 = 0 := by
    rcases hCR_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  have htau_u_V : (1 - U0 ^ 2 + V0 ^ 2) * V z 0 + (-2 * U0 * V0) * V z 1 + (2 * U0) * V z 2 = 0 := by
    rw [hV0_coords.1, hV0_coords.2.1, hV0_coords.2.2]; field_simp; ring
  have htau_v_V : (-2 * U0 * V0) * V z 0 + (1 + U0 ^ 2 - V0 ^ 2) * V z 1 + (2 * V0) * V z 2 = 0 := by
    rw [hV0_coords.1, hV0_coords.2.1, hV0_coords.2.2]; field_simp; ring
  have hpde0 : Vxx V z 0 + Vyy V z 0 = -(‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) * V z 0 := by
    have := congrArg (fun x : R3 => x 0) (hpde z); simp at this; linarith
  have hpde1 : Vxx V z 1 + Vyy V z 1 = -(‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) * V z 1 := by
    have := congrArg (fun x : R3 => x 1) (hpde z); simp at this; linarith
  have hpde2 : Vxx V z 2 + Vyy V z 2 = -(‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) * V z 2 := by
    have := congrArg (fun x : R3 => x 2) (hpde z); simp at this; linarith
  have hdot_u_zero : ((1 - U0 ^ 2 + V0 ^ 2) * Vxx V z 0 + (-2 * U0 * V0) * Vxx V z 1 + (2 * U0) * Vxx V z 2) +
      ((1 - U0 ^ 2 + V0 ^ 2) * Vyy V z 0 + (-2 * U0 * V0) * Vyy V z 1 + (2 * U0) * Vyy V z 2) = 0 := by
    calc _ = (1 - U0 ^ 2 + V0 ^ 2) * (Vxx V z 0 + Vyy V z 0) +
          (-2 * U0 * V0) * (Vxx V z 1 + Vyy V z 1) + (2 * U0) * (Vxx V z 2 + Vyy V z 2) := by ring
      _ = -(‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) *
          ((1 - U0 ^ 2 + V0 ^ 2) * V z 0 + (-2 * U0 * V0) * V z 1 + (2 * U0) * V z 2) := by
        rw [hpde0, hpde1, hpde2]; ring
      _ = 0 := by rw [htau_u_V, mul_zero]
  have hdot_v_zero : ((-2 * U0 * V0) * Vxx V z 0 + (1 + U0 ^ 2 - V0 ^ 2) * Vxx V z 1 + (2 * V0) * Vxx V z 2) +
      ((-2 * U0 * V0) * Vyy V z 0 + (1 + U0 ^ 2 - V0 ^ 2) * Vyy V z 1 + (2 * V0) * Vyy V z 2) = 0 := by
    calc _ = (-2 * U0 * V0) * (Vxx V z 0 + Vyy V z 0) +
          (1 + U0 ^ 2 - V0 ^ 2) * (Vxx V z 1 + Vyy V z 1) + (2 * V0) * (Vxx V z 2 + Vyy V z 2) := by ring
      _ = -(‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) *
          ((-2 * U0 * V0) * V z 0 + (1 + U0 ^ 2 - V0 ^ 2) * V z 1 + (2 * V0) * V z 2) := by
        rw [hpde0, hpde1, hpde2]; ring
      _ = 0 := by rw [htau_v_V, mul_zero]
  have hlap_u : Uxx0 + Uyy0 = 0 := by
    rw [h1x.2.2.2.1, h1y.2.2.2.1] at hdot_u_zero
    have hcancel : (U0 * (Ux0 ^ 2 - Vx0 ^ 2) + 2 * V0 * Ux0 * Vx0) +
        (U0 * (Uy0 ^ 2 - Vy0 ^ 2) + 2 * V0 * Uy0 * Vy0) = 0 := by
      have : (U0 * (Ux0 ^ 2 - Vx0 ^ 2) + 2 * V0 * Ux0 * Vx0) +
          (U0 * (Uy0 ^ 2 - Vy0 ^ 2) + 2 * V0 * Uy0 * Vy0) =
          U0 * ((Ux0 ^ 2 + Uy0 ^ 2) - (Vx0 ^ 2 + Vy0 ^ 2)) + 2 * V0 * (Ux0 * Vx0 + Uy0 * Vy0) := by ring
      rw [this, hq1, hq2]; ring
    have hdiv_add : 4 * (U0 * (Ux0 ^ 2 - Vx0 ^ 2) + 2 * V0 * Ux0 * Vx0) / (1 + U0 ^ 2 + V0 ^ 2) +
        4 * (U0 * (Uy0 ^ 2 - Vy0 ^ 2) + 2 * V0 * Uy0 * Vy0) / (1 + U0 ^ 2 + V0 ^ 2) = 0 := by
      rw [← add_div, ← mul_add, hcancel, mul_zero, zero_div]
    linarith
  have hlap_v : Vxx0 + Vyy0 = 0 := by
    rw [h1x.2.2.2.2, h1y.2.2.2.2] at hdot_v_zero
    have hcancel : (V0 * (Vx0 ^ 2 - Ux0 ^ 2) + 2 * U0 * Ux0 * Vx0) +
        (V0 * (Vy0 ^ 2 - Uy0 ^ 2) + 2 * U0 * Uy0 * Vy0) = 0 := by
      have : (V0 * (Vx0 ^ 2 - Ux0 ^ 2) + 2 * U0 * Ux0 * Vx0) +
          (V0 * (Vy0 ^ 2 - Uy0 ^ 2) + 2 * U0 * Uy0 * Vy0) =
          V0 * ((Vx0 ^ 2 + Vy0 ^ 2) - (Ux0 ^ 2 + Uy0 ^ 2)) + 2 * U0 * (Ux0 * Vx0 + Uy0 * Vy0) := by ring
      rw [this, hq1, hq2]; ring
    have hdiv_add : 4 * (V0 * (Vx0 ^ 2 - Ux0 ^ 2) + 2 * U0 * Ux0 * Vx0) / (1 + U0 ^ 2 + V0 ^ 2) +
        4 * (V0 * (Vy0 ^ 2 - Uy0 ^ 2) + 2 * U0 * Uy0 * Vy0) / (1 + U0 ^ 2 + V0 ^ 2) = 0 := by
      rw [← add_div, ← mul_add, hcancel, mul_zero, zero_div]
    linarith
  exact ⟨henergy_eq, hCR_or, hlap_u, hlap_v⟩

/-- Key PDE lemma in stereographic chart `V_N = {z | (V z) 2 ≠ 1}`:
if `V` is conformal and satisfies `ΔV + |∇V|² V = 0`, then on every open ball
`B ⊆ V_N`, either `w = stereoN ∘ V` is holomorphic on `B` or `star ∘ w` is holomorphic on `B`. -/
lemma stereoN_harmonic_and_conformal {V : ℂ → R3}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hnorm : ∀ z, ‖V z‖ = 1)
    (hpde : ∀ z, Vxx V z + Vyy V z + (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) • V z = 0)
    (hconf : ∀ z, ‖Vx V z‖ = ‖Vy V z‖ ∧ ⟪Vx V z, Vy V z⟫ = 0) :
    let VN : Set ℂ := {z : ℂ | V z 2 ≠ 1}
    let w : ℂ → ℂ := stereoN ∘ V
    IsOpen VN ∧
    ContDiffOn ℝ (⊤ : ℕ∞) w VN ∧
    (∀ z ∈ VN,
      ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2 =
        4 * (‖fderiv ℝ w z 1‖ ^ 2 + ‖fderiv ℝ w z Complex.I‖ ^ 2) / (1 + ‖w z‖ ^ 2) ^ 2) ∧
    (∀ z₀ r, 0 < r → ball z₀ r ⊆ VN →
      DifferentiableOn ℂ w (ball z₀ r) ∨ DifferentiableOn ℂ (star ∘ w) (ball z₀ r)) := by
  intro VN w
  have hVN_open : IsOpen VN :=
    isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hV.continuous)
  have hw_smooth : ContDiffOn ℝ (⊤ : ℕ∞) w VN :=
    contDiffOn_stereoN.comp hV.contDiffOn (fun z hz => hz)
  have hu_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (w z).re) VN :=
    𝓈.contDiff.comp_contDiffOn             hw_smooth
  have hv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (w z).im) VN :=
    𝓉.contDiff.comp_contDiffOn             hw_smooth
  let u : ℂ → ℝ := fun z => (w z).re
  let v : ℂ → ℝ := fun z => (w z).im
  let ux : ℂ → ℝ := fun z => fderiv ℝ u z 1
  let uy : ℂ → ℝ := fun z => fderiv ℝ u z Complex.I
  let vx : ℂ → ℝ := fun z => fderiv ℝ v z 1
  let vy : ℂ → ℝ := fun z => fderiv ℝ v z Complex.I
  have hpt := fun z (hz : z ∈ VN) => stereoN_pointwise_pde hV hnorm hpde hconf hz
  refine ⟨hVN_open, hw_smooth, fun z hz => (hpt z hz).1, ?_⟩
  let g : ℂ → ℂ := fun z => ⟨ux z + vy z, vx z - uy z⟩
  let h : ℂ → ℂ := fun z => ⟨ux z - vy z, -(vx z + uy z)⟩
  have hg_hol : DifferentiableOn ℂ g VN := by
    intro z hz
    have hnhds : VN ∈ 𝓝 z := hVN_open.mem_nhds hz
    have hux_d : DifferentiableAt ℝ ux z :=
      (((hu_smooth.contDiffAt hnhds).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num)
    have huy_d : DifferentiableAt ℝ uy z :=
      (((hu_smooth.contDiffAt hnhds).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num)
    have hvx_d : DifferentiableAt ℝ vx z :=
      (((hv_smooth.contDiffAt hnhds).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num)
    have hvy_d : DifferentiableAt ℝ vy z :=
      (((hv_smooth.contDiffAt hnhds).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num)
    have hg_eq : g = fun ζ => 𝒥                 (ux ζ + vy ζ) + Complex.I • 𝒥                 (vx ζ - uy ζ) := by
      funext ζ; apply 𝒪           <;> simp [g]
    have hdg : DifferentiableAt ℝ g z := by
      rw [hg_eq]
      exact (𝒥.differentiableAt.comp                 z (hux_d.add hvy_d)).add
        ((𝒥.differentiableAt.comp                 z (hvx_d.sub huy_d)).const_smul Complex.I)
    have hfderiv_g : ∀ d : ℂ, fderiv ℝ g z d =
        ⟨fderiv ℝ ux z d + fderiv ℝ vy z d, fderiv ℝ vx z d - fderiv ℝ uy z d⟩ := by
      intro d
      have h1 : HasFDerivAt g (𝒥.comp                 (fderiv ℝ ux z + fderiv ℝ vy z) +
          Complex.I • 𝒥.comp                 (fderiv ℝ vx z - fderiv ℝ uy z)) z := by
        rw [hg_eq]
        exact (𝒥.hasFDerivAt.comp                 z (hux_d.hasFDerivAt.add hvy_d.hasFDerivAt)).add
          ((𝒥.hasFDerivAt.comp                 z (hvx_d.hasFDerivAt.sub huy_d.hasFDerivAt)).const_smul Complex.I)
      rw [h1.fderiv]
      apply 𝒪           <;> simp
    have hsymm_u : fderiv ℝ ux z Complex.I = fderiv ℝ uy z 1 :=
      mixed_fderiv_symm ((hu_smooth.contDiffAt hnhds).of_le (WithTop.coe_le_coe.mpr le_top)) 1 Complex.I
    have hsymm_v : fderiv ℝ vx z Complex.I = fderiv ℝ vy z 1 :=
      mixed_fderiv_symm ((hv_smooth.contDiffAt hnhds).of_le (WithTop.coe_le_coe.mpr le_top)) 1 Complex.I
    have hlap := (hpt z hz).2.2
    have hCR : fderiv ℝ g z Complex.I = Complex.I * fderiv ℝ g z 1 := by
      rw [hfderiv_g Complex.I, hfderiv_g 1]
      apply 𝒪          
      · simp only [𝒸             , 𝒱           , 𝒲           , zero_mul, one_mul, zero_sub]
        linarith [hsymm_u, hlap.2]
      · simp only [𝒹             , 𝒱           , 𝒲           , zero_mul, one_mul, zero_add]
        linarith [hsymm_v, hlap.1]
    exact (hasDerivAt_of_fderiv_I hdg hCR).differentiableAt.differentiableWithinAt
  have hh_hol : DifferentiableOn ℂ h VN := by
    intro z hz
    have hnhds : VN ∈ 𝓝 z := hVN_open.mem_nhds hz
    have hux_d : DifferentiableAt ℝ ux z :=
      (((hu_smooth.contDiffAt hnhds).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num)
    have huy_d : DifferentiableAt ℝ uy z :=
      (((hu_smooth.contDiffAt hnhds).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num)
    have hvx_d : DifferentiableAt ℝ vx z :=
      (((hv_smooth.contDiffAt hnhds).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num)
    have hvy_d : DifferentiableAt ℝ vy z :=
      (((hv_smooth.contDiffAt hnhds).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num)
    have hh_eq : h = fun ζ => 𝒥                 (ux ζ - vy ζ) + Complex.I • 𝒥                 (-(vx ζ + uy ζ)) := by
      funext ζ; apply 𝒪           <;> simp [h]
    have hdh : DifferentiableAt ℝ h z := by
      rw [hh_eq]
      exact (𝒥.differentiableAt.comp                 z (hux_d.sub hvy_d)).add
        ((𝒥.differentiableAt.comp                 z (hvx_d.add huy_d).neg).const_smul Complex.I)
    have hfderiv_h : ∀ d : ℂ, fderiv ℝ h z d =
        ⟨fderiv ℝ ux z d - fderiv ℝ vy z d, -(fderiv ℝ vx z d + fderiv ℝ uy z d)⟩ := by
      intro d
      have h1 : HasFDerivAt h (𝒥.comp                 (fderiv ℝ ux z - fderiv ℝ vy z) +
          Complex.I • 𝒥.comp                 (-(fderiv ℝ vx z + fderiv ℝ uy z))) z := by
        rw [hh_eq]
        exact (𝒥.hasFDerivAt.comp                 z (hux_d.hasFDerivAt.sub hvy_d.hasFDerivAt)).add
          ((𝒥.hasFDerivAt.comp                 z (hvx_d.hasFDerivAt.add huy_d.hasFDerivAt).neg).const_smul Complex.I)
      rw [h1.fderiv]
      apply 𝒪           <;> simp
    have hsymm_u : fderiv ℝ ux z Complex.I = fderiv ℝ uy z 1 :=
      mixed_fderiv_symm ((hu_smooth.contDiffAt hnhds).of_le (WithTop.coe_le_coe.mpr le_top)) 1 Complex.I
    have hsymm_v : fderiv ℝ vx z Complex.I = fderiv ℝ vy z 1 :=
      mixed_fderiv_symm ((hv_smooth.contDiffAt hnhds).of_le (WithTop.coe_le_coe.mpr le_top)) 1 Complex.I
    have hlap := (hpt z hz).2.2
    have hCR : fderiv ℝ h z Complex.I = Complex.I * fderiv ℝ h z 1 := by
      rw [hfderiv_h Complex.I, hfderiv_h 1]
      apply 𝒪          
      · simp only [𝒸             , 𝒱           , 𝒲           , zero_mul, one_mul, zero_sub]
        linarith [hsymm_u, hlap.2]
      · simp only [𝒹             , 𝒱           , 𝒲           , zero_mul, one_mul, zero_add]
        linarith [hsymm_v, hlap.1]
    exact (hasDerivAt_of_fderiv_I hdh hCR).differentiableAt.differentiableWithinAt
  intro z₀ r hr hB
  have hg_an : AnalyticOnNhd ℂ g (ball z₀ r) := (hg_hol.mono hB).analyticOnNhd isOpen_ball
  have hh_an : AnalyticOnNhd ℂ h (ball z₀ r) := (hh_hol.mono hB).analyticOnNhd isOpen_ball
  have hmul : EqOn (g * h) 0 (ball z₀ r) := by
    intro z hz
    simp only [Pi.mul_apply, Pi.zero_apply]
    rcases (hpt z (hB hz)).2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hh0 : h z = 0 := by apply 𝒪           <;> simp [h] <;> linarith
      rw [hh0, mul_zero]
    · have hg0 : g z = 0 := by apply 𝒪           <;> simp [g] <;> linarith
      rw [hg0, zero_mul]
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero hg_an hh_an hmul (convex_ball z₀ r).isPreconnected
    with hg0 | hh0
  · right
    intro z hz
    have hw_d : DifferentiableAt ℝ w z := (hw_smooth.contDiffAt (hVN_open.mem_nhds (hB hz))).differentiableAt (by simp)
    have hconj_d : DifferentiableAt ℝ (star ∘ w) z :=
      𝒩.differentiableAt.comp               z hw_d
    have hdw_re : ∀ d : ℂ, (fderiv ℝ w z d).re = fderiv ℝ u z d := fun d => by
      have h := (𝓈.hasFDerivAt.comp             z hw_d.hasFDerivAt).fderiv
      exact (congrFun (congrArg DFunLike.coe h) d).symm
    have hdw_im : ∀ d : ℂ, (fderiv ℝ w z d).im = fderiv ℝ v z d := fun d => by
      have h := (𝓉.hasFDerivAt.comp             z hw_d.hasFDerivAt).fderiv
      exact (congrFun (congrArg DFunLike.coe h) d).symm
    have hfg : ∀ d : ℂ, fderiv ℝ (star ∘ w) z d = star (fderiv ℝ w z d) := fun d => by
      have h := (𝒩.toContinuousLinearMap.hasFDerivAt.comp               z hw_d.hasFDerivAt).fderiv
      exact congrFun (congrArg DFunLike.coe h) d
    have hg_z : g z = 0 := hg0 z hz
    have h1 : ux z + vy z = 0 := congrArg 𝓵          hg_z
    have h2 : vx z - uy z = 0 := congrArg 𝓶          hg_z
    have hCR : fderiv ℝ (star ∘ w) z Complex.I = Complex.I * fderiv ℝ (star ∘ w) z 1 := by
      rw [hfg Complex.I, hfg 1]
      apply 𝒪          
      · simp only [𝓅               , 𝓼              , 𝒸             , 𝒱           , 𝒲           ,
          zero_mul, one_mul, zero_sub, 𝓽              , neg_neg, hdw_re, hdw_im]
        change uy z = vx z; linarith
      · simp only [𝓅               , 𝓽              , 𝒹             , 𝒱           , 𝒲           ,
          zero_mul, one_mul, zero_add, 𝓼              , hdw_re, hdw_im]
        change -vy z = ux z; linarith
    exact (hasDerivAt_of_fderiv_I hconj_d hCR).differentiableAt.differentiableWithinAt
  · left
    intro z hz
    have hw_d : DifferentiableAt ℝ w z := (hw_smooth.contDiffAt (hVN_open.mem_nhds (hB hz))).differentiableAt (by simp)
    have hdw_re : ∀ d : ℂ, (fderiv ℝ w z d).re = fderiv ℝ u z d := fun d => by
      have h := (𝓈.hasFDerivAt.comp             z hw_d.hasFDerivAt).fderiv
      exact (congrFun (congrArg DFunLike.coe h) d).symm
    have hdw_im : ∀ d : ℂ, (fderiv ℝ w z d).im = fderiv ℝ v z d := fun d => by
      have h := (𝓉.hasFDerivAt.comp             z hw_d.hasFDerivAt).fderiv
      exact (congrFun (congrArg DFunLike.coe h) d).symm
    have hh_z : h z = 0 := hh0 z hz
    have h1 : ux z - vy z = 0 := congrArg 𝓵          hh_z
    have h2 : -(vx z + uy z) = 0 := congrArg 𝓶          hh_z
    have hCR : fderiv ℝ w z Complex.I = Complex.I * fderiv ℝ w z 1 := by
      apply 𝒪          
      · simp only [𝒸             , 𝒱           , 𝒲           , zero_mul, one_mul, zero_sub, hdw_re, hdw_im]
        change uy z = -vx z; linarith
      · simp only [𝒹             , 𝒱           , 𝒲           , zero_mul, one_mul, zero_add, hdw_re, hdw_im]
        change vy z = ux z; linarith
    exact (hasDerivAt_of_fderiv_I hw_d hCR).differentiableAt.differentiableWithinAt


/-! ### Section 4: Householder reflections, symmetries, and global holomorphicity trichotomy -/

/-- Householder reflection in `R3` mapping a unit vector `u` to a unit vector `v`. -/
noncomputable def householder (u v : R3) (_hu : ‖u‖ = 1) (_hv : ‖v‖ = 1) : R3 ≃ₗᵢ[ℝ] R3 :=
  if h : u = v then LinearIsometryEquiv.refl ℝ R3
  else
    let w : R3 := u - v
    have hw1 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hw : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hw1
    let f : R3 → R3 := fun x => x - (2 * ⟪x, w⟫ / ‖w‖ ^ 2) • w
    have hinv : ∀ x, f (f x) = x := fun x => by
      have hin : ⟪f x, w⟫ = -⟪x, w⟫ := by
        simp only [f, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        field_simp; ring
      simp only [f, hin]
      have : (2 * -⟪x, w⟫ / ‖w‖ ^ 2) • w = -((2 * ⟪x, w⟫ / ‖w‖ ^ 2) • w) := by
        rw [← neg_smul]; congr 1; ring
      rw [this, sub_neg_eq_add, sub_add_cancel]
    { toFun := f
      invFun := f
      map_add' := fun x y => by
        simp only [f, inner_add_left]
        have : (2 * (⟪x, w⟫ + ⟪y, w⟫) / ‖w‖ ^ 2) • w =
            (2 * ⟪x, w⟫ / ‖w‖ ^ 2) • w + (2 * ⟪y, w⟫ / ‖w‖ ^ 2) • w := by
          rw [← add_smul]; congr 1; ring
        rw [this]; abel
      map_smul' := fun r x => by
        simp only [f, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_sub, smul_smul]
        congr 2; ring
      left_inv := hinv
      right_inv := hinv
      norm_map' := fun x => by
        change ‖f x‖ = ‖x‖
        have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
          simp only [f, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm w x]
          rw [real_inner_self_eq_norm_sq]
          field_simp; ring
        nlinarith [norm_nonneg (f x), norm_nonneg x] }

lemma householder_apply_eq (u v : R3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    householder u v hu hv u = v := by
  unfold householder
  split_ifs with h
  · exact h
  · simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hw_sq : ‖u - v‖ ^ 2 = 2 * (1 - ⟪u, v⟫) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm v u]
      ring
    have hin : ⟪u, u - v⟫ = 1 - ⟪u, v⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow]
    have hne : ‖u - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    have hcoef : 2 * ⟪u, u - v⟫ / ‖u - v‖ ^ 2 = 1 := by
      rw [hin, hw_sq]; rw [hw_sq] at hne; exact div_self hne
    rw [hcoef, one_smul, sub_sub_cancel]

/-- Cross product in `R3`. -/
noncomputable def crossR3 (a b : R3) : R3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma crossR3_inner_left (a b : R3) : ⟪crossR3 a b, a⟫ = 0 := by
  rw [inner_R3]; simp [crossR3]; ring

lemma crossR3_inner_right (a b : R3) : ⟪crossR3 a b, b⟫ = 0 := by
  rw [inner_R3]; simp [crossR3]; ring

lemma crossR3_norm_sq (a b : R3) : ‖crossR3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [norm_sq_R3, norm_sq_R3, norm_sq_R3, inner_R3]; simp [crossR3]; ring

/-- Given any two unit vectors `q₀, q₁ ∈ S²`, there exists a unit vector `p ∈ S²` orthogonal to both. -/
lemma exists_unit_ortho_two (q₀ q₁ : R3) (hq₀ : ‖q₀‖ = 1) (hq₁ : ‖q₁‖ = 1) :
    ∃ p : R3, ‖p‖ = 1 ∧ ⟪p, q₀⟫ = 0 ∧ ⟪p, q₁⟫ = 0 := by
  by_cases hc : crossR3 q₀ q₁ ≠ 0
  · refine ⟨‖crossR3 q₀ q₁‖⁻¹ • crossR3 q₀ q₁, ?_, ?_, ?_⟩
    · rw [norm_smul, 𝒽                   (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
    · rw [inner_smul_left, crossR3_inner_left, mul_zero]
    · rw [inner_smul_left, crossR3_inner_right, mul_zero]
  · push Not at hc
    have hcol : ⟪q₀, q₁⟫ ^ 2 = 1 := by
      have h := crossR3_norm_sq q₀ q₁
      rw [hc, norm_zero, zero_pow two_ne_zero, hq₀, hq₁] at h
      linarith
    have hpm : q₁ = q₀ ∨ q₁ = -q₀ := by
      rcases sq_eq_one_iff.mp hcol with h1 | h1
      · left
        have hsq : ‖q₁ - q₀‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hq₀, hq₁,
            real_inner_comm q₀ q₁, h1]
          ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      · right
        have hsq : ‖q₁ + q₀‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hq₀, hq₁,
            real_inner_comm q₀ q₁, h1]
          ring
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    let e0 : R3 := EuclideanSpace.single 0 1
    let e1 : R3 := EuclideanSpace.single 1 1
    have hne : crossR3 q₀ e0 ≠ 0 ∨ crossR3 q₀ e1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have h0 : ‖crossR3 q₀ e0‖ ^ 2 = 0 := by rw [hboth.1]; simp
      have h1 : ‖crossR3 q₀ e1‖ ^ 2 = 0 := by rw [hboth.2]; simp
      rw [crossR3_norm_sq, hq₀] at h0 h1
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have he1 : ‖e1‖ = 1 := by simp [e1]
      have hi0 : ⟪q₀, e0⟫ = q₀ 0 := by rw [inner_R3]; simp [e0]
      have hi1 : ⟪q₀, e1⟫ = q₀ 1 := by rw [inner_R3]; simp [e1]
      rw [he0, hi0] at h0; rw [he1, hi1] at h1
      have hsum := norm_sq_R3 q₀
      rw [hq₀] at hsum
      nlinarith [sq_nonneg (q₀ 2)]
    rcases hne with hne0 | hne1
    · refine ⟨‖crossR3 q₀ e0‖⁻¹ • crossR3 q₀ e0, ?_, ?_, ?_⟩
      · rw [norm_smul, 𝒽                   (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne0)]
      · rw [inner_smul_left, crossR3_inner_left, mul_zero]
      · rcases hpm with rfl | rfl
        · rw [inner_smul_left, crossR3_inner_left, mul_zero]
        · rw [inner_neg_right, inner_smul_left, crossR3_inner_left, mul_zero, neg_zero]
    · refine ⟨‖crossR3 q₀ e1‖⁻¹ • crossR3 q₀ e1, ?_, ?_, ?_⟩
      · rw [norm_smul, 𝒽                   (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne1)]
      · rw [inner_smul_left, crossR3_inner_left, mul_zero]
      · rcases hpm with rfl | rfl
        · rw [inner_smul_left, crossR3_inner_left, mul_zero]
        · rw [inner_neg_right, inner_smul_left, crossR3_inner_left, mul_zero, neg_zero]

/-- Bundle of hypotheses for a finite-energy harmonic map `V : ℂ → S²`. -/
structure IsHarmonicMapS2 (V : ℂ → R3) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) V
  norm_eq_one : ∀ z, ‖V z‖ = 1
  pde : ∀ z, Vxx V z + Vyy V z + (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) • V z = 0
  finite_energy : Integrable (fun z : ℂ => ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) volume

/-- A non-constant map `V : ℂ → S²` that is holomorphic in both stereographic charts. -/
structure IsHoloSphereMap (V : ℂ → R3) : Prop where
  holN : DifferentiableOn ℂ (stereoN ∘ V) {z : ℂ | V z 2 ≠ 1}
  holS : DifferentiableOn ℂ (stereoS ∘ V) {z : ℂ | V z 2 ≠ -1}
  nonconst : ∀ z, ∃ᶠ ζ in 𝓝 z, V ζ ≠ V z

lemma IsHarmonicMapS2.comp_isometry {V : ℂ → R3} (h : IsHarmonicMapS2 V) (R : R3 ≃ₗᵢ[ℝ] R3) :
    IsHarmonicMapS2 (R ∘ V) ∧
    (∀ z, ‖Vx (R ∘ V) z‖ ^ 2 + ‖Vy (R ∘ V) z‖ ^ 2 = ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) := by
  obtain ⟨h1, h2, hVx, hVy, h5⟩ := isometry_comp_preserves R h.smooth h.norm_eq_one h.pde
  have he : ∀ z, ‖Vx (R ∘ V) z‖ ^ 2 + ‖Vy (R ∘ V) z‖ ^ 2 = ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2 := fun z => by
    rw [hVx, hVy, R.norm_map, R.norm_map]
  refine ⟨⟨h1, h2, h5, ?_⟩, he⟩
  simpa only [he] using h.finite_energy

lemma conj_measurePreserving : MeasurePreserving (fun z : ℂ => star z) volume volume := by
  have h1 : MeasurePreserving 𝓠                               volume volume :=
    𝔬                                        
  have h2 : MeasurePreserving (fun p : ℝ × ℝ => (p.1, -p.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hcomp := (h1.symm.comp h2).comp h1
  convert hcomp using 1
  funext z
  apply 𝒪           <;> simp [𝓠                              ]

lemma IsHarmonicMapS2.comp_conj {V : ℂ → R3} (h : IsHarmonicMapS2 V) :
    IsHarmonicMapS2 (fun z => V (star z)) ∧
    (∀ z, ‖Vx (fun ζ => V (star ζ)) z‖ ^ 2 + ‖Vy (fun ζ => V (star ζ)) z‖ ^ 2 =
      ‖Vx V (star z)‖ ^ 2 + ‖Vy V (star z)‖ ^ 2) ∧
    ∫ z : ℂ, (‖Vx (fun ζ => V (star ζ)) z‖ ^ 2 + ‖Vy (fun ζ => V (star ζ)) z‖ ^ 2) =
      ∫ z : ℂ, (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) := by
  let Vc : ℂ → R3 := fun z => V (star z)
  have hVc : ContDiff ℝ (⊤ : ℕ∞) Vc := h.smooth.comp 𝒩.contDiff              
  have hVx : ∀ z, Vx Vc z = Vx V (star z) := fun z => by
    unfold Vx
    have h1 := ((h.smooth.differentiable (by simp)).differentiableAt (x := star z)).hasFDerivAt.comp
      z 𝒩.toContinuousLinearMap.hasFDerivAt              
    have h2 : fderiv ℝ Vc z 1 = fderiv ℝ V (star z) (𝒩               1) :=
      congrFun (congrArg DFunLike.coe h1.fderiv) 1
    simpa using h2
  have hVy : ∀ z, Vy Vc z = -Vy V (star z) := fun z => by
    unfold Vy
    have h1 := ((h.smooth.differentiable (by simp)).differentiableAt (x := star z)).hasFDerivAt.comp
      z 𝒩.toContinuousLinearMap.hasFDerivAt              
    have h2 : fderiv ℝ Vc z Complex.I = fderiv ℝ V (star z) (𝒩               Complex.I) :=
      congrFun (congrArg DFunLike.coe h1.fderiv) Complex.I
    have hI : 𝒩               Complex.I = -Complex.I := by simp
    rw [hI, map_neg] at h2
    exact h2
  have hVxx : ∀ z, Vxx Vc z = Vxx V (star z) := fun z => by
    unfold Vxx
    rw [show Vx Vc = fun ζ => Vx V (star ζ) from funext hVx]
    have hd : DifferentiableAt ℝ (Vx V) (star z) :=
      (((h.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable
        (by simp)).differentiableAt
    have h1 := hd.hasFDerivAt.comp z 𝒩.toContinuousLinearMap.hasFDerivAt              
    have h2 : fderiv ℝ (fun ζ => Vx V (star ζ)) z 1 = fderiv ℝ (Vx V) (star z) (𝒩               1) :=
      congrFun (congrArg DFunLike.coe h1.fderiv) 1
    simpa using h2
  have hVyy : ∀ z, Vyy Vc z = Vyy V (star z) := fun z => by
    unfold Vyy
    rw [show Vy Vc = fun ζ => -(Vy V (star ζ)) from funext hVy]
    have hd : DifferentiableAt ℝ (Vy V) (star z) :=
      (((h.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable
        (by simp)).differentiableAt
    have h1 := (hd.hasFDerivAt.comp z 𝒩.toContinuousLinearMap.hasFDerivAt              ).neg
    have h2 : fderiv ℝ (fun ζ => -Vy V (star ζ)) z Complex.I =
        -(fderiv ℝ (Vy V) (star z) (𝒩               Complex.I)) :=
      congrFun (congrArg DFunLike.coe h1.fderiv) Complex.I
    have hI : 𝒩               Complex.I = -Complex.I := by simp
    rw [hI, map_neg, neg_neg] at h2
    exact h2
  have he : ∀ z, ‖Vx Vc z‖ ^ 2 + ‖Vy Vc z‖ ^ 2 = ‖Vx V (star z)‖ ^ 2 + ‖Vy V (star z)‖ ^ 2 := fun z => by
    rw [hVx, hVy, norm_neg]
  have hemb : MeasurableEmbedding (fun z : ℂ => star z) :=
    𝒩.toHomeomorph.measurableEmbedding              
  have hint : Integrable (fun z : ℂ => ‖Vx Vc z‖ ^ 2 + ‖Vy Vc z‖ ^ 2) volume := by
    simp_rw [he]
    exact (conj_measurePreserving.integrable_comp_emb hemb).mpr h.finite_energy
  have hint_eq : ∫ z : ℂ, (‖Vx Vc z‖ ^ 2 + ‖Vy Vc z‖ ^ 2) =
      ∫ z : ℂ, (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) := by
    simp_rw [he]
    exact conj_measurePreserving.integral_comp hemb (fun z => ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2)
  refine ⟨⟨hVc, fun z => h.norm_eq_one (star z), fun z => ?_, hint⟩, he, hint_eq⟩
  rw [hVxx z, hVyy z, he z]
  exact h.pde (star z)

/-- If `f` and `star ∘ f` are both complex differentiable on an open ball, `f` is constant on the ball. -/
lemma const_of_hol_and_antihol {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (h1 : DifferentiableOn ℂ f (ball z₀ r))
    (h2 : DifferentiableOn ℂ (star ∘ f) (ball z₀ r)) :
    ∀ z ∈ ball z₀ r, f z = f z₀ := by
  have hd0 : ∀ z ∈ ball z₀ r, fderiv ℝ f z = 0 := by
    intro z hz
    have hf1 : HasDerivAt f (deriv f z) z := (h1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hf2 : HasDerivAt (star ∘ f) (deriv (star ∘ f) z) z :=
      (h2.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hr1 : DifferentiableAt ℝ f z := hf1.differentiableAt.restrictScalars ℝ
    have hI1 : fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1 := by
      have hfd := hf1.hasFDerivAt.restrictScalars ℝ
      rw [hfd.fderiv]; simp
    have hI2 : star (fderiv ℝ f z Complex.I) = Complex.I * star (fderiv ℝ f z 1) := by
      have hfd := hf2.hasFDerivAt.restrictScalars ℝ
      have hcomp := 𝒩.toContinuousLinearMap.hasFDerivAt.comp               z hr1.hasFDerivAt
      have heq := hcomp.unique hfd
      have h1' : star (fderiv ℝ f z 1) = (1 : ℂ) * deriv (star ∘ f) z := by
        simpa using congrFun (congrArg DFunLike.coe heq) 1
      have hI' : star (fderiv ℝ f z Complex.I) = Complex.I * deriv (star ∘ f) z := by
        simpa using congrFun (congrArg DFunLike.coe heq) Complex.I
      rw [hI', ← one_mul (deriv (star ∘ f) z), ← h1']
    have h0_1 : fderiv ℝ f z 1 = 0 := by
      rw [hI1] at hI2
      simp only [star_mul', 𝓅               , 𝓿             ] at hI2
      have : (2 : ℂ) * Complex.I * (starRingEnd ℂ) (fderiv ℝ f z 1) = 0 := by
        linear_combination -hI2
      have hst : (starRingEnd ℂ) (fderiv ℝ f z 1) = 0 :=
        (mul_eq_zero.mp this).resolve_left (by simp)
      simpa using congrArg (starRingEnd ℂ) hst
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply 𝒪           <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, hI1, h0_1]; simp
  intro z hz
  have hdiff : DifferentiableOn ℝ f (ball z₀ r) := h1.restrictScalars ℝ
  have hfd_w : ∀ x ∈ ball z₀ r, fderivWithin ℝ f (ball z₀ r) x = 0 := fun x hx => by
    rw [fderivWithin_of_isOpen isOpen_ball hx, hd0 x hx]
  by_cases hr : 0 < r
  · exact (convex_ball z₀ r).is_const_of_fderivWithin_eq_zero hdiff hfd_w hz (mem_ball_self hr)
  · simp [ball_eq_empty.mpr (not_lt.mp hr)] at hz

/-- If `star ∘ f` is complex differentiable on `s`, then `f ∘ star` is complex differentiable on `star ⁻¹' s`. -/
lemma differentiableOn_comp_star_of_star_comp {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ (star ∘ f) s) :
    DifferentiableOn ℂ (f ∘ star) (star ⁻¹' s) := by
  intro z hz
  have hda : DifferentiableAt ℂ (star ∘ f) (star z) :=
    hf.differentiableAt (hs.mem_nhds hz)
  have hreal : DifferentiableAt ℝ (f ∘ star) z := by
    have h1 : f ∘ star = (star : ℂ → ℂ) ∘ (star ∘ f) ∘ (star : ℂ → ℂ) := by
      funext ζ; simp
    rw [h1]
    exact 𝒩.differentiableAt.comp               z
      ((hda.restrictScalars ℝ).comp z 𝒩.differentiableAt              )
  have hCR : fderiv ℝ (f ∘ star) z Complex.I = Complex.I * fderiv ℝ (f ∘ star) z 1 := by
    have h1 : f ∘ star = 𝒩               ∘ (star ∘ f) ∘ 𝒩               := by
      funext ζ; simp
    have hd_inner : HasFDerivAt (star ∘ f)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (star ∘ f) (star z))).restrictScalars ℝ) (star z) :=
      hda.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hcomp := (𝒩.toContinuousLinearMap.hasFDerivAt.comp               (star z) hd_inner).comp z
      𝒩.toContinuousLinearMap.hasFDerivAt              
    have hfd : fderiv ℝ (f ∘ star) z =
        (𝒩.toContinuousLinearMap.comp              
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (star ∘ f) (star z))).restrictScalars ℝ)).comp
          𝒩.toContinuousLinearMap               := by
      rw [h1]; exact hcomp.fderiv
    have hval1 : fderiv ℝ (f ∘ star) z 1 = star (deriv (star ∘ f) (star z)) := by
      rw [hfd]; simp
    have hvalI : fderiv ℝ (f ∘ star) z Complex.I = star ((-Complex.I) * deriv (star ∘ f) (star z)) := by
      rw [hfd]; simp
    rw [hval1, hvalI]
    simp only [star_mul', 𝓅               , map_neg, 𝓿             , neg_neg]
  exact (hasDerivAt_of_fderiv_I hreal hCR).differentiableAt.differentiableWithinAt

/-- Global trichotomy: every finite-energy harmonic map `V : ℂ → S²` is either constant,
globally holomorphic (`IsHoloSphereMap V`), or globally antiholomorphic (`IsHoloSphereMap (V ∘ star)`). -/
lemma global_trichotomy {V : ℂ → R3} (h : IsHarmonicMapS2 V) :
    (∀ z, Vx V z = 0 ∧ Vy V z = 0) ∨ IsHoloSphereMap V ∨ IsHoloSphereMap (fun z => V (star z)) := by
  have hΦ : ∀ z, hopfDiff V z = 0 := hopfDiff_eq_zero h.smooth h.norm_eq_one h.pde h.finite_energy
  have hconf : ∀ z, ‖Vx V z‖ = ‖Vy V z‖ ∧ ⟪Vx V z, Vy V z⟫ = 0 := conformal_of_hopfDiff_eq_zero hΦ
  have hN := stereoN_harmonic_and_conformal h.smooth h.norm_eq_one h.pde hconf
  have hR := h.comp_isometry reflectZ
  have hconfS : ∀ z, ‖Vx (reflectZ ∘ V) z‖ = ‖Vy (reflectZ ∘ V) z‖ ∧ ⟪Vx (reflectZ ∘ V) z, Vy (reflectZ ∘ V) z⟫ = 0 :=
    conformal_of_hopfDiff_eq_zero (hopfDiff_eq_zero hR.1.smooth hR.1.norm_eq_one hR.1.pde hR.1.finite_energy)
  have hS := stereoN_harmonic_and_conformal hR.1.smooth hR.1.norm_eq_one hR.1.pde hconfS
  set VN : Set ℂ := {z : ℂ | V z 2 ≠ 1}
  set VS : Set ℂ := {z : ℂ | V z 2 ≠ -1}
  have hVN_open : IsOpen VN := hN.1
  have hVS_eq : {z : ℂ | (reflectZ ∘ V) z 2 ≠ 1} = VS := by
    ext z; simp only [mem_ofPred_eq, 𝓋                  , reflectZ, VS,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    change -V z 2 ≠ 1 ↔ V z 2 ≠ -1
    constructor <;> intro hz h' <;> apply hz <;> linarith
  have hVS_open : IsOpen VS := by rw [← hVS_eq]; exact hS.1
  have hcover : ∀ z : ℂ, z ∈ VN ∨ z ∈ VS := fun z => by
    by_cases h2 : V z 2 = 1
    · right; simp only [VS, mem_ofPred_eq, h2]; norm_num
    · left; exact h2
  -- Define the three open sets O₀, O₊, O₋
  let O0 : Set ℂ := {z | ∃ r > 0, ∀ ζ ∈ ball z r, V ζ = V z}
  let Op : Set ℂ := {z | ∃ r > 0, (∃ ζ ∈ ball z r, V ζ ≠ V z) ∧
    ((ball z r ⊆ VN ∧ DifferentiableOn ℂ (stereoN ∘ V) (ball z r)) ∨
     (ball z r ⊆ VS ∧ DifferentiableOn ℂ (stereoS ∘ V) (ball z r)))}
  let Om : Set ℂ := {z | ∃ r > 0, (∃ ζ ∈ ball z r, V ζ ≠ V z) ∧
    ((ball z r ⊆ VN ∧ DifferentiableOn ℂ (star ∘ stereoN ∘ V) (ball z r)) ∨
     (ball z r ⊆ VS ∧ DifferentiableOn ℂ (star ∘ stereoS ∘ V) (ball z r)))}
  -- Helper: identity theorem on a ball in VN or VS for V
  have hball_const_of_nhds : ∀ {z₀ : ℂ} {r : ℝ} (hr : 0 < r),
      ((ball z₀ r ⊆ VN ∧ DifferentiableOn ℂ (stereoN ∘ V) (ball z₀ r)) ∨
       (ball z₀ r ⊆ VS ∧ DifferentiableOn ℂ (stereoS ∘ V) (ball z₀ r)) ∨
       (ball z₀ r ⊆ VN ∧ DifferentiableOn ℂ (star ∘ stereoN ∘ V) (ball z₀ r)) ∨
       (ball z₀ r ⊆ VS ∧ DifferentiableOn ℂ (star ∘ stereoS ∘ V) (ball z₀ r))) →
      ∀ z ∈ ball z₀ r, (∃ δ > 0, ∀ ζ ∈ ball z δ, V ζ = V z) →
      ∀ ζ ∈ ball z₀ r, V ζ = V z := by
    intro z₀ r hr hchart z hz ⟨δ, hδ, hconst⟩ ζ hζ
    have hfreq : ∃ᶠ w in 𝓝[≠] z, V w = V z := by
      have hev : ∀ᶠ w in 𝓝 z, V w = V z := 𝓭                        (ball_mem_nhds z hδ) hconst
      exact (hev.filter_mono nhdsWithin_le_nhds).frequently
    rcases hchart with ⟨hsub, hd⟩ | ⟨hsub, hd⟩ | ⟨hsub, hd⟩ | ⟨hsub, hd⟩
    · have han := hd.analyticOnNhd isOpen_ball
      have heq := han.eqOn_of_preconnected_of_frequently_eq
        (analyticOnNhd_const (v := stereoN (V z)))
        (convex_ball z₀ r).isPreconnected hz (hfreq.mono fun w hw => by simp [hw])
      have h1 : stereoN (V ζ) = stereoN (V z) := heq hζ
      rw [← invStereoN_stereoN (h.norm_eq_one ζ) (hsub hζ),
          ← invStereoN_stereoN (h.norm_eq_one z) (hsub hz), h1]
    · have han := hd.analyticOnNhd isOpen_ball
      have heq := han.eqOn_of_preconnected_of_frequently_eq
        (analyticOnNhd_const (v := stereoS (V z)))
        (convex_ball z₀ r).isPreconnected hz (hfreq.mono fun w hw => by simp [hw])
      have h1 : stereoN (reflectZ (V ζ)) = stereoN (reflectZ (V z)) := heq hζ
      have hsub' : ∀ w ∈ ball z₀ r, (reflectZ (V w)) 2 ≠ 1 := fun w hw => by
        have := hVS_eq ▸ hsub hw; exact this
      have h2 := congrArg invStereoN h1
      rw [invStereoN_stereoN (by simp [h.norm_eq_one ζ]) (hsub' ζ hζ),
          invStereoN_stereoN (by simp [h.norm_eq_one z]) (hsub' z hz)] at h2
      exact reflectZ.injective h2
    · have han := hd.analyticOnNhd isOpen_ball
      have heq := han.eqOn_of_preconnected_of_frequently_eq
        (analyticOnNhd_const (v := star (stereoN (V z))))
        (convex_ball z₀ r).isPreconnected hz (hfreq.mono fun w hw => by simp [hw])
      have h1 : stereoN (V ζ) = stereoN (V z) := star_injective (heq hζ)
      rw [← invStereoN_stereoN (h.norm_eq_one ζ) (hsub hζ),
          ← invStereoN_stereoN (h.norm_eq_one z) (hsub hz), h1]
    · have han := hd.analyticOnNhd isOpen_ball
      have heq := han.eqOn_of_preconnected_of_frequently_eq
        (analyticOnNhd_const (v := star (stereoS (V z))))
        (convex_ball z₀ r).isPreconnected hz (hfreq.mono fun w hw => by simp [hw])
      have h1 : stereoN (reflectZ (V ζ)) = stereoN (reflectZ (V z)) := star_injective (heq hζ)
      have hsub' : ∀ w ∈ ball z₀ r, (reflectZ (V w)) 2 ≠ 1 := fun w hw => by
        have := hVS_eq ▸ hsub hw; exact this
      have h2 := congrArg invStereoN h1
      rw [invStereoN_stereoN (by simp [h.norm_eq_one ζ]) (hsub' ζ hζ),
          invStereoN_stereoN (by simp [h.norm_eq_one z]) (hsub' z hz)] at h2
      exact reflectZ.injective h2
  -- 1. O0, Op, Om cover univ
  have hcov : O0 ∪ Op ∪ Om = 𝓸        := by
    ext z; simp only [mem_union, mem_univ, iff_true]
    rcases hcover z with hzN | hzS
    · obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp hVN_open z hzN
      by_cases hconst : ∀ ζ ∈ ball z r, V ζ = V z
      · exact Or.inl (Or.inl ⟨r, hr, hconst⟩)
      · push Not at hconst
        rcases hN.2.2.2 z r hr hBr with hhol | hanti
        · exact Or.inl (Or.inr ⟨r, hr, hconst, Or.inl ⟨hBr, hhol⟩⟩)
        · exact Or.inr ⟨r, hr, hconst, Or.inl ⟨hBr, hanti⟩⟩
    · obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp hVS_open z hzS
      have hBr' : ball z r ⊆ {w : ℂ | (reflectZ ∘ V) w 2 ≠ 1} := by rwa [hVS_eq]
      by_cases hconst : ∀ ζ ∈ ball z r, V ζ = V z
      · exact Or.inl (Or.inl ⟨r, hr, hconst⟩)
      · push Not at hconst
        rcases hS.2.2.2 z r hr hBr' with hhol | hanti
        · exact Or.inl (Or.inr ⟨r, hr, hconst, Or.inr ⟨hBr, hhol⟩⟩)
        · exact Or.inr ⟨r, hr, hconst, Or.inr ⟨hBr, hanti⟩⟩
  -- 2. O0, Op, Om are open
  have hO0_open : IsOpen O0 := by
    rw [Metric.isOpen_iff]
    intro z ⟨r, hr, hconst⟩
    refine ⟨r, hr, fun w hw => ?_⟩
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
    exact ⟨δ, hδ, fun ζ hζ => (hconst ζ (hBδ hζ)).trans (hconst w hw).symm⟩
  have hOp_open : IsOpen Op := by
    rw [Metric.isOpen_iff]
    intro z ⟨r, hr, ⟨ζ₀, hζ₀, hne⟩, hch⟩
    refine ⟨r, hr, fun w hw => ?_⟩
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
    have hnc : ∃ ζ ∈ ball w δ, V ζ ≠ V w := by
      by_contra hall; push Not at hall
      have heq1 := hball_const_of_nhds hr (hch.elim Or.inl (fun x => Or.inr (Or.inl x))) w hw ⟨δ, hδ, hall⟩ ζ₀ hζ₀
      have heq2 := hball_const_of_nhds hr (hch.elim Or.inl (fun x => Or.inr (Or.inl x))) w hw ⟨δ, hδ, hall⟩ z (mem_ball_self hr)
      exact hne (heq1.trans heq2.symm)
    refine ⟨δ, hδ, hnc, ?_⟩
    rcases hch with ⟨hsub, hd⟩ | ⟨hsub, hd⟩
    · exact Or.inl ⟨hBδ.trans hsub, hd.mono hBδ⟩
    · exact Or.inr ⟨hBδ.trans hsub, hd.mono hBδ⟩
  have hOm_open : IsOpen Om := by
    rw [Metric.isOpen_iff]
    intro z ⟨r, hr, ⟨ζ₀, hζ₀, hne⟩, hch⟩
    refine ⟨r, hr, fun w hw => ?_⟩
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
    have hnc : ∃ ζ ∈ ball w δ, V ζ ≠ V w := by
      by_contra hall; push Not at hall
      have heq1 := hball_const_of_nhds hr
        (hch.elim (fun x => Or.inr (Or.inr (Or.inl x))) (fun x => Or.inr (Or.inr (Or.inr x)))) w hw ⟨δ, hδ, hall⟩ ζ₀ hζ₀
      have heq2 := hball_const_of_nhds hr
        (hch.elim (fun x => Or.inr (Or.inr (Or.inl x))) (fun x => Or.inr (Or.inr (Or.inr x)))) w hw ⟨δ, hδ, hall⟩ z (mem_ball_self hr)
      exact hne (heq1.trans heq2.symm)
    refine ⟨δ, hδ, hnc, ?_⟩
    rcases hch with ⟨hsub, hd⟩ | ⟨hsub, hd⟩
    · exact Or.inl ⟨hBδ.trans hsub, hd.mono hBδ⟩
    · exact Or.inr ⟨hBδ.trans hsub, hd.mono hBδ⟩
  -- 3. Pairwise disjointness
  have h0p : Disjoint O0 Op := by
    rw [𝒿                ]
    intro z ⟨r0, hr0, hc0⟩ ⟨rp, hrp, ⟨ζ, hζ, hne⟩, hch⟩
    exact hne (hball_const_of_nhds hrp (hch.elim Or.inl (fun x => Or.inr (Or.inl x))) z (mem_ball_self hrp) ⟨r0, hr0, hc0⟩ ζ hζ)
  have h0m : Disjoint O0 Om := by
    rw [𝒿                ]
    intro z ⟨r0, hr0, hc0⟩ ⟨rm, hrm, ⟨ζ, hζ, hne⟩, hch⟩
    exact hne (hball_const_of_nhds hrm
      (hch.elim (fun x => Or.inr (Or.inr (Or.inl x))) (fun x => Or.inr (Or.inr (Or.inr x)))) z (mem_ball_self hrm) ⟨r0, hr0, hc0⟩ ζ hζ)
  have hpm : Disjoint Op Om := by
    rw [𝒿                ]
    intro z ⟨rp, hrp, ⟨ζp, hζp, hnep⟩, hchp⟩ ⟨rm, hrm, _, hchm⟩
    set r := min rp rm
    have hr : 0 < r := lt_min hrp hrm
    have hsubp : ball z r ⊆ ball z rp := ball_subset_ball (min_le_left _ _)
    have hsubm : ball z r ⊆ ball z rm := ball_subset_ball (min_le_right _ _)
    have hconst_r : ∀ ζ ∈ ball z r, V ζ = V z := by
      rcases hchp with ⟨hNp, hdp⟩ | ⟨hSp, hdp⟩
      · rcases hchm with ⟨hNm, hdm⟩ | ⟨hSm, hdm⟩
        · have hc := const_of_hol_and_antihol (hdp.mono hsubp) (hdm.mono hsubm)
          intro ζ hζ
          rw [← invStereoN_stereoN (h.norm_eq_one ζ) (hNp (hsubp hζ)),
              ← invStereoN_stereoN (h.norm_eq_one z) (hNp (mem_ball_self hrp))]
          exact congrArg invStereoN (hc ζ hζ)
        · have hdm_N : DifferentiableOn ℂ (star ∘ stereoN ∘ V) (ball z r) := by
            have heq : EqOn (star ∘ stereoN ∘ V) (fun ζ => (star (stereoS (V ζ)))⁻¹) (ball z r) := by
              intro ζ hζ
              have hmul := stereoN_mul_stereoS (h.norm_eq_one ζ) (hNp (hsubp hζ)) (hSm (hsubm hζ))
              have hsmul : star (stereoN (V ζ)) * star (stereoS (V ζ)) = 1 := by
                have := congrArg star hmul
                simpa [mul_comm] using this
              exact eq_inv_of_mul_eq_one_left hsmul
            have hne0 : ∀ ζ ∈ ball z r, star (stereoS (V ζ)) ≠ 0 := fun ζ hζ h0 => by
              have hmul := stereoN_mul_stereoS (h.norm_eq_one ζ) (hNp (hsubp hζ)) (hSm (hsubm hζ))
              have hs0 : stereoS (V ζ) = 0 := by simpa using congrArg star h0
              rw [hs0, mul_zero] at hmul; exact zero_ne_one hmul
            exact ((hdm.mono hsubm).inv hne0).congr heq
          have hc := const_of_hol_and_antihol (hdp.mono hsubp) hdm_N
          intro ζ hζ
          rw [← invStereoN_stereoN (h.norm_eq_one ζ) (hNp (hsubp hζ)),
              ← invStereoN_stereoN (h.norm_eq_one z) (hNp (mem_ball_self hrp))]
          exact congrArg invStereoN (hc ζ hζ)
      · rcases hchm with ⟨hNm, hdm⟩ | ⟨hSm, hdm⟩
        · have hdm_S : DifferentiableOn ℂ (star ∘ stereoS ∘ V) (ball z r) := by
            have heq : EqOn (star ∘ stereoS ∘ V) (fun ζ => (star (stereoN (V ζ)))⁻¹) (ball z r) := by
              intro ζ hζ
              have hmul := stereoN_mul_stereoS (h.norm_eq_one ζ) (hNm (hsubm hζ)) (hSp (hsubp hζ))
              have hsmul : star (stereoS (V ζ)) * star (stereoN (V ζ)) = 1 := by
                have := congrArg star hmul
                simpa [mul_comm] using this
              exact eq_inv_of_mul_eq_one_left hsmul
            have hne0 : ∀ ζ ∈ ball z r, star (stereoN (V ζ)) ≠ 0 := fun ζ hζ h0 => by
              have hmul := stereoN_mul_stereoS (h.norm_eq_one ζ) (hNm (hsubm hζ)) (hSp (hsubp hζ))
              have hn0 : stereoN (V ζ) = 0 := by simpa using congrArg star h0
              rw [hn0, zero_mul] at hmul; exact zero_ne_one hmul
            exact ((hdm.mono hsubm).inv hne0).congr heq
          have hc := const_of_hol_and_antihol (hdp.mono hsubp) hdm_S
          intro ζ hζ
          have hsub' : ∀ w ∈ ball z r, (reflectZ (V w)) 2 ≠ 1 := fun w hw => by
            have := hVS_eq ▸ hSp (hsubp hw); exact this
          have h2 := congrArg invStereoN (show stereoN (reflectZ (V ζ)) = stereoN (reflectZ (V z)) from hc ζ hζ)
          rw [invStereoN_stereoN (by simp [h.norm_eq_one ζ]) (hsub' ζ hζ),
              invStereoN_stereoN (by simp [h.norm_eq_one z]) (hsub' z (mem_ball_self hr))] at h2
          exact reflectZ.injective h2
        · have hc := const_of_hol_and_antihol (hdp.mono hsubp) (hdm.mono hsubm)
          intro ζ hζ
          have hsub' : ∀ w ∈ ball z r, (reflectZ (V w)) 2 ≠ 1 := fun w hw => by
            have := hVS_eq ▸ hSp (hsubp hw); exact this
          have h2 := congrArg invStereoN (show stereoN (reflectZ (V ζ)) = stereoN (reflectZ (V z)) from hc ζ hζ)
          rw [invStereoN_stereoN (by simp [h.norm_eq_one ζ]) (hsub' ζ hζ),
              invStereoN_stereoN (by simp [h.norm_eq_one z]) (hsub' z (mem_ball_self hr))] at h2
          exact reflectZ.injective h2
    exact hnep (hball_const_of_nhds hrp (hchp.elim Or.inl (fun x => Or.inr (Or.inl x))) z (mem_ball_self hrp) ⟨r, hr, hconst_r⟩ ζp hζp)
  -- 4. Connectedness of ℂ: one of O0, Op, Om is univ!
  have h0_or : O0 = univ ∨ Op = univ ∨ Om = univ := by
    have hcl0 : IsClopen O0 := ⟨by
      have : O0ᶜ = Op ∪ Om := by
        ext z; constructor
        · intro hz
          have hmem : z ∈ O0 ∪ Op ∪ Om := by rw [hcov]; trivial
          rcases hmem with (h1 | h2) | h3
          · exact absurd h1 hz
          · exact Or.inl h2
          · exact Or.inr h3
        · rintro (h2 | h3) h1
          · exact 𝒿.mp                 h0p h1 h2
          · exact 𝒿.mp                 h0m h1 h3
      rw [← isOpen_compl_iff, this]; exact hOp_open.union hOm_open, hO0_open⟩
    rcases isClopen_iff.mp hcl0 with h0e | h0u
    · right
      have hclp : IsClopen Op := ⟨by
        have : Opᶜ = Om := by
          ext z; constructor
          · intro hz
            have hmem : z ∈ O0 ∪ Op ∪ Om := by rw [hcov]; trivial
            rcases hmem with (h1 | h2) | h3
            · rw [h0e] at h1; exact h1.elim
            · exact absurd h2 hz
            · exact h3
          · intro h3 h2; exact 𝒿.mp                 hpm h2 h3
        rw [← isOpen_compl_iff, this]; exact hOm_open, hOp_open⟩
      rcases isClopen_iff.mp hclp with hpe | hpu
      · right
        rw [h0e, hpe, empty_union, empty_union] at hcov; exact hcov
      · exact Or.inl hpu
    · exact Or.inl h0u
  -- 5. Conclude the three cases!
  rcases h0_or with h0u | hpu | hmu
  · left
    intro z
    have hz : z ∈ O0 := by rw [h0u]; trivial
    obtain ⟨r, hr, hc⟩ := hz
    have hfd : fderiv ℝ V z = 0 := by
      have hev : V =ᶠ[𝓝 z] fun _ => V z := 𝓭                        (ball_mem_nhds z hr) hc
      rw [hev.fderiv_eq, fderiv_const_apply]
    simp [Vx, Vy, hfd]
  · right; left
    refine ⟨?_, ?_, ?_⟩
    · intro z hzN
      have hz : z ∈ Op := by rw [hpu]; trivial
      obtain ⟨r, hr, _, hch⟩ := hz
      rcases hch with ⟨_, hd⟩ | ⟨hSsub, hd⟩
      · exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt
      · obtain ⟨r', hr', hNsub⟩ := Metric.isOpen_iff.mp hVN_open z hzN
        set δ := min r r'
        have hδ : 0 < δ := lt_min hr hr'
        have heq : EqOn (stereoN ∘ V) (fun ζ => (stereoS (V ζ))⁻¹) (ball z δ) := fun ζ hζ =>
          eq_inv_of_mul_eq_one_left (stereoN_mul_stereoS (h.norm_eq_one ζ)
            (hNsub (ball_subset_ball (min_le_right _ _) hζ))
            (hSsub (ball_subset_ball (min_le_left _ _) hζ)))
        have hne0 : ∀ ζ ∈ ball z δ, stereoS (V ζ) ≠ 0 := fun ζ hζ h0 => by
          have hm := stereoN_mul_stereoS (h.norm_eq_one ζ)
            (hNsub (ball_subset_ball (min_le_right _ _) hζ))
            (hSsub (ball_subset_ball (min_le_left _ _) hζ))
          rw [h0, mul_zero] at hm; exact zero_ne_one hm
        have hdN : DifferentiableOn ℂ (stereoN ∘ V) (ball z δ) :=
          ((hd.mono (ball_subset_ball (min_le_left _ _))).inv hne0).congr heq
        exact (hdN.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).differentiableWithinAt
    · intro z hzS
      have hz : z ∈ Op := by rw [hpu]; trivial
      obtain ⟨r, hr, _, hch⟩ := hz
      rcases hch with ⟨hNsub, hd⟩ | ⟨_, hd⟩
      · obtain ⟨r', hr', hSsub⟩ := Metric.isOpen_iff.mp hVS_open z hzS
        set δ := min r r'
        have hδ : 0 < δ := lt_min hr hr'
        have heq : EqOn (stereoS ∘ V) (fun ζ => (stereoN (V ζ))⁻¹) (ball z δ) := fun ζ hζ =>
          eq_inv_of_mul_eq_one_right (stereoN_mul_stereoS (h.norm_eq_one ζ)
            (hNsub (ball_subset_ball (min_le_left _ _) hζ))
            (hSsub (ball_subset_ball (min_le_right _ _) hζ)))
        have hne0 : ∀ ζ ∈ ball z δ, stereoN (V ζ) ≠ 0 := fun ζ hζ h0 => by
          have hm := stereoN_mul_stereoS (h.norm_eq_one ζ)
            (hNsub (ball_subset_ball (min_le_left _ _) hζ))
            (hSsub (ball_subset_ball (min_le_right _ _) hζ))
          rw [h0, zero_mul] at hm; exact zero_ne_one hm
        have hdS : DifferentiableOn ℂ (stereoS ∘ V) (ball z δ) :=
          ((hd.mono (ball_subset_ball (min_le_left _ _))).inv hne0).congr heq
        exact (hdS.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).differentiableWithinAt
      · exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt
    · intro z
      rw [𝓲                    ]
      intro U hU
      obtain ⟨ε, hε, hBε⟩ := Metric.mem_nhds_iff.mp hU
      have hz : z ∈ Op := by rw [hpu]; trivial
      obtain ⟨r, hr, ⟨ζ₀, hζ₀, hne⟩, hch⟩ := hz
      by_contra hall
      push Not at hall
      have hcε : ∀ w ∈ ball z ε, V w = V z := fun w hw => hall w (hBε hw)
      exact hne (hball_const_of_nhds hr (hch.elim Or.inl (fun x => Or.inr (Or.inl x))) z (mem_ball_self hr) ⟨ε, hε, hcε⟩ ζ₀ hζ₀)
  · right; right
    have hantiN : DifferentiableOn ℂ (star ∘ stereoN ∘ V) VN := by
      intro z hzN
      have hz : z ∈ Om := by rw [hmu]; trivial
      obtain ⟨r, hr, _, hch⟩ := hz
      rcases hch with ⟨_, hd⟩ | ⟨hSsub, hd⟩
      · exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt
      · obtain ⟨r', hr', hNsub⟩ := Metric.isOpen_iff.mp hVN_open z hzN
        set δ := min r r'
        have hδ : 0 < δ := lt_min hr hr'
        have heq : EqOn (star ∘ stereoN ∘ V) (fun ζ => (star (stereoS (V ζ)))⁻¹) (ball z δ) := fun ζ hζ => by
          have hm := stereoN_mul_stereoS (h.norm_eq_one ζ)
            (hNsub (ball_subset_ball (min_le_right _ _) hζ))
            (hSsub (ball_subset_ball (min_le_left _ _) hζ))
          have hsm : star (stereoN (V ζ)) * star (stereoS (V ζ)) = 1 := by
            have := congrArg star hm; simpa [mul_comm] using this
          exact eq_inv_of_mul_eq_one_left hsm
        have hne0 : ∀ ζ ∈ ball z δ, star (stereoS (V ζ)) ≠ 0 := fun ζ hζ h0 => by
          have hm := stereoN_mul_stereoS (h.norm_eq_one ζ)
            (hNsub (ball_subset_ball (min_le_right _ _) hζ))
            (hSsub (ball_subset_ball (min_le_left _ _) hζ))
          have hs0 : stereoS (V ζ) = 0 := by simpa using congrArg star h0
          rw [hs0, mul_zero] at hm; exact zero_ne_one hm
        have hdN := ((hd.mono (ball_subset_ball (min_le_left _ _))).inv hne0).congr heq
        exact (hdN.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).differentiableWithinAt
    have hantiS : DifferentiableOn ℂ (star ∘ stereoS ∘ V) VS := by
      intro z hzS
      have hz : z ∈ Om := by rw [hmu]; trivial
      obtain ⟨r, hr, _, hch⟩ := hz
      rcases hch with ⟨hNsub, hd⟩ | ⟨_, hd⟩
      · obtain ⟨r', hr', hSsub⟩ := Metric.isOpen_iff.mp hVS_open z hzS
        set δ := min r r'
        have hδ : 0 < δ := lt_min hr hr'
        have heq : EqOn (star ∘ stereoS ∘ V) (fun ζ => (star (stereoN (V ζ)))⁻¹) (ball z δ) := fun ζ hζ => by
          have hm := stereoN_mul_stereoS (h.norm_eq_one ζ)
            (hNsub (ball_subset_ball (min_le_left _ _) hζ))
            (hSsub (ball_subset_ball (min_le_right _ _) hζ))
          have hsm : star (stereoS (V ζ)) * star (stereoN (V ζ)) = 1 := by
            have := congrArg star hm; simpa [mul_comm] using this
          exact eq_inv_of_mul_eq_one_left hsm
        have hne0 : ∀ ζ ∈ ball z δ, star (stereoN (V ζ)) ≠ 0 := fun ζ hζ h0 => by
          have hm := stereoN_mul_stereoS (h.norm_eq_one ζ)
            (hNsub (ball_subset_ball (min_le_left _ _) hζ))
            (hSsub (ball_subset_ball (min_le_right _ _) hζ))
          have hn0 : stereoN (V ζ) = 0 := by simpa using congrArg star h0
          rw [hn0, zero_mul] at hm; exact zero_ne_one hm
        have hdS := ((hd.mono (ball_subset_ball (min_le_left _ _))).inv hne0).congr heq
        exact (hdS.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).differentiableWithinAt
      · exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt
    refine ⟨?_, ?_, ?_⟩
    · exact differentiableOn_comp_star_of_star_comp hVN_open hantiN
    · exact differentiableOn_comp_star_of_star_comp hVS_open hantiS
    · intro z
      rw [𝓲                    ]
      intro U hU
      obtain ⟨ε, hε, hBε⟩ := Metric.mem_nhds_iff.mp hU
      have hz : star z ∈ Om := by rw [hmu]; trivial
      obtain ⟨r, hr, ⟨ζ₀, hζ₀, hne⟩, hch⟩ := hz
      by_contra hall; push Not at hall
      have hcε : ∀ w ∈ ball (star z) ε, V w = V (star z) := fun w hw => by
        have hw' : star w ∈ ball z ε := by
          rw [mem_ball, dist_eq_norm] at hw ⊢
          have : star w - z = star (w - star z) := by simp
          rw [this, norm_star]; exact hw
        simpa using hall (star w) (hBε hw')
      exact hne (hball_const_of_nhds hr
        (hch.elim (fun x => Or.inr (Or.inr (Or.inl x))) (fun x => Or.inr (Or.inr (Or.inr x))))
        (star z) (mem_ball_self hr) ⟨ε, hε, hcε⟩ ζ₀ hζ₀)


/-! ### Section 5: Spherical area integral, Area Formula, and Courant-Lebesgue -/

/-- The integral of the spherical area density `8 / (1 + ‖a‖²)²` over `ℂ` equals `8π`. -/
lemma lintegral_spherical_area :
    ∫⁻ a : ℂ, 𝒜              (8 / (1 + ‖a‖ ^ 2) ^ 2) = 𝒜              (8 * Real.pi) := by
  rw [← 𝓃                                     ]
  simp only [smul_eq_mul, 𝓍                           , sq_abs]
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      𝒜              p.1 * 𝒜              (8 / (1 + p.1 ^ 2) ^ 2)) :=
    (𝒬.comp                         continuous_fst).measurable.mul
      (𝒬.comp                         (continuous_const.div
        ((continuous_const.add (continuous_fst.pow 2)).pow 2)
        (fun p => by dsimp; positivity))).measurable
  rw [lintegral_prod _ hmeas.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, 𝕕              ]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
  have hmeas_r : Measurable (fun x : ℝ => 𝒜              x * 𝒜              (8 / (1 + x ^ 2) ^ 2)) :=
    (𝒬.comp                         continuous_id).measurable.mul
      (𝒬.comp                         (continuous_const.div
        ((continuous_const.add (continuous_id.pow 2)).pow 2)
        (fun x => by dsimp; positivity))).measurable
  rw [lintegral_mul_const _ hmeas_r]
  -- Compute `∫⁻ r in Ioi 0, ENNReal.ofReal (r * (8 / (1 + r²)²)) = ENNReal.ofReal 4`
  have hrad : ∫⁻ r in Ioi (0 : ℝ), 𝒜              r * 𝒜              (8 / (1 + r ^ 2) ^ 2) =
      𝒜              4 := by
    have hcongr : ∫⁻ r in Ioi (0 : ℝ), 𝒜              r * 𝒜              (8 / (1 + r ^ 2) ^ 2) =
        ∫⁻ r in Ioi (0 : ℝ), 𝒜              (8 * r / (1 + r ^ 2) ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← 𝒴                  (le_of_lt hr)]
      congr 1; ring
    rw [hcongr]
    have hderiv : ∀ r ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -4 / (1 + t ^ 2)) (8 * r / (1 + r ^ 2) ^ 2) r := by
      intro r _
      have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_add 1
      have hdiv := (hasDerivAt_const r (-4 : ℝ)).div hden (by positivity)
      exact hdiv.congr_deriv (by field_simp; ring)
    have htend : Tendsto (fun t : ℝ => -4 / (1 + t ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero)
      exact tendsto_const_nhds.div_atTop h1
    have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ 8 * r / (1 + r ^ 2) ^ 2 := fun r hr => by
      have hr0 : (0 : ℝ) < r := hr; positivity
    have hcont0 : ContinuousWithinAt (fun t : ℝ => -4 / (1 + t ^ 2)) (Ici 0) 0 :=
      (continuous_const.div (continuous_const.add (continuous_id.pow 2))
        (fun t => by dsimp; positivity)).continuousAt.continuousWithinAt
    have hint : IntegrableOn (fun r : ℝ => 8 * r / (1 + r ^ 2) ^ 2) (Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg hcont0
        (fun r hr => hderiv r (Ioi_subset_Ici_self hr)) hnonneg htend
    have hval : ∫ r in Ioi (0 : ℝ), 8 * r / (1 + r ^ 2) ^ 2 = 4 := by
      have h1 := integral_Ioi_of_hasDerivAt_of_nonneg hcont0
        (fun r hr => hderiv r (Ioi_subset_Ici_self hr)) hnonneg htend
      norm_num at h1
      exact h1
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg), hval]
  rw [hrad, ← 𝒴                  (by norm_num)]
  congr 1; ring

/-- Real determinant of complex scalar multiplication `h ↦ h * c` on `ℂ` equals `‖c‖²`. -/
lemma det_mul_complex (c : ℂ) :
    LinearMap.det (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap) =
      ‖c‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix 𝕀                , Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, 𝔾                    , 𝔹                         ,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    𝒸             , 𝒹             , 𝒱           , 𝒲           ,
    zero_mul, zero_sub, zero_add]
  rw [𝒯              , 𝒦                   ]
  ring

/-- Every set of isolated points in a second-countable space (in particular `ℂ`) is countable. -/
lemma countable_of_isolated {s : Set ℂ} (h : ∀ z ∈ s, ∀ᶠ ζ in 𝓝[≠] z, ζ ∉ s) : s.Countable := by
  obtain ⟨B, hBc, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis ℂ
  have hpick : ∀ z : s, ∃ U ∈ B, z.1 ∈ U ∧ U ∩ s = {z.1} := by
    intro ⟨z, hz⟩
    have hnhds : {ζ : ℂ | ζ = z ∨ ζ ∉ s} ∈ 𝓝 z := by
      have h1 := eventually_nhdsWithin_iff.mp (h z hz)
      filter_upwards [h1] with ζ hζ
      by_cases heq : ζ = z
      · exact Or.inl heq
      · exact Or.inr (hζ heq)
    obtain ⟨U, hUB, hzU, hUsub⟩ := hB_basis.mem_nhds_iff.mp hnhds
    refine ⟨U, hUB, hzU, ?_⟩
    ext ζ; simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hζU, hζs⟩
      rcases hUsub hζU with rfl | hns
      · rfl
      · exact absurd hζs hns
    · rintro rfl; exact ⟨hzU, hz⟩
  choose f hfB hfmem hfeq using hpick
  have hinj : Function.Injective f := by
    intro x y hxy
    have hx : x.1 ∈ f y ∩ s := ⟨hxy ▸ hfmem x, x.2⟩
    rw [hfeq y, mem_singleton_iff] at hx
    exact Subtype.ext hx
  have hsub : range f ⊆ B := by rintro _ ⟨x, rfl⟩; exact hfB x
  have : Countable (range f) := (hBc.mono hsub).to_subtype
  have : Countable s := Function.Injective.countable (f := fun x => (⟨f x, mem_range_self x⟩ : range f))
    (fun x y hxy => hinj (congrArg Subtype.val hxy))
  exact Set.to_countable s

/-- Local injectivity of a holomorphic function at a point where `deriv w z ≠ 0`. -/
lemma exists_open_injOn_of_deriv_ne_zero {w : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hw : DifferentiableOn ℂ w Ω) {z : ℂ} (hz : z ∈ Ω) (hd : deriv w z ≠ 0) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ Ω ∧ InjOn w U := by
  have han : AnalyticAt ℂ w z := hw.analyticAt (hΩ.mem_nhds hz)
  let f' : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun x => x * deriv w z
      invFun := fun x => x * (deriv w z)⁻¹
      map_add' := fun x y => add_mul x y _
      map_smul' := fun c x => by simp [mul_assoc]
      left_inv := fun x => by simp [hd]
      right_inv := fun x => by simp [hd]
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.mul continuous_const }
  have hstrict : HasStrictFDerivAt w (f' : ℂ →L[ℂ] ℂ) z := by
    have h1 := (han.contDiffAt (n := 1)).hasStrictFDerivAt (by norm_num)
    have h2 : fderiv ℂ w z = (f' : ℂ →L[ℂ] ℂ) := by
      rw [(hw.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt.hasFDerivAt.fderiv]
      ext; simp [f']
    rwa [h2] at h1
  let e := hstrict.toOpenPartialHomeomorph w
  refine ⟨e.source ∩ Ω, e.open_source.inter hΩ, ⟨hstrict.mem_toOpenPartialHomeomorph_source, hz⟩,
    inter_subset_right, e.injOn.mono inter_subset_left⟩

/-- Area formula for a locally non-constant holomorphic function `w` on an open set `Ω ⊆ ℂ`. -/
lemma area_formula_holomorphic {w : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hw : DifferentiableOn ℂ w Ω)
    (hnc : ∀ z ∈ Ω, ∃ᶠ ζ in 𝓝 z, w ζ ≠ w z)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    let Ω' : Set ℂ := {z ∈ Ω | deriv w z ≠ 0}
    volume (Ω \ Ω') = 0 ∧
    volume (w '' (Ω \ Ω')) = 0 ∧
    ∫⁻ z in Ω, 𝒜              (‖deriv w z‖ ^ 2) * g (w z) =
      ∫⁻ a : ℂ, (Ω' ∩ w ⁻¹' {a}).encard * g a := by
  intro Ω'
  -- 1. `Ω \ Ω'` is countable (isolated zeros of `deriv w`)
  have hcrit_count : (Ω \ Ω').Countable := by
    apply countable_of_isolated
    intro z ⟨hzΩ, hz_not⟩
    have hz0 : deriv w z = 0 := by
      by_contra hne; exact hz_not ⟨hzΩ, hne⟩
    have han_d : AnalyticAt ℂ (deriv w) z := (hw.analyticAt (hΩ.mem_nhds hzΩ)).deriv
    rcases han_d.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · -- If `deriv w = 0` near `z`, then `w` is constant on a ball around `z`, contradicting `hnc`
      obtain ⟨r, hr, hBr⟩ := Metric.eventually_nhds_iff.mp (hzero.and (hΩ.mem_nhds hzΩ))
      have hconst : ∀ ζ ∈ ball z r, w ζ = w z := by
        have hdiff : DifferentiableOn ℂ w (ball z r) :=
          hw.mono (fun ζ hζ => (hBr hζ).2)
        have hfd0 : ∀ ζ ∈ ball z r, fderivWithin ℂ w (ball z r) ζ = 0 := fun ζ hζ => by
          rw [fderivWithin_of_isOpen isOpen_ball hζ]
          have h1 := (hdiff.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt.hasFDerivAt
          rw [h1.fderiv, (hBr hζ).1]; simp
        intro ζ hζ
        exact (convex_ball z r).is_const_of_fderivWithin_eq_zero hdiff hfd0 hζ (mem_ball_self hr)
      exfalso
      obtain ⟨ζ, hζne, hζB⟩ := ((hnc z hzΩ).and_eventually (ball_mem_nhds z hr)).exists
      exact hζne (hconst ζ hζB)
    · filter_upwards [hne] with ζ hζ ⟨hζΩ, hnot⟩
      exact hnot ⟨hζΩ, hζ⟩
  -- Match by matching `⟨hζΩ, hnot⟩` cleanly:
  have hvol_crit : volume (Ω \ Ω') = 0 := hcrit_count.measure_zero volume
  have hvol_img : volume (w '' (Ω \ Ω')) = 0 := (hcrit_count.image w).measure_zero volume
  have hΩ'_open : IsOpen Ω' := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzΩ, hd⟩
    obtain ⟨U, hU, hzU, hUΩ, _⟩ := exists_open_injOn_of_deriv_ne_zero hΩ hw hzΩ hd
    have hcont_d : ContinuousAt (deriv w) z := ((hw.analyticAt (hΩ.mem_nhds hzΩ)).deriv).continuousAt
    have hne_nhds : {ζ | deriv w ζ ≠ 0} ∈ 𝓝 z := hcont_d.eventually_ne hd
    obtain ⟨r, hr, hBr⟩ := Metric.mem_nhds_iff.mp (𝓀                (hU.mem_nhds hzU) hne_nhds)
    exact ⟨r, hr, fun ζ hζ => ⟨hUΩ (hBr hζ).1, (hBr hζ).2⟩⟩
  -- 2. Cover `Ω'` by countably many open sets `U : ℕ → Set ℂ` on which `w` is injective
  have hmain_eq : ∫⁻ z in Ω', 𝒜              (‖deriv w z‖ ^ 2) * g (w z) =
      ∫⁻ a : ℂ, (Ω' ∩ w ⁻¹' {a}).encard * g a := by
    by_cases hneΩ' : Ω'.Nonempty
    · obtain ⟨B, hBc, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis ℂ
      let S : Set (Set ℂ) := {b ∈ B | b ⊆ Ω' ∧ InjOn w b}
      have hSc : S.Countable := hBc.mono (fun _ hb => hb.1)
      have hSne : S.Nonempty := by
        obtain ⟨z, hz⟩ := hneΩ'
        obtain ⟨V, hVopen, hzV, hVΩ, hVinj⟩ := exists_open_injOn_of_deriv_ne_zero hΩ hw hz.1 hz.2
        obtain ⟨b, hbB, hzb, hbsub⟩ := hB_basis.mem_nhds_iff.mp
          (𝓀                (hVopen.mem_nhds hzV) (hΩ'_open.mem_nhds hz))
        exact ⟨b, hbB, hbsub.trans inter_subset_right, hVinj.mono (hbsub.trans inter_subset_left)⟩
      obtain ⟨U, hUsurj⟩ := hSc.exists_eq_range hSne
      have hUmem : ∀ n, U n ∈ S := fun n => by rw [hUsurj]; exact mem_range_self n
      have hUopen : ∀ n, IsOpen (U n) := fun n => hB_basis.isOpen (hUmem n).1
      have hUsub : ∀ n, U n ⊆ Ω' := fun n => (hUmem n).2.1
      have hUinj : ∀ n, InjOn w (U n) := fun n => (hUmem n).2.2
      have hUcov : ⋃ n, U n = Ω' := by
        ext z; simp only [mem_iUnion]
        constructor
        · rintro ⟨n, hn⟩; exact hUsub n hn
        · intro hz
          obtain ⟨V, hVopen, hzV, _, hVinj⟩ := exists_open_injOn_of_deriv_ne_zero hΩ hw hz.1 hz.2
          obtain ⟨b, hbB, hzb, hbsub⟩ := hB_basis.mem_nhds_iff.mp
            (𝓀                (hVopen.mem_nhds hzV) (hΩ'_open.mem_nhds hz))
          have hbS : b ∈ S := ⟨hbB, hbsub.trans inter_subset_right, hVinj.mono (hbsub.trans inter_subset_left)⟩
          rw [hUsurj] at hbS
          obtain ⟨n, rfl⟩ := hbS
          exact ⟨n, hzb⟩
      -- Disjointify `U` into `D = disjointed U`
      let D : ℕ → Set ℂ := disjointed U
      have hD_meas : ∀ n, MeasurableSet (D n) :=
        MeasurableSet.disjointed (fun n => (hUopen n).measurableSet)
      have hD_disj : Pairwise (𝔣              Disjoint D) := disjoint_disjointed U
      have hD_union : ⋃ n, D n = Ω' := by rw [iUnion_disjointed, hUcov]
      have hD_sub : ∀ n, D n ⊆ U n := fun n => disjointed_subset U n
      have hD_inj : ∀ n, InjOn w (D n) := fun n => (hUinj n).mono (hD_sub n)
      have hD_fderiv : ∀ n, ∀ z ∈ D n,
          HasFDerivWithinAt w ((ContinuousLinearMap.toSpanSingleton ℂ (deriv w z)).restrictScalars ℝ) (D n) z := by
        intro n z hz
        have hzΩ : z ∈ Ω := (hUsub n (hD_sub n hz)).1
        exact ((hw.differentiableAt (hΩ.mem_nhds hzΩ)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
      have hD_img_meas : ∀ n, MeasurableSet (w '' D n) := fun n =>
        𝔇                                              (hD_meas n) (hD_fderiv n) (hD_inj n)
      have hD_piece : ∀ n,
          ∫⁻ z in D n, 𝒜              (‖deriv w z‖ ^ 2) * g (w z) =
            ∫⁻ a : ℂ, (w '' D n).indicator g a := by
        intro n
        rw [lintegral_indicator (hD_img_meas n)]
        rw [𝔈                                                             volume (hD_meas n)
          (hD_fderiv n) (hD_inj n) g]
        refine setLIntegral_congr_fun (hD_meas n) fun z _ => ?_
        congr 2
        rw [ContinuousLinearMap.det, det_mul_complex, abs_of_nonneg (sq_nonneg _)]
      rw [← hD_union, lintegral_iUnion hD_meas hD_disj]
      simp_rw [hD_piece]
      rw [← lintegral_tsum (fun n => (hg.indicator (hD_img_meas n)).aemeasurable)]
      refine lintegral_congr fun a => ?_
      -- Show `∑' n, (w '' D n).indicator g a = (Ω' ∩ w ⁻¹' {a}).encard * g a`
      have htsum_mul : ∑' n, (w '' D n).indicator g a =
          (∑' n, (w '' D n).indicator (fun _ => (1 : ℝ≥0∞)) a) * g a := by
        rw [← 𝔥                     ]
        congr 1; funext n
        by_cases ha : a ∈ w '' D n <;> simp [𝔄            , ha]
      rw [htsum_mul]
      congr 1
      -- Show `∑' n, (w '' D n).indicator (fun _ => 1) a = (Ω' ∩ w ⁻¹' {a}).encard`
      let Ia : Set ℕ := {n | a ∈ w '' D n}
      have hsum_card : ∑' n, (w '' D n).indicator (fun _ => (1 : ℝ≥0∞)) a = Ia.encard := by
        have h1 : ∀ n, (w '' D n).indicator (fun _ => (1 : ℝ≥0∞)) a = Ia.indicator (fun _ => (1 : ℝ≥0∞)) n := by
          intro n; by_cases ha : a ∈ w '' D n <;> simp [𝔄            , Ia, ha]
        simp_rw [h1]
        rw [← lintegral_count, lintegral_indicator (MeasurableSet.of_discrete), lintegral_one,
          Measure.restrict_apply_univ, Measure.count_apply (MeasurableSet.of_discrete)]
      rw [hsum_card]
      -- Construct bijection between `Ia` and `Ω' ∩ w ⁻¹' {a}`
      have hbij : Nonempty (Ia ≃ ↑(Ω' ∩ w ⁻¹' {a})) := by
        have hex : ∀ n : Ia, ∃ z : ↑(Ω' ∩ w ⁻¹' {a}), z.1 ∈ D n.1 := fun ⟨n, hn⟩ => by
          obtain ⟨z, hzD, hzw⟩ := hn
          exact ⟨⟨z, hUsub n (hD_sub n hzD), hzw⟩, hzD⟩
        choose φ hφ using hex
        have hinv_ex : ∀ z : ↑(Ω' ∩ w ⁻¹' {a}), ∃ n : Ia, z.1 ∈ D n.1 := fun ⟨z, hzΩ', hzw⟩ => by
          have hzU : z ∈ ⋃ n, D n := hD_union.symm ▸ hzΩ'
          obtain ⟨n, hn⟩ := mem_iUnion.mp hzU
          exact ⟨⟨n, ⟨z, hn, hzw⟩⟩, hn⟩
        choose ψ hψ using hinv_ex
        refine ⟨⟨φ, ψ, ?_, ?_⟩⟩
        · intro ⟨n, hn⟩
          apply Subtype.ext
          by_contra hne
          exact 𝒿.mp                 (hD_disj hne) (hψ (φ ⟨n, hn⟩)) (hφ ⟨n, hn⟩)
        · intro ⟨z, hzΩ', hzw⟩
          apply Subtype.ext
          exact hD_inj (ψ ⟨z, hzΩ', hzw⟩).1 (hφ (ψ ⟨z, hzΩ', hzw⟩)) (hψ ⟨z, hzΩ', hzw⟩)
            ((φ (ψ ⟨z, hzΩ', hzw⟩)).2.2.trans hzw.symm)
      obtain ⟨e⟩ := hbij
      rw [hD_union]
      exact congrArg ENat.toENNReal (Set.encard_congr e)
    · rw [𝓩                            ] at hneΩ'
      simp [hneΩ']
  refine ⟨hvol_crit, hvol_img, ?_⟩
  have hsub : Ω' ⊆ Ω := fun _ hz => hz.1
  have hae : (Ω' : Set ℂ) =ᵐ[volume] Ω := by
    rw [𝓣                      ]
    exact ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hvol_crit⟩
  rw [← Measure.restrict_congr_set hae]
  exact hmain_eq

/-- For a holomorphic sphere map `V`, `|∇V|² = 8 |w'|² / (1 + |w|²)²` on `V_N`. -/
lemma gradNormSq_eq_holomorphic {V : ℂ → R3} (h : IsHarmonicMapS2 V) (hhol : IsHoloSphereMap V)
    {z : ℂ} (hz : V z 2 ≠ 1) :
    ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2 =
      8 * ‖deriv (stereoN ∘ V) z‖ ^ 2 / (1 + ‖stereoN (V z)‖ ^ 2) ^ 2 := by
  have hΦ : ∀ ζ, hopfDiff V ζ = 0 := hopfDiff_eq_zero h.smooth h.norm_eq_one h.pde h.finite_energy
  have hconf := conformal_of_hopfDiff_eq_zero hΦ
  have hpt := stereoN_pointwise_pde h.smooth h.norm_eq_one h.pde hconf hz
  have hVN_open : IsOpen {ζ : ℂ | V ζ 2 ≠ 1} :=
    isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp h.smooth.continuous)
  have hd : HasDerivAt (stereoN ∘ V) (deriv (stereoN ∘ V) z) z :=
    (hhol.holN.differentiableAt (hVN_open.mem_nhds hz)).hasDerivAt
  have hfd := hd.hasFDerivAt.restrictScalars ℝ
  have h1 : fderiv ℝ (stereoN ∘ V) z 1 = deriv (stereoN ∘ V) z := by
    rw [hfd.fderiv]; simp
  have hI : fderiv ℝ (stereoN ∘ V) z Complex.I = Complex.I * deriv (stereoN ∘ V) z := by
    rw [hfd.fderiv]; simp
  rw [hpt.1, h1, hI, norm_mul, 𝔵             , one_mul]
  change 4 * (‖deriv (stereoN ∘ V) z‖ ^ 2 + ‖deriv (stereoN ∘ V) z‖ ^ 2) / (1 + ‖stereoN (V z)‖ ^ 2) ^ 2 = _
  ring

/-- Connectedness of `ℂ \ (closedBall 0 ρ ∪ closedBall (d : ℂ) ρ)` for `ρ > 0` and `d : ℝ`. -/
lemma isPreconnected_compl_two_disks (d : ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    IsPreconnected ({z : ℂ | ρ < ‖z‖ ∧ ρ < ‖z - (d : ℂ)‖}) := by
  let S : Set ℂ := {z : ℂ | ρ < ‖z‖ ∧ ρ < ‖z - (d : ℂ)‖}
  let M : ℝ := max (|d| + ρ + 1) (ρ + 1)
  have hM_gt_ρ : ρ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hM_gt_d : |d| + ρ < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_pos : 0 < M := lt_trans hρ hM_gt_ρ
  -- Helper: straight segment between two points inside `S` gives `JoinedIn S`
  have hseg : ∀ a b : ℂ, (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ S) → JoinedIn S a b := by
    intro a b hmem
    refine ⟨{ toFun := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
              continuous_toFun := by fun_prop
              source' := by simp
              target' := by simp }, fun t => hmem t.1 t.2⟩
  -- Point p₀ = ⟨M, M⟩ ∈ S
  let p0 : ℂ := ⟨M, M⟩
  let p1 : ℂ := ⟨M, -M⟩
  have hre_ge_M : ∀ z : ℂ, M ≤ z.re → z ∈ S := fun z hz => by
    have h1 : ρ < ‖z‖ := calc ρ < M := hM_gt_ρ
      _ ≤ z.re := hz
      _ ≤ |z.re| := le_abs_self _
      _ ≤ ‖z‖ := 𝓯                      z
    have h2 : ρ < ‖z - (d : ℂ)‖ := calc ρ < M - |d| := by linarith
      _ ≤ z.re - d := by linarith [le_abs_self d]
      _ ≤ |z.re - d| := le_abs_self _
      _ = |(z - (d : ℂ)).re| := by simp
      _ ≤ ‖z - (d : ℂ)‖ := 𝓯                      _
    exact ⟨h1, h2⟩
  have him_ge_M : ∀ z : ℂ, M ≤ |z.im| → z ∈ S := fun z hz => by
    have h1 : ρ < ‖z‖ := calc ρ < M := hM_gt_ρ
      _ ≤ |z.im| := hz
      _ ≤ ‖z‖ := 𝓰                      z
    have h2 : ρ < ‖z - (d : ℂ)‖ := calc ρ < M := hM_gt_ρ
      _ ≤ |z.im| := hz
      _ = |(z - (d : ℂ)).im| := by simp
      _ ≤ ‖z - (d : ℂ)‖ := 𝓰                      _
    exact ⟨h1, h2⟩
  -- Every z ∈ S is JoinedIn S to p0!
  have hjoin_p0 : ∀ z ∈ S, JoinedIn S z p0 := by
    intro z hz
    have hnorm_sq : ∀ w : ℂ, ρ < ‖w‖ ↔ ρ ^ 2 < w.re ^ 2 + w.im ^ 2 := fun w => by
      have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [𝒯              , 𝒦                   ]; ring
      rw [← hw]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith [norm_nonneg w]
    have hnorm_d_sq : ∀ w : ℂ, ρ < ‖w - (d : ℂ)‖ ↔ ρ ^ 2 < (w.re - d) ^ 2 + w.im ^ 2 := fun w => by
      have h1 := hnorm_sq (w - (d : ℂ))
      simpa using h1
    by_cases hy : 0 ≤ z.im
    · -- Move vertically up to `q = ⟨z.re, max M z.im⟩`, then horizontally to `⟨M, max M z.im⟩`, then vertically to `p0`
      let y1 : ℝ := max M z.im
      let q : ℂ := ⟨z.re, y1⟩
      let q2 : ℂ := ⟨M, y1⟩
      have h1 : JoinedIn S z q := hseg z q fun t ht => by
        have hre : ((1 - t) • z + t • q).re = z.re := by simp [q]; ring
        have him : ((1 - t) • z + t • q).im = (1 - t) * z.im + t * y1 := by simp [q]
        have him_ge : z.im ≤ (1 - t) * z.im + t * y1 := by
          have : z.im ≤ y1 := le_max_right M z.im
          nlinarith [ht.1, ht.2]
        have him_sq : z.im ^ 2 ≤ ((1 - t) • z + t • q).im ^ 2 := by rw [him]; nlinarith
        refine ⟨(hnorm_sq _).mpr ?_, (hnorm_d_sq _).mpr ?_⟩
        · rw [hre]; linarith [(hnorm_sq z).mp hz.1]
        · rw [hre]; linarith [(hnorm_d_sq z).mp hz.2]
      have h2 : JoinedIn S q q2 := hseg q q2 fun t ht => him_ge_M _ (by
        have him : ((1 - t) • q + t • q2).im = y1 := by simp [q, q2]; ring
        rw [him, abs_of_nonneg (le_trans hM_pos.le (le_max_left M z.im))]
        exact le_max_left M z.im)
      have h3 : JoinedIn S q2 p0 := hseg q2 p0 fun t ht => hre_ge_M _ (by
        simp [q2, p0]; ring_nf; rfl)
      exact (h1.trans h2).trans h3
    · push Not at hy
      let y1 : ℝ := min (-M) z.im
      let q : ℂ := ⟨z.re, y1⟩
      let q2 : ℂ := ⟨M, y1⟩
      have h1 : JoinedIn S z q := hseg z q fun t ht => by
        have hre : ((1 - t) • z + t • q).re = z.re := by simp [q]; ring
        have him : ((1 - t) • z + t • q).im = (1 - t) * z.im + t * y1 := by simp [q]
        have him_le : (1 - t) * z.im + t * y1 ≤ z.im := by
          have : y1 ≤ z.im := min_le_right (-M) z.im
          nlinarith [ht.1, ht.2]
        have him_sq : z.im ^ 2 ≤ ((1 - t) • z + t • q).im ^ 2 := by rw [him]; nlinarith
        refine ⟨(hnorm_sq _).mpr ?_, (hnorm_d_sq _).mpr ?_⟩
        · rw [hre]; linarith [(hnorm_sq z).mp hz.1]
        · rw [hre]; linarith [(hnorm_d_sq z).mp hz.2]
      have h2 : JoinedIn S q q2 := hseg q q2 fun t ht => him_ge_M _ (by
        have him : ((1 - t) • q + t • q2).im = y1 := by simp [q, q2]; ring
        have hyle : y1 ≤ -M := min_le_left (-M) z.im
        rw [him, abs_of_nonpos (by linarith)]; linarith)
      have h3 : JoinedIn S q2 p0 := hseg q2 p0 fun t ht => hre_ge_M _ (by
        simp [q2, p0]; ring_nf; rfl)
      exact (h1.trans h2).trans h3
  have hpc : IsPathConnected S := ⟨p0, hre_ge_M p0 le_rfl, fun z hz => (hjoin_p0 z hz).symm⟩
  exact hpc.isConnected.isPreconnected

/-- Distance squared from the North Pole to `invStereoN (M : ℂ)` for real `M`. -/
lemma norm_N_sub_invStereoN_real (M : ℝ) :
    ‖(EuclideanSpace.single 2 1 : R3) - invStereoN (M : ℂ)‖ ^ 2 = 4 / (1 + M ^ 2) := by
  let N : R3 := EuclideanSpace.single 2 1
  rw [norm_sq_R3]
  have hMn : ‖(M : ℂ)‖ ^ 2 = M ^ 2 := by rw [𝓐                , 𝕙               , sq_abs]
  have h0 : (N - invStereoN (M : ℂ)) 0 = -(2 * M / (1 + M ^ 2)) := by
    change N 0 - invStereoN (M : ℂ) 0 = _
    rw [invStereoN_0, 𝒷                , hMn]; simp [N]
  have h1 : (N - invStereoN (M : ℂ)) 1 = 0 := by
    change N 1 - invStereoN (M : ℂ) 1 = _
    rw [invStereoN_1, 𝒳                ]; simp [N]
  have h2 : (N - invStereoN (M : ℂ)) 2 = 1 - (M ^ 2 - 1) / (1 + M ^ 2) := by
    change N 2 - invStereoN (M : ℂ) 2 = _
    rw [invStereoN_2, hMn]; simp [N]
  change (N - invStereoN (M : ℂ)) 0 ^ 2 + (N - invStereoN (M : ℂ)) 1 ^ 2 +
    (N - invStereoN (M : ℂ)) 2 ^ 2 = 4 / (1 + M ^ 2)
  rw [h0, h1, h2]
  have hD : 1 + M ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- On `S²`, removing two closed Euclidean balls of radius `1/4` centered on the equator leaves
a connected set `W'`. -/
lemma isPreconnected_sphere_sdiff_two_equator_caps {a0 a1 : R3}
    (ha0 : ‖a0‖ = 1) (ha1 : ‖a1‖ = 1) (ha0_2 : a0 2 = 0) (ha1_2 : a1 2 = 0) :
    IsPreconnected {y : R3 | ‖y‖ = 1 ∧ (1 / 4 : ℝ) < ‖y - a0‖ ∧ (1 / 4 : ℝ) < ‖y - a1‖} := by
  let N : R3 := EuclideanSpace.single 2 1
  let W' : Set R3 := {y : R3 | ‖y‖ = 1 ∧ (1 / 4 : ℝ) < ‖y - a0‖ ∧ (1 / 4 : ℝ) < ‖y - a1‖}
  -- Show `W' \ {N}` is the image under `invStereoN` of the complement of two closed disks in `ℂ`!
  let u0 : ℂ := ⟨a0 0, a0 1⟩
  let u1 : ℂ := ⟨a1 0, a1 1⟩
  have hu0 : ‖u0‖ = 1 := by
    have hsq : u0.re ^ 2 + u0.im ^ 2 = 1 := by
      have := norm_sq_R3 a0; rw [ha0, ha0_2] at this; simp [u0]; linarith
    have : ‖u0‖ ^ 2 = 1 := by rw [𝒯              , 𝒦                   ]; linarith
    nlinarith [norm_nonneg u0]
  have hu1 : ‖u1‖ = 1 := by
    have hsq : u1.re ^ 2 + u1.im ^ 2 = 1 := by
      have := norm_sq_R3 a1; rw [ha1, ha1_2] at this; simp [u1]; linarith
    have : ‖u1‖ ^ 2 = 1 := by rw [𝒯              , 𝒦                   ]; linarith
    nlinarith [norm_nonneg u1]
  let c0 : ℂ := ((32 / 31 : ℝ) : ℂ) * u0
  let c1 : ℂ := ((32 / 31 : ℝ) : ℂ) * u1
  let ρ : ℝ := 𝓒         63 / 31
  have hρ_pos : 0 < ρ := by positivity
  have hρ_sq : ρ ^ 2 = 63 / 961 := by
    simp only [ρ, div_pow, 𝓳            (by norm_num : (0 : ℝ) ≤ 63)]; norm_num
  have hcap_iff : ∀ (a : R3) (u : ℂ), ‖a‖ = 1 → a 2 = 0 → u = ⟨a 0, a 1⟩ →
      ∀ w : ℂ, (1 / 4 : ℝ) < ‖invStereoN w - a‖ ↔ ρ < ‖w - ((32 / 31 : ℝ) : ℂ) * u‖ := by
    intro a u ha ha2 hu w
    have hsq_a : a 0 ^ 2 + a 1 ^ 2 = 1 := by
      have := norm_sq_R3 a; rw [ha, ha2] at this; linarith
    have hD : 0 < 1 + ‖w‖ ^ 2 := by positivity
    have hdist_sq : ‖invStereoN w - a‖ ^ 2 =
        2 - 4 * (w.re * a 0 + w.im * a 1) / (1 + ‖w‖ ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, invStereoN_norm, ha,
        real_inner_comm a (invStereoN w), inner_R3, invStereoN_0, invStereoN_1, ha2]
      ring
    have hdisk_sq : ‖w - ((32 / 31 : ℝ) : ℂ) * u‖ ^ 2 =
        ‖w‖ ^ 2 - (64 / 31) * (w.re * a 0 + w.im * a 1) + 1024 / 961 := by
      rw [𝒯              , 𝒦                   , 𝒯              , 𝒦                   , hu]
      simp only [𝔰             , 𝔱             , 𝒸             , 𝒹             ,
        𝒷                , 𝒳                , zero_mul, sub_zero, add_zero]
      nlinarith [hsq_a]
    constructor
    · intro hlt
      have h1 : (1 / 16 : ℝ) < ‖invStereoN w - a‖ ^ 2 := by
        have := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 1 / 4) two_ne_zero
        norm_num at this; exact this
      rw [hdist_sq] at h1
      have h2 : 4 * (w.re * a 0 + w.im * a 1) < (31 / 16) * (1 + ‖w‖ ^ 2) := by
        have := (div_lt_iff₀ hD).mp (by linarith : 4 * (w.re * a 0 + w.im * a 1) / (1 + ‖w‖ ^ 2) < 31 / 16)
        linarith
      have h3 : ρ ^ 2 < ‖w - ((32 / 31 : ℝ) : ℂ) * u‖ ^ 2 := by
        rw [hρ_sq, hdisk_sq]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h3
    · intro hlt
      have h1 : ρ ^ 2 < ‖w - ((32 / 31 : ℝ) : ℂ) * u‖ ^ 2 :=
        pow_lt_pow_left₀ hlt hρ_pos.le two_ne_zero
      rw [hρ_sq, hdisk_sq] at h1
      have h2 : 4 * (w.re * a 0 + w.im * a 1) / (1 + ‖w‖ ^ 2) < 31 / 16 := by
        rw [div_lt_iff₀ hD]; linarith
      have h3 : (1 / 4 : ℝ) ^ 2 < ‖invStereoN w - a‖ ^ 2 := by rw [hdist_sq]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h3
  -- Rotate & translate `ℂ` so `c0 ↦ 0` and `c1 ↦ d : ℝ`
  let U_C : Set ℂ := {w : ℂ | ρ < ‖w - c0‖ ∧ ρ < ‖w - c1‖}
  have hUC_conn : IsPreconnected U_C := by
    let α : ℂ := if c1 = c0 then 1 else star (c1 - c0) / (‖c1 - c0‖ : ℂ)
    have hα : ‖α‖ = 1 := by
      dsimp only [α]; split_ifs with h
      · simp
      · have hne : ‖c1 - c0‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
        rw [norm_div, norm_star, 𝓐                , 𝒽                   (norm_nonneg _), div_self hne]
    let d : ℝ := (α * (c1 - c0)).re
    have hd_eq : α * (c1 - c0) = (d : ℂ) := by
      apply 𝒪          
      · simp [d]
      · simp only [𝒳                ]
        dsimp only [α]; split_ifs with h
        · rw [h, sub_self, mul_zero, 𝔫              ]
        · have hprod : star (c1 - c0) * (c1 - c0) = ((‖c1 - c0‖ ^ 2 : ℝ) : ℂ) := by
            rw [𝓅               , mul_comm, 𝓻               , 𝓫                        ]
          rw [div_mul_eq_mul_div, hprod]
          have : (((‖c1 - c0‖ ^ 2 : ℝ) : ℂ) / (‖c1 - c0‖ : ℂ)) = ((‖c1 - c0‖ ^ 2 / ‖c1 - c0‖ : ℝ) : ℂ) := by
            push_cast; rfl
          rw [this, 𝒳                ]
    have hα_mul : α * star α = 1 := by
      have h1 : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [𝓅               , 𝓻               , 𝓫                        ]
      rw [h1, hα]; norm_num
    let Tinv : ℂ → ℂ := fun z => star α * z + c0
    have himg : U_C = Tinv '' {z : ℂ | ρ < ‖z‖ ∧ ρ < ‖z - (d : ℂ)‖} := by
      ext w; constructor
      · intro ⟨h0, h1⟩
        refine ⟨α * (w - c0), ⟨?_, ?_⟩, ?_⟩
        · rw [norm_mul, hα, one_mul]; exact h0
        · rw [← hd_eq, ← mul_sub, show w - c0 - (c1 - c0) = w - c1 by ring, norm_mul, hα, one_mul]; exact h1
        · dsimp only [Tinv]; rw [← mul_assoc, mul_comm (star α) α, hα_mul, one_mul, sub_add_cancel]
      · rintro ⟨z, ⟨h0, h1⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · dsimp only [Tinv]; rw [add_sub_cancel_right, norm_mul, norm_star, hα, one_mul]; exact h0
        · dsimp only [Tinv]
          have hsub : star α * z + c0 - c1 = star α * (z - (d : ℂ)) := by
            rw [mul_sub, ← hd_eq, ← mul_assoc, mul_comm (star α) α, hα_mul, one_mul]; ring
          rw [hsub, norm_mul, norm_star, hα, one_mul]; exact h1
    rw [himg]
    exact (isPreconnected_compl_two_disks d ρ hρ_pos).image Tinv (by fun_prop : Continuous Tinv).continuousOn
  -- `W' \ {N} = invStereoN '' U_C`, which is preconnected, and `N ∈ closure (W' \ {N})`!
  have hW'_sub : invStereoN '' U_C ⊆ W' := by
    rintro _ ⟨w, ⟨h0, h1⟩, rfl⟩
    exact ⟨invStereoN_norm w,
      (hcap_iff a0 u0 ha0 ha0_2 rfl w).mpr h0,
      (hcap_iff a1 u1 ha1 ha1_2 rfl w).mpr h1⟩
  have hW'_clos : W' ⊆ closure (invStereoN '' U_C) := by
    intro y ⟨hy, h0, h1⟩
    by_cases hy2 : y 2 ≠ 1
    · apply subset_closure
      refine ⟨stereoN y, ⟨?_, ?_⟩, invStereoN_stereoN hy hy2⟩
      · exact (hcap_iff a0 u0 ha0 ha0_2 rfl (stereoN y)).mp (by rwa [invStereoN_stereoN hy hy2])
      · exact (hcap_iff a1 u1 ha1 ha1_2 rfl (stereoN y)).mp (by rwa [invStereoN_stereoN hy hy2])
    · push Not at hy2
      have hyN : y = N := by
        have hsum := norm_sq_R3 y; rw [hy, hy2] at hsum
        have h00 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        have h11 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        ext i; fin_cases i <;> simp [N, h00, h11, hy2]
      rw [hyN, Metric.mem_closure_iff]
      intro ε hε
      -- Take `w = R_big` real and huge: `invStereoN R_big → N` and `R_big ∈ U_C`!
      let M : ℝ := max (32 / 31 + ρ + 1) (2 / ε + 1)
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      have hM_in : (M : ℂ) ∈ U_C := by
        have hM_gt : 32 / 31 + ρ < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hc0_norm : ‖c0‖ = 32 / 31 := by
          simp only [c0, norm_mul, 𝓐                , 𝒽                   (by norm_num : (0 : ℝ) ≤ 32 / 31),
            hu0, mul_one]
        have hc1_norm : ‖c1‖ = 32 / 31 := by
          simp only [c1, norm_mul, 𝓐                , 𝒽                   (by norm_num : (0 : ℝ) ≤ 32 / 31),
            hu1, mul_one]
        have hMn : ‖(M : ℂ)‖ = M := by simp [abs_of_pos hM_pos]
        refine ⟨?_, ?_⟩
        · calc ρ < M - 32 / 31 := lt_sub_iff_add_lt.mpr (by rw [add_comm]; exact hM_gt)
            _ = ‖(M : ℂ)‖ - ‖c0‖ := by rw [hMn, hc0_norm]
            _ ≤ ‖(M : ℂ) - c0‖ := norm_sub_norm_le _ _
        · calc ρ < M - 32 / 31 := lt_sub_iff_add_lt.mpr (by rw [add_comm]; exact hM_gt)
            _ = ‖(M : ℂ)‖ - ‖c1‖ := by rw [hMn, hc1_norm]
            _ ≤ ‖(M : ℂ) - c1‖ := norm_sub_norm_le _ _
      refine ⟨invStereoN (M : ℂ), ⟨(M : ℂ), hM_in, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖N - invStereoN (M : ℂ)‖ ^ 2 = 4 / (1 + M ^ 2) :=
        norm_N_sub_invStereoN_real M
      have hlt : 4 / (1 + M ^ 2) < ε ^ 2 := by
        have hMε : 2 / ε < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have h1 : 4 / ε ^ 2 < M ^ 2 := by
          have := mul_lt_mul'' hMε hMε (by positivity) (by positivity)
          ring_nf at this ⊢; exact this
        have h2 : 4 / ε ^ 2 < 1 + M ^ 2 := by linarith
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ (pow_pos hε 2)).mp h2
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [hsq]; exact hlt)
  exact (hUC_conn.image invStereoN contDiff_invStereoN.continuous.continuousOn).subset_closure
    hW'_sub hW'_clos

/-- On `S²`, removing two closed Euclidean balls of radius `1/4` leaves a connected set `W`. -/
lemma isPreconnected_sphere_sdiff_two_caps {q₀ q₁ : R3} (hq₀ : ‖q₀‖ = 1) (hq₁ : ‖q₁‖ = 1) :
    IsPreconnected {y : R3 | ‖y‖ = 1 ∧ (1 / 4 : ℝ) < ‖y - q₀‖ ∧ (1 / 4 : ℝ) < ‖y - q₁‖} := by
  obtain ⟨p, hp, hp0, hp1⟩ := exists_unit_ortho_two q₀ q₁ hq₀ hq₁
  let N : R3 := EuclideanSpace.single 2 1
  have hN : ‖N‖ = 1 := by simp [N]
  let R := householder p N hp hN
  have hRp : R p = N := householder_apply_eq p N hp hN
  let a0 := R q₀
  let a1 := R q₁
  have ha0 : ‖a0‖ = 1 := by simp [a0, hq₀]
  have ha1 : ‖a1‖ = 1 := by simp [a1, hq₁]
  have ha0_2 : a0 2 = 0 := by
    have h1 : ⟪N, a0⟫ = 0 := by rw [← hRp, R.inner_map_map, hp0]
    rw [inner_R3] at h1; simpa [N] using h1
  have ha1_2 : a1 2 = 0 := by
    have h1 : ⟪N, a1⟫ = 0 := by rw [← hRp, R.inner_map_map, hp1]
    rw [inner_R3] at h1; simpa [N] using h1
  let W' : Set R3 := {y : R3 | ‖y‖ = 1 ∧ (1 / 4 : ℝ) < ‖y - a0‖ ∧ (1 / 4 : ℝ) < ‖y - a1‖}
  have hW' : IsPreconnected W' := isPreconnected_sphere_sdiff_two_equator_caps ha0 ha1 ha0_2 ha1_2
  have hW_eq : {y : R3 | ‖y‖ = 1 ∧ (1 / 4 : ℝ) < ‖y - q₀‖ ∧ (1 / 4 : ℝ) < ‖y - q₁‖} = R.symm '' W' := by
    ext y; constructor
    · intro ⟨hy, h0, h1⟩
      refine ⟨R y, ⟨by simp [hy], ?_, ?_⟩, R.symm_apply_apply y⟩
      · have : R y - a0 = R (y - q₀) := by simp [a0]
        rw [this, R.norm_map]; exact h0
      · have : R y - a1 = R (y - q₁) := by simp [a1]
        rw [this, R.norm_map]; exact h1
    · rintro ⟨x, ⟨hx, h0, h1⟩, rfl⟩
      refine ⟨by simp [hx], ?_, ?_⟩
      · have : R.symm x - q₀ = R.symm (x - a0) := by simp [a0]
        rw [this, R.symm.norm_map]; exact h0
      · have : R.symm x - q₁ = R.symm (x - a1) := by simp [a1]
        rw [this, R.symm.norm_map]; exact h1
  rw [hW_eq]
  exact hW'.image _ R.symm.continuous.continuousOn

/-- A holomorphic sphere map `V : ℂ → S²` is locally open into `S²`. -/
lemma isHoloSphereMap_open_image {V : ℂ → R3} (h : IsHarmonicMapS2 V) (hhol : IsHoloSphereMap V)
    {A : Set ℂ} (hA : IsOpen A) :
    ∃ U : Set R3, IsOpen U ∧ V '' A = U ∩ {y : R3 | ‖y‖ = 1} := by
  -- For each `z ∈ A`, there is an open ball in `R3` around `V z` whose intersection with `S²` is in `V '' A`!
  have hloc : ∀ z ∈ A, ∃ δ > 0, ball (V z) δ ∩ {y : R3 | ‖y‖ = 1} ⊆ V '' A := by
    intro z hzA
    by_cases h2 : V z 2 ≠ 1
    · have hVN : IsOpen {ζ : ℂ | V ζ 2 ≠ 1} :=
        isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp h.smooth.continuous)
      have han : AnalyticAt ℂ (stereoN ∘ V) z := hhol.holN.analyticAt (hVN.mem_nhds h2)
      rcases han.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
      · exfalso
        have hconstV : ∀ᶠ ζ in 𝓝 z, V ζ = V z := by
          filter_upwards [hconst, hVN.mem_nhds h2] with ζ hζ hζ2
          rw [← invStereoN_stereoN (h.norm_eq_one ζ) hζ2, ← invStereoN_stereoN (h.norm_eq_one z) h2]
          exact congrArg invStereoN hζ
        obtain ⟨ζ, hζne, hζeq⟩ := ((hhol.nonconst z).and_eventually hconstV).exists
        exact hζne hζeq
      · have himg : (stereoN ∘ V) '' (A ∩ {ζ : ℂ | V ζ 2 ≠ 1}) ∈ 𝓝 (stereoN (V z)) :=
          hopen (𝓴                    (𝓀                (hA.mem_nhds hzA) (hVN.mem_nhds h2)))
        have hcont_sN : ContinuousAt stereoN (V z) :=
          contDiffOn_stereoN.continuousOn.continuousAt
            ((isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds h2)
        have hpre : stereoN ⁻¹' ((stereoN ∘ V) '' (A ∩ {ζ : ℂ | V ζ 2 ≠ 1})) ∩ {y : R3 | y 2 ≠ 1} ∈ 𝓝 (V z) :=
          𝓀                (hcont_sN.preimage_mem_nhds himg)
            ((isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds h2)
        obtain ⟨δ, hδ, hBδ⟩ := Metric.mem_nhds_iff.mp hpre
        refine ⟨δ, hδ, fun y ⟨hyB, hynorm⟩ => ?_⟩
        obtain ⟨⟨ζ, ⟨hζA, hζ2⟩, hζeq⟩, hy2⟩ := hBδ hyB
        refine ⟨ζ, hζA, ?_⟩
        rw [← invStereoN_stereoN (h.norm_eq_one ζ) hζ2, ← invStereoN_stereoN hynorm hy2]
        exact congrArg invStereoN hζeq
    · push Not at h2
      have h2S : V z 2 ≠ -1 := by rw [h2]; norm_num
      have hVS : IsOpen {ζ : ℂ | V ζ 2 ≠ -1} :=
        isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp h.smooth.continuous)
      have han : AnalyticAt ℂ (stereoS ∘ V) z := hhol.holS.analyticAt (hVS.mem_nhds h2S)
      rcases han.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
      · exfalso
        have hconstV : ∀ᶠ ζ in 𝓝 z, V ζ = V z := by
          filter_upwards [hconst, hVS.mem_nhds h2S] with ζ hζ hζ2
          have hζ2' : reflectZ (V ζ) 2 ≠ 1 := by
            change -V ζ 2 ≠ 1; intro h'; exact hζ2 (by linarith)
          have hz2' : reflectZ (V z) 2 ≠ 1 := by
            change -V z 2 ≠ 1; intro h'; exact h2S (by linarith)
          have h1 := congrArg invStereoN (show stereoN (reflectZ (V ζ)) = stereoN (reflectZ (V z)) from hζ)
          rw [invStereoN_stereoN (by simp [h.norm_eq_one ζ]) hζ2',
              invStereoN_stereoN (by simp [h.norm_eq_one z]) hz2'] at h1
          exact reflectZ.injective h1
        obtain ⟨ζ, hζne, hζeq⟩ := ((hhol.nonconst z).and_eventually hconstV).exists
        exact hζne hζeq
      · have himg : (stereoS ∘ V) '' (A ∩ {ζ : ℂ | V ζ 2 ≠ -1}) ∈ 𝓝 (stereoS (V z)) :=
          hopen (𝓴                    (𝓀                (hA.mem_nhds hzA) (hVS.mem_nhds h2S)))
        have hcont_sS : ContinuousAt stereoS (V z) := by
          have hz2' : reflectZ (V z) 2 ≠ 1 := by change -V z 2 ≠ 1; rw [h2]; norm_num
          exact (contDiffOn_stereoN.continuousOn.continuousAt
            ((isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds hz2')).comp
            reflectZ.continuous.continuousAt
        have hpre : stereoS ⁻¹' ((stereoS ∘ V) '' (A ∩ {ζ : ℂ | V ζ 2 ≠ -1})) ∩ {y : R3 | y 2 ≠ -1} ∈ 𝓝 (V z) :=
          𝓀                (hcont_sS.preimage_mem_nhds himg)
            ((isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds h2S)
        obtain ⟨δ, hδ, hBδ⟩ := Metric.mem_nhds_iff.mp hpre
        refine ⟨δ, hδ, fun y ⟨hyB, hynorm⟩ => ?_⟩
        obtain ⟨⟨ζ, ⟨hζA, hζ2⟩, hζeq⟩, hy2⟩ := hBδ hyB
        refine ⟨ζ, hζA, ?_⟩
        have hζ2' : reflectZ (V ζ) 2 ≠ 1 := by change -V ζ 2 ≠ 1; intro h'; exact hζ2 (by linarith)
        have hy2' : reflectZ y 2 ≠ 1 := by change -y 2 ≠ 1; intro h'; exact hy2 (by linarith)
        have h1 := congrArg invStereoN (show stereoN (reflectZ (V ζ)) = stereoN (reflectZ y) from hζeq)
        have hyn : ‖y‖ = 1 := hynorm
        rw [invStereoN_stereoN (by simp [h.norm_eq_one ζ]) hζ2',
            invStereoN_stereoN (by simp [hyn]) hy2'] at h1
        exact reflectZ.injective h1
  choose δ hδpos hδsub using hloc
  refine ⟨⋃ (z : A), ball (V z.1) (δ z.1 z.2), isOpen_iUnion fun z => isOpen_ball, ?_⟩
  ext y; constructor
  · rintro ⟨z, hzA, rfl⟩
    exact ⟨mem_iUnion.mpr ⟨⟨z, hzA⟩, mem_ball_self (hδpos z hzA)⟩, h.norm_eq_one z⟩
  · rintro ⟨hyU, hynorm⟩
    obtain ⟨⟨z, hzA⟩, hyB⟩ := mem_iUnion.mp hyU
    exact hδsub z hzA ⟨hyB, hynorm⟩

/-- Courant-Lebesgue lemma: for every `R ≥ 1`, there exists `r ∈ [R, e * R]` such that
the image of the circle `‖z‖ = r` under `V` lies in `closedBall (V r) (√(2π * E(R)))`. -/
lemma courant_lebesgue_circle {V : ℂ → R3} (h : IsHarmonicMapS2 V) (R : ℝ) (hR : 1 ≤ R) :
    let E_R : ℝ := ∫ z in {z : ℂ | R ≤ ‖z‖}, (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2)
    ∃ r ∈ Icc R (𝓂        1 * R),
      ∀ z : ℂ, ‖z‖ = r → ‖V z - V (r : ℂ)‖ ≤ 𝓒         (2 * Real.pi * E_R) := by
  intro E_R
  have hR_pos : 0 < R := by linarith
  have heR_gt : R < 𝓂        1 * R := by
    have : 1 < 𝓂        1 := by linarith [𝕣                   (one_ne_zero)]
    nlinarith
  -- Angular derivative `∂_θ V(r e^{iθ})` has norm squared `≤ r² (‖Vx‖² + ‖Vy‖²)`
  have hang_deriv : ∀ r θ : ℝ,
      HasDerivAt (fun t : ℝ => V (𝒢.symm                  (r, t)))
        ((-r * 𝒵        θ) • Vx V (𝒢.symm                  (r, θ)) +
         (r * 𝒶        θ) • Vy V (𝒢.symm                  (r, θ))) θ := by
    intro r θ
    have hcurve : HasDerivAt (fun t : ℝ => 𝒢.symm                  (r, t))
        (⟨-r * 𝒵        θ, r * 𝒶        θ⟩ : ℂ) θ := by
      have heq : (fun t : ℝ => 𝒢.symm                  (r, t)) =
          fun t => 𝒥                 (r * 𝒶        t) + Complex.I • 𝒥                 (r * 𝒵        t) := by
        funext t; rw [𝒰                            ]
        apply 𝒪           <;> simp
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ => 𝒥                 (r * 𝒶        t))
          (𝒥                 (-r * 𝒵        θ)) θ := by
        have := (𝕞                   θ).const_mul r
        have hcomp := 𝒥.hasFDerivAt.comp_hasDerivAt                 θ this
        exact hcomp.congr_deriv (by simp [𝒻                      ])
      have h2 : HasDerivAt (fun t : ℝ => Complex.I • 𝒥                 (r * 𝒵        t))
          (Complex.I • 𝒥                 (r * 𝒶        θ)) θ := by
        have := (𝕝                   θ).const_mul r
        have hcomp := (𝒥.hasFDerivAt.comp_hasDerivAt                 θ this).const_smul Complex.I
        exact hcomp.congr_deriv (by simp)
      exact (h1.add h2).congr_deriv (by
        apply 𝒪          
        · simp only [𝓗             , 𝒻                      , 𝒷                ,
            smul_eq_mul, 𝒸             , 𝒱           , 𝒲           , 𝒳                ]; ring
        · simp only [𝓘             , 𝒻                      , 𝒳                ,
            smul_eq_mul, 𝒹             , 𝒱           , 𝒲           , 𝒷                ]; ring)
    have hVd := ((h.smooth.differentiable (by simp)).differentiableAt
      (x := 𝒢.symm                  (r, θ))).hasFDerivAt
    have hcomp := hVd.comp_hasDerivAt θ hcurve
    refine hcomp.congr_deriv ?_
    have hvec : (⟨-r * 𝒵        θ, r * 𝒶        θ⟩ : ℂ) =
        (-r * 𝒵        θ) • (1 : ℂ) + (r * 𝒶        θ) • Complex.I := by
      apply 𝒪          
      · simp only [𝓗             , 𝓜                , 𝒸             , 𝒷                ,
          𝒳                , 𝓦             , 𝓧             , 𝒱           , 𝒲           ]; ring
      · simp only [𝓘             , 𝓜                , 𝒹             , 𝒷                ,
          𝒳                , 𝓦             , 𝓧             , 𝒱           , 𝒲           ]; ring
    rw [hvec, map_add, map_smul, map_smul]; rfl
  let g_ang : ℝ → ℝ → ℝ := fun r θ =>
    ‖(-r * 𝒵        θ) • Vx V (𝒢.symm                  (r, θ)) +
     (r * 𝒶        θ) • Vy V (𝒢.symm                  (r, θ))‖ ^ 2
  have hg_le : ∀ r θ : ℝ,
      g_ang r θ ≤ r ^ 2 * (‖Vx V (𝒢.symm                  (r, θ))‖ ^ 2 +
        ‖Vy V (𝒢.symm                  (r, θ))‖ ^ 2) := by
    intro r θ
    set z := 𝒢.symm                  (r, θ)
    have htri : ‖(-r * 𝒵        θ) • Vx V z + (r * 𝒶        θ) • Vy V z‖ ≤
        |r * 𝒵        θ| * ‖Vx V z‖ + |r * 𝒶        θ| * ‖Vy V z‖ := by
      calc _ ≤ ‖(-r * 𝒵        θ) • Vx V z‖ + ‖(r * 𝒶        θ) • Vy V z‖ := norm_add_le _ _
        _ = |-r * 𝒵        θ| * ‖Vx V z‖ + |r * 𝒶        θ| * ‖Vy V z‖ := by
          simp [norm_smul]
        _ = |r * 𝒵        θ| * ‖Vx V z‖ + |r * 𝒶        θ| * ‖Vy V z‖ := by
          rw [show -r * 𝒵        θ = -(r * 𝒵        θ) by ring, abs_neg]
    have hcs : (|r * 𝒵        θ| * ‖Vx V z‖ + |r * 𝒶        θ| * ‖Vy V z‖) ^ 2 ≤
        ((r * 𝒵        θ) ^ 2 + (r * 𝒶        θ) ^ 2) * (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) := by
      have hsq1 : |r * 𝒵        θ| ^ 2 = (r * 𝒵        θ) ^ 2 := sq_abs _
      have hsq2 : |r * 𝒶        θ| ^ 2 = (r * 𝒶        θ) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|r * 𝒵        θ| * ‖Vy V z‖ - |r * 𝒶        θ| * ‖Vx V z‖), hsq1, hsq2]
    have htrig : (r * 𝒵        θ) ^ 2 + (r * 𝒶        θ) ^ 2 = r ^ 2 := by
      have := 𝕗                      θ; nlinarith
    calc g_ang r θ ≤ (|r * 𝒵        θ| * ‖Vx V z‖ + |r * 𝒶        θ| * ‖Vy V z‖) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ _ := by rw [← htrig]; exact hcs
  -- Integrate `g_ang r θ / r` over `r ∈ (R, eR)`, `θ ∈ (-π, π)` and bound by `E_R`!
  have hpolar_cont : Continuous (fun p : ℝ × ℝ => 𝒢.symm                  p) := by
    have : (fun p : ℝ × ℝ => 𝒢.symm                  p) =
        fun p => (p.1 : ℂ) * (𝒶        p.2 + 𝒵        p.2 * Complex.I) := by
      funext p; exact 𝒰                             p
    rw [this]; fun_prop
  have hVx_cont : Continuous (Vx V) :=
    ((h.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have hVy_cont : Continuous (Vy V) :=
    ((h.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have hg_cont : Continuous (fun p : ℝ × ℝ => g_ang p.1 p.2) := by
    refine Continuous.pow (Continuous.norm ?_) 2
    refine Continuous.add ?_ ?_
    · exact ((continuous_fst.neg.mul (𝓹.comp                   continuous_snd)).smul
        (hVx_cont.comp hpolar_cont))
    · exact ((continuous_fst.mul (𝓺.comp                   continuous_snd)).smul
        (hVy_cont.comp hpolar_cont))
  have hER_nn : 0 ≤ E_R := setIntegral_nonneg (measurableSet_le measurable_const continuous_norm.measurable)
    (fun _ _ => by positivity)
  have hER_eq_lint : ∫⁻ z in {z : ℂ | R ≤ ‖z‖}, 𝒜              (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) =
      𝒜              E_R := by
    rw [← ofReal_integral_eq_lintegral_ofReal h.finite_energy.integrableOn
      (ae_of_all _ fun _ => by positivity)]
  have hI_le : ∫⁻ r in Ioo R (𝓂        1 * R),
      𝒜              (r⁻¹ * ∫ θ in Ioo (-Real.pi) Real.pi, g_ang r θ) ≤ 𝒜              E_R := by
    have hstep1 : ∫⁻ r in Ioo R (𝓂        1 * R),
        𝒜              (r⁻¹ * ∫ θ in Ioo (-Real.pi) Real.pi, g_ang r θ) =
        ∫⁻ p in Ioo R (𝓂        1 * R) ×ˢ Ioo (-Real.pi) Real.pi,
          𝒜              (p.1⁻¹ * g_ang p.1 p.2) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hmeas : Measurable (fun p : ℝ × ℝ => 𝒜              (p.1⁻¹ * g_ang p.1 p.2)) :=
        𝒬.measurable.comp                        
          ((continuous_fst.measurable.inv).mul hg_cont.measurable)
      rw [lintegral_prod _ hmeas.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hrpos : 0 < r := lt_trans hR_pos hr.1
      have hint_θ : IntegrableOn (fun θ => g_ang r θ) (Ioo (-Real.pi) Real.pi) volume :=
        (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hmeas_g : Measurable (fun y : ℝ => 𝒜              (g_ang r y)) :=
        𝒬.measurable.comp                        
          (hg_cont.comp (continuous_const.prodMk continuous_id)).measurable
      rw [𝒴                  (inv_nonneg.mpr hrpos.le),
        ofReal_integral_eq_lintegral_ofReal hint_θ (ae_of_all _ fun _ => sq_nonneg _),
        ← lintegral_const_mul _ hmeas_g]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      rw [← 𝒴                  (inv_nonneg.mpr hrpos.le)]
    rw [hstep1, ← hER_eq_lint]
    calc ∫⁻ p in Ioo R (𝓂        1 * R) ×ˢ Ioo (-Real.pi) Real.pi,
            𝒜              (p.1⁻¹ * g_ang p.1 p.2)
        ≤ ∫⁻ p in Ioo R (𝓂        1 * R) ×ˢ Ioo (-Real.pi) Real.pi,
            𝒜              p.1 * 𝒜              (‖Vx V (𝒢.symm                  p)‖ ^ 2 +
              ‖Vy V (𝒢.symm                  p)‖ ^ 2) := by
          refine setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
          have hp1 : 0 < p.1 := lt_trans hR_pos hp.1.1
          rw [← 𝒴                  hp1.le]
          refine 𝒾                        ?_
          calc p.1⁻¹ * g_ang p.1 p.2
              ≤ p.1⁻¹ * (p.1 ^ 2 * (‖Vx V (𝒢.symm                  p)‖ ^ 2 +
                ‖Vy V (𝒢.symm                  p)‖ ^ 2)) := by gcongr; exact hg_le p.1 p.2
            _ = p.1 * (‖Vx V (𝒢.symm                  p)‖ ^ 2 +
                ‖Vy V (𝒢.symm                  p)‖ ^ 2) := by field_simp
      _ ≤ ∫⁻ p in polarCoord.target,
            𝒜              p.1 * ({z : ℂ | R ≤ ‖z‖}.indicator
              (fun z => 𝒜              (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2)) (𝒢.symm                  p)) := by
          calc ∫⁻ p in Ioo R (𝓂        1 * R) ×ˢ Ioo (-Real.pi) Real.pi, _
              = ∫⁻ p in Ioo R (𝓂        1 * R) ×ˢ Ioo (-Real.pi) Real.pi,
                  𝒜              p.1 * ({z : ℂ | R ≤ ‖z‖}.indicator
                    (fun z => 𝒜              (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2)) (𝒢.symm                  p)) := by
                refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
                have hmem : 𝒢.symm                  p ∈ {z : ℂ | R ≤ ‖z‖} := by
                  simp only [mem_ofPred_eq, 𝓍                           ]
                  rw [abs_of_pos (lt_trans hR_pos hp.1.1)]; exact hp.1.1.le
                rw [𝓇                    hmem]
            _ ≤ _ := by
                refine lintegral_mono_set ?_
                rw [polarCoord_target]
                exact prod_mono (fun r hr => lt_trans hR_pos hr.1) Subset.rfl
      _ = ∫⁻ z : ℂ, {z : ℂ | R ≤ ‖z‖}.indicator
            (fun z => 𝒜              (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2)) z := by
          simpa only [smul_eq_mul] using 𝓃                                     
            ({z : ℂ | R ≤ ‖z‖}.indicator (fun z => 𝒜              (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2)))
      _ = ∫⁻ z in {z : ℂ | R ≤ ‖z‖}, 𝒜              (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) :=
          lintegral_indicator (measurableSet_le measurable_const continuous_norm.measurable) _
  -- Deduce existence of `r ∈ Icc R (e * R)` with `∫ θ in Ioo (-π) π, g_ang r θ ≤ E_R`!
  have hex_r : ∃ r ∈ Icc R (𝓂        1 * R),
      ∫ θ in Ioo (-Real.pi) Real.pi, g_ang r θ ≤ E_R := by
    by_contra hall
    push Not at hall
    -- Since `r ↦ ∫ θ in Ioo (-π) π, g_ang r θ` is continuous on compact `[R, eR]`, it has a min > E_R!
    let ψ : ℝ → ℝ := fun r => ∫ θ in (-Real.pi)..Real.pi, g_ang r θ
    have hψ_eq : ∀ r, ∫ θ in Ioo (-Real.pi) Real.pi, g_ang r θ = ψ r := fun r => by
      simp only [ψ]
      rw [intervalIntegral.integral_of_le (by linarith [𝓆          ]), integral_Ioc_eq_integral_Ioo]
    have hψ_cont : Continuous ψ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont (-Real.pi) Real.pi
    obtain ⟨r_min, hr_min, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr heR_gt.le) hψ_cont.continuousOn
    have hgt : E_R < ψ r_min := by rw [← hψ_eq]; exact hall r_min hr_min
    -- Then `∫⁻ r in Ioo R (eR), ofReal (r⁻¹ * ψ r) ≥ ofReal (ψ r_min) * ∫⁻ r in Ioo R (eR), ofReal (r⁻¹) = ofReal (ψ r_min)`!
    have hlog : ∫⁻ r in Ioo R (𝓂        1 * R), 𝒜              (r⁻¹ * ψ r_min) =
        𝒜              (ψ r_min) := by
      have hint_inv : IntegrableOn (fun r : ℝ => r⁻¹ * ψ r_min) (Ioo R (𝓂        1 * R)) volume := by
        have hcont_inv : ContinuousOn (fun r : ℝ => r⁻¹ * ψ r_min) (Icc R (𝓂        1 * R)) :=
          (continuousOn_id.inv₀ (fun r hr => (lt_of_lt_of_le hR_pos hr.1).ne')).mul continuousOn_const
        exact hcont_inv.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_inv
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => by
          have hrpos : 0 < r := lt_trans hR_pos hr.1
          have hψpos : 0 < ψ r_min := lt_of_le_of_lt hER_nn hgt
          positivity)]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le heR_gt.le,
        intervalIntegral.integral_mul_const,
        integral_inv_of_pos hR_pos (lt_trans hR_pos heR_gt)]
      rw [mul_div_cancel_right₀ _ hR_pos.ne', 𝕚           , one_mul]
    have hle_contra : 𝒜              (ψ r_min) ≤ 𝒜              E_R := by
      rw [← hlog]
      refine le_trans (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_) hI_le
      refine 𝒾                        ?_
      rw [hψ_eq]
      have hrpos : 0 < r := lt_trans hR_pos hr.1
      have hle_min : ψ r_min ≤ ψ r := hmin (Ioo_subset_Icc_self hr)
      gcongr
    have := (𝓌                            hER_nn).mp hle_contra
    linarith
  obtain ⟨r, hr, hrad_bound⟩ := hex_r
  refine ⟨r, hr, fun z hz => ?_⟩
  -- Write `z = polarCoord.symm (r, θ)` for some `θ ∈ [-π, π]`!
  have hrpos : 0 < r := lt_of_lt_of_le hR_pos hr.1
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
  let θ : ℝ := 𝔂           z
  have hθ_mem : θ ∈ Icc (-Real.pi) Real.pi := ⟨(𝓱                     z).le, 𝓷                 z⟩
  have hz_polar : z = 𝒢.symm                  (r, θ) := by
    rw [𝒰                            , ← hz]
    simpa [θ, mul_comm] using (𝓛                                  z).symm
  have hr_polar : (r : ℂ) = 𝒢.symm                  (r, 0) := by
    rw [𝒰                            ]; simp
  rw [hz_polar, hr_polar]
  -- By FTC + Cauchy-Schwarz on `[0, θ]` (or `[θ, 0]`):
  let γ : ℝ → R3 := fun t => V (𝒢.symm                  (r, t))
  let γ' : ℝ → R3 := fun t =>
    (-r * 𝒵        t) • Vx V (𝒢.symm                  (r, t)) +
    (r * 𝒶        t) • Vy V (𝒢.symm                  (r, t))
  have hγ'_cont : Continuous γ' :=
    ((continuous_const.mul 𝓹                  ).smul (hVx_cont.comp (hpolar_cont.comp (continuous_const.prodMk continuous_id)))).add
      ((continuous_const.mul 𝓺                  ).smul (hVy_cont.comp (hpolar_cont.comp (continuous_const.prodMk continuous_id))))
  have hftc : γ θ - γ 0 = ∫ t in (0 : ℝ)..θ, γ' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hang_deriv r t)
      (hγ'_cont.intervalIntegrable 0 θ)).symm
  have hlen : ‖γ θ - γ 0‖ ≤ ∫ t in (-Real.pi)..Real.pi, ‖γ' t‖ := by
    rw [hftc]
    have hint_norm : IntegrableOn (fun t => ‖γ' t‖) (Ioc (-Real.pi) Real.pi) volume :=
      (continuous_norm.comp hγ'_cont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rcases le_total 0 θ with h0θ | hθ0
    · calc ‖∫ t in (0 : ℝ)..θ, γ' t‖
          ≤ ∫ t in (0 : ℝ)..θ, ‖γ' t‖ := intervalIntegral.norm_integral_le_integral_norm h0θ
        _ ≤ ∫ t in (-Real.pi)..Real.pi, ‖γ' t‖ := by
            rw [intervalIntegral.integral_of_le h0θ, intervalIntegral.integral_of_le (by linarith [𝓆          ])]
            exact setIntegral_mono_set hint_norm (ae_of_all _ fun _ => norm_nonneg _)
              (Eventually.of_forall (Ioc_subset_Ioc (by linarith [𝓆          ]) hθ_mem.2))
    · rw [intervalIntegral.integral_symm, norm_neg]
      calc ‖∫ t in θ..(0 : ℝ), γ' t‖
          ≤ ∫ t in θ..(0 : ℝ), ‖γ' t‖ := intervalIntegral.norm_integral_le_integral_norm hθ0
        _ ≤ ∫ t in (-Real.pi)..Real.pi, ‖γ' t‖ := by
            rw [intervalIntegral.integral_of_le hθ0, intervalIntegral.integral_of_le (by linarith [𝓆          ])]
            exact setIntegral_mono_set hint_norm (ae_of_all _ fun _ => norm_nonneg _)
              (Eventually.of_forall (Ioc_subset_Ioc hθ_mem.1 𝓆.le          ))
  -- Cauchy-Schwarz: `(∫_{-π}^π ‖γ' t‖)² ≤ (2π) * ∫_{-π}^π ‖γ' t‖² ≤ 2π * E_R`!
  have hcs : (∫ t in (-Real.pi)..Real.pi, ‖γ' t‖) ^ 2 ≤
      (2 * Real.pi) * (∫ t in (-Real.pi)..Real.pi, ‖γ' t‖ ^ 2) := by
    have h1 : ∀ a : ℝ, 0 ≤ ∫ t in (-Real.pi)..Real.pi, (a * 1 - ‖γ' t‖) ^ 2 := fun a =>
      intervalIntegral.integral_nonneg (by linarith [𝓆          ]) (fun _ _ => sq_nonneg _)
    set I1 := ∫ t in (-Real.pi)..Real.pi, ‖γ' t‖
    set I2 := ∫ t in (-Real.pi)..Real.pi, ‖γ' t‖ ^ 2
    have hexpand : ∀ a : ℝ, ∫ t in (-Real.pi)..Real.pi, (a * 1 - ‖γ' t‖) ^ 2 =
        a ^ 2 * (2 * Real.pi) - 2 * a * I1 + I2 := by
      intro a
      have heq : (fun t => (a * 1 - ‖γ' t‖) ^ 2) =
          fun t => (a ^ 2 - 2 * a * ‖γ' t‖) + ‖γ' t‖ ^ 2 := by funext t; ring
      have hi1 : IntervalIntegrable (fun t => 2 * a * ‖γ' t‖) volume (-Real.pi) Real.pi :=
        ((continuous_norm.comp hγ'_cont).intervalIntegrable (-Real.pi) Real.pi).const_mul (2 * a)
      have hi2 : IntervalIntegrable (fun t => ‖γ' t‖ ^ 2) volume (-Real.pi) Real.pi :=
        ((continuous_norm.comp hγ'_cont).pow 2).intervalIntegrable (-Real.pi) Real.pi
      rw [heq, intervalIntegral.integral_add (intervalIntegrable_const.sub hi1) hi2,
        intervalIntegral.integral_sub intervalIntegrable_const hi1,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [smul_eq_mul, I1, I2]; ring
    have hquad := h1 (I1 / (2 * Real.pi))
    rw [hexpand] at hquad
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    have hcalc : (I1 / (2 * Real.pi)) ^ 2 * (2 * Real.pi) - 2 * (I1 / (2 * Real.pi)) * I1 + I2 =
        I2 - I1 ^ 2 / (2 * Real.pi) := by field_simp; ring
    rw [hcalc] at hquad
    have : I1 ^ 2 / (2 * Real.pi) ≤ I2 := by linarith
    have := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp this
    linarith
  have hI2_le : ∫ t in (-Real.pi)..Real.pi, ‖γ' t‖ ^ 2 ≤ E_R := by
    rw [intervalIntegral.integral_of_le (by linarith [𝓆          ]), integral_Ioc_eq_integral_Ioo]
    exact hrad_bound
  have hsq_le : ‖γ θ - γ 0‖ ^ 2 ≤ 2 * Real.pi * E_R := by
    calc ‖γ θ - γ 0‖ ^ 2 ≤ (∫ t in (-Real.pi)..Real.pi, ‖γ' t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlen 2
      _ ≤ 2 * Real.pi * (∫ t in (-Real.pi)..Real.pi, ‖γ' t‖ ^ 2) := hcs
      _ ≤ 2 * Real.pi * E_R := by gcongr
  exact 𝕛                     hsq_le


/-! ### Section 6: Boundedness near `∞`, Rationality `w = P / Q`, and Degree Formula -/

/-- Pure geometric helper: if `‖w‖ < 1/4` and `y ∈ S²` lies on the equator `y 2 = 0`,
then `‖invStereoN w - y‖ > 1/4`. -/
lemma norm_invStereoN_sub_gt_quarter {w : ℂ} (hw : ‖w‖ < 1 / 4) {y : R3}
    (hy : ‖y‖ = 1) (hy2 : y 2 = 0) : (1 / 4 : ℝ) < ‖invStereoN w - y‖ := by
  have hinner : ⟪invStereoN w, y⟫ ≤ 2 * ‖w‖ / (1 + ‖w‖ ^ 2) := by
    rw [inner_R3, invStereoN_0, invStereoN_1, hy2, mul_zero, add_zero]
    have hcs : w.re * y 0 + w.im * y 1 ≤ ‖w‖ := by
      have hy01 : y 0 ^ 2 + y 1 ^ 2 = 1 := by
        have := norm_sq_R3 y; rw [hy, hy2] at this; linarith
      have hw01 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [𝒯              , 𝒦                   ]; ring
      have hsq : (w.re * y 0 + w.im * y 1) ^ 2 ≤ ‖w‖ ^ 2 := by
        nlinarith [sq_nonneg (w.re * y 1 - w.im * y 0), hy01, hw01]
      exact le_of_sq_le_sq hsq (norm_nonneg w)
    have hD : 0 < 1 + ‖w‖ ^ 2 := by positivity
    calc 2 * w.re / (1 + ‖w‖ ^ 2) * y 0 + 2 * w.im / (1 + ‖w‖ ^ 2) * y 1
        = 2 * (w.re * y 0 + w.im * y 1) / (1 + ‖w‖ ^ 2) := by ring
      _ ≤ 2 * ‖w‖ / (1 + ‖w‖ ^ 2) := by gcongr
  have hinner_lt : ⟪invStereoN w, y⟫ < 1 / 2 := by
    calc ⟪invStereoN w, y⟫ ≤ 2 * ‖w‖ / (1 + ‖w‖ ^ 2) := hinner
      _ ≤ 2 * ‖w‖ / 1 := div_le_div_of_nonneg_left (by positivity) one_pos (by nlinarith [sq_nonneg ‖w‖])
      _ < 1 / 2 := by linarith
  have hnorm_gt : (1 / 4 : ℝ) ^ 2 < ‖invStereoN w - y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, invStereoN_norm, hy,
      real_inner_comm (invStereoN w) y]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hnorm_gt

/-- If `y ∈ S²` is the North Pole `y 2 = 1`, then `stereoS y = 0`. -/
lemma stereoS_eq_zero_of_coord2_eq_one {y : R3} (hy : ‖y‖ = 1) (h2 : y 2 = 1) :
    stereoS y = 0 := by
  have hsum := norm_sq_R3 y
  rw [hy, h2] at hsum
  have h00 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have h11 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  rw [stereoS_apply, h00, h11]; apply 𝒪           <;> simp

/-- The tail Dirichlet energy `∫_{‖z‖ ≥ R} |∇V|²` tends to `0` as `R → ∞`. -/
lemma exists_tail_energy_lt {V : ℂ → R3} (h : IsHarmonicMapS2 V) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∫ z in {z : ℂ | R ≤ ‖z‖}, (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) < ε := by
  let f : ℂ → ℝ := fun z => ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2
  let F : ℕ → ℂ → ℝ := fun n z => ({z : ℂ | (n : ℝ) ≤ ‖z‖}.indicator f) z
  have hmeas : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    h.finite_energy.aestronglyMeasurable.indicator
      (measurableSet_le measurable_const continuous_norm.measurable)
  have hbound : ∀ n, ∀ᵐ z ∂volume, ‖F n z‖ ≤ f z := fun n => ae_of_all _ fun z => by
    dsimp only [F]
    by_cases hz : z ∈ {ζ : ℂ | (n : ℝ) ≤ ‖ζ‖}
    · rw [𝓇                    hz, 𝒽                   (by positivity)]
    · rw [𝓁                       hz, norm_zero]; positivity
  have hlim : ∀ᵐ z ∂volume, Tendsto (fun n => F n z) atTop (𝓝 0) := ae_of_all _ fun z => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [𝕓                          (Nat.floor ‖z‖ + 1)] with n hn
    have hgt : ‖z‖ < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one ‖z‖) (by exact_mod_cast hn.le)
    have hnot : z ∉ {ζ : ℂ | (n : ℝ) ≤ ‖ζ‖} := by simp [not_le.mpr hgt]
    simp [F, 𝓁                       hnot]
  have htend : Tendsto (fun n : ℕ => ∫ z, F n z) atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence f hmeas h.finite_energy hbound hlim
  simp only [integral_zero] at htend
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨max (N : ℝ) 1, le_max_right _ _, fun R hR => ?_⟩
  have hNR : (N : ℝ) ≤ R := le_trans (le_max_left _ _) hR
  have hN_lt : ∫ z in {z : ℂ | (N : ℝ) ≤ ‖z‖}, f z < ε := by
    have h1 := hN N le_rfl
    rw [𝕠           , sub_zero, abs_of_nonneg] at h1
    · rwa [integral_indicator (measurableSet_le measurable_const continuous_norm.measurable)] at h1
    · rw [integral_indicator (measurableSet_le measurable_const continuous_norm.measurable)]
      exact setIntegral_nonneg (measurableSet_le measurable_const continuous_norm.measurable)
        (fun _ _ => by positivity)
  have hmono : ∫ z in {z : ℂ | R ≤ ‖z‖}, f z ≤ ∫ z in {z : ℂ | (N : ℝ) ≤ ‖z‖}, f z :=
    setIntegral_mono_set h.finite_energy.integrableOn (ae_of_all _ fun _ => by positivity)
      (Eventually.of_forall fun z hz => le_trans hNR hz)
  exact lt_of_le_of_lt hmono hN_lt

/-- Every non-constant finite-energy holomorphic sphere map stays in a spherical cap
`closedBall q₀ (3/4)` outside some large disk `closedBall 0 r₀`. -/
lemma exists_radius_stay_in_cap {V : ℂ → R3} (h : IsHarmonicMapS2 V) (hhol : IsHoloSphereMap V) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∃ q₀ : R3, ‖q₀‖ = 1 ∧ ∀ z : ℂ, r₀ ≤ ‖z‖ → ‖V z - q₀‖ ≤ 3 / 4 := by
  let ε : ℝ := min 1 (1 / (32 * Real.pi))
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε_le_1 : ε ≤ 1 := min_le_left _ _
  have hε_le_pi : 2 * Real.pi * ε ≤ 1 / 16 := by
    have h1 : ε ≤ 1 / (32 * Real.pi) := min_le_right _ _
    calc 2 * Real.pi * ε ≤ 2 * Real.pi * (1 / (32 * Real.pi)) := by gcongr
      _ = 1 / 16 := by field_simp; ring
  obtain ⟨R₀, hR₀_ge1, htail⟩ := exists_tail_energy_lt h hε_pos
  have hER₀_lt : ∫ z in {z : ℂ | R₀ ≤ ‖z‖}, (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) < ε := htail R₀ le_rfl
  obtain ⟨r₀, hr₀_mem, hr₀_circ⟩ := courant_lebesgue_circle h R₀ hR₀_ge1
  have hr₀_ge1 : 1 ≤ r₀ := le_trans hR₀_ge1 hr₀_mem.1
  have hrad0 : ∀ z : ℂ, ‖z‖ = r₀ → ‖V z - V (r₀ : ℂ)‖ ≤ 1 / 4 := fun z hz => by
    calc ‖V z - V (r₀ : ℂ)‖
        ≤ 𝓒         (2 * Real.pi * ∫ ζ in {ζ : ℂ | R₀ ≤ ‖ζ‖}, (‖Vx V ζ‖ ^ 2 + ‖Vy V ζ‖ ^ 2)) :=
          hr₀_circ z hz
      _ ≤ 𝓒         (1 / 16) := 𝓾                 (by linarith [mul_le_mul_of_nonneg_left hER₀_lt.le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)])
      _ = 1 / 4 := by norm_num
  set q₀ : R3 := V (r₀ : ℂ)
  refine ⟨r₀, hr₀_ge1, q₀, h.norm_eq_one _, fun z hz => ?_⟩
  rcases eq_or_lt_of_le hz with heq | hlt
  · exact le_trans (hrad0 z heq.symm) (by norm_num)
  · -- Pick outer good radius `r₁ > ‖z‖`
    let R₁ : ℝ := max (‖z‖ + 1) R₀
    have hR₁_ge1 : 1 ≤ R₁ := le_trans hR₀_ge1 (le_max_right _ _)
    have hER₁_lt : ∫ ζ in {ζ : ℂ | R₁ ≤ ‖ζ‖}, (‖Vx V ζ‖ ^ 2 + ‖Vy V ζ‖ ^ 2) < ε :=
      htail R₁ (le_max_right _ _)
    obtain ⟨r₁, hr₁_mem, hr₁_circ⟩ := courant_lebesgue_circle h R₁ hR₁_ge1
    have hzr₁ : ‖z‖ < r₁ := lt_of_lt_of_le (by linarith [le_max_left (‖z‖ + 1) R₀]) hr₁_mem.1
    have hr₀r₁ : r₀ < r₁ := lt_trans hlt hzr₁
    have hrad1 : ∀ ζ : ℂ, ‖ζ‖ = r₁ → ‖V ζ - V (r₁ : ℂ)‖ ≤ 1 / 4 := fun ζ hζ => by
      calc ‖V ζ - V (r₁ : ℂ)‖
          ≤ 𝓒         (2 * Real.pi * ∫ w in {w : ℂ | R₁ ≤ ‖w‖}, (‖Vx V w‖ ^ 2 + ‖Vy V w‖ ^ 2)) :=
            hr₁_circ ζ hζ
        _ ≤ 𝓒         (1 / 16) := 𝓾                 (by linarith [mul_le_mul_of_nonneg_left hER₁_lt.le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)])
        _ = 1 / 4 := by norm_num
    set q₁ : R3 := V (r₁ : ℂ)
    let A : Set ℂ := {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < r₁}
    let K : Set ℂ := {ζ : ℂ | r₀ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r₁}
    let W : Set R3 := {y : R3 | ‖y‖ = 1 ∧ (1 / 4 : ℝ) < ‖y - q₀‖ ∧ (1 / 4 : ℝ) < ‖y - q₁‖}
    have hA_open : IsOpen A :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hK_compact : IsCompact K := by
      have hsub : K ⊆ closedBall (0 : ℂ) r₁ := fun ζ hζ => by simp [mem_closedBall, dist_zero_right, hζ.2]
      have hcl : IsClosed K :=
        (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
      exact (isCompact_closedBall (0 : ℂ) r₁).of_isClosed_subset hcl hsub
    have hVK_closed : IsClosed (V '' K) := (hK_compact.image h.smooth.continuous).isClosed
    obtain ⟨Uopen, hUopen, hVA_eq⟩ := isHoloSphereMap_open_image h hhol hA_open
    -- Show `W ⊆ Uopen ∪ (V '' K)ᶜ` and `W ∩ Uopen ∩ (V '' K)ᶜ = ∅`
    have hW_sub : W ⊆ Uopen ∪ (V '' K)ᶜ := by
      intro y hyW
      by_cases hyK : y ∈ V '' K
      · left
        obtain ⟨ζ, hζK, rfl⟩ := hyK
        have hζA : ζ ∈ A := by
          refine ⟨lt_of_le_of_ne hζK.1 (fun heq => ?_), lt_of_le_of_ne hζK.2 (fun heq => ?_)⟩
          · linarith [hrad0 ζ heq.symm, hyW.2.1]
          · linarith [hrad1 ζ heq, hyW.2.2]
        have : V ζ ∈ V '' A := ⟨ζ, hζA, rfl⟩
        rw [hVA_eq] at this; exact this.1
      · right; exact hyK
    have hW_disj : W ∩ (Uopen ∩ (V '' K)ᶜ) = ∅ := by
      ext y; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hyW, hyU, hynK⟩
      have hyA : y ∈ V '' A := by rw [hVA_eq]; exact ⟨hyU, hyW.1⟩
      obtain ⟨ζ, hζA, rfl⟩ := hyA
      exact hynK ⟨ζ, ⟨hζA.1.le, hζA.2.le⟩, rfl⟩
    -- Connectedness of `W`: either `W ⊆ (V '' K)ᶜ` or `W ⊆ Uopen`
    have hW_conn : IsPreconnected W :=
      isPreconnected_sphere_sdiff_two_caps (h.norm_eq_one _) (h.norm_eq_one _)
    have hW_disj_K : W ⊆ (V '' K)ᶜ := by
      by_contra hnot
      have hne_U : (W ∩ Uopen).Nonempty := by
        obtain ⟨y, hyW, hynC⟩ := 𝔃.mp              hnot
        rcases hW_sub hyW with hyU | hyC
        · exact ⟨y, hyW, hyU⟩
        · exact absurd hyC hynC
      have hW_sub_U : W ⊆ Uopen := by
        by_contra hnotU
        obtain ⟨y, hyW, hynU⟩ := 𝔃.mp              hnotU
        have hne_C : (W ∩ (V '' K)ᶜ).Nonempty := by
          rcases hW_sub hyW with hyU | hyC
          · exact absurd hyU hynU
          · exact ⟨y, hyW, hyC⟩
        obtain ⟨x, hxW, hxU, hxC⟩ := hW_conn Uopen (V '' K)ᶜ hUopen hVK_closed.isOpen_compl
          hW_sub hne_U hne_C
        have : x ∈ W ∩ (Uopen ∩ (V '' K)ᶜ) := ⟨hxW, hxU, hxC⟩
        rw [hW_disj] at this; exact this
      -- Now `W ⊆ V '' A`! Derive area contradiction!
      have hW_in_VA : W ⊆ V '' A := fun y hyW => by rw [hVA_eq]; exact ⟨hW_sub_U hyW, hyW.1⟩
      obtain ⟨p, hp, hp0, hp1⟩ := exists_unit_ortho_two q₀ q₁ (h.norm_eq_one _) (h.norm_eq_one _)
      let N : R3 := EuclideanSpace.single 2 1
      have hN : ‖N‖ = 1 := by simp [N]
      let R := householder p N hp hN
      have hRp : R p = N := householder_apply_eq p N hp hN
      have hRV := h.comp_isometry R
      -- Pick holomorphic orientation `V₁` (either `R ∘ V` or `(R ∘ V) ∘ star`)
      have hV₁_ex : ∃ V₁ : ℂ → R3, IsHarmonicMapS2 V₁ ∧ IsHoloSphereMap V₁ ∧
          V₁ '' A = R '' (V '' A) ∧
          ∫⁻ ζ in A, 𝒜              (‖Vx V₁ ζ‖ ^ 2 + ‖Vy V₁ ζ‖ ^ 2) ≤ 𝒜              ε := by
        have hA_en : ∫⁻ ζ in A, 𝒜              (‖Vx (R ∘ V) ζ‖ ^ 2 + ‖Vy (R ∘ V) ζ‖ ^ 2) ≤
            𝒜              ε := by
          have hsub_R₀ : A ⊆ {ζ : ℂ | R₀ ≤ ‖ζ‖} := fun ζ hζ => le_trans hr₀_mem.1 hζ.1.le
          calc ∫⁻ ζ in A, 𝒜              (‖Vx (R ∘ V) ζ‖ ^ 2 + ‖Vy (R ∘ V) ζ‖ ^ 2)
              = ∫⁻ ζ in A, 𝒜              (‖Vx V ζ‖ ^ 2 + ‖Vy V ζ‖ ^ 2) := by
                simp_rw [hRV.2]
            _ ≤ ∫⁻ ζ in {ζ : ℂ | R₀ ≤ ‖ζ‖}, 𝒜              (‖Vx V ζ‖ ^ 2 + ‖Vy V ζ‖ ^ 2) :=
                lintegral_mono_set hsub_R₀
            _ = 𝒜              (∫ ζ in {ζ : ℂ | R₀ ≤ ‖ζ‖}, (‖Vx V ζ‖ ^ 2 + ‖Vy V ζ‖ ^ 2)) :=
                (ofReal_integral_eq_lintegral_ofReal h.finite_energy.integrableOn
                  (ae_of_all _ fun _ => by positivity)).symm
            _ ≤ 𝒜              ε := 𝒾                        hER₀_lt.le
        rcases global_trichotomy hRV.1 with hzero | hhol1 | hhol2
        · exfalso
          have hconst : ∀ x y, (R ∘ V) x = (R ∘ V) y := by
            have hfd0 : ∀ ζ, fderiv ℝ (R ∘ V) ζ = 0 := fun ζ => by
              refine ContinuousLinearMap.ext fun v => ?_
              have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply 𝒪           <;> simp
              conv_lhs => rw [hv]
              rw [map_add, map_smul, map_smul]
              change v.re • Vx (R ∘ V) ζ + v.im • Vy (R ∘ V) ζ = 0
              rw [(hzero ζ).1, (hzero ζ).2]; simp
            exact is_const_of_fderiv_eq_zero (hRV.1.smooth.differentiable (by simp)) hfd0
          obtain ⟨ζ, hζne, _⟩ := ((hhol.nonconst 0).and_eventually (Eventually.of_forall fun _ => trivial)).exists
          exact hζne (R.injective (hconst ζ 0))
        · exact ⟨R ∘ V, hRV.1, hhol1, by rw [𝓮             ], hA_en⟩
        · have hRVc := hRV.1.comp_conj
          refine ⟨fun ζ => (R ∘ V) (star ζ), hRVc.1, hhol2, ?_, ?_⟩
          · rw [show (fun ζ => (R ∘ V) (star ζ)) '' A = (R ∘ V) '' ((star : ℂ → ℂ) '' A) from
              𝓮              (R ∘ V) star A]
            have hstarA : (star : ℂ → ℂ) '' A = A := by
              ext ζ; constructor
              · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨by simpa using h1, by simpa using h2⟩
              · intro ⟨h1, h2⟩; exact ⟨star ζ, ⟨by simpa using h1, by simpa using h2⟩, star_star ζ⟩
            rw [hstarA, 𝓮             ]
          · simp_rw [hRVc.2.1]
            have hstar_pre : (star : ℂ → ℂ) ⁻¹' A = A := by
              ext ζ; simp [A]
            have hmp := conj_measurePreserving
            have hemb := 𝒩.toHomeomorph.measurableEmbedding              
            have hchange : ∫⁻ ζ in A, 𝒜              (‖Vx (R ∘ V) (star ζ)‖ ^ 2 + ‖Vy (R ∘ V) (star ζ)‖ ^ 2) =
                ∫⁻ ζ in A, 𝒜              (‖Vx (R ∘ V) ζ‖ ^ 2 + ‖Vy (R ∘ V) ζ‖ ^ 2) := by
              rw [← lintegral_indicator hA_open.measurableSet, ← lintegral_indicator hA_open.measurableSet]
              have hcomp_eq : (fun ζ => A.indicator (fun w => 𝒜              (‖Vx (R ∘ V) w‖ ^ 2 + ‖Vy (R ∘ V) w‖ ^ 2)) (star ζ)) =
                  A.indicator (fun ζ => 𝒜              (‖Vx (R ∘ V) (star ζ)‖ ^ 2 + ‖Vy (R ∘ V) (star ζ)‖ ^ 2)) := by
                funext ζ; by_cases hζ : ζ ∈ A
                · have hs : star ζ ∈ A := by rw [← hstar_pre] at hζ; exact hζ
                  rw [𝓇                    hζ, 𝓇                    hs]
                · have hs : star ζ ∉ A := by intro hs; apply hζ; rw [← hstar_pre]; exact hs
                  rw [𝓁                       hζ, 𝓁                       hs]
              rw [← hcomp_eq]
              exact hmp.lintegral_comp_emb hemb _
            rw [hchange]; exact hA_en
      obtain ⟨V₁, hV₁, hhol₁, hV₁_img, hV₁_en⟩ := hV₁_ex
      -- Every `w ∈ ball 0 (1/4)` has `invStereoN w ∈ R '' W ⊆ V₁ '' A`!
      let Ω : Set ℂ := A ∩ {ζ : ℂ | V₁ ζ 2 ≠ 1}
      have hΩ_open : IsOpen Ω := hA_open.inter
        (isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hV₁.smooth.continuous))
      have hball_sub : ball (0 : ℂ) (1 / 4) ⊆ (stereoN ∘ V₁) '' Ω := by
        intro w hw
        have hwn : ‖w‖ < 1 / 4 := by simpa [mem_ball, dist_zero_right] using hw
        have hdist : ∀ q : R3, ‖q‖ = 1 → ⟪p, q⟫ = 0 → (1 / 4 : ℝ) < ‖R.symm (invStereoN w) - q‖ := by
          intro q hq hpq
          have hRq2 : (R q) 2 = 0 := by
            have h1 : ⟪N, R q⟫ = 0 := by rw [← hRp, R.inner_map_map, hpq]
            rw [inner_R3] at h1; simpa [N] using h1
          have hnorm_eq : ‖R.symm (invStereoN w) - q‖ = ‖invStereoN w - R q‖ := by
            have : R (R.symm (invStereoN w) - q) = invStereoN w - R q := by simp
            rw [← this, R.norm_map]
          rw [hnorm_eq]
          exact norm_invStereoN_sub_gt_quarter hwn (by simp [hq]) hRq2
        have hyRW : invStereoN w ∈ R '' W :=
          ⟨R.symm (invStereoN w), ⟨by simp [invStereoN_norm],
            hdist q₀ (h.norm_eq_one _) hp0, hdist q₁ (h.norm_eq_one _) hp1⟩, R.apply_symm_apply _⟩
        have hyV₁A : invStereoN w ∈ V₁ '' A := hV₁_img.symm ▸ (Set.image_mono hW_in_VA hyRW)
        obtain ⟨ζ, hζA, hζeq⟩ := hyV₁A
        have hζ2 : V₁ ζ 2 ≠ 1 := by
          rw [hζeq, invStereoN_2]
          intro h1
          have hD : 0 < 1 + ‖w‖ ^ 2 := by positivity
          have := (div_eq_one_iff_eq hD.ne').mp h1
          linarith
        exact ⟨ζ, ⟨hζA, hζ2⟩, by simp [hζeq, stereoN_invStereoN]⟩
      -- Apply Area Formula on `Ω` to get `∫⁻ a in ball 0 (1/4), 8/(1+‖a‖²)² ≤ ENNReal.ofReal ε`!
      let g_sph : ℂ → ℝ≥0∞ := fun a => 𝒜              (8 / (1 + ‖a‖ ^ 2) ^ 2)
      have hg_meas : Measurable g_sph :=
        𝒬.measurable.comp                        
          (continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
            (fun a => by dsimp; positivity)).measurable
      have hnc_Ω : ∀ ζ ∈ Ω, ∃ᶠ w in 𝓝 ζ, (stereoN ∘ V₁) w ≠ (stereoN ∘ V₁) ζ := by
        intro ζ hζ
        have hVN₁ : IsOpen {w : ℂ | V₁ w 2 ≠ 1} :=
          isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hV₁.smooth.continuous)
        refine ((hhol₁.nonconst ζ).and_eventually (hVN₁.mem_nhds hζ.2)).mono fun w ⟨hwne, hw2⟩ heq => ?_
        apply hwne
        rw [← invStereoN_stereoN (hV₁.norm_eq_one w) hw2,
            ← invStereoN_stereoN (hV₁.norm_eq_one ζ) hζ.2]
        exact congrArg invStereoN heq
      have harea := area_formula_holomorphic hΩ_open (hhol₁.holN.mono inter_subset_right) hnc_Ω g_sph hg_meas
      let Ω' := {ζ ∈ Ω | deriv (stereoN ∘ V₁) ζ ≠ 0}
      have hball_le : ∫⁻ a in ball (0 : ℂ) (1 / 4), g_sph a ≤ 𝒜              ε := by
        calc ∫⁻ a in ball (0 : ℂ) (1 / 4), g_sph a
            = ∫⁻ a : ℂ, (ball (0 : ℂ) (1 / 4)).indicator g_sph a :=
                (lintegral_indicator isOpen_ball.measurableSet _).symm
          _ ≤ ∫⁻ a : ℂ, (Ω' ∩ (stereoN ∘ V₁) ⁻¹' {a}).encard * g_sph a := by
                refine lintegral_mono_ae ?_
                filter_upwards [compl_mem_ae_iff.mpr harea.2.1] with a ha_not_crit
                by_cases haB : a ∈ ball (0 : ℂ) (1 / 4)
                · rw [𝓇                    haB]
                  obtain ⟨ζ, hζΩ, hζeq⟩ := hball_sub haB
                  have hζΩ' : ζ ∈ Ω' := by
                    by_contra hnot; exact ha_not_crit ⟨ζ, ⟨hζΩ, hnot⟩, hζeq⟩
                  have hge1 : (1 : ℝ≥0∞) ≤ (Ω' ∩ (stereoN ∘ V₁) ⁻¹' {a}).encard := by
                    have hne : (Ω' ∩ (stereoN ∘ V₁) ⁻¹' {a}).Nonempty := ⟨ζ, hζΩ', hζeq⟩
                    have h1 : (1 : ℕ∞) ≤ (Ω' ∩ (stereoN ∘ V₁) ⁻¹' {a}).encard :=
                      Order.one_le_iff_ne_zero.mpr (Set.encard_ne_zero.mpr hne)
                    exact_mod_cast h1
                  calc g_sph a = 1 * g_sph a := (one_mul _).symm
                    _ ≤ _ := by gcongr
                · rw [𝓁                       haB]; exact zero_le
          _ = ∫⁻ ζ in Ω, 𝒜              (‖deriv (stereoN ∘ V₁) ζ‖ ^ 2) * g_sph (stereoN (V₁ ζ)) :=
              harea.2.2.symm
          _ = ∫⁻ ζ in Ω, 𝒜              (‖Vx V₁ ζ‖ ^ 2 + ‖Vy V₁ ζ‖ ^ 2) := by
              refine setLIntegral_congr_fun hΩ_open.measurableSet fun ζ hζ => ?_
              rw [gradNormSq_eq_holomorphic hV₁ hhol₁ hζ.2, ← 𝒴                  (sq_nonneg _)]
              congr 1; ring
          _ ≤ ∫⁻ ζ in A, 𝒜              (‖Vx V₁ ζ‖ ^ 2 + ‖Vy V₁ ζ‖ ^ 2) :=
              lintegral_mono_set inter_subset_left
          _ ≤ 𝒜              ε := hV₁_en
      -- Compute lower bound on `∫⁻ a in ball 0 (1/4), g_sph a`: at least `7 * (π / 16) > 1 ≥ ε`!
      have hball_ge : 𝒜              (7 * Real.pi / 16) ≤ ∫⁻ a in ball (0 : ℂ) (1 / 4), g_sph a := by
        have hconst_le : ∀ a ∈ ball (0 : ℂ) (1 / 4), 𝒜              7 ≤ g_sph a := fun a ha => by
          refine 𝒾                        ?_
          have han : ‖a‖ < 1 / 4 := by simpa [mem_ball, dist_zero_right] using ha
          have h1 : (1 + ‖a‖ ^ 2) ^ 2 ≤ (17 / 16 : ℝ) ^ 2 := by
            have : 1 + ‖a‖ ^ 2 ≤ 17 / 16 := by nlinarith [norm_nonneg a]
            exact pow_le_pow_left₀ (by positivity) this 2
          have h2 : (8 : ℝ) / (17 / 16) ^ 2 ≤ 8 / (1 + ‖a‖ ^ 2) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
          linarith [show (7 : ℝ) ≤ 8 / (17 / 16 : ℝ) ^ 2 by norm_num]
        calc 𝒜              (7 * Real.pi / 16)
            = 𝒜              7 * volume (ball (0 : ℂ) (1 / 4)) := by
              rw [𝔮                  , show (NNReal.pi : ℝ≥0∞) = 𝒜              Real.pi by
                  rw [𝒜             ]; congr 1; ext; simp [NNReal.pi, 𝓆.le          ]; rfl,
                ← 𝔨                  (by norm_num), ← 𝒴                  (by positivity),
                ← 𝒴                  (by norm_num)]
              congr 1; ring
          _ = ∫⁻ _ in ball (0 : ℂ) (1 / 4), 𝒜              7 := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ a in ball (0 : ℂ) (1 / 4), g_sph a :=
              setLIntegral_mono' isOpen_ball.measurableSet hconst_le
      have hcontra := le_trans hball_ge hball_le
      have hreal := (𝓌                            hε_pos.le).mp hcontra
      linarith [𝕘               , hε_le_1]
    -- Now `W ⊆ (V '' K)ᶜ`, so `V '' K ⊆ closedBall q₀ (1/4) ∪ closedBall q₁ (1/4)`!
    have hVK_sub : V '' K ⊆ closedBall q₀ (1 / 4) ∪ closedBall q₁ (1 / 4) := by
      rintro y ⟨ζ, hζK, rfl⟩
      by_contra hnot
      simp only [mem_union, mem_closedBall, dist_eq_norm, not_or, not_le] at hnot
      exact hW_disj_K ⟨h.norm_eq_one ζ, hnot.1, hnot.2⟩ ⟨ζ, hζK, rfl⟩
    -- `K` is connected (image of `[r₀, r₁] × [-π, π]` under `Complex.polarCoord.symm`)!
    have hK_conn : IsPreconnected K := by
      have hK_eq : K = 𝒢.symm                  '' (Icc r₀ r₁ ×ˢ Icc (-Real.pi) Real.pi) := by
        ext ζ; constructor
        · intro hζ
          refine ⟨(‖ζ‖, 𝔂           ζ), ⟨hζ, ⟨(𝓱                     ζ).le, 𝓷                 ζ⟩⟩, ?_⟩
          rw [𝒰                            ]
          simpa [mul_comm] using 𝓛                                  ζ
        · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩
          have hrpos : 0 < r := lt_of_lt_of_le (by linarith) hr1
          simp only [K, mem_ofPred_eq, 𝓍                           , abs_of_pos hrpos]
          exact ⟨hr1, hr2⟩
      rw [hK_eq]
      have hpolar_cont : Continuous (fun p : ℝ × ℝ => 𝒢.symm                  p) := by
        have : (fun p : ℝ × ℝ => 𝒢.symm                  p) =
            fun p => (p.1 : ℂ) * (𝒶        p.2 + 𝒵        p.2 * Complex.I) := by
          funext p; exact 𝒰                             p
        rw [this]; fun_prop
      exact (isPreconnected_Icc.prod isPreconnected_Icc).image _ hpolar_cont.continuousOn
    have hVK_conn : IsPreconnected (V '' K) := hK_conn.image V h.smooth.continuous.continuousOn
    -- `closedBall q₀ (1/4)` and `closedBall q₁ (1/4)` must intersect!
    have hballs_inter : (closedBall q₀ (1 / 4) ∩ closedBall q₁ (1 / 4)).Nonempty := by
      by_contra hempty
      rw [𝓩                            ] at hempty
      have hq0_in : q₀ ∈ V '' K := ⟨(r₀ : ℂ), ⟨by simp [abs_of_pos (by linarith : 0 < r₀)],
        by simp [abs_of_pos (by linarith : 0 < r₀), hr₀r₁.le]⟩, rfl⟩
      have hq1_in : q₁ ∈ V '' K := ⟨(r₁ : ℂ), ⟨by simp [abs_of_pos (by linarith : 0 < r₁), hr₀r₁.le],
        by simp [abs_of_pos (by linarith : 0 < r₁)]⟩, rfl⟩
      have hcov : V '' K ⊆ (closedBall q₀ (1 / 4))ᶜ ∪ (closedBall q₁ (1 / 4))ᶜ := by
        intro x _
        by_contra hnot
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
        have : x ∈ closedBall q₀ (1 / 4) ∩ closedBall q₁ (1 / 4) := ⟨hnot.1, hnot.2⟩
        rw [hempty] at this; exact this
      have hne0 : (V '' K ∩ (closedBall q₀ (1 / 4))ᶜ).Nonempty := by
        refine ⟨q₁, hq1_in, fun h => ?_⟩
        have : q₁ ∈ closedBall q₀ (1 / 4) ∩ closedBall q₁ (1 / 4) := ⟨h, mem_closedBall_self (by norm_num)⟩
        rw [hempty] at this; exact this
      have hne1 : (V '' K ∩ (closedBall q₁ (1 / 4))ᶜ).Nonempty := by
        refine ⟨q₀, hq0_in, fun h => ?_⟩
        have : q₀ ∈ closedBall q₀ (1 / 4) ∩ closedBall q₁ (1 / 4) := ⟨mem_closedBall_self (by norm_num), h⟩
        rw [hempty] at this; exact this
      obtain ⟨x, hxVK, hx0c, hx1c⟩ := hVK_conn _ _
        isClosed_closedBall.isOpen_compl isClosed_closedBall.isOpen_compl hcov hne0 hne1
      rcases hVK_sub hxVK with hx0 | hx1
      · exact hx0c hx0
      · exact hx1c hx1
    obtain ⟨y, hy0, hy1⟩ := hballs_inter
    rw [mem_closedBall, dist_eq_norm] at hy0 hy1
    have hq01 : ‖q₁ - q₀‖ ≤ 1 / 2 := by
      calc ‖q₁ - q₀‖ = ‖(y - q₀) - (y - q₁)‖ := by congr 1; abel
        _ ≤ ‖y - q₀‖ + ‖y - q₁‖ := norm_sub_le _ _
        _ ≤ 1 / 4 + 1 / 4 := add_le_add hy0 hy1
        _ = 1 / 2 := by norm_num
    have hzK : z ∈ K := ⟨hz, hzr₁.le⟩
    rcases hVK_sub ⟨z, hzK, rfl⟩ with hz0 | hz1
    · rw [mem_closedBall, dist_eq_norm] at hz0; linarith
    · rw [mem_closedBall, dist_eq_norm] at hz1
      calc ‖V z - q₀‖ = ‖(V z - q₁) + (q₁ - q₀)‖ := by congr 1; abel
        _ ≤ ‖V z - q₁‖ + ‖q₁ - q₀‖ := norm_add_le _ _
        _ ≤ 1 / 4 + 1 / 2 := add_le_add hz1 hq01
        _ = 3 / 4 := by norm_num

/-- Main quantization theorem for a non-constant holomorphic sphere map `V : ℂ → S²`:
its Dirichlet energy `∫ |∇V|²` equals `8π d` for some `d : ℕ`. -/
lemma energy_quantized_of_holoSphereMap {V : ℂ → R3} (h : IsHarmonicMapS2 V)
    (hhol : IsHoloSphereMap V) :
    ∃ d : ℕ, ∫ z : ℂ, (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) = (d : ℝ) * (8 * Real.pi) := by
  -- 1. Get cap `closedBall q₀ (3/4)` outside `r₀` and rotate `q₀` to South Pole `S = (0, 0, -1)`
  obtain ⟨r₀, hr₀_ge1, q₀, hq₀, hcap⟩ := exists_radius_stay_in_cap h hhol
  let S : R3 := -EuclideanSpace.single 2 1
  have hS : ‖S‖ = 1 := by simp [S]
  let R := householder q₀ S hq₀ hS
  have hRq₀ : R q₀ = S := householder_apply_eq q₀ S hq₀ hS
  have hRV := h.comp_isometry R
  -- Pick `V₁` (either `R ∘ V` or `(R ∘ V) ∘ star`) satisfying `IsHoloSphereMap V₁` with same energy and `‖V₁ z - S‖ ≤ 3/4` for `‖z‖ ≥ r₀`
  have hV₁_ex : ∃ V₁ : ℂ → R3, IsHarmonicMapS2 V₁ ∧ IsHoloSphereMap V₁ ∧
      (∫ z : ℂ, (‖Vx V₁ z‖ ^ 2 + ‖Vy V₁ z‖ ^ 2) = ∫ z : ℂ, (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2)) ∧
      (∀ z : ℂ, r₀ ≤ ‖z‖ → ‖V₁ z - S‖ ≤ 3 / 4) := by
    have hcap_RV : ∀ z : ℂ, r₀ ≤ ‖z‖ → ‖(R ∘ V) z - S‖ ≤ 3 / 4 := fun z hz => by
      have : (R ∘ V) z - S = R (V z - q₀) := by simp [hRq₀]
      rw [this, R.norm_map]; exact hcap z hz
    have hen_RV : ∫ z : ℂ, (‖Vx (R ∘ V) z‖ ^ 2 + ‖Vy (R ∘ V) z‖ ^ 2) =
        ∫ z : ℂ, (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) := by simp_rw [hRV.2]
    rcases global_trichotomy hRV.1 with hzero | hhol1 | hhol2
    · exfalso
      have hfd0 : ∀ ζ, fderiv ℝ (R ∘ V) ζ = 0 := fun ζ => by
        refine ContinuousLinearMap.ext fun v => ?_
        have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply 𝒪           <;> simp
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul]
        change v.re • Vx (R ∘ V) ζ + v.im • Vy (R ∘ V) ζ = 0
        rw [(hzero ζ).1, (hzero ζ).2]; simp
      have hconst := is_const_of_fderiv_eq_zero (hRV.1.smooth.differentiable (by simp)) hfd0
      obtain ⟨ζ, hζne, _⟩ := ((hhol.nonconst 0).and_eventually (Eventually.of_forall fun _ => trivial)).exists
      exact hζne (R.injective (hconst ζ 0))
    · exact ⟨R ∘ V, hRV.1, hhol1, hen_RV, hcap_RV⟩
    · have hRVc := hRV.1.comp_conj
      exact ⟨fun z => (R ∘ V) (star z), hRVc.1, hhol2, hRVc.2.2.trans hen_RV,
        fun z hz => hcap_RV (star z) (by simpa using hz)⟩
  obtain ⟨V₁, hV₁, hhol₁, hen_eq, hcap₁⟩ := hV₁_ex
  rw [← hen_eq]
  -- 2. For `‖z‖ ≥ r₀`, `V₁ z 2 < 0` and `‖stereoN (V₁ z)‖ ≤ 1`!
  let w : ℂ → ℂ := stereoN ∘ V₁
  let wS : ℂ → ℂ := stereoS ∘ V₁
  have hw_bdd : ∀ z : ℂ, r₀ ≤ ‖z‖ → V₁ z 2 ≠ 1 ∧ ‖w z‖ ≤ 1 := by
    intro z hz
    have hsq : ‖V₁ z - S‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hcap₁ z hz) 2
    have h2 : 2 + 2 * V₁ z 2 ≤ 9 / 16 := by
      have h1 : ‖V₁ z - S‖ ^ 2 = 2 + 2 * V₁ z 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hV₁.norm_eq_one z, hS,
          real_inner_comm S (V₁ z), inner_R3]
        simp [S]; ring
      linarith
    have hlt0 : V₁ z 2 < 0 := by linarith
    refine ⟨by linarith, ?_⟩
    have hnw : ‖w z‖ ^ 2 = (1 + V₁ z 2) / (1 - V₁ z 2) := by
      have h1m : 1 - V₁ z 2 ≠ 0 := by linarith
      have hsum : V₁ z 0 ^ 2 + V₁ z 1 ^ 2 + V₁ z 2 ^ 2 = 1 := by
        have := norm_sq_R3 (V₁ z); rw [hV₁.norm_eq_one z, one_pow] at this; exact this.symm
      rw [𝒯              , 𝒦                   ]
      simp only [w, 𝓋                  , stereoN]
      field_simp; nlinarith
    have hle1 : ‖w z‖ ^ 2 ≤ 1 := by
      rw [hnw, div_le_one (by linarith)]; linarith
    exact le_of_sq_le_sq (by simpa using hle1) zero_le_one
  -- 3. The pole set `Poles = {z | V₁ z 2 = 1}` is finite!
  let Poles : Set ℂ := {z : ℂ | V₁ z 2 = 1}
  have hPoles_sub : Poles ⊆ closedBall (0 : ℂ) r₀ := fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact (hw_bdd z hgt.le).1 hz
  have hPoles_closed : IsClosed Poles :=
    isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hV₁.smooth.continuous) continuous_const
  have hPoles_compact : IsCompact Poles := (isCompact_closedBall (0 : ℂ) r₀).of_isClosed_subset hPoles_closed hPoles_sub
  have hVS_open : IsOpen {z : ℂ | V₁ z 2 ≠ -1} :=
    isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hV₁.smooth.continuous)
  have hVN_open : IsOpen {z : ℂ | V₁ z 2 ≠ 1} :=
    isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hV₁.smooth.continuous)
  have hPoles_isolated : ∀ p ∈ Poles, ∀ᶠ z in 𝓝[≠] p, z ∉ Poles := by
    intro p hp
    have hpS : V₁ p 2 ≠ -1 := by rw [hp]; norm_num
    have han : AnalyticAt ℂ wS p := hhol₁.holS.analyticAt (hVS_open.mem_nhds hpS)
    rcases han.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      have hconstV : ∀ᶠ z in 𝓝 p, V₁ z = V₁ p := by
        filter_upwards [hzero, hVS_open.mem_nhds hpS] with z hz hzS
        have h1 : wS z = wS p := by
          have hp0 : wS p = 0 := stereoS_eq_zero_of_coord2_eq_one (hV₁.norm_eq_one p) hp
          rw [hz, hp0]
        have hz2' : reflectZ (V₁ z) 2 ≠ 1 := by change -V₁ z 2 ≠ 1; intro h'; exact hzS (by linarith)
        have hp2' : reflectZ (V₁ p) 2 ≠ 1 := by change -V₁ p 2 ≠ 1; intro h'; exact hpS (by linarith)
        have h2 := congrArg invStereoN (show stereoN (reflectZ (V₁ z)) = stereoN (reflectZ (V₁ p)) from h1)
        rw [invStereoN_stereoN (by simp [hV₁.norm_eq_one z]) hz2',
            invStereoN_stereoN (by simp [hV₁.norm_eq_one p]) hp2'] at h2
        exact reflectZ.injective h2
      obtain ⟨ζ, hζne, hζeq⟩ := ((hhol₁.nonconst p).and_eventually hconstV).exists
      exact hζne hζeq
    · filter_upwards [hne] with z hzne hzP
      exact hzne (stereoS_eq_zero_of_coord2_eq_one (hV₁.norm_eq_one z) hzP)
  have hPoles_finite : Poles.Finite := by
    have hopen_ex : ∀ p ∈ Poles, ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ U ∩ Poles = {p} := by
      intro p hp
      have hnhds : {z : ℂ | z = p ∨ z ∉ Poles} ∈ 𝓝 p := by
        filter_upwards [eventually_nhdsWithin_iff.mp (hPoles_isolated p hp)] with z hz
        by_cases hzp : z = p; exact Or.inl hzp; exact Or.inr (hz hzp)
      obtain ⟨r, hr, hBr⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨ball p r, isOpen_ball, mem_ball_self hr, ?_⟩
      ext z; simp only [mem_inter_iff, mem_singleton_iff]
      exact ⟨fun ⟨hzB, hzP⟩ => (hBr hzB).resolve_right (not_not.mpr hzP),
        by rintro rfl; exact ⟨mem_ball_self hr, hp⟩⟩
    choose U hUopen hpU hUeq using hopen_ex
    classical
    let U' : ℂ → Set ℂ := fun p => if hp : p ∈ Poles then U p hp else ∅
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hPoles_compact.elim_finite_subcover_image (c := U')
      (fun p hp => by simp only [U', dif_pos hp]; exact hUopen p hp)
      (fun p hp => mem_biUnion hp (by simp only [U', dif_pos hp]; exact hpU p hp))
    refine ht_fin.subset fun p hp => ?_
    obtain ⟨q, hqt, hpUq⟩ := mem_iUnion₂.mp (ht_cov hp)
    have hqP : q ∈ Poles := ht_sub hqt
    simp only [U', dif_pos hqP] at hpUq
    have hmem : p ∈ U q hqP ∩ Poles := ⟨hpUq, hp⟩
    rw [hUeq q hqP, mem_singleton_iff] at hmem
    rwa [hmem]
  let Pfin : Finset ℂ := hPoles_finite.toFinset
  have hPfin_mem : ∀ z : ℂ, z ∈ Pfin ↔ V₁ z 2 = 1 := fun z => by
    simp [Pfin, Poles]
  -- 4. Factor out each pole `p ∈ Pfin` using `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`!
  have hpole_order : ∀ p ∈ Pfin,
      ∃ (m : ℕ) (g : ℂ → ℂ), 1 ≤ m ∧ AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
        ∀ᶠ z in 𝓝 p, wS z = (z - p) ^ m * g z := by
    intro p hp
    have hp1 : V₁ p 2 = 1 := (hPfin_mem p).mp hp
    have hpS : V₁ p 2 ≠ -1 := by rw [hp1]; norm_num
    have han : AnalyticAt ℂ wS p := hhol₁.holS.analyticAt (hVS_open.mem_nhds hpS)
    have hnot0 : ¬ ∀ᶠ z in 𝓝 p, wS z = 0 := by
      intro h0
      have hconstV : ∀ᶠ z in 𝓝 p, V₁ z = V₁ p := by
        filter_upwards [h0, hVS_open.mem_nhds hpS] with z hz hzS
        have hp0 : wS p = 0 := h0.self_of_nhds
        have hz2' : reflectZ (V₁ z) 2 ≠ 1 := by change -V₁ z 2 ≠ 1; intro h'; exact hzS (by linarith)
        have hp2' : reflectZ (V₁ p) 2 ≠ 1 := by change -V₁ p 2 ≠ 1; intro h'; exact hpS (by linarith)
        have h2 := congrArg invStereoN (show stereoN (reflectZ (V₁ z)) = stereoN (reflectZ (V₁ p)) from hz.trans hp0.symm)
        rw [invStereoN_stereoN (by simp [hV₁.norm_eq_one z]) hz2',
            invStereoN_stereoN (by simp [hV₁.norm_eq_one p]) hp2'] at h2
        exact reflectZ.injective h2
      obtain ⟨ζ, hζne, hζeq⟩ := ((hhol₁.nonconst p).and_eventually hconstV).exists
      exact hζne hζeq
    obtain ⟨m, g, hgan, hgp, hfac⟩ := (han.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnot0
    have hm1 : 1 ≤ m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := Nat.lt_one_iff.mp h0
      have hwSp : wS p = 0 := stereoS_eq_zero_of_coord2_eq_one (hV₁.norm_eq_one p) hp1
      have hself := hfac.self_of_nhds
      simp [hm0, hwSp] at hself
      exact hgp hself.symm
    exact ⟨m, g, hm1, hgan, hgp, hfac.mono fun z hz => by simpa [smul_eq_mul] using hz⟩
  classical
  let m : ℂ → ℕ := fun p => if hp : p ∈ Pfin then (hpole_order p hp).choose else 0
  let g_pole : ℂ → ℂ → ℂ := fun p =>
    if hp : p ∈ Pfin then (hpole_order p hp).choose_spec.choose else fun _ => 1
  have hm_spec : ∀ p (hp : p ∈ Pfin),
      1 ≤ m p ∧ AnalyticAt ℂ (g_pole p) p ∧ g_pole p p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, wS z = (z - p) ^ (m p) * g_pole p z := fun p hp => by
    simp only [m, g_pole, dif_pos hp]
    exact (hpole_order p hp).choose_spec.choose_spec
  -- 5. Build monic denominator polynomial `Q` and entire function `f = Q * w`!
  let Q : Polynomial ℂ := ∏ p ∈ Pfin, (𝓨            - 𝓙            p) ^ (m p)
  have hQ_monic : Q.Monic := 𝔏                              Pfin _ fun p _ =>
    (𝔐                        p).pow (m p)
  have hQ_eval : ∀ z : ℂ, Q.eval z = ∏ p ∈ Pfin, (z - p) ^ (m p) := fun z => by
    simp [Q, 𝔓                   ]
  have hQ_zero_iff : ∀ z : ℂ, Q.eval z = 0 ↔ z ∈ Pfin := fun z => by
    rw [hQ_eval, 𝕎                      ]
    constructor
    · rintro ⟨p, hp, hpow⟩
      have hsub := eq_zero_of_pow_eq_zero hpow
      rw [sub_eq_zero.mp hsub]; exact hp
    · intro hz
      exact ⟨z, hz, by rw [sub_self, zero_pow (by linarith [(hm_spec z hz).1])]⟩
  let f : ℂ → ℂ := fun z =>
    if hz : z ∈ Pfin then (∏ q ∈ Pfin.erase z, (z - q) ^ (m q)) / g_pole z z
    else Q.eval z * w z
  have hf_ne_pole : ∀ p ∈ Pfin, f p ≠ 0 := fun p hp => by
    simp only [f, dif_pos hp]
    refine div_ne_zero ?_ (hm_spec p hp).2.2.1
    rw [𝕍                      ]
    intro q hq
    exact pow_ne_zero _ (sub_ne_zero.mpr (𝕏                      hq).symm)
  have hf_diff : Differentiable ℂ f := by
    intro z
    by_cases hz : z ∈ Pfin
    · -- Near `z ∈ Pfin`, `f ζ = (∏ q ∈ Pfin.erase z, (ζ - q)^(m q)) / g_pole z ζ`!
      have ⟨_, hgan, hgp, hfac⟩ := hm_spec z hz
      let hloc : ℂ → ℂ := fun ζ => (∏ q ∈ Pfin.erase z, (ζ - q) ^ (m q)) / g_pole z ζ
      have hhloc_diff : DifferentiableAt ℂ hloc z := by
        have hnum : DifferentiableAt ℂ (fun ζ => ∏ q ∈ Pfin.erase z, (ζ - q) ^ (m q)) z :=
          DifferentiableAt.fun_finsetProd fun q _ => ((differentiableAt_id.sub_const q).pow (m q))
        exact hnum.div hgan.differentiableAt hgp
      have hev : f =ᶠ[𝓝 z] hloc := by
        have hP_nhds : ∀ᶠ ζ in 𝓝 z, ζ ≠ z → ζ ∉ Pfin :=
          (eventually_nhdsWithin_iff.mp (hPoles_isolated z ((hPfin_mem z).mp hz))).mono
            fun ζ h hne hp => h hne ((hPfin_mem ζ).mp hp)
        have hS_nhds : ∀ᶠ ζ in 𝓝 z, V₁ ζ 2 ≠ -1 :=
          hVS_open.mem_nhds (show V₁ z 2 ≠ -1 by rw [(hPfin_mem z).mp hz]; norm_num)
        have hgp_nhds : ∀ᶠ ζ in 𝓝 z, g_pole z ζ ≠ 0 := hgan.continuousAt.eventually_ne hgp
        filter_upwards [hfac, hP_nhds, hS_nhds, hgp_nhds] with ζ hζfac hζnotP hζS hζgp
        by_cases hζz : ζ = z
        · subst hζz; dsimp only [f, hloc]; rw [dif_pos hz]
        · have hnot : ζ ∉ Pfin := hζnotP hζz
          simp only [f, dif_neg hnot, hloc]
          have hζN : V₁ ζ 2 ≠ 1 := fun h1 => hnot ((hPfin_mem ζ).mpr h1)
          have hmul : w ζ * wS ζ = 1 := stereoN_mul_stereoS (hV₁.norm_eq_one ζ) hζN hζS
          have hQsplit : Q.eval ζ = (ζ - z) ^ (m z) * ∏ q ∈ Pfin.erase z, (ζ - q) ^ (m q) := by
            rw [hQ_eval, ← 𝕐                     Pfin _ hz]
          have hpow_ne : (ζ - z) ^ (m z) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hζz)
          rw [hζfac] at hmul
          have hw_eq : w ζ = ((ζ - z) ^ (m z) * g_pole z ζ)⁻¹ := eq_inv_of_mul_eq_one_left hmul
          rw [hQsplit, hw_eq]
          field_simp
      exact hhloc_diff.congr_of_eventuallyEq hev
    · -- Away from `Pfin`, `f ζ = Q.eval ζ * w ζ` in a neighborhood of `z`!
      have hnot_mem : z ∈ {ζ : ℂ | V₁ ζ 2 ≠ 1} := fun h1 => hz ((hPfin_mem z).mpr h1)
      have hprod_diff : DifferentiableAt ℂ (fun ζ => Q.eval ζ * w ζ) z :=
        (Q.differentiable.differentiableAt).mul (hhol₁.holN.differentiableAt (hVN_open.mem_nhds hnot_mem))
      have hev : f =ᶠ[𝓝 z] fun ζ => Q.eval ζ * w ζ := by
        filter_upwards [hVN_open.mem_nhds hnot_mem] with ζ hζ
        have hnot : ζ ∉ Pfin := fun hp => hζ ((hPfin_mem ζ).mp hp)
        dsimp only [f]; rw [dif_neg hnot]
      exact hprod_diff.congr_of_eventuallyEq hev
  -- 6. Polynomial growth of `f` ⇒ `f = P.eval` for a polynomial `P` with `P.natDegree ≤ Q.natDegree`!
  let d : ℕ := Q.natDegree
  let C : ℝ := ∑ k ∈ 𝓎            (d + 1), ‖Q.coeff k‖
  have hC_nn : 0 ≤ C := 𝕆                 fun _ _ => norm_nonneg _
  have hQ_bound : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖Q.eval z‖ ≤ C * ‖z‖ ^ d := by
    intro z hz1
    rw [𝔖                           ]
    calc ‖∑ k ∈ 𝓎            (d + 1), Q.coeff k * z ^ k‖
        ≤ ∑ k ∈ 𝓎            (d + 1), ‖Q.coeff k * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ 𝓎            (d + 1), ‖Q.coeff k‖ * ‖z‖ ^ d := by
          refine 𝕌                 fun k hk => ?_
          rw [norm_mul, norm_pow]
          have hkd : k ≤ d := Nat.lt_succ_iff.mp (𝓢.mp                hk)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hkd) (norm_nonneg _)
      _ = C * ‖z‖ ^ d := (𝕊              _ _ _).symm
  have hf_deriv_zero : ∀ n : ℕ, d < n → iteratedDeriv n f 0 = 0 := by
    intro n hdn
    by_contra hne
    have hpos : 0 < ‖iteratedDeriv n f 0‖ := norm_pos_iff.mpr hne
    have hbound_R : ∀ R : ℝ, r₀ ≤ R → ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * C / R ^ (n - d) := by
      intro R hR
      have hR1 : 1 ≤ R := le_trans hr₀_ge1 hR
      have hRpos : 0 < R := by linarith
      have hsphere : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ C * R ^ d := fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz
        have hzr : r₀ ≤ ‖z‖ := by linarith
        have hnot : z ∉ Pfin := fun hp => (hw_bdd z hzr).1 ((hPfin_mem z).mp hp)
        simp only [f, dif_neg hnot, norm_mul]
        calc ‖Q.eval z‖ * ‖w z‖ ≤ ‖Q.eval z‖ * 1 := by gcongr; exact (hw_bdd z hzr).2
          _ = ‖Q.eval z‖ := mul_one _
          _ ≤ C * ‖z‖ ^ d := hQ_bound z (le_trans hr₀_ge1 hzr)
          _ = C * R ^ d := by rw [hz]
      have hcauchy := 𝔳                                                          n hRpos
        (hf_diff.diffContOnCl (s := ball 0 R)) hsphere
      calc ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * (C * R ^ d) / R ^ n := hcauchy
        _ = (n.factorial : ℝ) * C / R ^ (n - d) := by
            have hpow : R ^ n = R ^ (n - d) * R ^ d := by
              rw [← pow_add, Nat.sub_add_cancel hdn.le]
            rw [hpow]; field_simp
    -- Pick `R` huge so `(n! * C) / R^(n - d) < ‖iteratedDeriv n f 0‖`!
    set R : ℝ := max r₀ (((n.factorial : ℝ) * C + 1) / ‖iteratedDeriv n f 0‖ + 1)
    have hR_ge : r₀ ≤ R := le_max_left _ _
    have hR1 : 1 ≤ R := le_trans hr₀_ge1 hR_ge
    have hR_gt : ((n.factorial : ℝ) * C + 1) / ‖iteratedDeriv n f 0‖ < R :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hpow_ge : R ≤ R ^ (n - d) := by
      have h1 : 1 ≤ n - d := Nat.sub_pos_of_lt hdn
      simpa using pow_le_pow_right₀ hR1 h1
    have hlt : (n.factorial : ℝ) * C / R ^ (n - d) < ‖iteratedDeriv n f 0‖ := by
      calc (n.factorial : ℝ) * C / R ^ (n - d)
          ≤ (n.factorial : ℝ) * C / R := by
            exact div_le_div_of_nonneg_left (by positivity) (by linarith) hpow_ge
        _ < ((n.factorial : ℝ) * C + 1) / R := by gcongr; linarith
        _ < ‖iteratedDeriv n f 0‖ := by
            rw [div_lt_iff₀ (by linarith)]
            have := (div_lt_iff₀ hpos).mp hR_gt
            linarith
    linarith [hbound_R R hR_ge]
  let P : Polynomial ℂ :=
    ∑ k ∈ 𝓎            (d + 1), 𝓙            ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0) * 𝓨            ^ k
  have hP_eval : ∀ z : ℂ, P.eval z = f z := fun z => by
    have htaylor := 𝔯                                  (c := 0) (z := z) hf_diff
    simp only [sub_zero] at htaylor
    rw [← htaylor, tsum_eq_sum (s := 𝓎            (d + 1))]
    · simp [P, 𝔔                        ]
    · intro n hn
      have hdn : d < n := by simp [𝓢               ] at hn; omega
      simp [hf_deriv_zero n hdn]
  have hP_deg : P.natDegree ≤ d := by
    refine le_trans (𝔊                           _ _) ?_
    refine 𝕄             fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (𝓢.mp                hk)
    exact le_trans (𝔎                                   _ _) hkd
  have hPQ_coprime : ∀ z : ℂ, Q.eval z = 0 → P.eval z ≠ 0 := fun z hz => by
    rw [hP_eval]; exact hf_ne_pole z ((hQ_zero_iff z).mp hz)
  have hw_rat : ∀ z : ℂ, Q.eval z ≠ 0 → w z = P.eval z / Q.eval z := fun z hz => by
    have hnot : z ∉ Pfin := fun hp => hz ((hQ_zero_iff z).mpr hp)
    have h1 : P.eval z = Q.eval z * w z := by rw [hP_eval]; dsimp only [f]; rw [dif_neg hnot]
    rw [h1, mul_div_cancel_left₀ _ hz]
  -- 7. Count roots of `P - C a * Q` for all `a` outside a finite bad set `Bad`!
  let Wpoly : Polynomial ℂ := 𝓊                     P * Q - P * 𝓊                     Q
  have hderiv_w : ∀ z : ℂ, Q.eval z ≠ 0 → deriv w z = Wpoly.eval z / (Q.eval z) ^ 2 := by
    intro z hz
    have hnot : z ∉ Pfin := fun hp => hz ((hQ_zero_iff z).mpr hp)
    have hnhds : {ζ : ℂ | V₁ ζ 2 ≠ 1} ∈ 𝓝 z := hVN_open.mem_nhds (fun h1 => hnot ((hPfin_mem z).mpr h1))
    have hev : w =ᶠ[𝓝 z] fun ζ => P.eval ζ / Q.eval ζ := by
      filter_upwards [hnhds] with ζ hζ
      exact hw_rat ζ (fun h0 => hζ ((hPfin_mem ζ).mp ((hQ_zero_iff ζ).mp h0)))
    have hd_rat : HasDerivAt (fun ζ => P.eval ζ / Q.eval ζ) (Wpoly.eval z / (Q.eval z) ^ 2) z := by
      have h1 := (P.hasDerivAt z).div (Q.hasDerivAt z) hz
      exact h1.congr_deriv (by simp [Wpoly])
    exact (hd_rat.congr_of_eventuallyEq hev).deriv
  have hWpoly_ne : Wpoly ≠ 0 := by
    intro hW0
    -- If Wpoly = 0, then `deriv w = 0` on `VN` (nonempty since `r₀ ∈ VN`), contradicting `hhol₁.nonconst`!
    have hr₀_in : (r₀ : ℂ) ∈ {ζ : ℂ | V₁ ζ 2 ≠ 1} :=
      (hw_bdd (r₀ : ℂ) (by simp [abs_of_pos (by linarith : 0 < r₀)])).1
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hVN_open (r₀ : ℂ) hr₀_in
    have hfd0 : ∀ ζ ∈ ball (r₀ : ℂ) δ, fderivWithin ℂ w (ball (r₀ : ℂ) δ) ζ = 0 := fun ζ hζ => by
      rw [fderivWithin_of_isOpen isOpen_ball hζ]
      have hQne : Q.eval ζ ≠ 0 := fun h0 => (hBδ hζ) ((hPfin_mem ζ).mp ((hQ_zero_iff ζ).mp h0))
      have hd0 : deriv w ζ = 0 := by rw [hderiv_w ζ hQne, hW0]; simp
      rw [(hhol₁.holN.differentiableAt (hVN_open.mem_nhds (hBδ hζ))).hasDerivAt.hasFDerivAt.fderiv, hd0]
      simp
    have hconst : ∀ ζ ∈ ball (r₀ : ℂ) δ, w ζ = w (r₀ : ℂ) := fun ζ hζ =>
      (convex_ball (r₀ : ℂ) δ).is_const_of_fderivWithin_eq_zero
        (hhol₁.holN.mono hBδ) hfd0 hζ (mem_ball_self hδ)
    have hconstV : ∀ᶠ ζ in 𝓝 (r₀ : ℂ), V₁ ζ = V₁ (r₀ : ℂ) := by
      filter_upwards [ball_mem_nhds (r₀ : ℂ) hδ] with ζ hζ
      rw [← invStereoN_stereoN (hV₁.norm_eq_one ζ) (hBδ hζ),
          ← invStereoN_stereoN (hV₁.norm_eq_one (r₀ : ℂ)) hr₀_in]
      exact congrArg invStereoN (hconst ζ hζ)
    obtain ⟨ζ, hζne, hζeq⟩ := ((hhol₁.nonconst (r₀ : ℂ)).and_eventually hconstV).exists
    exact hζne hζeq
  -- Define finite bad set `Bad = {P.coeff d} ∪ w '' (Wpoly.roots.toFinset : Set ℂ)`
  let Bad : Set ℂ := {P.coeff d} ∪ w '' (Wpoly.roots.toFinset : Set ℂ)
  have hBad_fin : Bad.Finite :=
    (Set.finite_singleton _).union (Wpoly.roots.toFinset.finite_toSet.image w)
  have hBad_null : volume Bad = 0 := hBad_fin.countable.measure_zero volume
  -- For every `a ∉ Bad`, the fiber `Ω' ∩ w ⁻¹' {a}` has exact cardinality `d`!
  let Ω : Set ℂ := {z : ℂ | V₁ z 2 ≠ 1}
  let Ω' : Set ℂ := {z ∈ Ω | deriv w z ≠ 0}
  have hcard_fiber : ∀ a : ℂ, a ∉ Bad → (Ω' ∩ w ⁻¹' {a}).encard = (d : ℕ∞) := by
    intro a ha
    have ha_ne_c : a ≠ P.coeff d := fun h => ha (Or.inl h)
    let Ra : Polynomial ℂ := P - 𝓙            a * Q
    have hRa_coeff_d : Ra.coeff d = P.coeff d - a := by
      simp [Ra, 𝓪                     , hQ_monic.coeff_natDegree, d]
    have hRa_coeff_gt : ∀ k, d < k → Ra.coeff k = 0 := fun k hk => by
      simp only [Ra, 𝔜                   , 𝓪                     ]
      rw [𝓑                                        (lt_of_le_of_lt hP_deg hk),
          𝓑                                        hk]; ring
    have hRa_deg : Ra.natDegree = d := by
      apply le_antisymm
      · rw [𝔍                                        ]; exact hRa_coeff_gt
      · exact 𝔒                                  (by rw [hRa_coeff_d]; exact sub_ne_zero.mpr ha_ne_c.symm)
    have hRa_ne0 : Ra ≠ 0 := by
      intro h0; have := congrArg (fun p : Polynomial ℂ => p.coeff d) h0
      rw [hRa_coeff_d, 𝔛                    ] at this; exact ha_ne_c (sub_eq_zero.mp this).symm
    -- Show `Ω' ∩ w ⁻¹' {a} = (Ra.roots.toFinset : Set ℂ)`
    have hset_eq : Ω' ∩ w ⁻¹' {a} = (Ra.roots.toFinset : Set ℂ) := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, 𝕒             ,
        Multiset.mem_toFinset, 𝓓                    hRa_ne0, 𝔞.def                ]
      constructor
      · rintro ⟨⟨hzΩ, _⟩, hwa⟩
        have hQne : Q.eval z ≠ 0 := fun h0 => hzΩ ((hPfin_mem z).mp ((hQ_zero_iff z).mp h0))
        have h1 := hw_rat z hQne
        rw [hwa] at h1
        have h2 : P.eval z = a * Q.eval z := ((eq_div_iff hQne).mp h1).symm
        simp [Ra, h2]
      · intro hRa0
        have hP_eq : P.eval z = a * Q.eval z := by
          simp only [Ra, 𝓔                  , 𝓖                  , 𝓚                ] at hRa0
          exact sub_eq_zero.mp hRa0
        have hQne : Q.eval z ≠ 0 := by
          intro hQ0
          have hP0 : P.eval z = 0 := by rw [hP_eq, hQ0, mul_zero]
          exact hPQ_coprime z hQ0 hP0
        have hzΩ : z ∈ Ω := fun h1 => hQne ((hQ_zero_iff z).mpr ((hPfin_mem z).mpr h1))
        have hwa : w z = a := by rw [hw_rat z hQne, hP_eq, mul_div_cancel_right₀ _ hQne]
        have hWne : Wpoly.eval z ≠ 0 := by
          intro hW0
          apply ha; right
          refine ⟨z, ?_, hwa⟩
          simp [𝓓                    hWpoly_ne, hW0]
        have hdw_ne : deriv w z ≠ 0 := by
          rw [hderiv_w z hQne]
          exact div_ne_zero hWne (pow_ne_zero 2 hQne)
        exact ⟨⟨hzΩ, hdw_ne⟩, hwa⟩
    -- Every root of `Ra` is simple (`(derivative Ra).eval z ≠ 0`), so `Ra.roots.Nodup`!
    have hnodup : Ra.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro z
      rw [𝔚                     ]
      by_contra hgt
      push Not at hgt
      have h2 : 2 ≤ Ra.rootMultiplicity z := hgt
      have hdvd : (𝓨            - 𝓙            z) ^ 2 ∣ Ra :=
        (𝔑                                  hRa_ne0).mp h2
      obtain ⟨q, hq⟩ := hdvd
      have hRa0 : Ra.eval z = 0 := by rw [hq]; simp
      have hdRa0 : (𝓊                     Ra).eval z = 0 := by
        rw [hq, 𝓥                        , 𝔘                        ]
        simp
      have hz_mem : z ∈ Ω' ∩ w ⁻¹' {a} := by
        rw [hset_eq]; simp [𝓓                    hRa_ne0, hRa0]
      have hQne : Q.eval z ≠ 0 := fun h0 => hz_mem.1.1 ((hPfin_mem z).mp ((hQ_zero_iff z).mp h0))
      have hP_eq : P.eval z = a * Q.eval z := by
        simp only [Ra, 𝓔                  , 𝓖                  , 𝓚                ] at hRa0
        exact sub_eq_zero.mp hRa0
      have hdRa_eq : (𝓊                     Ra).eval z * Q.eval z = Wpoly.eval z := by
        simp only [Ra, Wpoly, 𝔗                        , 𝓥                        ,
          𝔙                      , zero_mul, zero_add, 𝓔                  ,
          𝓖                  , 𝓚                , hP_eq]
        ring
      have hW0 : Wpoly.eval z = 0 := by rw [← hdRa_eq, hdRa0, zero_mul]
      have hdw0 : deriv w z = 0 := by rw [hderiv_w z hQne, hW0, zero_div]
      exact hz_mem.1.2 hdw0
    -- Since `ℂ` is algebraically closed, `Ra.roots.card = Ra.natDegree = d`!
    have hsplits : Ra.Splits := IsAlgClosed.splits Ra
    have hcard : Ra.roots.card = d := by
      rw [← hRa_deg]
      exact 𝔉.mp                                hsplits
    rw [hset_eq, Set.encard_coe_eq_coe_finsetCard, Multiset.toFinset_card_of_nodup hnodup, hcard]
  -- 8. Apply Area Formula to `Ω` and compute the total energy = `8π d`!
  let g_sph : ℂ → ℝ≥0∞ := fun a => 𝒜              (8 / (1 + ‖a‖ ^ 2) ^ 2)
  have hg_meas : Measurable g_sph :=
    𝒬.measurable.comp                        
      (continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
        (fun a => by dsimp; positivity)).measurable
  have hnc_Ω : ∀ ζ ∈ Ω, ∃ᶠ w' in 𝓝 ζ, w w' ≠ w ζ := by
    intro ζ hζ
    refine ((hhol₁.nonconst ζ).and_eventually (hVN_open.mem_nhds hζ)).mono fun w' ⟨hwne, hw2⟩ heq => ?_
    apply hwne
    rw [← invStereoN_stereoN (hV₁.norm_eq_one w') hw2,
        ← invStereoN_stereoN (hV₁.norm_eq_one ζ) hζ]
    exact congrArg invStereoN heq
  have harea := area_formula_holomorphic hVN_open hhol₁.holN hnc_Ω g_sph hg_meas
  have hΩ_ae_univ : (Ω : Set ℂ) =ᵐ[volume] 𝓸        := by
    rw [𝓣                      ]
    refine ⟨by simp, ?_⟩
    have hdiff : 𝓸        \ Ω = Poles := by ext z; simp [Ω, Poles]
    rw [hdiff]
    exact hPoles_finite.countable.measure_zero volume
  have hlint_total : ∫⁻ z : ℂ, 𝒜              (‖Vx V₁ z‖ ^ 2 + ‖Vy V₁ z‖ ^ 2) =
      𝒜              ((d : ℝ) * (8 * Real.pi)) := by
    calc ∫⁻ z : ℂ, 𝒜              (‖Vx V₁ z‖ ^ 2 + ‖Vy V₁ z‖ ^ 2)
        = ∫⁻ z in 𝓸       , 𝒜              (‖Vx V₁ z‖ ^ 2 + ‖Vy V₁ z‖ ^ 2) := by
          rw [Measure.restrict_univ]
      _ = ∫⁻ z in Ω, 𝒜              (‖Vx V₁ z‖ ^ 2 + ‖Vy V₁ z‖ ^ 2) :=
          (Measure.restrict_congr_set hΩ_ae_univ).symm ▸ rfl
      _ = ∫⁻ z in Ω, 𝒜              (‖deriv w z‖ ^ 2) * g_sph (w z) := by
          refine setLIntegral_congr_fun hVN_open.measurableSet fun z hz => ?_
          dsimp only [w, g_sph]
          rw [gradNormSq_eq_holomorphic hV₁ hhol₁ hz, ← 𝒴                  (sq_nonneg _)]
          dsimp only [𝓋                  ]
          congr 1; ring
      _ = ∫⁻ a : ℂ, (Ω' ∩ w ⁻¹' {a}).encard * g_sph a := harea.2.2
      _ = ∫⁻ a : ℂ, (d : ℝ≥0∞) * g_sph a := by
          refine lintegral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr hBad_null] with a ha
          rw [hcard_fiber a ha]; simp
      _ = (d : ℝ≥0∞) * ∫⁻ a : ℂ, g_sph a := lintegral_const_mul _ hg_meas
      _ = (d : ℝ≥0∞) * 𝒜              (8 * Real.pi) := by rw [lintegral_spherical_area]
      _ = 𝒜              ((d : ℝ) * (8 * Real.pi)) := by
          rw [𝒴                  (Nat.cast_nonneg d), 𝔩                     ]
  refine ⟨d, ?_⟩
  have hboch : 𝒜              (∫ z : ℂ, (‖Vx V₁ z‖ ^ 2 + ‖Vy V₁ z‖ ^ 2)) =
      𝒜              ((d : ℝ) * (8 * Real.pi)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hV₁.finite_energy (ae_of_all _ fun _ => by positivity)]
    exact hlint_total
  exact (𝔪                           
    (integral_nonneg fun _ => by positivity) (by positivity)).mp hboch

/-! ### Section 7: Final Assembly -/

theorem main_proof :
    ∀ U : R2 → R3,
      ContDiff ℝ (⊤ : ℕ∞) U →
      (∀ x, ‖U x‖ = 1) →
      (∀ x, laplacian U x + gradNormSq U x • U x = 0) →
      Integrable (fun x => gradNormSq U x) volume →
      ∃ n : ℕ, (1 / (4 * Real.pi)) * ∫ x, gradNormSq U x = (n : ℝ) := by
  intro U hU hnorm hpde hint
  let V : ℂ → R3 := U ∘ eC2
  have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V := hU.comp eC2.toContinuousLinearEquiv.contDiff
  have hV_norm : ∀ z, ‖V z‖ = 1 := fun z => hnorm (eC2 z)
  have hgrad_eq : ∀ z : ℂ, ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2 = gradNormSq U (eC2 z) := fun z => by
    rw [gradNormSq, Fin.sum_univ_two, Vx_eq_partialDeriv U hU z, Vy_eq_partialDeriv U hU z]
  have hV_pde : ∀ z : ℂ, Vxx V z + Vyy V z + (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) • V z = 0 := fun z => by
    rw [Vxx_eq_partial U hU z, Vyy_eq_partial U hU z, hgrad_eq z]
    have h1 := hpde (eC2 z)
    rw [laplacian, Fin.sum_univ_two] at h1
    exact h1
  have hemb : MeasurableEmbedding eC2 := eC2.toHomeomorph.measurableEmbedding
  have hV_int : Integrable (fun z : ℂ => ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) volume := by
    simp_rw [hgrad_eq]
    exact (eC2_measurePreserving.integrable_comp_emb hemb).mpr hint
  have hint_eq : ∫ x : R2, gradNormSq U x = ∫ z : ℂ, (‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) := by
    simp_rw [hgrad_eq]
    exact (eC2_measurePreserving.integral_comp hemb (fun x => gradNormSq U x)).symm
  have hHM : IsHarmonicMapS2 V := ⟨hV_smooth, hV_norm, hV_pde, hV_int⟩
  rw [hint_eq]
  rcases global_trichotomy hHM with hzero | hhol | hanti
  · refine ⟨0, ?_⟩
    have h0 : (fun z : ℂ => ‖Vx V z‖ ^ 2 + ‖Vy V z‖ ^ 2) = fun _ => 0 := by
      funext z; rw [(hzero z).1, (hzero z).2]; simp
    rw [h0, integral_zero, mul_zero]; simp
  · obtain ⟨d, hd⟩ := energy_quantized_of_holoSphereMap hHM hhol
    refine ⟨2 * d, ?_⟩
    rw [hd]; push_cast; field_simp; ring
  · have hVc := hHM.comp_conj
    obtain ⟨d, hd⟩ := energy_quantized_of_holoSphereMap hVc.1 hanti
    refine ⟨2 * d, ?_⟩
    rw [← hVc.2.2, hd]; push_cast; field_simp; ring

end OMA.P_mo_464506

theorem OMA.solution : type_of% @OMA.S_mo_464506.main :=
  OMA.P_mo_464506.main_proof
