import OMAStatements.S_mo_20971
noncomputable section
section
namespace MO20971.ODEFlow
open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter
abbrev IUnit : Set ℝ:=Icc (-1 : ℝ) 1
def clampI (u : ℝ) : IUnit :=
  ⟨max (-1) (min 1 u),
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩
lemma continuous_clampI : Continuous clampI:=by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.max (continuous_const.min continuous_id)
lemma clampI_of_mem {u : ℝ} (hu : u∈IUnit) : (clampI u : ℝ)=u:=by
  simp only [clampI,min_eq_right hu.2,max_eq_right hu.1]
lemma clampI_eq_mk {u : ℝ} (hu : u∈IUnit) : clampI u=⟨u,hu⟩ :=
  Subtype.ext (clampI_of_mem hu)
lemma clampI_coe (s : IUnit) : clampI (s : ℝ)=s:=by
  ext
  exact clampI_of_mem s.2
def compMap {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (hf : Continuous f) (γ : IUnit →ᵇ E) : IUnit →ᵇ F :=
  BoundedContinuousFunction.mkOfCompact ⟨f∘γ,hf.comp γ.continuous⟩
@[simp]
lemma compMap_apply {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (hf : Continuous f) (γ : IUnit →ᵇ E) (s : IUnit) :
    compMap f hf γ s=f (γ s):=rfl
def ptwiseApplyAt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : IUnit →ᵇ (E →L[ℝ] F)) : (IUnit →ᵇ E) →L[ℝ] (IUnit →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun:=fun h=>BoundedContinuousFunction.mkOfCompact
        ⟨fun s=>A s (h s),A.continuous.clm_apply h.continuous⟩
      map_add':=fun h₁ h₂=>by ext s;simp
      map_smul':=fun c h=>by ext s;simp }
    ‖A‖
    (fun h=>by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg h))]
      intro s
      calc ‖A s (h s)‖ ≤ ‖A s‖ * ‖h s‖:=ContinuousLinearMap.le_opNorm (A s) (h s)
        _ ≤ ‖A‖ * ‖h‖:=mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm A s)
            (BoundedContinuousFunction.norm_coe_le_norm h s) (norm_nonneg _) (norm_nonneg A))
def ptwiseApply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (IUnit →ᵇ (E →L[ℝ] F)) →L[ℝ] (IUnit →ᵇ E) →L[ℝ] (IUnit →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun:=ptwiseApplyAt
      map_add':=fun A₁ A₂=>by ext h s;simp [ptwiseApplyAt]
      map_smul':=fun c A=>by ext h s;simp [ptwiseApplyAt] }
    1
    (fun A=>by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun h=>by
        rw [BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg h))]
        intro s
        calc ‖A s (h s)‖ ≤ ‖A s‖ * ‖h s‖:=ContinuousLinearMap.le_opNorm (A s) (h s)
          _ ≤ ‖A‖ * ‖h‖:=mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm A s)
              (BoundedContinuousFunction.norm_coe_le_norm h s) (norm_nonneg _) (norm_nonneg A))
@[simp]
lemma ptwiseApply_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : IUnit →ᵇ (E →L[ℝ] F)) (h : IUnit →ᵇ E) (s : IUnit) :
    ptwiseApply A h s=A s (h s):=rfl
lemma continuous_compMap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] (f : E → F) (hf : Continuous f) :
    Continuous (compMap f hf):=by
  rw [Metric.continuous_iff]
  intro γ ε hε
  have hK : IsCompact (Metric.closedBall (0 : E) (‖γ‖+1)):=isCompact_closedBall 0 (‖γ‖+1)
  have huc : UniformContinuousOn f (Metric.closedBall 0 (‖γ‖+1)) :=
    hK.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ,hδpos,hδ⟩:=huc (ε / 2) (half_pos hε)
  refine ⟨min δ 1,lt_min hδpos zero_lt_one,fun η hη=>?_⟩
  have hηδ : dist η γ < δ:=lt_of_lt_of_le hη (min_le_left _ _)
  have hη1 : dist η γ < 1:=lt_of_lt_of_le hη (min_le_right _ _)
  have hle : dist (compMap f hf η) (compMap f hf γ) ≤ ε / 2:=by
    rw [BoundedContinuousFunction.dist_le (le_of_lt (half_pos hε))]
    intro s
    have hγs : γ s∈Metric.closedBall (0 : E) (‖γ‖+1):=by
      simp only [Metric.mem_closedBall,dist_zero_right]
      linarith [BoundedContinuousFunction.norm_coe_le_norm γ s]
    have hds : dist (η s) (γ s) < δ :=
      lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist s) hηδ
    have hηs : η s∈Metric.closedBall (0 : E) (‖γ‖+1):=by
      simp only [Metric.mem_closedBall,dist_zero_right]
      have h1 : ‖η s - γ s‖ ≤ dist η γ:=by
        rw [← dist_eq_norm];exact BoundedContinuousFunction.dist_coe_le_dist s
      have h2 : ‖η s‖ ≤ ‖γ s‖+‖η s - γ s‖:=norm_le_insert' (η s) (γ s)
      linarith [BoundedContinuousFunction.norm_coe_le_norm γ s]
    exact le_of_lt (hδ (η s) hηs (γ s) hγs hds)
  linarith
lemma hasFDerivAt_compMap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (γ : IUnit →ᵇ E) :
    HasFDerivAt (compMap f hf.continuous)
      (ptwiseApply (compMap (fderiv ℝ f) (hf.continuous_fderiv one_ne_zero) γ)) γ:=by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hK : IsCompact (Metric.closedBall (0 : E) (‖γ‖+1)):=isCompact_closedBall 0 (‖γ‖+1)
  have huc : UniformContinuousOn (fderiv ℝ f) (Metric.closedBall 0 (‖γ‖+1)) :=
    hK.uniformContinuousOn_of_continuous (hf.continuous_fderiv one_ne_zero).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ,hδpos,hδ⟩:=huc c hc
  filter_upwards [Metric.ball_mem_nhds (0 : IUnit →ᵇ E) (lt_min hδpos zero_lt_one)] with h hh
  rw [Metric.mem_ball,dist_zero_right] at hh
  have hhδ : ‖h‖ < δ:=lt_of_lt_of_le hh (min_le_left _ _)
  have hh1 : ‖h‖ < 1:=lt_of_lt_of_le hh (min_le_right _ _)
  rw [BoundedContinuousFunction.norm_le (mul_nonneg (le_of_lt hc) (norm_nonneg h))]
  intro s
  let g : ℝ → F:=fun t=>f (γ s+t•h s) - (fderiv ℝ f (γ s)) (t•h s)
  have hg_deriv : ∀ t∈Icc (0 : ℝ) 1,
      HasDerivWithinAt g
        ((fderiv ℝ f (γ s+t•h s) - fderiv ℝ f (γ s)) (h s)) (Icc 0 1) t:=by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ=>γ s+t•h s) (h s) t:=by
      simpa using (hasDerivAt_id t |>.smul_const (h s)).const_add (γ s)
    have hf1 : HasFDerivAt f (fderiv ℝ f (γ s+t•h s)) (γ s+t•h s) :=
      (hf.differentiable one_ne_zero _).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ=>f (γ s+t•h s))
        ((fderiv ℝ f (γ s+t•h s)) (h s)) t :=
      hf1.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t : ℝ=>(fderiv ℝ f (γ s)) (t•h s))
        ((fderiv ℝ f (γ s)) (h s)) t:=by
      have hlin : (fun t : ℝ=>(fderiv ℝ f (γ s)) (t•h s)) =
          fun t : ℝ=>t•(fderiv ℝ f (γ s)) (h s):=by
        ext u;exact map_smul _ _ _
      rw [hlin]
      simpa using (hasDerivAt_id t).smul_const ((fderiv ℝ f (γ s)) (h s))
    have hsub : HasDerivAt (fun t : ℝ=>f (γ s+t•h s) - (fderiv ℝ f (γ s)) (t•h s))
        ((fderiv ℝ f (γ s+t•h s)) (h s) - (fderiv ℝ f (γ s)) (h s)) t:=h2.sub h3
    simpa [g] using hsub.hasDerivWithinAt
  have hg_bound : ∀ t∈Icc (0 : ℝ) 1,
      ‖(fderiv ℝ f (γ s+t•h s) - fderiv ℝ f (γ s)) (h s)‖ ≤ c * ‖h‖:=by
    intro t ht
    have hγs : γ s∈Metric.closedBall (0 : E) (‖γ‖+1):=by
      simp only [Metric.mem_closedBall,dist_zero_right]
      linarith [BoundedContinuousFunction.norm_coe_le_norm γ s]
    have hts_dist : dist (γ s+t•h s) (γ s) < δ:=by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
      calc t * ‖h s‖ ≤ 1 * ‖h‖:=mul_le_mul ht.2 (BoundedContinuousFunction.norm_coe_le_norm h s)
            (norm_nonneg _) zero_le_one
        _=‖h‖:=one_mul _
        _ < δ:=hhδ
    have hts : γ s+t•h s∈Metric.closedBall (0 : E) (‖γ‖+1):=by
      simp only [Metric.mem_closedBall,dist_zero_right]
      have h1 : ‖γ s+t•h s‖ ≤ ‖γ s‖+‖t•h s‖:=norm_add_le _ _
      have h2 : ‖t•h s‖ ≤ ‖h‖:=by
        rw [norm_smul,Real.norm_of_nonneg ht.1]
        calc t * ‖h s‖ ≤ 1 * ‖h‖:=mul_le_mul ht.2 (BoundedContinuousFunction.norm_coe_le_norm h s)
              (norm_nonneg _) zero_le_one
          _=‖h‖:=one_mul _
      linarith [BoundedContinuousFunction.norm_coe_le_norm γ s]
    have hdiff : ‖fderiv ℝ f (γ s+t•h s) - fderiv ℝ f (γ s)‖ ≤ c:=by
      rw [← dist_eq_norm]
      exact le_of_lt (hδ _ hts _ hγs hts_dist)
    calc ‖(fderiv ℝ f (γ s+t•h s) - fderiv ℝ f (γ s)) (h s)‖
        ≤ ‖fderiv ℝ f (γ s+t•h s) - fderiv ℝ f (γ s)‖ * ‖h s‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ c * ‖h‖:=mul_le_mul hdiff (BoundedContinuousFunction.norm_coe_le_norm h s)
          (norm_nonneg _) (le_of_lt hc)
  have hmvt:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht=>hg_deriv t ht) (fun t ht=>hg_bound t ht)
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hval : (compMap f hf.continuous (γ+h) - compMap f hf.continuous γ -
      ptwiseApply (compMap (fderiv ℝ f) (hf.continuous_fderiv one_ne_zero) γ) h) s=g 1 - g 0:=by
    simp only [BoundedContinuousFunction.coe_sub,BoundedContinuousFunction.coe_add,
      Pi.sub_apply,Pi.add_apply,compMap_apply,ptwiseApply_apply,g,one_smul,zero_smul,
      add_zero,map_zero,sub_zero]
    abel
  rw [hval]
  simpa using hmvt
lemma contDiff_compMap_nat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∀ (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E → F) (hf : ContDiff ℝ n f),ContDiff ℝ n (compMap f hf.continuous)
  | 0,F,_,_,f,hf=>contDiff_zero.mpr (continuous_compMap f hf.continuous)
  | n+1,F,_,_,f,hf=>by
      have hf1 : ContDiff ℝ 1 f:=hf.of_le (by exact_mod_cast Nat.succ_pos n)
      have hf_succ : ContDiff ℝ ((n : ℕ∞ω)+1) f:=by
        simpa [Nat.cast_add,Nat.cast_one] using hf
      have hfd : ContDiff ℝ n (fderiv ℝ f) :=
        (contDiff_succ_iff_fderiv.mp hf_succ).2.2
      have hgoal : ContDiff ℝ ((n : ℕ∞ω)+1) (compMap f hf.continuous):=by
        rw [contDiff_succ_iff_fderiv]
        refine ⟨fun γ=>(hasFDerivAt_compMap f hf1 γ).differentiableAt,?_,?_⟩
        · simp
        · have heq : fderiv ℝ (compMap f hf.continuous) =
              (fun γ=>ptwiseApply (compMap (fderiv ℝ f) hfd.continuous γ)):=by
            ext γ h s
            have h1:=(hasFDerivAt_compMap f hf1 γ).fderiv
            rw [h1]
          rw [heq]
          exact (ptwiseApply (E:=E) (F:=F)).contDiff.comp (contDiff_compMap_nat n (fderiv ℝ f) hfd)
      simpa [Nat.cast_add,Nat.cast_one] using hgoal
lemma contDiff_compMap_infty {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (compMap f hf.continuous):=by
  rw [contDiff_infty]
  intro n
  exact contDiff_compMap_nat n f (hf.of_le (WithTop.coe_le_coe.mpr le_top))
def constCurve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] (IUnit →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun:=fun x=>BoundedContinuousFunction.const IUnit x
      map_add':=fun x y=>by ext s;rfl
      map_smul':=fun c x=>by ext s;rfl }
    1
    (fun x=>by
      rw [one_mul,BoundedContinuousFunction.norm_le (norm_nonneg x)]
      intro s;exact le_rfl)
@[simp]
lemma constCurve_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (s : IUnit) : constCurve x s=x:=rfl
def evalOne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (IUnit →ᵇ E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun:=fun γ=>γ ⟨1,by norm_num⟩
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
    1
    (fun γ=>by rw [one_mul];exact BoundedContinuousFunction.norm_coe_le_norm γ _)
@[simp]
lemma evalOne_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : IUnit →ᵇ E) : evalOne γ=γ ⟨1,by norm_num⟩:=rfl
def intOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    (IUnit →ᵇ E) →L[ℝ] (IUnit →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun:=fun η=>BoundedContinuousFunction.mkOfCompact
        ⟨fun s=>∫ u in (0 : ℝ)..(s : ℝ),η (clampI u),
          (intervalIntegral.continuous_primitive
            (fun a b=>(η.continuous.comp continuous_clampI).intervalIntegrable a b) 0).comp
            continuous_subtype_val⟩
      map_add':=fun η₁ η₂=>by
        ext s
        exact intervalIntegral.integral_add
          ((η₁.continuous.comp continuous_clampI).intervalIntegrable _ _)
          ((η₂.continuous.comp continuous_clampI).intervalIntegrable _ _)
      map_smul':=fun c η=>by
        ext s
        exact intervalIntegral.integral_smul c (fun u=>η (clampI u)) }
    1
    (fun η=>by
      rw [one_mul,BoundedContinuousFunction.norm_le (norm_nonneg η)]
      intro s
      have h1 : ‖∫ u in (0 : ℝ)..(s : ℝ),η (clampI u)‖ ≤ ‖η‖ * |(s : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
          BoundedContinuousFunction.norm_coe_le_norm η (clampI u)
      have hs : |(s : ℝ) - 0| ≤ 1:=by
        rw [sub_zero,abs_le];exact s.2
      calc ‖∫ u in (0 : ℝ)..(s : ℝ),η (clampI u)‖ ≤ ‖η‖ * |(s : ℝ) - 0|:=h1
        _ ≤ ‖η‖ * 1:=mul_le_mul_of_nonneg_left hs (norm_nonneg η)
        _=‖η‖:=mul_one _)
@[simp]
lemma intOp_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (η : IUnit →ᵇ E) (s : IUnit) :
    intOp η s=∫ u in (0 : ℝ)..(s : ℝ),η (clampI u):=rfl
theorem local_ode_flow_contDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [CompleteSpace E]
    (f : E → E) (hf : ContDiff ℝ ∞ f) (x₀ : E) :
    ∃ (δ r : ℝ),0 < δ∧0 < r ∧
      ∃ φ : ℝ → E → E,
        ContDiffOn ℝ ∞ (fun p : ℝ × E=>φ p.1 p.2) (Ioo (-δ) δ ×ˢ Metric.ball x₀ r) ∧
        (∀ x∈Metric.ball x₀ r,φ 0 x=x) ∧
        (∀ x∈Metric.ball x₀ r,∀ t∈Ioo (-δ) δ,HasDerivAt (fun s=>φ s x) (f (φ t x)) t):=by
  let Φ : ℝ × E × (IUnit →ᵇ E) → ℝ × E × (IUnit →ᵇ E) :=
    fun p=>(p.1,p.2.1,p.2.2 - constCurve p.2.1 - p.1•intOp (compMap f hf.continuous p.2.2))
  have hΦ_smooth : ContDiff ℝ ∞ Φ:=by
    refine contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk ?_)
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × E × (IUnit →ᵇ E)=>p.2.2) :=
      contDiff_snd.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × E × (IUnit →ᵇ E)=>constCurve p.2.1) :=
      (constCurve (E:=E)).contDiff.comp (contDiff_fst.comp contDiff_snd)
    have h3 : ContDiff ℝ ∞ (fun p : ℝ × E × (IUnit →ᵇ E)=>intOp (compMap f hf.continuous p.2.2)) :=
      (intOp (E:=E)).contDiff.comp ((contDiff_compMap_infty f hf).comp h1)
    exact (h1.sub h2).sub (contDiff_fst.smul h3)
  let p₀ : ℝ × E × (IUnit →ᵇ E):=(0,x₀,constCurve x₀)
  let v₀ : IUnit →ᵇ E:=intOp (compMap f hf.continuous (constCurve x₀))
  let L : (ℝ × E × (IUnit →ᵇ E)) ≃L[ℝ] (ℝ × E × (IUnit →ᵇ E)) :=
    ContinuousLinearEquiv.equivOfInverse
      { toLinearMap :=
          { toFun:=fun q=>(q.1,q.2.1,q.2.2 - constCurve q.2.1 - q.1•v₀)
            map_add':=fun q₁ q₂=>by
              refine Prod.ext rfl (Prod.ext rfl ?_)
              ext s
              simp only [Prod.snd_add,Prod.fst_add,map_add,BoundedContinuousFunction.coe_sub,
                BoundedContinuousFunction.coe_add,BoundedContinuousFunction.coe_smul,
                Pi.sub_apply,Pi.add_apply,add_smul]
              abel
            map_smul':=fun c q=>by
              refine Prod.ext rfl (Prod.ext rfl ?_)
              ext s
              simp only [Prod.smul_snd,Prod.smul_fst,map_smul,BoundedContinuousFunction.coe_sub,
                BoundedContinuousFunction.coe_smul,Pi.sub_apply,
                smul_eq_mul,smul_sub,smul_smul,RingHom.id_apply] }
        cont:=continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (((continuous_snd.comp continuous_snd).sub
            ((constCurve (E:=E)).continuous.comp (continuous_fst.comp continuous_snd))).sub
            (continuous_fst.smul continuous_const))) }
      { toLinearMap :=
          { toFun:=fun q=>(q.1,q.2.1,q.2.2+constCurve q.2.1+q.1•v₀)
            map_add':=fun q₁ q₂=>by
              refine Prod.ext rfl (Prod.ext rfl ?_)
              ext s
              simp only [Prod.snd_add,Prod.fst_add,map_add,BoundedContinuousFunction.coe_add,
                BoundedContinuousFunction.coe_smul,Pi.add_apply,add_smul]
              abel
            map_smul':=fun c q=>by
              refine Prod.ext rfl (Prod.ext rfl ?_)
              ext s
              simp only [Prod.smul_snd,Prod.smul_fst,map_smul,BoundedContinuousFunction.coe_add,
                BoundedContinuousFunction.coe_smul,Pi.add_apply,
                smul_eq_mul,smul_add,smul_smul,RingHom.id_apply] }
        cont:=continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (((continuous_snd.comp continuous_snd).add
            ((constCurve (E:=E)).continuous.comp (continuous_fst.comp continuous_snd))).add
            (continuous_fst.smul continuous_const))) }
      (fun q=>by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        ext s
        show (q.2.2 - constCurve q.2.1 - q.1•v₀+constCurve q.2.1+q.1•v₀) s=q.2.2 s
        simp only [BoundedContinuousFunction.coe_add,BoundedContinuousFunction.coe_sub,
          Pi.add_apply,Pi.sub_apply]
        abel)
      (fun q=>by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        ext s
        show (q.2.2+constCurve q.2.1+q.1•v₀ - constCurve q.2.1 - q.1•v₀) s=q.2.2 s
        simp only [BoundedContinuousFunction.coe_add,BoundedContinuousFunction.coe_sub,
          Pi.add_apply,Pi.sub_apply]
        abel)
  have hΦ_deriv : HasFDerivAt Φ
      (L : (ℝ × E × (IUnit →ᵇ E)) →L[ℝ] (ℝ × E × (IUnit →ᵇ E))) p₀:=by
    have h1 : HasFDerivAt (fun p : ℝ × E × (IUnit →ᵇ E)=>p.1)
        (ContinuousLinearMap.fst ℝ ℝ (E × (IUnit →ᵇ E))) p₀:=hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℝ × E × (IUnit →ᵇ E)=>p.2.1)
        ((ContinuousLinearMap.fst ℝ E (IUnit →ᵇ E)).comp
          (ContinuousLinearMap.snd ℝ ℝ (E × (IUnit →ᵇ E)))) p₀ :=
      hasFDerivAt_fst.comp p₀ hasFDerivAt_snd
    have h3 : HasFDerivAt (fun p : ℝ × E × (IUnit →ᵇ E)=>p.2.2)
        ((ContinuousLinearMap.snd ℝ E (IUnit →ᵇ E)).comp
          (ContinuousLinearMap.snd ℝ ℝ (E × (IUnit →ᵇ E)))) p₀ :=
      hasFDerivAt_snd.comp p₀ hasFDerivAt_snd
    have h4 : HasFDerivAt (fun p : ℝ × E × (IUnit →ᵇ E)=>constCurve p.2.1)
        ((constCurve (E:=E)).comp ((ContinuousLinearMap.fst ℝ E (IUnit →ᵇ E)).comp
          (ContinuousLinearMap.snd ℝ ℝ (E × (IUnit →ᵇ E))))) p₀ :=
      (constCurve (E:=E)).hasFDerivAt.comp p₀ h2
    have h5_cd : ContDiff ℝ ∞
        (fun p : ℝ × E × (IUnit →ᵇ E)=>intOp (compMap f hf.continuous p.2.2)) :=
      (intOp (E:=E)).contDiff.comp ((contDiff_compMap_infty f hf).comp
        (contDiff_snd.comp contDiff_snd))
    have h5_inner : HasFDerivAt
        (fun p : ℝ × E × (IUnit →ᵇ E)=>intOp (compMap f hf.continuous p.2.2))
        (fderiv ℝ (fun p : ℝ × E × (IUnit →ᵇ E)=>intOp (compMap f hf.continuous p.2.2)) p₀) p₀ :=
      (h5_cd.differentiable (by simp) p₀).hasFDerivAt
    have h5 : HasFDerivAt
        (fun p : ℝ × E × (IUnit →ᵇ E)=>p.1•intOp (compMap f hf.continuous p.2.2))
        ((0 : ℝ)•fderiv ℝ (fun p : ℝ × E × (IUnit →ᵇ E) =>
            intOp (compMap f hf.continuous p.2.2)) p₀ +
          (ContinuousLinearMap.fst ℝ ℝ (E × (IUnit →ᵇ E))).smulRight v₀) p₀ :=
      h1.smul h5_inner
    have h6:=(h3.sub h4).sub h5
    have hprod:=h1.prodMk (h2.prodMk h6)
    have hL_eq : (L : (ℝ × E × (IUnit →ᵇ E)) →L[ℝ] (ℝ × E × (IUnit →ᵇ E))) =
        (ContinuousLinearMap.fst ℝ ℝ (E × (IUnit →ᵇ E))).prod
          (((ContinuousLinearMap.fst ℝ E (IUnit →ᵇ E)).comp
              (ContinuousLinearMap.snd ℝ ℝ (E × (IUnit →ᵇ E)))).prod
            (((ContinuousLinearMap.snd ℝ E (IUnit →ᵇ E)).comp
                (ContinuousLinearMap.snd ℝ ℝ (E × (IUnit →ᵇ E))) -
              (constCurve (E:=E)).comp ((ContinuousLinearMap.fst ℝ E (IUnit →ᵇ E)).comp
                (ContinuousLinearMap.snd ℝ ℝ (E × (IUnit →ᵇ E))))) -
              ((0 : ℝ)•fderiv ℝ (fun p : ℝ × E × (IUnit →ᵇ E) =>
                  intOp (compMap f hf.continuous p.2.2)) p₀ +
                (ContinuousLinearMap.fst ℝ ℝ (E × (IUnit →ᵇ E))).smulRight v₀))):=by
      apply ContinuousLinearMap.ext
      intro ⟨a,b,c⟩
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp [L]
    rw [hL_eq]
    exact hprod
  have hΦp₀ : Φ p₀=(0,x₀,0):=by
    simp [Φ,p₀]
  have hΦ_at : ContDiffAt ℝ ∞ Φ p₀:=hΦ_smooth.contDiffAt
  have hne : (∞ : ℕ∞ω)≠0:=by simp
  let e:=hΦ_at.toOpenPartialHomeomorph Φ hΦ_deriv hne
  have hmem_src : p₀∈e.source:=hΦ_at.mem_toOpenPartialHomeomorph_source hΦ_deriv hne
  have hmem_tgt : (0,x₀,(0 : IUnit →ᵇ E))∈e.target:=by
    rw [← hΦp₀]
    exact hΦ_at.image_mem_toOpenPartialHomeomorph_target hΦ_deriv hne
  let V : Set (ℝ × E × (IUnit →ᵇ E)):=e.source ∩ {p | IsUnit (fderiv ℝ Φ p)}
  have hV_open : IsOpen V :=
    e.open_source.inter (Units.isOpen.preimage (hΦ_smooth.continuous_fderiv hne))
  have hp₀_V : p₀∈V:=by
    refine ⟨hmem_src,?_⟩
    show IsUnit (fderiv ℝ Φ p₀)
    rw [hΦ_deriv.fderiv]
    exact ⟨⟨(L : (ℝ × E × (IUnit →ᵇ E)) →L[ℝ] (ℝ × E × (IUnit →ᵇ E))),
      (L.symm : (ℝ × E × (IUnit →ᵇ E)) →L[ℝ] (ℝ × E × (IUnit →ᵇ E))),
      by apply ContinuousLinearMap.ext;intro q;simp,
      by apply ContinuousLinearMap.ext;intro q;simp⟩,rfl⟩
  let U : Set (ℝ × E × (IUnit →ᵇ E)):=e.target ∩ e.symm ⁻¹' V
  have hU_open : IsOpen U :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
  have hmem_U : (0,x₀,(0 : IUnit →ᵇ E))∈U:=by
    refine ⟨hmem_tgt,?_⟩
    show e.symm (0,x₀,0)∈V
    have hli : e.symm (0,x₀,0)=p₀:=by
      rw [← hΦp₀]
      have:=e.left_inv hmem_src
      rwa [ContDiffAt.toOpenPartialHomeomorph_coe] at this
    rw [hli]
    exact hp₀_V
  have he_symm_smooth : ∀ q∈U,ContDiffAt ℝ ∞ e.symm q:=by
    intro q hq
    let p:=e.symm q
    have hpV : p∈V:=hq.2
    obtain ⟨u,hu⟩:=hpV.2
    let Lp : (ℝ × E × (IUnit →ᵇ E)) ≃L[ℝ] (ℝ × E × (IUnit →ᵇ E)) :=
      ContinuousLinearEquiv.ofUnit u
    have hLp : HasFDerivAt Φ
        (Lp : (ℝ × E × (IUnit →ᵇ E)) →L[ℝ] (ℝ × E × (IUnit →ᵇ E))) p:=by
      have h1 : HasFDerivAt Φ (fderiv ℝ Φ p) p:=(hΦ_smooth.differentiable hne p).hasFDerivAt
      have h2 : (Lp : (ℝ × E × (IUnit →ᵇ E)) →L[ℝ] (ℝ × E × (IUnit →ᵇ E)))=fderiv ℝ Φ p:=by
        rw [← hu];apply ContinuousLinearMap.ext;intro x;rfl
      rwa [h2]
    have hΦp_cd : ContDiffAt ℝ ∞ Φ p:=hΦ_smooth.contDiffAt
    let ep:=hΦp_cd.toOpenPartialHomeomorph Φ hLp hne
    have hΦp_eq : Φ p=q:=by
      have:=e.right_inv hq.1
      rwa [ContDiffAt.toOpenPartialHomeomorph_coe] at this
    have hep_smooth : ContDiffAt ℝ ∞ ep.symm q:=by
      rw [← hΦp_eq]
      exact hΦp_cd.to_localInverse hLp hne
    refine hep_smooth.congr_of_eventuallyEq ?_
    have hsrc : p∈ep.source:=hΦp_cd.mem_toOpenPartialHomeomorph_source hLp hne
    have hnhds_p : ep.source∈nhds p:=ep.open_source.mem_nhds hsrc
    have hcont_q : ContinuousAt e.symm q :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hq.1)
    have hnhds_q : e.target ∩ e.symm ⁻¹' ep.source∈nhds q :=
      Filter.inter_mem (e.open_target.mem_nhds hq.1) (hcont_q.preimage_mem_nhds hnhds_p)
    filter_upwards [hnhds_q] with q' hq'
    have hΦ_eq : Φ (e.symm q')=q':=by
      have:=e.right_inv hq'.1
      rwa [ContDiffAt.toOpenPartialHomeomorph_coe] at this
    have hli:=ep.left_inv hq'.2
    rw [ContDiffAt.toOpenPartialHomeomorph_coe,hΦ_eq] at hli
    exact hli.symm
  rw [Metric.isOpen_iff] at hU_open
  obtain ⟨ρ,hρpos,hρ⟩:=hU_open _ hmem_U
  have hδ'pos : 0 < ρ / 2:=half_pos hρpos
  have hrpos : 0 < ρ / 2:=half_pos hρpos
  have hbox_sub : ∀ ε∈Ioo (-(ρ / 2)) (ρ / 2),∀ x∈Metric.ball x₀ (ρ / 2),
      (ε,x,(0 : IUnit →ᵇ E))∈U:=by
    intro ε hε x hx
    apply hρ
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨?_,?_⟩
    · rw [Real.dist_eq,sub_zero,abs_lt]
      exact ⟨by linarith [hε.1],by linarith [hε.2]⟩
    · rw [Prod.dist_eq,max_lt_iff]
      refine ⟨lt_trans hx (by linarith),?_⟩
      simpa using hρpos
  let G : ℝ → E → (IUnit →ᵇ E):=fun ε x=>(e.symm (ε,x,0)).2.2
  have hG_eq : ∀ ε∈Ioo (-(ρ / 2)) (ρ / 2),∀ x∈Metric.ball x₀ (ρ / 2),
      ∀ s : IUnit,G ε x s=x+ε•∫ u in (0 : ℝ)..(s : ℝ),f (G ε x (clampI u)):=by
    intro ε hε x hx s
    have hmem : (ε,x,(0 : IUnit →ᵇ E))∈e.target:=(hbox_sub ε hε x hx).1
    have hri : Φ (e.symm (ε,x,0))=(ε,x,0):=by
      have:=e.right_inv hmem
      rwa [ContDiffAt.toOpenPartialHomeomorph_coe] at this
    have h1 : (e.symm (ε,x,0)).1=ε:=congrArg Prod.fst hri
    have h2 : (e.symm (ε,x,0)).2.1=x:=congrArg (fun p=>p.2.1) hri
    have h3 : (Φ (e.symm (ε,x,0))).2.2=0:=congrArg (fun p=>p.2.2) hri
    simp only [Φ,h1,h2] at h3
    have h3s:=congrArg (fun γ : IUnit →ᵇ E=>γ s) h3
    simp only [BoundedContinuousFunction.coe_sub,BoundedContinuousFunction.coe_smul,
      BoundedContinuousFunction.coe_zero,Pi.sub_apply,Pi.zero_apply,
      constCurve_apply,intOp_apply,compMap_apply] at h3s
    exact eq_of_sub_eq_zero (by simpa [G,sub_sub] using h3s)
  have hδpos : 0 < ρ / 4:=by linarith
  let φ : ℝ → E → E:=fun t x=>evalOne (G t x)
  refine ⟨ρ / 4,ρ / 2,hδpos,hrpos,φ,?_,?_,?_⟩
  · intro p hp
    have hp' : (p.1,p.2,(0 : IUnit →ᵇ E))∈U :=
      hbox_sub p.1 ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩ p.2 hp.2
    have he_cd : ContDiffAt ℝ ∞ e.symm (p.1,p.2,0):=he_symm_smooth _ hp'
    have hmap : ContDiffAt ℝ ∞ (fun q : ℝ × E=>(q.1,q.2,(0 : IUnit →ᵇ E))) p :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
    have hG_cd : ContDiffAt ℝ ∞ (fun q : ℝ × E=>G q.1 q.2) p :=
      (contDiffAt_snd.comp _ contDiffAt_snd).comp p (he_cd.comp p hmap)
    exact ((evalOne (E:=E)).contDiff.contDiffAt.comp p hG_cd).contDiffWithinAt
  · intro x hx
    have h:=hG_eq 0 ⟨by linarith,hδ'pos⟩ x hx ⟨1,by norm_num⟩
    simpa [φ] using h
  · intro x hx t ht
    have hδ_mem : ρ / 4∈Ioo (-(ρ / 2)) (ρ / 2):=⟨by linarith,by linarith⟩
    let α : ℝ → E:=fun s=>G (ρ / 4) x (clampI (s / (ρ / 4)))
    have hα_int : ∀ s∈Ioo (-(ρ / 4)) (ρ / 4),
        α s=x+∫ v in (0 : ℝ)..s,f (α v):=by
      intro s hs
      have hsI : s / (ρ / 4)∈IUnit:=by
        constructor<;>[rw [le_div_iff₀ hδpos];rw [div_le_iff₀ hδpos]]<;>linarith [hs.1,hs.2]
      have hG:=hG_eq (ρ / 4) hδ_mem x hx ⟨s / (ρ / 4),hsI⟩
      have hchg : (ρ / 4)•∫ u in (0 : ℝ)..(s / (ρ / 4)),f (G (ρ / 4) x (clampI u)) =
          ∫ v in (0 : ℝ)..s,f (G (ρ / 4) x (clampI (v / (ρ / 4)))):=by
        have hcomp:=intervalIntegral.integral_comp_div
          (f:=fun u=>f (G (ρ / 4) x (clampI u))) (a:=(0 : ℝ)) (b:=s) (c:=ρ / 4)
          (ne_of_gt hδpos)
        simpa [zero_div] using hcomp.symm
      simpa [α,clampI_eq_mk hsI,hchg] using hG
    have hα_deriv : ∀ s∈Ioo (-(ρ / 4)) (ρ / 4),HasDerivAt α (f (α s)) s:=by
      intro s hs
      have hcont : Continuous (fun v=>f (α v)) :=
        hf.continuous.comp ((G (ρ / 4) x).continuous.comp
          (continuous_clampI.comp (continuous_id.div_const (ρ / 4))))
      have hFTC : HasDerivAt (fun w=>x+∫ v in (0 : ℝ)..w,f (α v)) (f (α s)) s:=by
        simpa using (intervalIntegral.integral_hasDerivAt_right
          (hcont.intervalIntegrable 0 s)
          (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add x
      refine hFTC.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hs] with w hw
      exact hα_int w hw
    have hφ_eq_α : ∀ s∈Ioo (-(ρ / 4)) (ρ / 4),φ s x=α s:=by
      intro s hs
      have hs_mem : s∈Ioo (-(ρ / 2)) (ρ / 2):=⟨by linarith [hs.1],by linarith [hs.2]⟩
      let β₁ : ℝ → E:=fun u=>G s x (clampI u)
      let β₂ : ℝ → E:=fun u=>α (s * u)
      have hβ₁_int : ∀ u∈IUnit,β₁ u=x+s•∫ v in (0 : ℝ)..u,f (β₁ v):=by
        intro u hu
        have h:=hG_eq s hs_mem x hx ⟨u,hu⟩
        simpa [β₁,clampI_eq_mk hu] using h
      have hβ₁_cont : ContinuousOn β₁ (Icc (-1) 1) :=
        ((G s x).continuous.comp continuous_clampI).continuousOn
      have hβ₁_deriv : ∀ u∈Ioo (-1 : ℝ) 1,HasDerivAt β₁ (s•f (β₁ u)) u:=by
        intro u hu
        have hcont : Continuous (fun v=>f (β₁ v)) :=
          hf.continuous.comp ((G s x).continuous.comp continuous_clampI)
        have hFTC : HasDerivAt (fun w=>x+s•∫ v in (0 : ℝ)..w,f (β₁ v))
            (s•f (β₁ u)) u:=by
          have h0:=intervalIntegral.integral_hasDerivAt_right
            (hcont.intervalIntegrable 0 u)
            (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
          simpa using (h0.const_smul s).const_add x
        refine hFTC.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
        exact hβ₁_int w (Ioo_subset_Icc_self hw)
      have hβ₂_cont : ContinuousOn β₂ (Icc (-1) 1):=by
        have hsub : Continuous (fun u : ℝ=>G (ρ / 4) x (clampI (s * u / (ρ / 4)))) :=
          (G (ρ / 4) x).continuous.comp (continuous_clampI.comp
            ((continuous_const.mul continuous_id).div_const (ρ / 4)))
        exact hsub.continuousOn
      have hβ₂_deriv : ∀ u∈Ioo (-1 : ℝ) 1,HasDerivAt β₂ (s•f (β₂ u)) u:=by
        intro u hu
        have hsu : s * u∈Ioo (-(ρ / 4)) (ρ / 4):=by
          have habs : |s| < ρ / 4:=abs_lt.mpr hs
          have hub : |u| < 1:=abs_lt.mpr hu
          have hmul : |s * u| < ρ / 4:=by
            rw [abs_mul]
            calc |s| * |u| ≤ |s| * 1:=mul_le_mul_of_nonneg_left (le_of_lt hub) (abs_nonneg s)
              _=|s|:=mul_one _
              _ < ρ / 4:=habs
          exact abs_lt.mp hmul
        have h1 : HasDerivAt (fun w : ℝ=>s * w) s u:=by
          simpa using (hasDerivAt_id u).const_mul s
        exact (hα_deriv (s * u) hsu).scomp u h1
      let R:=max ‖G s x‖ ‖G (ρ / 4) x‖+1
      have hK : IsCompact (Metric.closedBall (0 : E) R):=isCompact_closedBall 0 R
      have hlip_f : ∃ Kf : NNReal,LipschitzOnWith Kf f (Metric.closedBall 0 R):=by
        obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn
          (hf.continuous_fderiv hne).continuousOn
        refine ⟨⟨max C 0,le_max_right _ _⟩,?_⟩
        exact Convex.lipschitzOnWith_of_nnnorm_fderiv_le
          (fun y _=>hf.differentiable hne y)
          (fun y hy=>by
            show (‖fderiv ℝ f y‖₊ : ℝ) ≤ max C 0
            exact le_trans (hC y hy) (le_max_left _ _))
          (convex_closedBall 0 R)
      obtain ⟨Kf,hKf⟩:=hlip_f
      let K : NNReal:=‖s‖₊ * Kf
      have hlip : ∀ u∈Ioo (-1 : ℝ) 1,
          LipschitzOnWith K (fun y=>s•f y) (Metric.closedBall 0 R):=by
        intro u _ y₁ hy₁ y₂ hy₂
        have h1:=hKf hy₁ hy₂
        simp only [edist_dist,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,K]
        rw [ENNReal.ofReal_mul (abs_nonneg s)]
        have h2 : ENNReal.ofReal ‖f y₁ - f y₂‖ ≤ (Kf : ENNReal) * ENNReal.ofReal ‖y₁ - y₂‖:=by
          simpa [edist_dist,dist_eq_norm] using h1
        have hs_eq : ENNReal.ofReal |s|=(‖s‖₊ : ENNReal):=by
          rw [← Real.norm_eq_abs,ofReal_norm]
          rfl
        calc ENNReal.ofReal |s| * ENNReal.ofReal ‖f y₁ - f y₂‖
            ≤ ENNReal.ofReal |s| * ((Kf : ENNReal) * ENNReal.ofReal ‖y₁ - y₂‖):=by gcongr
          _=(ENNReal.ofReal |s| * (Kf : ENNReal)) * ENNReal.ofReal ‖y₁ - y₂‖:=by ring
          _=((‖s‖₊ * Kf : NNReal) : ENNReal) * ENNReal.ofReal ‖y₁ - y₂‖:=by
              rw [hs_eq,ENNReal.coe_mul]
      have hβ₁_mem : ∀ u∈Ioo (-1 : ℝ) 1,β₁ u∈Metric.closedBall 0 R:=by
        intro u _
        simp only [Metric.mem_closedBall,dist_zero_right,R]
        show ‖G s x (clampI u)‖ ≤ max ‖G s x‖ ‖G (ρ / 4) x‖+1
        have:=BoundedContinuousFunction.norm_coe_le_norm (G s x) (clampI u)
        linarith [le_max_left ‖G s x‖ ‖G (ρ / 4) x‖]
      have hβ₂_mem : ∀ u∈Ioo (-1 : ℝ) 1,β₂ u∈Metric.closedBall 0 R:=by
        intro u _
        simp only [Metric.mem_closedBall,dist_zero_right,R]
        show ‖G (ρ / 4) x (clampI (s * u / (ρ / 4)))‖ ≤ max ‖G s x‖ ‖G (ρ / 4) x‖+1
        have:=BoundedContinuousFunction.norm_coe_le_norm (G (ρ / 4) x) (clampI (s * u / (ρ / 4)))
        linarith [le_max_right ‖G s x‖ ‖G (ρ / 4) x‖]
      have h0 : β₁ 0=β₂ 0:=by
        have h1:=hβ₁_int 0 ⟨by norm_num,by norm_num⟩
        have h2:=hα_int 0 ⟨neg_lt_zero.mpr hδpos,hδpos⟩
        simp only [intervalIntegral.integral_same,smul_zero,add_zero] at h1 h2
        simp [β₂,mul_zero,h1,h2]
      have heq:=ODE_solution_unique_of_mem_Icc
        (v:=fun _ y=>s•f y) (s:=fun _=>Metric.closedBall 0 R)
        (a:=-1) (b:=1) (t₀:=0)
        hlip ⟨by norm_num,by norm_num⟩
        hβ₁_cont hβ₁_deriv hβ₁_mem
        hβ₂_cont hβ₂_deriv hβ₂_mem h0
      have h1:=heq (right_mem_Icc.mpr (by norm_num))
      have hc1 : clampI (1 : ℝ)=⟨1,by norm_num⟩:=clampI_eq_mk (right_mem_Icc.mpr (by norm_num))
      simpa [φ,β₁,β₂,hc1,mul_one] using h1
    rw [hφ_eq_α t ht]
    refine (hα_deriv t ht).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hφ_eq_α s hs
local instance (M : OMA.S_mo_20971.ClosedManifold) : IsManifold (𝓡 M.dim) ∞ M.space:=M.smooth
local instance (M : OMA.S_mo_20971.ClosedManifold) : T2Space M.space:=M.hausdorff
local instance (M : OMA.S_mo_20971.ClosedManifold) : CompactSpace M.space:=M.compact
local instance (M : OMA.S_mo_20971.ClosedManifold) : SecondCountableTopology M.space :=
  M.countableBase
private lemma iterate_comp_of_commute {α : Type*} {f g : α → α} (h : Function.Commute f g) :
    ∀ (n : ℕ) (x : α),(f∘g)^[n] x=f^[n] (g^[n] x)
  | 0,_=>rfl
  | n+1,x=>by
      rw [Function.iterate_succ_apply,Function.comp_apply,iterate_comp_of_commute h n (f (g x))]
      have h1 : g^[n] (f (g x))=f (g^[n] (g x)):=(h.symm.iterate_left n (g x))
      rw [h1,← Function.iterate_succ_apply f n,← Function.iterate_succ_apply g n]
private lemma exists_ball_mapsTo_of_continuousAt {E : Type} [MetricSpace E]
    {y₀ : E} {R : ℝ} (hR : 0 < R) {φ : ℝ → E → E}
    (hcont : ContinuousAt (fun p : ℝ × E=>φ p.1 p.2) (0,y₀)) (h0 : φ 0 y₀=y₀) :
    ∃ δ > 0,∃ r > 0,∀ t∈Ioo (-δ) δ,∀ y∈Metric.ball y₀ r,φ t y∈Metric.ball y₀ R:=by
  have hpre : (fun p : ℝ × E=>φ p.1 p.2) ⁻¹' Metric.ball y₀ R∈nhds ((0 : ℝ),y₀) :=
    hcont.preimage_mem_nhds (by rw [h0];exact Metric.ball_mem_nhds y₀ hR)
  rw [nhds_prod_eq,Filter.mem_prod_iff] at hpre
  obtain ⟨s₁,hs₁,s₂,hs₂,hs_sub⟩:=hpre
  obtain ⟨δ,hδ,hδs⟩:=Metric.mem_nhds_iff.mp hs₁
  obtain ⟨r,hr,hrs⟩:=Metric.mem_nhds_iff.mp hs₂
  refine ⟨δ,hδ,r,hr,fun t ht y hy=>?_⟩
  have ht' : t∈s₁:=hδs (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt];exact ht)
  exact hs_sub (Set.mk_mem_prod ht' (hrs hy))
private lemma local_manifold_flow (M : OMA.S_mo_20971.ClosedManifold)
    (V : (x : M.space) → TangentSpace (𝓡 M.dim) x)
    (hV : ContMDiff (𝓡 M.dim) (𝓡 M.dim).tangent ∞
      (fun x=>(⟨x,V x⟩ : TangentBundle (𝓡 M.dim) M.space)))
    (x₀ : M.space) :
    ∃ (δ : ℝ) (U : Set M.space) (ψ : ℝ → M.space → M.space),
      0 < δ∧IsOpen U∧x₀∈U ∧
      ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) (𝓡 M.dim) ∞
        (fun p : ℝ × M.space=>ψ p.1 p.2) (Ioo (-δ) δ ×ˢ U) ∧
      (∀ x∈U,ψ 0 x=x) ∧
      (∀ x∈U,IsMIntegralCurveOn (fun t=>ψ t x) V (Ioo (-δ) δ)):=by
  classical
  let c:=chartAt (EuclideanSpace ℝ (Fin M.dim)) x₀
  let y₀ : EuclideanSpace ℝ (Fin M.dim):=c x₀
  have hy₀ : y₀∈c.target:=c.map_source (mem_chart_source (EuclideanSpace ℝ (Fin M.dim)) x₀)
  obtain ⟨R₀,hR₀pos,hR₀sub⟩:=Metric.isOpen_iff.mp c.open_target y₀ hy₀
  set R:=R₀ / 3 with hR_def
  have hRpos : 0 < R:=by linarith
  let b : ContDiffBump y₀:=⟨R,2 * R,hRpos,by linarith⟩
  have hball_sub : Metric.closedBall y₀ (2 * R)⊆c.target:=by
    intro y hy
    apply hR₀sub
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hy
    linarith
  let triv:=trivializationAt (EuclideanSpace ℝ (Fin M.dim)) (TangentSpace (𝓡 M.dim)) x₀
  let vChart : EuclideanSpace ℝ (Fin M.dim) → EuclideanSpace ℝ (Fin M.dim) :=
    fun y=>(triv ⟨c.symm y,V (c.symm y)⟩).2
  let f : EuclideanSpace ℝ (Fin M.dim) → EuclideanSpace ℝ (Fin M.dim) :=
    fun y=>if y∈c.target then b y•vChart y else 0
  have hvChart_smooth : ContDiffOn ℝ ∞ vChart c.target:=by
    have hc_symm : ContMDiffOn (𝓡 M.dim) (𝓡 M.dim) ∞ c.symm c.target :=
      contMDiffOn_chart_symm
    have hV_comp : ContMDiffOn (𝓡 M.dim) (𝓡 M.dim).tangent ∞
        (fun y=>(⟨c.symm y,V (c.symm y)⟩ : TangentBundle (𝓡 M.dim) M.space)) c.target :=
      hV.comp_contMDiffOn hc_symm
    have htriv_smooth : ContMDiffOn (𝓡 M.dim).tangent ((𝓡 M.dim).prod (𝓡 M.dim)) ∞
        triv triv.source:=triv.contMDiffOn
    have hmaps : MapsTo (fun y=>(⟨c.symm y,V (c.symm y)⟩ : TangentBundle (𝓡 M.dim) M.space))
        c.target triv.source:=by
      intro y hy
      rw [TangentBundle.trivializationAt_source]
      exact c.map_target hy
    have hcomp:=htriv_smooth.comp hV_comp hmaps
    have hsnd : ContMDiffOn (𝓡 M.dim) (𝓡 M.dim) ∞ vChart c.target :=
      contMDiff_snd.comp_contMDiffOn hcomp
    rwa [contMDiffOn_iff_contDiffOn] at hsnd
  have hf_smooth : ContDiff ℝ ∞ f:=by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy' : y∈Metric.closedBall y₀ (2 * R)
    · have hy_tgt : y∈c.target:=hball_sub hy'
      have hcd : ContDiffAt ℝ ∞ (fun z=>b z•vChart z) y :=
        (b.contDiff.contDiffAt).smul (hvChart_smooth.contDiffAt (c.open_target.mem_nhds hy_tgt))
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [c.open_target.mem_nhds hy_tgt] with z hz
      simp [f,hz]
    · have hopen_compl : IsOpen (Metric.closedBall y₀ (2 * R))ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      refine contDiffAt_const (c:=(0 : EuclideanSpace ℝ (Fin M.dim))).congr_of_eventuallyEq ?_
      filter_upwards [hopen_compl.mem_nhds hy'] with z hz
      have hbz : b z=0:=by
        apply b.zero_of_le_dist
        simp only [Set.mem_compl_iff,Metric.mem_closedBall,not_le] at hz
        exact le_of_lt hz
      simp [f,hbz]
  obtain ⟨δ₁,r₁,hδ₁pos,hr₁pos,φ,hφ_smooth,hφ0,hφ_deriv⟩ :=
    local_ode_flow_contDiff f hf_smooth y₀
  have hφ_cont0 : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin M.dim)=>φ p.1 p.2) (0,y₀):=by
    have hmem : (0,y₀)∈Ioo (-δ₁) δ₁ ×ˢ Metric.ball y₀ r₁ :=
      ⟨⟨neg_lt_zero.mpr hδ₁pos,hδ₁pos⟩,Metric.mem_ball_self hr₁pos⟩
    exact hφ_smooth.continuousOn.continuousAt
      ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hmem)
  have hφ00 : φ 0 y₀=y₀:=hφ0 y₀ (Metric.mem_ball_self hr₁pos)
  obtain ⟨δ₂,hδ₂pos,r₂,hr₂pos,hφ_sub⟩ :=
    exists_ball_mapsTo_of_continuousAt hRpos hφ_cont0 hφ00
  set δ:=min δ₁ δ₂
  set r:=min r₁ (min r₂ R)
  have hδpos : 0 < δ:=lt_min hδ₁pos hδ₂pos
  have hrpos : 0 < r:=lt_min hr₁pos (lt_min hr₂pos hRpos)
  have hφ_in_ball : ∀ t∈Ioo (-δ) δ,∀ y∈Metric.ball y₀ r,φ t y∈Metric.ball y₀ R:=by
    intro t ht y hy
    exact hφ_sub t (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) ht) y
      (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hy)
  let U : Set M.space:=c.source ∩ c ⁻¹' Metric.ball y₀ r
  have hU_open : IsOpen U :=
    c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hx₀_U : x₀∈U:=⟨mem_chart_source (EuclideanSpace ℝ (Fin M.dim)) x₀,
    Metric.mem_ball_self hrpos⟩
  let ψ : ℝ → M.space → M.space:=fun t x=>c.symm (φ t (c x))
  refine ⟨δ,U,ψ,hδpos,hU_open,hx₀_U,?_,?_,?_⟩
  · have hstep1 : ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) ∞
        (fun p : ℝ × M.space=>(p.1,c p.2)) (Ioo (-δ) δ ×ˢ U):=by
      refine contMDiffOn_fst.prodMk ?_
      have hc_on : ContMDiffOn (𝓡 M.dim) (𝓡 M.dim) ∞ c U :=
        (contMDiffOn_chart (I:=𝓡 M.dim) (x:=x₀)).mono inter_subset_left
      exact hc_on.comp contMDiffOn_snd (fun p hp=>hp.2)
    have hstep2 : ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) (𝓡 M.dim) ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin M.dim)=>φ p.1 p.2) (Ioo (-δ) δ ×ˢ Metric.ball y₀ r):=by
      have hcd : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin M.dim)=>φ p.1 p.2)
          (Ioo (-δ) δ ×ˢ Metric.ball y₀ r) :=
        hφ_smooth.mono (prod_mono
          (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
          (Metric.ball_subset_ball (min_le_left _ _)))
      rw [contMDiffOn_iff]
      refine ⟨hcd.continuousOn,fun p q=>?_⟩
      simpa [extChartAt,chartAt_self_eq] using hcd
    have hstep12 : ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) (𝓡 M.dim) ∞
        (fun p : ℝ × M.space=>φ p.1 (c p.2)) (Ioo (-δ) δ ×ˢ U) :=
      hstep2.comp hstep1 (fun p hp=>⟨hp.1,hp.2.2⟩)
    have hc_symm : ContMDiffOn (𝓡 M.dim) (𝓡 M.dim) ∞ c.symm c.target :=
      contMDiffOn_chart_symm
    exact hc_symm.comp hstep12 (fun p hp=>hball_sub (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) (hφ_in_ball p.1 hp.1 (c p.2) hp.2.2))))
  · intro x hx
    have h1 : φ 0 (c x)=c x:=hφ0 (c x) (Metric.ball_subset_ball (min_le_left _ _) hx.2)
    simp only [ψ,h1]
    exact c.left_inv hx.1
  · intro x hx t ht
    have hcx : c x∈Metric.ball y₀ r:=hx.2
    have hcx1 : c x∈Metric.ball y₀ r₁:=Metric.ball_subset_ball (min_le_left _ _) hcx
    have ht1 : t∈Ioo (-δ₁) δ₁ :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) ht
    have hyt : φ t (c x)∈Metric.ball y₀ R:=hφ_in_ball t ht (c x) hcx
    have hyt_tgt : φ t (c x)∈c.target :=
      hball_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hyt))
    have hbt : b (φ t (c x))=1:=b.one_of_mem_closedBall (Metric.ball_subset_closedBall hyt)
    have hft : f (φ t (c x))=vChart (φ t (c x)):=by
      simp [f,hyt_tgt,hbt]
    have hderiv_φ : HasDerivAt (fun s=>φ s (c x)) (vChart (φ t (c x))) t:=by
      rw [← hft]
      exact hφ_deriv (c x) hcx1 t ht1
    have hmf_φ : HasMFDerivAt 𝓘(ℝ,ℝ) (𝓡 M.dim) (fun s=>φ s (c x)) t
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (vChart (φ t (c x)))):=by
      rw [hasMFDerivAt_iff_hasFDerivAt]
      exact hderiv_φ.hasFDerivAt
    have hmd_symm : MDifferentiableAt (𝓡 M.dim) (𝓡 M.dim) c.symm (φ t (c x)) :=
      (contMDiffOn_chart_symm (I:=𝓡 M.dim) (x:=x₀) (n:=∞)).mdifferentiableOn (by simp)
        |>.mdifferentiableAt (c.open_target.mem_nhds hyt_tgt)
    have hmf_comp:=(hmd_symm.hasMFDerivAt).comp t hmf_φ
    have hval : mfderiv (𝓡 M.dim) (𝓡 M.dim) c.symm (φ t (c x)) (vChart (φ t (c x))) =
        V (ψ t x):=by
      let z:=ψ t x
      have hz_src : z∈c.source:=c.map_target hyt_tgt
      have hcz : c z=φ t (c x):=c.right_inv hyt_tgt
      have hv_eq : vChart (φ t (c x)) =
          mfderiv (𝓡 M.dim) (𝓡 M.dim) (extChartAt (𝓡 M.dim) x₀) z (V z):=by
        show (triv ⟨z,V z⟩).2=_
        have hclm:=TangentBundle.continuousLinearMapAt_trivializationAt (I:=𝓡 M.dim)
          (x₀:=x₀) (x:=z) hz_src
        have h1 : (triv ⟨z,V z⟩).2=triv.continuousLinearMapAt ℝ z (V z):=by
          rw [Bundle.Trivialization.continuousLinearMapAt_apply,
            Bundle.Trivialization.linearMapAt_def_of_mem _
              (by simpa [triv,TangentBundle.trivializationAt_baseSet] using hz_src)]
          rfl
        rw [h1,hclm]
        rfl
      have hsymm_eq : mfderiv (𝓡 M.dim) (𝓡 M.dim) c.symm (φ t (c x)) =
          mfderivWithin (𝓡 M.dim) (𝓡 M.dim) (extChartAt (𝓡 M.dim) x₀).symm
            (range (𝓡 M.dim)) (extChartAt (𝓡 M.dim) x₀ z):=by
        have hr : range (𝓡 M.dim)=Set.univ:=by simp
        rw [hr,mfderivWithin_univ]
        show mfderiv (𝓡 M.dim) (𝓡 M.dim) c.symm (φ t (c x)) =
          mfderiv (𝓡 M.dim) (𝓡 M.dim) c.symm (c z)
        rw [hcz]
      rw [hv_eq,hsymm_eq]
      have hz_tgt : extChartAt (𝓡 M.dim) x₀ z∈(extChartAt (𝓡 M.dim) x₀).target:=by
        rw [extChartAt_target,extChartAt_coe]
        exact ⟨by simpa [c,hcz] using hyt_tgt,Set.mem_range_self _⟩
      have hinv:=mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I:=𝓡 M.dim) hz_tgt
      have hz_src' : z∈(extChartAt (𝓡 M.dim) x₀).source:=by
        simpa [extChartAt_source] using hz_src
      have hli : (extChartAt (𝓡 M.dim) x₀).symm (extChartAt (𝓡 M.dim) x₀ z)=z :=
        (extChartAt (𝓡 M.dim) x₀).left_inv hz_src'
      rw [hli] at hinv
      exact congrArg (fun L=>L (V z)) hinv
    refine Eq.mp ?_ (hmf_comp.hasMFDerivWithinAt (s:=Ioo (-δ) δ))
    congr 1
    apply ContinuousLinearMap.ext
    intro s
    let sr : ℝ:=s
    have hs:=map_smul (mfderiv (𝓡 M.dim) (𝓡 M.dim) c.symm (φ t (c x))) sr
      (vChart (φ t (c x)))
    exact hs.trans (congrArg (sr•·) hval)
theorem compact_manifold_global_flow (M : OMA.S_mo_20971.ClosedManifold)
    (V : (x : M.space) → TangentSpace (𝓡 M.dim) x)
    (hV : ContMDiff (𝓡 M.dim) (𝓡 M.dim).tangent ∞
      (fun x=>(⟨x,V x⟩ : TangentBundle (𝓡 M.dim) M.space))) :
    ∃ Φ : ℝ → M.space → M.space,
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) (𝓡 M.dim) ∞ (fun p : ℝ × M.space=>Φ p.1 p.2) ∧
      (∀ x,Φ 0 x=x) ∧
      (∀ s t x,Φ (s+t) x=Φ s (Φ t x)) ∧
      (∀ x,IsMIntegralCurve (fun t=>Φ t x) V):=by
  by_cases hemp : IsEmpty M.space
  · refine ⟨fun _ x=>x,?_,fun x=>rfl,fun _ _ x=>rfl,fun x=>isEmptyElim x⟩
    intro p;exact isEmptyElim p.2
  rw [not_isEmpty_iff] at hemp
  choose δloc Uloc ψloc hδloc hUloc hxUloc hψsmooth hψ0 hψic using
    fun x=>local_manifold_flow M V hV x
  have hcover : (Set.univ : Set M.space)⊆⋃ x,Uloc x :=
    fun x _=>Set.mem_iUnion.mpr ⟨x,hxUloc x⟩
  obtain ⟨S,hScover⟩:=isCompact_univ.elim_finite_subcover Uloc hUloc hcover
  have hS_ne : S.Nonempty:=by
    obtain ⟨x₀⟩:=hemp
    obtain ⟨x,hxS,_⟩:=Set.mem_iUnion₂.mp (hScover (Set.mem_univ x₀))
    exact ⟨x,hxS⟩
  let ε : ℝ:=S.inf' hS_ne δloc
  have hεpos : 0 < ε:=(Finset.lt_inf'_iff hS_ne).mpr fun x _=>hδloc x
  have hεle : ∀ x∈S,ε ≤ δloc x:=fun x hx=>Finset.inf'_le δloc hx
  have hex_in_S : ∀ x : M.space,∃ a∈S,x∈Uloc a:=by
    intro x
    obtain ⟨a,ha,hxa⟩:=Set.mem_iUnion₂.mp (hScover (Set.mem_univ x))
    exact ⟨a,ha,hxa⟩
  let pick (x : M.space) : M.space:=Classical.choose (hex_in_S x)
  have hpick_mem (x : M.space) : pick x∈S:=(Classical.choose_spec (hex_in_S x)).1
  have hpick_U (x : M.space) : x∈Uloc (pick x):=(Classical.choose_spec (hex_in_S x)).2
  let Φs : ℝ → M.space → M.space:=fun t x=>ψloc (pick x) t x
  have hV1 : ContMDiff (𝓡 M.dim) (𝓡 M.dim).tangent 1
      (fun x=>(⟨x,V x⟩ : TangentBundle (𝓡 M.dim) M.space)) :=
    hV.of_le (WithTop.coe_le_coe.mpr le_top)
  have hΦs_eq : ∀ a∈S,∀ x∈Uloc a,∀ t∈Ioo (-ε) ε,Φs t x=ψloc a t x:=by
    intro a ha x hx t ht
    have hεa : Ioo (-ε) ε⊆Ioo (-(δloc a)) (δloc a) :=
      Ioo_subset_Ioo (neg_le_neg (hεle a ha)) (hεle a ha)
    have hεp : Ioo (-ε) ε⊆Ioo (-(δloc (pick x))) (δloc (pick x)) :=
      Ioo_subset_Ioo (neg_le_neg (hεle (pick x) (hpick_mem x))) (hεle (pick x) (hpick_mem x))
    have hic1 : IsMIntegralCurveOn (fun s=>Φs s x) V (Ioo (-ε) ε) :=
      (hψic (pick x) x (hpick_U x)).mono hεp
    have hic2 : IsMIntegralCurveOn (fun s=>ψloc a s x) V (Ioo (-ε) ε) :=
      (hψic a x hx).mono hεa
    have h0 : Φs 0 x=ψloc a 0 x:=by
      simp only [Φs,hψ0 (pick x) x (hpick_U x),hψ0 a x hx]
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      ⟨neg_lt_zero.mpr hεpos,hεpos⟩ hV1 hic1 hic2 h0 ht
  have hΦs_0 : ∀ x,Φs 0 x=x:=fun x=>hψ0 (pick x) x (hpick_U x)
  have hΦs_ic : ∀ x,IsMIntegralCurveOn (fun t=>Φs t x) V (Ioo (-ε) ε):=fun x =>
    (hψic (pick x) x (hpick_U x)).mono
      (Ioo_subset_Ioo (neg_le_neg (hεle (pick x) (hpick_mem x))) (hεle (pick x) (hpick_mem x)))
  have hΦs_smooth : ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) (𝓡 M.dim) ∞
      (fun p : ℝ × M.space=>Φs p.1 p.2) (Ioo (-ε) ε ×ˢ Set.univ):=by
    intro p hp
    let a:=pick p.2
    have hopen : IsOpen (Ioo (-ε) ε ×ˢ Uloc a):=isOpen_Ioo.prod (hUloc a)
    have hmem : p∈Ioo (-ε) ε ×ˢ Uloc a:=⟨hp.1,hpick_U p.2⟩
    have hsub : Ioo (-ε) ε ×ˢ Uloc a⊆Ioo (-(δloc a)) (δloc a) ×ˢ Uloc a :=
      prod_mono (Ioo_subset_Ioo (neg_le_neg (hεle a (hpick_mem p.2))) (hεle a (hpick_mem p.2)))
        Subset.rfl
    have hcd : ContMDiffAt (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) (𝓡 M.dim) ∞
        (fun q : ℝ × M.space=>ψloc a q.1 q.2) p :=
      ((hψsmooth a).mono hsub).contMDiffAt (hopen.mem_nhds hmem)
    refine (hcd.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hopen.mem_nhds hmem] with q hq
    exact hΦs_eq a (hpick_mem p.2) q.2 hq.2 q.1 hq.1
  have hΦs_add : ∀ s t : ℝ,∀ x : M.space,
      |s| < ε → |t| < ε → |s+t| < ε → Φs (s+t) x=Φs s (Φs t x):=by
    intro s t x hs ht hst
    set a:=max (-ε) (-ε - t)
    set b:=min ε (ε - t)
    have htl:=(abs_lt.mp ht).1
    have htu:=(abs_lt.mp ht).2
    have hsl:=(abs_lt.mp hs).1
    have hsu:=(abs_lt.mp hs).2
    have hstl:=(abs_lt.mp hst).1
    have hstu:=(abs_lt.mp hst).2
    have ha0 : a < 0:=max_lt (neg_lt_zero.mpr hεpos) (by linarith)
    have hb0 : 0 < b:=lt_min hεpos (by linarith)
    have has : a < s:=max_lt hsl (by linarith)
    have hsb : s < b:=lt_min hsu (by linarith)
    have hic1 : IsMIntegralCurveOn (fun u=>Φs (u+t) x) V (Ioo a b):=by
      have hsub : Ioo a b⊆{u | u+t∈Ioo (-ε) ε}:=by
        intro u hu
        have h1 : -ε - t < u:=lt_of_le_of_lt (le_max_right _ _) hu.1
        have h2 : u < ε - t:=lt_of_lt_of_le hu.2 (min_le_right _ _)
        exact ⟨by linarith,by linarith⟩
      exact ((hΦs_ic x).comp_add t).mono hsub
    have hic2 : IsMIntegralCurveOn (fun u=>Φs u (Φs t x)) V (Ioo a b):=by
      have hsub : Ioo a b⊆Ioo (-ε) ε :=
        Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
      exact (hΦs_ic (Φs t x)).mono hsub
    have h0 : Φs (0+t) x=Φs 0 (Φs t x):=by
      rw [zero_add,hΦs_0]
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      ⟨ha0,hb0⟩ hV1 hic1 hic2 h0 ⟨has,hsb⟩
  have hΦs_iter : ∀ (m : ℕ),0 < m → ∀ (u : ℝ),|u| < ε / 2 →
      ∀ (x : M.space),(Φs (u / (m : ℝ)))^[m] x=Φs u x:=by
    intro m hm u hu x
    have hm_pos : (0 : ℝ) < m:=Nat.cast_pos.mpr hm
    suffices h : ∀ k ≤ m,(Φs (u / (m : ℝ)))^[k] x=Φs ((k : ℝ) * (u / (m : ℝ))) x by
      have h1:=h m le_rfl
      have hmul : (m : ℝ) * (u / (m : ℝ))=u:=mul_div_cancel₀ u (ne_of_gt hm_pos)
      rwa [hmul] at h1
    intro k hk
    induction k with
    | zero=>simp [hΦs_0]
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih (Nat.le_of_succ_le hk)]
      have hstep : |u / (m : ℝ)| < ε:=by
        rw [abs_div,abs_of_pos hm_pos]
        have hm1 : (1 : ℝ) ≤ m:=by exact_mod_cast hm
        calc |u| / m ≤ |u| / 1:=div_le_div_of_nonneg_left (abs_nonneg u) zero_lt_one hm1
          _=|u|:=div_one _
          _ < ε:=by linarith
      have hk_le : (k : ℝ) ≤ m:=by exact_mod_cast (Nat.le_of_succ_le hk)
      have hks : |(k : ℝ) * (u / (m : ℝ))| < ε:=by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k),abs_div,abs_of_pos hm_pos]
        calc (k : ℝ) * (|u| / m)=((k : ℝ) / m) * |u|:=by ring
          _ ≤ 1 * |u|:=mul_le_mul_of_nonneg_right ((div_le_one hm_pos).mpr hk_le) (abs_nonneg u)
          _=|u|:=one_mul _
          _ < ε:=by linarith
      have hks1 : |u / (m : ℝ)+(k : ℝ) * (u / (m : ℝ))| < ε:=by
        have heq : u / (m : ℝ)+(k : ℝ) * (u / (m : ℝ))=((k+1 : ℕ) : ℝ) * (u / (m : ℝ)):=by
          push_cast;ring
        rw [heq,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_div,abs_of_pos hm_pos]
        have hk1_le : ((k+1 : ℕ) : ℝ) ≤ m:=by exact_mod_cast hk
        calc ((k+1 : ℕ) : ℝ) * (|u| / m)=(((k+1 : ℕ) : ℝ) / m) * |u|:=by ring
          _ ≤ 1 * |u|:=mul_le_mul_of_nonneg_right ((div_le_one hm_pos).mpr hk1_le) (abs_nonneg u)
          _=|u|:=one_mul _
          _ < ε:=by linarith
      rw [← hΦs_add (u / (m : ℝ)) ((k : ℝ) * (u / (m : ℝ))) x hstep hks hks1]
      congr 1
      push_cast;ring
  have hΦs_indep : ∀ (N₁ N₂ : ℕ),0 < N₁ → 0 < N₂ → ∀ (t : ℝ),
      |t / (N₁ : ℝ)| < ε / 2 → |t / (N₂ : ℝ)| < ε / 2 →
      ∀ (x : M.space),(Φs (t / (N₁ : ℝ)))^[N₁] x=(Φs (t / (N₂ : ℝ)))^[N₂] x:=by
    intro N₁ N₂ hN₁ hN₂ t ht₁ ht₂ x
    have h1 : ∀ y : M.space,(Φs (t / ((N₁ * N₂ : ℕ) : ℝ)))^[N₂] y=Φs (t / (N₁ : ℝ)) y:=by
      intro y
      have heq : t / ((N₁ * N₂ : ℕ) : ℝ)=(t / (N₁ : ℝ)) / (N₂ : ℝ):=by
        push_cast;rw [div_div]
      rw [heq]
      exact hΦs_iter N₂ hN₂ (t / (N₁ : ℝ)) ht₁ y
    have h2 : ∀ y : M.space,(Φs (t / ((N₁ * N₂ : ℕ) : ℝ)))^[N₁] y=Φs (t / (N₂ : ℝ)) y:=by
      intro y
      have heq : t / ((N₁ * N₂ : ℕ) : ℝ)=(t / (N₂ : ℝ)) / (N₁ : ℝ):=by
        push_cast;rw [div_div,mul_comm]
      rw [heq]
      exact hΦs_iter N₁ hN₁ (t / (N₂ : ℝ)) ht₂ y
    have hfun1 : (Φs (t / (N₁ : ℝ)))=(Φs (t / ((N₁ * N₂ : ℕ) : ℝ)))^[N₂] :=
      funext fun y=>(h1 y).symm
    have hfun2 : (Φs (t / (N₂ : ℝ)))=(Φs (t / ((N₁ * N₂ : ℕ) : ℝ)))^[N₁] :=
      funext fun y=>(h2 y).symm
    rw [hfun1,hfun2,← Function.iterate_mul,← Function.iterate_mul,mul_comm]
  let stepN (t : ℝ) : ℕ:=Nat.floor (|t| / (ε / 2))+1
  have hstepN_pos : ∀ t : ℝ,0 < stepN t:=fun t=>Nat.succ_pos _
  have hstepN_lt : ∀ t : ℝ,|t / (stepN t : ℝ)| < ε / 2:=by
    intro t
    have hNpos : (0 : ℝ) < stepN t:=Nat.cast_pos.mpr (hstepN_pos t)
    rw [abs_div,abs_of_pos hNpos,div_lt_iff₀ hNpos]
    have hfl : |t| / (ε / 2) < (stepN t : ℝ):=by
      simpa [stepN] using Nat.lt_floor_add_one (|t| / (ε / 2))
    have hε2 : 0 < ε / 2:=half_pos hεpos
    calc |t|=(|t| / (ε / 2)) * (ε / 2):=(div_mul_cancel₀ |t| (ne_of_gt hε2)).symm
      _ < (stepN t : ℝ) * (ε / 2):=mul_lt_mul_of_pos_right hfl hε2
      _=ε / 2 * (stepN t : ℝ):=mul_comm _ _
  let Φ : ℝ → M.space → M.space:=fun t x=>(Φs (t / (stepN t : ℝ)))^[stepN t] x
  have hΦ_eq_iter : ∀ (N : ℕ),0 < N → ∀ (t : ℝ),|t / (N : ℝ)| < ε / 2 →
      ∀ (x : M.space),Φ t x=(Φs (t / (N : ℝ)))^[N] x:=fun N hN t ht x =>
    hΦs_indep (stepN t) N (hstepN_pos t) hN t (hstepN_lt t) ht x
  have hΦ_small : ∀ t : ℝ,|t| < ε / 2 → ∀ x,Φ t x=Φs t x:=by
    intro t ht x
    have h1:=hΦ_eq_iter 1 one_pos t (by simpa using ht) x
    simpa using h1
  have hΦ_0 : ∀ x,Φ 0 x=x:=fun x=>by
    rw [hΦ_small 0 (by simpa using half_pos hεpos) x,hΦs_0]
  have hΦ_add : ∀ s t x,Φ (s+t) x=Φ s (Φ t x):=by
    intro s t x
    let N:=Nat.floor ((|s|+|t|) / (ε / 4))+1
    have hNpos : 0 < N:=Nat.succ_pos _
    have hNposR : (0 : ℝ) < N:=Nat.cast_pos.mpr hNpos
    have hε4 : 0 < ε / 4:=by linarith
    have hfl : (|s|+|t|) / (ε / 4) < (N : ℝ):=by
      simpa [N] using Nat.lt_floor_add_one ((|s|+|t|) / (ε / 4))
    have hsum_lt : |s|+|t| < (N : ℝ) * (ε / 4):=(div_lt_iff₀ hε4).mp hfl
    have hsN : |s / (N : ℝ)| < ε / 4:=by
      rw [abs_div,abs_of_pos hNposR,div_lt_iff₀ hNposR]
      linarith [abs_nonneg t]
    have htN : |t / (N : ℝ)| < ε / 4:=by
      rw [abs_div,abs_of_pos hNposR,div_lt_iff₀ hNposR]
      linarith [abs_nonneg s]
    have hstN : |(s+t) / (N : ℝ)| < ε / 2:=by
      rw [add_div]
      calc |s / (N : ℝ)+t / (N : ℝ)| ≤ |s / (N : ℝ)|+|t / (N : ℝ)|:=abs_add_le _ _
        _ < ε / 4+ε / 4:=add_lt_add hsN htN
        _=ε / 2:=by ring
    rw [hΦ_eq_iter N hNpos (s+t) hstN x,
        hΦ_eq_iter N hNpos t (lt_trans htN (by linarith)) x,
        hΦ_eq_iter N hNpos s (lt_trans hsN (by linarith)) _]
    have hcomm : Function.Commute (Φs (s / (N : ℝ))) (Φs (t / (N : ℝ))):=by
      intro y
      have h1:=hΦs_add (s / (N : ℝ)) (t / (N : ℝ)) y (by linarith) (by linarith) (by
        rw [← add_div];linarith)
      have h2:=hΦs_add (t / (N : ℝ)) (s / (N : ℝ)) y (by linarith) (by linarith) (by
        rw [add_comm,← add_div];linarith)
      rw [add_comm] at h2
      exact h1.symm.trans h2
    have hcomp_eq : Φs ((s+t) / (N : ℝ))=Φs (s / (N : ℝ))∘Φs (t / (N : ℝ)):=by
      funext y
      rw [add_div]
      exact hΦs_add (s / (N : ℝ)) (t / (N : ℝ)) y (by linarith) (by linarith) (by
        rw [← add_div];linarith)
    rw [hcomp_eq]
    exact iterate_comp_of_commute hcomm N x
  have hΦ_smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) (𝓡 M.dim) ∞
      (fun p : ℝ × M.space=>Φ p.1 p.2):=by
    intro ⟨t₀,x₀⟩
    let N:=Nat.floor ((|t₀|+1) / (ε / 2))+1
    have hNpos : 0 < N:=Nat.succ_pos _
    have hNposR : (0 : ℝ) < N:=Nat.cast_pos.mpr hNpos
    have hε2 : 0 < ε / 2:=half_pos hεpos
    have hfl : (|t₀|+1) / (ε / 2) < (N : ℝ):=by
      simpa [N] using Nat.lt_floor_add_one ((|t₀|+1) / (ε / 2))
    have hbound : |t₀|+1 < (N : ℝ) * (ε / 2):=(div_lt_iff₀ hε2).mp hfl
    have hsmall : ∀ t∈Ioo (t₀ - 1) (t₀+1),|t / (N : ℝ)| < ε / 2:=by
      intro t ht
      rw [abs_div,abs_of_pos hNposR,div_lt_iff₀ hNposR]
      have habs : |t| < |t₀|+1:=by
        rw [abs_lt]
        have h1 : -|t₀| ≤ t₀:=neg_abs_le t₀
        have h2 : t₀ ≤ |t₀|:=le_abs_self t₀
        exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
      linarith
    let stepMap : ℝ × M.space → ℝ × M.space:=fun p=>(p.1,Φs (p.1 / (N : ℝ)) p.2)
    have hstep_smooth : ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) ∞
        stepMap (Ioo (t₀ - 1) (t₀+1) ×ˢ Set.univ):=by
      refine contMDiffOn_fst.prodMk ?_
      have hdiv : ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) ∞
          (fun p : ℝ × M.space=>(p.1 / (N : ℝ),p.2)) (Ioo (t₀ - 1) (t₀+1) ×ˢ Set.univ):=by
        refine ((contDiff_id.div_const (N : ℝ)).contMDiff.comp contMDiff_fst).contMDiffOn.prodMk
          contMDiffOn_snd
      refine hΦs_smooth.comp hdiv ?_
      intro p hp
      exact ⟨abs_lt.mp (lt_trans (hsmall p.1 hp.1) (by linarith)),Set.mem_univ _⟩
    have hstep_maps : MapsTo stepMap (Ioo (t₀ - 1) (t₀+1) ×ˢ Set.univ)
        (Ioo (t₀ - 1) (t₀+1) ×ˢ Set.univ):=fun p hp=>⟨hp.1,Set.mem_univ _⟩
    have hiter_smooth : ∀ k : ℕ,ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) ∞
        (stepMap^[k]) (Ioo (t₀ - 1) (t₀+1) ×ˢ Set.univ):=by
      intro k
      induction k with
      | zero=>exact contMDiffOn_id
      | succ k ih =>
        rw [Function.iterate_succ]
        exact ih.comp hstep_smooth hstep_maps
    have hiter_eq : ∀ k : ℕ,∀ p : ℝ × M.space,
        stepMap^[k] p=(p.1,(Φs (p.1 / (N : ℝ)))^[k] p.2):=by
      intro k p
      induction k with
      | zero=>rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply',ih]
        simp [stepMap,Function.iterate_succ_apply']
    have hN_smooth : ContMDiffAt (𝓘(ℝ,ℝ).prod (𝓡 M.dim)) (𝓡 M.dim) ∞
        (fun p : ℝ × M.space=>(stepMap^[N] p).2) (t₀,x₀):=by
      have hmem : (t₀,x₀)∈Ioo (t₀ - 1) (t₀+1) ×ˢ Set.univ :=
        ⟨⟨by linarith,by linarith⟩,Set.mem_univ _⟩
      exact (contMDiff_snd.comp_contMDiffOn (hiter_smooth N)).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)
    refine hN_smooth.congr_of_eventuallyEq ?_
    have hmem : (t₀,x₀)∈Ioo (t₀ - 1) (t₀+1) ×ˢ Set.univ :=
      ⟨⟨by linarith,by linarith⟩,Set.mem_univ _⟩
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hmem] with q hq
    rw [hΦ_eq_iter N hNpos q.1 (hsmall q.1 hq.1) q.2,hiter_eq N q]
  have hΦ_ic : ∀ x,IsMIntegralCurve (fun t=>Φ t x) V:=by
    intro x t₀
    have hic_shift:=(hΦs_ic (Φ t₀ x)).comp_add (-t₀)
    have ht₀_mem : t₀∈{t : ℝ | t+(-t₀)∈Ioo (-ε) ε}:=by
      simpa using (⟨neg_lt_zero.mpr hεpos,hεpos⟩ : (0 : ℝ)∈Ioo (-ε) ε)
    have hopen_shift : IsOpen {t : ℝ | t+(-t₀)∈Ioo (-ε) ε} :=
      isOpen_Ioo.preimage (continuous_id.add continuous_const)
    have hmf:=(hic_shift t₀ ht₀_mem).hasMFDerivAt (hopen_shift.mem_nhds ht₀_mem)
    have hval0 : ((fun u=>Φs u (Φ t₀ x))∘fun t=>t+(-t₀)) t₀=Φ t₀ x:=by
      simp [hΦs_0]
    rw [hval0] at hmf
    refine hmf.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show t₀∈Ioo (t₀ - ε / 2) (t₀+ε / 2) by
      exact ⟨by linarith,by linarith⟩)] with t ht
    have hlt : |t+(-t₀)| < ε / 2:=abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    change Φ t x=Φs (t+(-t₀)) (Φ t₀ x)
    calc Φ t x=Φ ((t+(-t₀))+t₀) x:=by ring_nf
      _=Φ (t+(-t₀)) (Φ t₀ x):=hΦ_add (t+(-t₀)) t₀ x
      _=Φs (t+(-t₀)) (Φ t₀ x):=hΦ_small (t+(-t₀)) hlt (Φ t₀ x)
  exact ⟨Φ,hΦ_smooth,hΦ_0,hΦ_add,hΦ_ic⟩
end MO20971.ODEFlow
end
section
namespace MO20971.Ehresmann
open scoped Manifold ContDiff Topology
open Set Filter OMA.S_mo_20971
local instance (M : ClosedManifold) : IsManifold (𝓡 M.dim) ∞ M.space:=M.smooth
local instance (M : ClosedManifold) : T2Space M.space:=M.hausdorff
local instance (M : ClosedManifold) : CompactSpace M.space:=M.compact
local instance (M : ClosedManifold) : SecondCountableTopology M.space:=M.countableBase
lemma mem_maximalAtlas_of_contMDiffOn {E : ClosedManifold}
    (ch : OpenPartialHomeomorph E.space (EuclideanSpace ℝ (Fin E.dim)))
    (h1 : ContMDiffOn (𝓡 E.dim) (𝓡 E.dim) ∞ ch ch.source)
    (h2 : ContMDiffOn (𝓡 E.dim) (𝓡 E.dim) ∞ ch.symm ch.target) :
    ch∈IsManifold.maximalAtlas (𝓡 E.dim) ∞ E.space:=by
  rw [IsManifold.mem_maximalAtlas_iff]
  intro c hc
  have hc_md : ContMDiffOn (𝓡 E.dim) (𝓡 E.dim) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hc_symm_md : ContMDiffOn (𝓡 E.dim) (𝓡 E.dim) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hcomp1 : ContDiffOn ℝ ∞ (c∘ch.symm) (ch.target ∩ ch.symm ⁻¹' c.source) :=
    contMDiffOn_iff_contDiffOn.mp (hc_md.comp (h2.mono inter_subset_left) fun _ hv=>hv.2)
  have hcomp2 : ContDiffOn ℝ ∞ (ch∘c.symm) (c.target ∩ c.symm ⁻¹' ch.source) :=
    contMDiffOn_iff_contDiffOn.mp (h1.comp (hc_symm_md.mono inter_subset_left) fun _ hv=>hv.2)
  have hmem1 : ch.symm.trans c∈contDiffGroupoid ∞ (𝓡 E.dim) :=
    ⟨by simpa [contDiffPregroupoid,OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.symm_source] using hcomp1,
     by simpa [contDiffPregroupoid,OpenPartialHomeomorph.trans_target,
          OpenPartialHomeomorph.symm_target] using hcomp2⟩
  have hmem2 : c.symm.trans ch∈contDiffGroupoid ∞ (𝓡 E.dim) :=
    ⟨by simpa [contDiffPregroupoid,OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.symm_source] using hcomp2,
     by simpa [contDiffPregroupoid,OpenPartialHomeomorph.trans_target,
          OpenPartialHomeomorph.symm_target] using hcomp1⟩
  exact ⟨hmem1,hmem2⟩
private lemma pd_left_inv {E H E' H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H' M'] {n : WithTop ℕ∞}
    (e : PartialDiffeomorph I I' M M' n) {x : M} (hx : x∈e.source) :
    e.symm (e x)=x:=e.left_inv' hx
private lemma pd_right_inv {E H E' H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H' M'] {n : WithTop ℕ∞}
    (e : PartialDiffeomorph I I' M M' n) {y : M'} (hy : y∈e.target) :
    e (e.symm y)=y:=e.right_inv' hy
lemma contMDiffAt_to_contDiffAt_of_refl {V W HV HW : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace HV] [ChartedSpace HV V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace HW] [ChartedSpace HW W]
    {I : ModelWithCorners ℝ V HV} {J : ModelWithCorners ℝ W HW}
    [I.Boundaryless]
    (hI : ∀ x : V,extChartAt I x=PartialEquiv.refl V)
    (hJ : ∀ y : W,extChartAt J y=PartialEquiv.refl W)
    {f : V → W} {x : V} (hf : ContMDiffAt I J ∞ f x) :
    ContDiffAt ℝ ∞ f x:=by
  have h1:=(contMDiffAt_iff.mp hf).2
  rw [hI x,hJ (f x),ModelWithCorners.range_eq_univ] at h1
  exact (by simpa using h1 : ContDiffWithinAt ℝ ∞ f Set.univ x).contDiffAt Filter.univ_mem
lemma contDiff_to_contMDiff_of_refl {V W HV HW : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace HV] [ChartedSpace HV V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace HW] [ChartedSpace HW W]
    {I : ModelWithCorners ℝ V HV} {J : ModelWithCorners ℝ W HW}
    (hI : ∀ x : V,extChartAt I x=PartialEquiv.refl V)
    (hJ : ∀ y : W,extChartAt J y=PartialEquiv.refl W)
    {f : V → W} (hf : ContDiff ℝ ∞ f) :
    ContMDiff I J ∞ f:=by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hf.continuous.continuousAt,?_⟩
  rw [hI x,hJ (f x)]
  simpa using hf.contDiffAt.contDiffWithinAt
lemma extChartAt_prod_refl {V₁ V₂ H₁ H₂ : Type}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [TopologicalSpace H₁] [ChartedSpace H₁ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [TopologicalSpace H₂] [ChartedSpace H₂ V₂]
    {I₁ : ModelWithCorners ℝ V₁ H₁} {I₂ : ModelWithCorners ℝ V₂ H₂}
    (h1 : ∀ x : V₁,extChartAt I₁ x=PartialEquiv.refl V₁)
    (h2 : ∀ y : V₂,extChartAt I₂ y=PartialEquiv.refl V₂)
    (p : V₁ × V₂) :
    extChartAt (I₁.prod I₂) p=PartialEquiv.refl (V₁ × V₂):=by
  rw [extChartAt_prod,h1,h2]
  exact PartialEquiv.ext (fun _=>rfl) (fun _=>rfl) (by simp)
lemma chart_equiv_of_local_diffeo {E : ClosedManifold} {V H : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H] [ChartedSpace H V]
    {J : ModelWithCorners ℝ V H} [J.Boundaryless]
    (hJ : ∀ v : V,extChartAt J v=PartialEquiv.refl V)
    (hE : OpenPartialHomeomorph E.space V) {e : E.space} (he_src : e∈hE.source)
    (hE_md : ContMDiffOn (𝓡 E.dim) J ∞ hE hE.source)
    (hE_symm_md : ContMDiffOn J (𝓡 E.dim) ∞ hE.symm hE.target) :
    ∃ (equiv : EuclideanSpace ℝ (Fin E.dim) ≃L[ℝ] V),
      hE.trans equiv.symm.toHomeomorph.toOpenPartialHomeomorph ∈
        IsManifold.maximalAtlas (𝓡 E.dim) ∞ E.space:=by
  let cE0:=chartAt (EuclideanSpace ℝ (Fin E.dim)) e
  let φ_loc : EuclideanSpace ℝ (Fin E.dim) → V:=fun v=>hE (cE0.symm v)
  let ψ_loc : V → EuclideanSpace ℝ (Fin E.dim):=fun w=>cE0 (hE.symm w)
  have he_cE0 : e∈cE0.source:=mem_chart_source (EuclideanSpace ℝ (Fin E.dim)) e
  have hφ_at : DifferentiableAt ℝ φ_loc (cE0 e):=by
    have hcd1 : ContMDiffAt (𝓡 E.dim) (𝓡 E.dim) ∞ cE0.symm (cE0 e) :=
      contMDiffOn_chart_symm.contMDiffAt (cE0.open_target.mem_nhds (cE0.map_source he_cE0))
    have hcd2 : ContMDiffAt (𝓡 E.dim) J ∞ hE (cE0.symm (cE0 e)):=by
      rw [cE0.left_inv he_cE0]
      exact hE_md.contMDiffAt (hE.open_source.mem_nhds he_src)
    have hcd:=contMDiffAt_to_contDiffAt_of_refl (extChartAt_model_space_eq_id ℝ) hJ
      (hcd2.comp (cE0 e) hcd1)
    exact hcd.differentiableAt (by simp)
  have hψ_at : DifferentiableAt ℝ ψ_loc (hE e):=by
    have hcd1 : ContMDiffAt J (𝓡 E.dim) ∞ hE.symm (hE e) :=
      hE_symm_md.contMDiffAt (hE.open_target.mem_nhds (hE.map_source he_src))
    have hcd2 : ContMDiffAt (𝓡 E.dim) (𝓡 E.dim) ∞ cE0 (hE.symm (hE e)):=by
      rw [hE.left_inv he_src]
      exact contMDiffOn_chart.contMDiffAt (cE0.open_source.mem_nhds he_cE0)
    have hcd:=contMDiffAt_to_contDiffAt_of_refl hJ (extChartAt_model_space_eq_id ℝ)
      (hcd2.comp (hE e) hcd1)
    exact hcd.differentiableAt (by simp)
  have hleft : ∀ᶠ v in nhds (cE0 e),ψ_loc (φ_loc v)=v:=by
    have hopen : IsOpen (cE0.target ∩ cE0.symm ⁻¹' hE.source) :=
      cE0.continuousOn_symm.isOpen_inter_preimage cE0.open_target hE.open_source
    have hmem : cE0 e∈cE0.target ∩ cE0.symm ⁻¹' hE.source :=
      ⟨cE0.map_source he_cE0,by change cE0.symm (cE0 e)∈hE.source;rw [cE0.left_inv he_cE0];exact he_src⟩
    filter_upwards [hopen.mem_nhds hmem] with v hv
    simp only [ψ_loc,φ_loc,hE.left_inv hv.2,cE0.right_inv hv.1]
  have hright : ∀ᶠ w in nhds (hE e),φ_loc (ψ_loc w)=w:=by
    have hopen : IsOpen (hE.target ∩ hE.symm ⁻¹' cE0.source) :=
      hE.continuousOn_symm.isOpen_inter_preimage hE.open_target cE0.open_source
    have hmem : hE e∈hE.target ∩ hE.symm ⁻¹' cE0.source :=
      ⟨hE.map_source he_src,by change hE.symm (hE e)∈cE0.source;rw [hE.left_inv he_src];exact he_cE0⟩
    filter_upwards [hopen.mem_nhds hmem] with w hw
    simp only [φ_loc,ψ_loc,cE0.left_inv hw.2,hE.right_inv hw.1]
  have hφ_e : φ_loc (cE0 e)=hE e:=by simp [φ_loc,cE0.left_inv he_cE0]
  have hψ_e : ψ_loc (hE e)=cE0 e:=by simp [ψ_loc,hE.left_inv he_src]
  have hL_left : (fderiv ℝ ψ_loc (hE e)).comp (fderiv ℝ φ_loc (cE0 e)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin E.dim)):=by
    have h1 : HasFDerivAt (ψ_loc∘φ_loc) ((fderiv ℝ ψ_loc (hE e)).comp (fderiv ℝ φ_loc (cE0 e))) (cE0 e):=by
      have hψ' : HasFDerivAt ψ_loc (fderiv ℝ ψ_loc (hE e)) (φ_loc (cE0 e)):=by
        rw [hφ_e];exact hψ_at.hasFDerivAt
      exact hψ'.comp (cE0 e) hφ_at.hasFDerivAt
    exact h1.unique ((hasFDerivAt_id (cE0 e)).congr_of_eventuallyEq hleft)
  have hL_right : (fderiv ℝ φ_loc (cE0 e)).comp (fderiv ℝ ψ_loc (hE e)) =
      ContinuousLinearMap.id ℝ V:=by
    have h1 : HasFDerivAt (φ_loc∘ψ_loc) ((fderiv ℝ φ_loc (cE0 e)).comp (fderiv ℝ ψ_loc (hE e))) (hE e):=by
      have hφ' : HasFDerivAt φ_loc (fderiv ℝ φ_loc (cE0 e)) (ψ_loc (hE e)):=by
        rw [hψ_e];exact hφ_at.hasFDerivAt
      exact hφ'.comp (hE e) hψ_at.hasFDerivAt
    exact h1.unique ((hasFDerivAt_id (hE e)).congr_of_eventuallyEq hright)
  let equiv : EuclideanSpace ℝ (Fin E.dim) ≃L[ℝ] V :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℝ φ_loc (cE0 e)) (fderiv ℝ ψ_loc (hE e))
      (fun v=>by simpa using congrArg (fun L=>L v) hL_left)
      (fun w=>by simpa using congrArg (fun L=>L w) hL_right)
  refine ⟨equiv,mem_maximalAtlas_of_contMDiffOn _ ?_ ?_⟩
  · have h1 : ContMDiffOn (𝓡 E.dim) J ∞ hE (hE.trans equiv.symm.toHomeomorph.toOpenPartialHomeomorph).source :=
      hE_md.mono (fun _ hx=>hx.1)
    have h2 : ContMDiff J (𝓡 E.dim) ∞ equiv.symm :=
      contDiff_to_contMDiff_of_refl hJ (extChartAt_model_space_eq_id ℝ) equiv.symm.contDiff
    exact h2.comp_contMDiffOn h1
  · have h1 : ContMDiff (𝓡 E.dim) J ∞ equiv :=
      contDiff_to_contMDiff_of_refl (extChartAt_model_space_eq_id ℝ) hJ equiv.contDiff
    exact hE_symm_md.comp h1.contMDiffOn (fun _ hv=>hv.2)
lemma bundleAtlas_contMDiff {F E B : ClosedManifold} {p : E.space → B.space}
    (A : BundleAtlas F E B p) : ContMDiff (𝓡 E.dim) (𝓡 B.dim) ∞ p:=by
  intro e
  let b:=p e
  have he : e∈(A.chart b).source:=by rw [A.source];exact A.covers b
  have hcd : ContMDiffAt (𝓡 E.dim) (𝓡 B.dim) ∞ (fun x=>(A.chart b x).1) e :=
    contMDiffAt_fst.comp e ((A.chart b).contMDiffOn_toFun.contMDiffAt
      ((A.chart b).open_source.mem_nhds he))
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [(A.chart b).open_source.mem_nhds he] with x hx
  rw [A.source] at hx
  exact (A.overBase b x hx).symm
lemma bundleAtlas_isSubmersion {F E B : ClosedManifold} {p : E.space → B.space}
    (A : BundleAtlas F E B p) : Manifold.IsSubmersion (𝓡 E.dim) (𝓡 B.dim) ∞ p:=by
  refine Manifold.IsSubmersionOfComplement.isSubmersion (F:=EuclideanSpace ℝ (Fin F.dim)) ?_
  intro e
  let b:=p e
  have he : e∈(A.chart b).source:=by rw [A.source];exact A.covers b
  have hbe : (A.chart b e).1=b:=A.overBase b e (A.covers b)
  let cB:=chartAt (EuclideanSpace ℝ (Fin B.dim)) b
  let cF:=chartAt (EuclideanSpace ℝ (Fin F.dim)) (A.chart b e).2
  let prodChart : OpenPartialHomeomorph (B.space × F.space)
      (EuclideanSpace ℝ (Fin B.dim) × EuclideanSpace ℝ (Fin F.dim)):=cB.prod cF
  let hE : OpenPartialHomeomorph E.space
      (EuclideanSpace ℝ (Fin B.dim) × EuclideanSpace ℝ (Fin F.dim)) :=
    (A.chart b).toOpenPartialHomeomorph.trans prodChart
  have he_src : e∈hE.source:=by
    refine ⟨he,?_⟩
    show (A.chart b e).1∈cB.source∧(A.chart b e).2∈cF.source
    exact ⟨by rw [hbe];exact mem_chart_source _ b,mem_chart_source _ (A.chart b e).2⟩
  have hE_md : ContMDiffOn (𝓡 E.dim) ((𝓡 B.dim).prod (𝓡 F.dim)) ∞ hE hE.source:=by
    have h1 : ContMDiffOn (𝓡 E.dim) ((𝓡 B.dim).prod (𝓡 F.dim)) ∞ (A.chart b) hE.source :=
      (A.chart b).contMDiffOn_toFun.mono (fun _ hx=>hx.1)
    have h2 : ContMDiffOn ((𝓡 B.dim).prod (𝓡 F.dim)) ((𝓡 B.dim).prod (𝓡 F.dim)) ∞
        prodChart prodChart.source :=
      (contMDiffOn_chart (I:=𝓡 B.dim) (x:=b)).prodMap
        (contMDiffOn_chart (I:=𝓡 F.dim) (x:=(A.chart b e).2))
    exact h2.comp h1 (fun _ hx=>hx.2)
  have hE_symm_md : ContMDiffOn ((𝓡 B.dim).prod (𝓡 F.dim)) (𝓡 E.dim) ∞ hE.symm hE.target:=by
    have h1 : ContMDiffOn ((𝓡 B.dim).prod (𝓡 F.dim)) ((𝓡 B.dim).prod (𝓡 F.dim)) ∞
        prodChart.symm hE.target :=
      ((contMDiffOn_chart_symm (I:=𝓡 B.dim) (x:=b)).prodMap
        (contMDiffOn_chart_symm (I:=𝓡 F.dim) (x:=(A.chart b e).2))).mono (fun _ hy=>hy.1)
    exact (A.chart b).contMDiffOn_invFun.comp h1 (fun _ hy=>hy.2)
  obtain ⟨equiv,hdom_mem⟩:=chart_equiv_of_local_diffeo
    (extChartAt_prod_refl (extChartAt_model_space_eq_id ℝ) (extChartAt_model_space_eq_id ℝ))
    hE he_src hE_md hE_symm_md
  let domChart:=hE.trans equiv.symm.toHomeomorph.toOpenPartialHomeomorph
  refine Manifold.IsSubmersionAtOfComplement.mk_of_charts equiv domChart cB
    ⟨he_src,Set.mem_univ _⟩ (mem_chart_source _ b) hdom_mem
    (IsManifold.subset_maximalAtlas (chart_mem_atlas _ b)) ?_ ?_
  · intro x hx
    have hxA : x∈(A.chart b).source:=hx.1.1
    have hxU : p x∈A.U b:=by rwa [A.source] at hxA
    have h1 : (A.chart b x).1=p x:=A.overBase b x hxU
    have hxB : (A.chart b x).1∈cB.source:=hx.1.2.1
    rwa [h1] at hxB
  · intro v hv
    have hv_tgt : v∈domChart.target:=by simpa [OpenPartialHomeomorph.extend_target] using hv
    have hev : equiv v∈hE.target:=hv_tgt.2
    have hsymm : domChart.symm v=hE.symm (equiv v):=rfl
    have hmemA : hE.symm (equiv v)∈(A.chart b).source:=(hE.map_target hev).1
    have hmemU : p (hE.symm (equiv v))∈A.U b:=by rwa [A.source] at hmemA
    have hover : p (hE.symm (equiv v))=(A.chart b (hE.symm (equiv v))).1 :=
      (A.overBase b _ hmemU).symm
    have hri : (A.chart b (hE.symm (equiv v)))=prodChart.symm (equiv v) :=
      (A.chart b).right_inv hev.2
    have hfst : (prodChart.symm (equiv v)).1=cB.symm (equiv v).1:=rfl
    have hcB_ri : cB (cB.symm (equiv v).1)=(equiv v).1:=cB.right_inv hev.1.1
    show cB (p (domChart.symm v))=(equiv v).1
    rw [hsymm,hover,hri,hfst,hcB_ri]
lemma bundleAtlas_modelsFiber {F E B : ClosedManifold} {p : E.space → B.space}
    (A : BundleAtlas F E B p) (b : B.space) :
    ModelsFiber F E B p b (fun z=>(A.chart b).symm (b,z)):=by
  let i : F.space → E.space:=fun z=>(A.chart b).symm (b,z)
  have hi_right : ∀ z : F.space,A.chart b (i z)=(b,z):=fun z =>
    (A.chart b).right_inv (by rw [A.target];exact ⟨A.covers b,Set.mem_univ _⟩)
  refine ⟨⟨?_,?_⟩,?_⟩
  · refine Manifold.IsImmersionOfComplement.isImmersion (F:=EuclideanSpace ℝ (Fin B.dim)) ?_
    intro z
    have hmem_tgt : (b,z)∈(A.chart b).target:=by
      rw [A.target];exact ⟨A.covers b,Set.mem_univ _⟩
    let cB:=chartAt (EuclideanSpace ℝ (Fin B.dim)) b
    let cF:=chartAt (EuclideanSpace ℝ (Fin F.dim)) z
    let cB_shift : OpenPartialHomeomorph B.space (EuclideanSpace ℝ (Fin B.dim)) :=
      cB.trans (Homeomorph.subRight (cB b)).toOpenPartialHomeomorph
    let prodChart : OpenPartialHomeomorph (B.space × F.space)
        (EuclideanSpace ℝ (Fin B.dim) × EuclideanSpace ℝ (Fin F.dim)):=cB_shift.prod cF
    let hE : OpenPartialHomeomorph E.space
        (EuclideanSpace ℝ (Fin B.dim) × EuclideanSpace ℝ (Fin F.dim)) :=
      (A.chart b).toOpenPartialHomeomorph.trans prodChart
    have hi_src : i z∈hE.source:=by
      refine ⟨(A.chart b).map_target hmem_tgt,?_⟩
      show A.chart b (i z)∈prodChart.source
      rw [hi_right z]
      exact ⟨⟨mem_chart_source _ b,Set.mem_univ _⟩,mem_chart_source _ z⟩
    have hE_md : ContMDiffOn (𝓡 E.dim) ((𝓡 B.dim).prod (𝓡 F.dim)) ∞ hE hE.source:=by
      have h1 : ContMDiffOn (𝓡 E.dim) ((𝓡 B.dim).prod (𝓡 F.dim)) ∞ (A.chart b) hE.source :=
        (A.chart b).contMDiffOn_toFun.mono (fun _ hx=>hx.1)
      have hcBs : ContMDiffOn (𝓡 B.dim) (𝓡 B.dim) ∞ cB_shift cB_shift.source:=by
        have hsub : ContMDiff (𝓡 B.dim) (𝓡 B.dim) ∞
            (fun w : EuclideanSpace ℝ (Fin B.dim)=>w - cB b) :=
          contMDiff_id.sub contMDiff_const
        exact hsub.comp_contMDiffOn (contMDiffOn_chart.mono (fun _ hx=>hx.1))
      exact (hcBs.prodMap (contMDiffOn_chart (I:=𝓡 F.dim) (x:=z))).comp h1 (fun _ hx=>hx.2)
    have hE_symm_md : ContMDiffOn ((𝓡 B.dim).prod (𝓡 F.dim)) (𝓡 E.dim) ∞ hE.symm hE.target:=by
      have hcBs_symm : ContMDiffOn (𝓡 B.dim) (𝓡 B.dim) ∞ cB_shift.symm cB_shift.target:=by
        have hadd : ContMDiff (𝓡 B.dim) (𝓡 B.dim) ∞
            (fun w : EuclideanSpace ℝ (Fin B.dim)=>w+cB b) :=
          contMDiff_id.add contMDiff_const
        exact contMDiffOn_chart_symm.comp hadd.contMDiffOn (fun _ hw=>hw.2)
      have h1 : ContMDiffOn ((𝓡 B.dim).prod (𝓡 F.dim)) ((𝓡 B.dim).prod (𝓡 F.dim)) ∞
          prodChart.symm hE.target :=
        (hcBs_symm.prodMap (contMDiffOn_chart_symm (I:=𝓡 F.dim) (x:=z))).mono
          (fun _ hy=>hy.1)
      exact (A.chart b).contMDiffOn_invFun.comp h1 (fun _ hy=>hy.2)
    obtain ⟨equivBF,hcod_mem⟩:=chart_equiv_of_local_diffeo
      (extChartAt_prod_refl (extChartAt_model_space_eq_id ℝ) (extChartAt_model_space_eq_id ℝ))
      hE hi_src hE_md hE_symm_md
    let equivImm : (EuclideanSpace ℝ (Fin F.dim) × EuclideanSpace ℝ (Fin B.dim)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin E.dim) :=
      (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin F.dim))
        (EuclideanSpace ℝ (Fin B.dim))).trans equivBF.symm
    let codChart:=hE.trans equivBF.symm.toHomeomorph.toOpenPartialHomeomorph
    refine Manifold.IsImmersionAtOfComplement.mk_of_charts equivImm cF codChart
      (mem_chart_source _ z) ⟨hi_src,Set.mem_univ _⟩
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ z)) hcod_mem ?_ ?_
    · intro w hw
      have hbw : (b,w)∈(A.chart b).target:=by rw [A.target];exact ⟨A.covers b,Set.mem_univ _⟩
      refine ⟨⟨(A.chart b).map_target hbw,?_⟩,Set.mem_univ _⟩
      show A.chart b (i w)∈prodChart.source
      rw [hi_right w]
      exact ⟨⟨mem_chart_source _ b,Set.mem_univ _⟩,hw⟩
    · intro v hv
      have hv' : v∈cF.target:=by simpa [OpenPartialHomeomorph.extend_target] using hv
      show equivBF.symm (cB (A.chart b (i (cF.symm v))).1 - cB b,cF (A.chart b (i (cF.symm v))).2) =
        equivBF.symm (0,v)
      rw [hi_right (cF.symm v),sub_self,cF.right_inv hv']
  · have hi_cont : Continuous i:=by
      have h1 : Continuous (fun z : F.space=>(b,z)):=continuous_const.prodMk continuous_id
      have h2 : ContinuousOn (A.chart b).symm (A.chart b).target :=
        (A.chart b).contMDiffOn_invFun.continuousOn
      exact h2.comp_continuous h1 (fun _=>by rw [A.target];exact ⟨A.covers b,Set.mem_univ _⟩)
    have hi_inj : Function.Injective i:=by
      intro z₁ z₂ h
      have h3:=congrArg (A.chart b) h
      rw [hi_right z₁,hi_right z₂] at h3
      exact congrArg Prod.snd h3
    exact (hi_cont.isClosedEmbedding hi_inj).isEmbedding
  · ext e
    constructor
    · rintro ⟨z,rfl⟩
      have hmem : (b,z)∈(A.chart b).target:=by rw [A.target];exact ⟨A.covers b,Set.mem_univ _⟩
      have hsrc : i z∈(A.chart b).source:=(A.chart b).map_target hmem
      have hU : p (i z)∈A.U b:=by rwa [A.source] at hsrc
      have hover:=A.overBase b (i z) hU
      rw [hi_right z] at hover
      exact hover.symm
    · intro he
      have hpe : p e=b:=he
      have hsrc : e∈(A.chart b).source:=by rw [A.source];show p e∈A.U b;rw [hpe];exact A.covers b
      refine ⟨(A.chart b e).2,?_⟩
      have hover : (A.chart b e).1=b:=by
        rw [A.overBase b e (by rw [hpe];exact A.covers b),hpe]
      show (A.chart b).symm (b,(A.chart b e).2)=e
      have hpair : (b,(A.chart b e).2)=A.chart b e:=by
        ext
        · exact hover.symm
        · rfl
      rw [hpair,pd_left_inv (A.chart b) hsrc]
lemma smoothBundle_to_submersionCriterion {F E B : ClosedManifold} {p : E.space → B.space}
    (h : SmoothBundle F E B p) : SubmersionCriterion F E B p:=by
  obtain ⟨A⟩:=h
  exact ⟨A.onto,bundleAtlas_isSubmersion A,
    fun x=>⟨x,mem_connectedComponent,_,bundleAtlas_modelsFiber A x⟩⟩
lemma horizontal_lift {E F : ClosedManifold} {q : E.space → F.space}
    (hq : Manifold.IsSubmersion (𝓡 E.dim) (𝓡 F.dim) ∞ q)
    (y₀ : F.space) (R : ℝ) (hR : 0 < R)
    (hball_sub : Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀ y₀) (2 * R) ⊆
      (chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀).target)
    (j : Fin F.dim) :
    ∃ V : (x : E.space) → TangentSpace (𝓡 E.dim) x,
      ContMDiff (𝓡 E.dim) (𝓡 E.dim).tangent ∞
        (fun x=>(⟨x,V x⟩ : TangentBundle (𝓡 E.dim) E.space)) ∧
      ∀ x : E.space,q x∈(chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀).source →
        chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀ (q x) ∈
          Metric.ball (chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀ y₀) R →
        mfderiv (𝓡 E.dim) (𝓡 F.dim)
          (chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀∘q) x (V x) =
            EuclideanSpace.single j (1 : ℝ):=by
  classical
  let cF:=chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀
  let z₀ : EuclideanSpace ℝ (Fin F.dim):=cF y₀
  let b : ContDiffBump z₀:=⟨R,2 * R,hR,by linarith⟩
  let χ : F.space → ℝ:=fun y=>if y∈cF.source then b (cF y) else 0
  let K : Set F.space:=cF.symm '' Metric.closedBall z₀ (2 * R)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall z₀ (2 * R)).image_of_continuousOn
      (cF.continuousOn_symm.mono hball_sub)
  have hK_closed : IsClosed K:=hK_compact.isClosed
  have hχ_zero_outside : ∀ y : F.space,y∉K → χ y=0:=by
    intro y hy
    by_cases hys : y∈cF.source
    · have hnot : cF y∉Metric.closedBall z₀ (2 * R):=fun hm =>
        hy ⟨cF y,hm,cF.left_inv hys⟩
      simp only [Metric.mem_closedBall,not_le] at hnot
      simp only [χ,hys,↓reduceIte,b.zero_of_le_dist (le_of_lt hnot)]
    · simp [χ,hys]
  have hχ_smooth : ContMDiff (𝓡 F.dim) 𝓘(ℝ,ℝ) ∞ χ:=by
    intro y
    by_cases hyK : y∈K
    · obtain ⟨w,hw,rfl⟩:=hyK
      have hsrc : cF.symm w∈cF.source:=cF.map_target (hball_sub hw)
      have hcd : ContMDiffAt (𝓡 F.dim) 𝓘(ℝ,ℝ) ∞ (fun z=>b (cF z)) (cF.symm w) :=
        b.contDiff.contMDiff.contMDiffAt.comp (cF.symm w)
          (contMDiffOn_chart.contMDiffAt (cF.open_source.mem_nhds hsrc))
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [cF.open_source.mem_nhds hsrc] with z hz
      simp [χ,hz]
    · refine contMDiffAt_const (c:=(0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hyK] with z hz
      exact hχ_zero_outside z hz
  let ej : EuclideanSpace ℝ (Fin F.dim):=EuclideanSpace.single j (1 : ℝ)
  let t : (x : E.space) → Set (TangentSpace (𝓡 E.dim) x):=fun x =>
    if q x∈cF.source then
      { v | mfderiv (𝓡 E.dim) (𝓡 F.dim) (cF∘q) x v=χ (q x)•ej }
    else Set.univ
  have ht_convex : ∀ x : E.space,Convex ℝ (t x):=by
    intro x
    by_cases hx : q x∈cF.source
    · simp only [t,hx,↓reduceIte]
      intro v₁ hv₁ v₂ hv₂ a b ha hb hab
      show mfderiv (𝓡 E.dim) (𝓡 F.dim) (cF∘q) x (a•v₁+b•v₂)=χ (q x)•ej
      rw [map_add,map_smul,map_smul,hv₁,hv₂]
      change a•(χ (q x)•ej)+b•(χ (q x)•ej)=χ (q x)•ej
      rw [← add_smul a b (χ (q x)•ej),hab,one_smul]
    · simp only [t,hx,↓reduceIte]
      exact convex_univ
  have ht_local : ∀ x₀ : E.space,∃ U∈nhds x₀,
      ∃ s_loc : (x : E.space) → TangentSpace (𝓡 E.dim) x,
        ContMDiffOn (𝓡 E.dim) ((𝓡 E.dim).prod 𝓘(ℝ,EuclideanSpace ℝ (Fin E.dim))) ∞
          (fun x=>(⟨x,s_loc x⟩ : TangentBundle (𝓡 E.dim) E.space)) U ∧
        ∀ x∈U,s_loc x∈t x:=by
    intro x₀
    let cE:=chartAt (EuclideanSpace ℝ (Fin E.dim)) x₀
    let triv:=trivializationAt (EuclideanSpace ℝ (Fin E.dim)) (TangentSpace (𝓡 E.dim)) x₀
    by_cases hqK : q x₀∈K
    · have hq_cF : q x₀∈cF.source:=by
        obtain ⟨w,hw,heq⟩:=hqK
        rw [← heq]
        exact cF.map_target (hball_sub hw)
      have hsub:=hq.isSubmersionAt x₀
      let dc:=hsub.domChart
      let cc:=hsub.codChart
      let eqv:=hsub.equiv
      let W : Set E.space:=dc.source ∩ cE.source ∩ q ⁻¹' (cc.source ∩ cF.source)
      have hW_open : IsOpen W :=
        (dc.open_source.inter cE.open_source).inter
          ((cc.open_source.inter cF.open_source).preimage hq.contMDiff.continuous)
      have hx₀_W : x₀∈W :=
        ⟨⟨hsub.mem_domChart_source,mem_chart_source _ x₀⟩,
         ⟨hsub.mem_codChart_source,hq_cF⟩⟩
      let Vtrans : Set (EuclideanSpace ℝ (Fin F.dim)):=cF.target ∩ cF.symm ⁻¹' cc.source
      have hVtrans_open : IsOpen Vtrans :=
        cF.continuousOn_symm.isOpen_inter_preimage cF.open_target cc.open_source
      have hcc_cF_cd : ContDiffOn ℝ ∞ (cc∘cF.symm) Vtrans:=by
        have h1 : ContMDiffOn (𝓡 F.dim) (𝓡 F.dim) ∞ cF.symm Vtrans :=
          contMDiffOn_chart_symm.mono inter_subset_left
        have h2 : ContMDiffOn (𝓡 F.dim) (𝓡 F.dim) ∞ cc cc.source :=
          contMDiffOn_of_mem_maximalAtlas hsub.codChart_mem_maximalAtlas
        have hcomp:=h2.comp h1 (fun _ hw=>hw.2)
        rwa [contMDiffOn_iff_contDiffOn] at hcomp
      have hcc_cF_fderiv : ContDiffOn ℝ ∞ (fderiv ℝ (cc∘cF.symm)) Vtrans :=
        hcc_cF_cd.fderiv_of_isOpen hVtrans_open (by simp)
      let wVec : E.space → EuclideanSpace ℝ (Fin F.dim) :=
        fun x=>fderiv ℝ (cc∘cF.symm) (cF (q x)) (χ (q x)•ej)
      let vDom : E.space → EuclideanSpace ℝ (Fin E.dim) :=
        fun x=>eqv.symm (wVec x,0)
      let s_loc : (x : E.space) → TangentSpace (𝓡 E.dim) x :=
        fun x=>mfderiv (𝓡 E.dim) (𝓡 E.dim) dc.symm (dc x) (vDom x)
      refine ⟨W,hW_open.mem_nhds hx₀_W,s_loc,?_,?_⟩
      · let Utrans : Set (EuclideanSpace ℝ (Fin E.dim)):=dc.target ∩ dc.symm ⁻¹' cE.source
        have hUtrans_open : IsOpen Utrans :=
          dc.continuousOn_symm.isOpen_inter_preimage dc.open_target cE.open_source
        have hcE_dc_cd : ContDiffOn ℝ ∞ (cE∘dc.symm) Utrans:=by
          have h1 : ContMDiffOn (𝓡 E.dim) (𝓡 E.dim) ∞ dc.symm Utrans :=
            (contMDiffOn_symm_of_mem_maximalAtlas hsub.domChart_mem_maximalAtlas).mono inter_subset_left
          have h2 : ContMDiffOn (𝓡 E.dim) (𝓡 E.dim) ∞ cE cE.source:=contMDiffOn_chart
          have hcomp:=h2.comp h1 (fun _ hu=>hu.2)
          rwa [contMDiffOn_iff_contDiffOn] at hcomp
        have hcE_dc_fderiv : ContDiffOn ℝ ∞ (fderiv ℝ (cE∘dc.symm)) Utrans :=
          hcE_dc_cd.fderiv_of_isOpen hUtrans_open (by simp)
        have hq_W : ContMDiffOn (𝓡 E.dim) (𝓡 F.dim) ∞ q W:=hq.contMDiff.contMDiffOn
        have hcFq_W : ContMDiffOn (𝓡 E.dim) (𝓡 F.dim) ∞ (cF∘q) W :=
          contMDiffOn_chart.comp hq_W (fun _ hx=>hx.2.2)
        have hχq_W : ContMDiffOn (𝓡 E.dim) 𝓘(ℝ,ℝ) ∞ (χ∘q) W :=
          (hχ_smooth.comp hq.contMDiff).contMDiffOn
        have hfd_comp : ContMDiffOn (𝓡 E.dim)
            𝓘(ℝ,EuclideanSpace ℝ (Fin F.dim) →L[ℝ] EuclideanSpace ℝ (Fin F.dim)) ∞
            (fun x=>fderiv ℝ (cc∘cF.symm) (cF (q x))) W:=by
          have h1 : ContMDiffOn (𝓡 F.dim)
              𝓘(ℝ,EuclideanSpace ℝ (Fin F.dim) →L[ℝ] EuclideanSpace ℝ (Fin F.dim)) ∞
              (fderiv ℝ (cc∘cF.symm)) Vtrans:=by
            rwa [contMDiffOn_iff_contDiffOn]
          refine h1.comp hcFq_W ?_
          intro x hx
          exact ⟨cF.map_source hx.2.2,by simpa [cF.left_inv hx.2.2] using hx.2.1⟩
        have hwVec_W : ContMDiffOn (𝓡 E.dim) (𝓡 F.dim) ∞ wVec W :=
          hfd_comp.clm_apply (hχq_W.smul contMDiffOn_const)
        have hvDom_W : ContMDiffOn (𝓡 E.dim) (𝓡 E.dim) ∞ vDom W:=by
          let L : EuclideanSpace ℝ (Fin F.dim) →L[ℝ] EuclideanSpace ℝ (Fin E.dim) :=
            (eqv.symm : _ →L[ℝ] _).comp
              (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin F.dim)) hsub.complement)
          have hvEq : vDom=fun x=>L (wVec x):=rfl
          rw [hvEq]
          exact L.contDiff.contMDiff.comp_contMDiffOn hwVec_W
        have hdc_W : ContMDiffOn (𝓡 E.dim) (𝓡 E.dim) ∞ dc W :=
          (contMDiffOn_of_mem_maximalAtlas hsub.domChart_mem_maximalAtlas).mono (fun _ hx=>hx.1.1)
        have hfdE_comp : ContMDiffOn (𝓡 E.dim)
            𝓘(ℝ,EuclideanSpace ℝ (Fin E.dim) →L[ℝ] EuclideanSpace ℝ (Fin E.dim)) ∞
            (fun x=>fderiv ℝ (cE∘dc.symm) (dc x)) W:=by
          have h1 : ContMDiffOn (𝓡 E.dim)
              𝓘(ℝ,EuclideanSpace ℝ (Fin E.dim) →L[ℝ] EuclideanSpace ℝ (Fin E.dim)) ∞
              (fderiv ℝ (cE∘dc.symm)) Utrans:=by
            rwa [contMDiffOn_iff_contDiffOn]
          refine h1.comp hdc_W ?_
          intro x hx
          exact ⟨dc.map_source hx.1.1,by simpa [dc.left_inv hx.1.1] using hx.1.2⟩
        let fibCoord : E.space → EuclideanSpace ℝ (Fin E.dim) :=
          fun x=>fderiv ℝ (cE∘dc.symm) (dc x) (vDom x)
        have hfib_W : ContMDiffOn (𝓡 E.dim) (𝓡 E.dim) ∞ fibCoord W :=
          hfdE_comp.clm_apply hvDom_W
        have htriv_inv : ContMDiffOn ((𝓡 E.dim).prod (𝓡 E.dim)) (𝓡 E.dim).tangent ∞
            triv.toOpenPartialHomeomorph.symm triv.target:=triv.contMDiffOn_symm
        have hpair_W : ContMDiffOn (𝓡 E.dim) ((𝓡 E.dim).prod (𝓡 E.dim)) ∞
            (fun x=>(x,fibCoord x)) W:=contMDiffOn_id.prodMk hfib_W
        have hmaps_triv : MapsTo (fun x=>(x,fibCoord x)) W triv.target:=by
          intro x hx
          rw [TangentBundle.trivializationAt_target]
          exact ⟨hx.1.2,Set.mem_univ _⟩
        refine (htriv_inv.comp hpair_W hmaps_triv).congr ?_
        intro x hx
        have hx_cE : x∈cE.source:=hx.1.2
        have hx_dc : x∈dc.source:=hx.1.1
        have htriv_eq : triv ⟨x,s_loc x⟩=(x,fibCoord x):=by
          refine Prod.ext (triv.coe_fst (by rw [TangentBundle.trivializationAt_source];exact hx_cE)) ?_
          have h1 : (triv ⟨x,s_loc x⟩).2=triv.continuousLinearMapAt ℝ x (s_loc x):=by
            rw [Bundle.Trivialization.continuousLinearMapAt_apply,
              Bundle.Trivialization.linearMapAt_def_of_mem _
                (by simpa [triv,TangentBundle.trivializationAt_baseSet] using hx_cE)]
            rfl
          rw [h1,TangentBundle.continuousLinearMapAt_trivializationAt hx_cE]
          have hmd1 : MDifferentiableAt (𝓡 E.dim) (𝓡 E.dim) dc.symm (dc x) :=
            (contMDiffOn_symm_of_mem_maximalAtlas hsub.domChart_mem_maximalAtlas).mdifferentiableOn
              (by simp) |>.mdifferentiableAt (dc.open_target.mem_nhds (dc.map_source hx_dc))
          have hmd2 : MDifferentiableAt (𝓡 E.dim) (𝓡 E.dim) (extChartAt (𝓡 E.dim) x₀) (dc.symm (dc x)):=by
            rw [dc.left_inv hx_dc]
            exact mdifferentiableAt_extChartAt hx_cE
          have hcomp:=(mfderiv_comp (dc x) hmd2 hmd1).symm
          have heq_f : mfderiv (𝓡 E.dim) (𝓡 E.dim) (extChartAt (𝓡 E.dim) x₀∘dc.symm) (dc x) =
              fderiv ℝ (cE∘dc.symm) (dc x):=by
            rw [mfderiv_eq_fderiv];rfl
          rw [dc.left_inv hx_dc] at hcomp
          have happ:=congrArg (fun L=>L (vDom x)) (hcomp.trans heq_f)
          exact happ
        have hmem_src : (⟨x,s_loc x⟩ : TangentBundle (𝓡 E.dim) E.space)∈triv.source:=by
          rw [TangentBundle.trivializationAt_source];exact hx_cE
        show (⟨x,s_loc x⟩ : TangentBundle (𝓡 E.dim) E.space) =
          triv.toOpenPartialHomeomorph.symm (x,fibCoord x)
        rw [← htriv_eq]
        exact (triv.toOpenPartialHomeomorph.left_inv hmem_src).symm
      · intro x hx
        have hqx_cF : q x∈cF.source:=hx.2.2
        have hqx_cc : q x∈cc.source:=hx.2.1
        have hx_dc : x∈dc.source:=hx.1.1
        simp only [t,hqx_cF,↓reduceIte]
        show mfderiv (𝓡 E.dim) (𝓡 F.dim) (cF∘q) x (s_loc x)=χ (q x)•ej
        have hmd_dc_symm : MDifferentiableAt (𝓡 E.dim) (𝓡 E.dim) dc.symm (dc x) :=
          (contMDiffOn_symm_of_mem_maximalAtlas hsub.domChart_mem_maximalAtlas).mdifferentiableOn
            (by simp) |>.mdifferentiableAt (dc.open_target.mem_nhds (dc.map_source hx_dc))
        have hmd_q : MDifferentiableAt (𝓡 E.dim) (𝓡 F.dim) q x :=
          hq.contMDiff.mdifferentiable (by simp) x
        have hmd_cF : MDifferentiableAt (𝓡 F.dim) (𝓡 F.dim) cF (q x) :=
          (contMDiffOn_chart (I:=𝓡 F.dim) (x:=y₀) (n:=∞)).mdifferentiableOn (by simp)
            |>.mdifferentiableAt (cF.open_source.mem_nhds hqx_cF)
        have hmd_cc : MDifferentiableAt (𝓡 F.dim) (𝓡 F.dim) cc (q x) :=
          (contMDiffOn_of_mem_maximalAtlas hsub.codChart_mem_maximalAtlas).mdifferentiableOn
            (by simp) |>.mdifferentiableAt (cc.open_source.mem_nhds hqx_cc)
        have hmd_cc_symm : MDifferentiableAt (𝓡 F.dim) (𝓡 F.dim) cc.symm (cc (q x)) :=
          (contMDiffOn_symm_of_mem_maximalAtlas hsub.codChart_mem_maximalAtlas).mdifferentiableOn
            (by simp) |>.mdifferentiableAt (cc.open_target.mem_nhds (cc.map_source hqx_cc))
        let Lwritten : EuclideanSpace ℝ (Fin E.dim) →L[ℝ] EuclideanSpace ℝ (Fin F.dim) :=
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin F.dim)) hsub.complement).comp
            (eqv : EuclideanSpace ℝ (Fin E.dim) →L[ℝ] _)
        have hwritten : ∀ᶠ u in nhds (dc x),(cc∘q∘dc.symm) u=Lwritten u:=by
          filter_upwards [dc.open_target.mem_nhds (dc.map_source hx_dc)] with u hu
          have h1:=hsub.writtenInCharts (by simpa [OpenPartialHomeomorph.extend_target] using hu)
          simpa [Lwritten,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm] using h1
        have hder_written : HasFDerivAt (cc∘q∘dc.symm) Lwritten (dc x) :=
          Lwritten.hasFDerivAt.congr_of_eventuallyEq hwritten
        have hcc_q_val : mfderiv (𝓡 E.dim) (𝓡 F.dim) (cc∘q) x (s_loc x)=wVec x:=by
          have h1:=mfderiv_comp (dc x) (by rw [dc.left_inv hx_dc];exact hmd_cc.comp x hmd_q) hmd_dc_symm
          rw [dc.left_inv hx_dc] at h1
          have h2 : mfderiv (𝓡 E.dim) (𝓡 F.dim) ((cc∘q)∘dc.symm) (dc x) =
              fderiv ℝ (cc∘q∘dc.symm) (dc x):=mfderiv_eq_fderiv
          change ((mfderiv (𝓡 E.dim) (𝓡 F.dim) (cc∘q) x).comp
            (mfderiv (𝓡 E.dim) (𝓡 E.dim) dc.symm (dc x))) (vDom x)=wVec x
          rw [← h1,h2,hder_written.fderiv]
          change ((eqv (eqv.symm (wVec x,0)))).1=wVec x
          simp
        have hev_cF : ∀ᶠ z in nhds x,(cF∘q) z=((cF∘cc.symm)∘(cc∘q)) z:=by
          filter_upwards [(cc.open_source.preimage hq.contMDiff.continuous).mem_nhds hqx_cc] with z hz
          simp [cc.left_inv hz]
        have hmf_cF_eq : mfderiv (𝓡 E.dim) (𝓡 F.dim) (cF∘q) x (s_loc x) =
            fderiv ℝ (cF∘cc.symm) (cc (q x)) (mfderiv (𝓡 E.dim) (𝓡 F.dim) (cc∘q) x (s_loc x)):=by
          have hmd_cF' : MDifferentiableAt (𝓡 F.dim) (𝓡 F.dim) cF (cc.symm (cc (q x))):=by
            rw [cc.left_inv hqx_cc];exact hmd_cF
          have hmd_cFcc : MDifferentiableAt (𝓡 F.dim) (𝓡 F.dim) (cF∘cc.symm) (cc (q x)) :=
            hmd_cF'.comp (cc (q x)) hmd_cc_symm
          have hcomp_mf : HasMFDerivAt (𝓡 E.dim) (𝓡 F.dim) ((cF∘cc.symm)∘cc∘q) x
              ((mfderiv (𝓡 F.dim) (𝓡 F.dim) (cF∘cc.symm) (cc (q x))).comp
                (mfderiv (𝓡 E.dim) (𝓡 F.dim) (cc∘q) x)) :=
            hmd_cFcc.hasMFDerivAt.comp x (hmd_cc.comp x hmd_q).hasMFDerivAt
          have hmf_eq : mfderiv (𝓡 E.dim) (𝓡 F.dim) (cF∘q) x =
              (mfderiv (𝓡 F.dim) (𝓡 F.dim) (cF∘cc.symm) (cc (q x))).comp
                (mfderiv (𝓡 E.dim) (𝓡 F.dim) (cc∘q) x) :=
            (hcomp_mf.congr_of_eventuallyEq hev_cF).mfderiv
          have hfeq : mfderiv (𝓡 F.dim) (𝓡 F.dim) (cF∘cc.symm) (cc (q x)) =
              fderiv ℝ (cF∘cc.symm) (cc (q x)):=mfderiv_eq_fderiv
          have hstep1 : mfderiv (𝓡 E.dim) (𝓡 F.dim) (cF∘q) x (s_loc x) =
              mfderiv (𝓡 F.dim) (𝓡 F.dim) (cF∘cc.symm) (cc (q x))
                (mfderiv (𝓡 E.dim) (𝓡 F.dim) (cc∘q) x (s_loc x)) :=
            congrArg (fun L=>L (s_loc x)) hmf_eq
          have hstep2 : mfderiv (𝓡 F.dim) (𝓡 F.dim) (cF∘cc.symm) (cc (q x))
                (mfderiv (𝓡 E.dim) (𝓡 F.dim) (cc∘q) x (s_loc x)) =
              fderiv ℝ (cF∘cc.symm) (cc (q x))
                (mfderiv (𝓡 E.dim) (𝓡 F.dim) (cc∘q) x (s_loc x)) :=
            congrArg (fun L : EuclideanSpace ℝ (Fin F.dim) →L[ℝ] EuclideanSpace ℝ (Fin F.dim) =>
              L (mfderiv (𝓡 E.dim) (𝓡 F.dim) (cc∘q) x (s_loc x))) hfeq
          exact hstep1.trans hstep2
        rw [hmf_cF_eq,hcc_q_val]
        have hev_id : ∀ᶠ w in nhds (cF (q x)),((cF∘cc.symm)∘(cc∘cF.symm)) w=w:=by
          have hmemV : cF (q x)∈Vtrans :=
            ⟨cF.map_source hqx_cF,by simpa [cF.left_inv hqx_cF] using hqx_cc⟩
          filter_upwards [hVtrans_open.mem_nhds hmemV] with w hw
          simp [cc.left_inv hw.2,cF.right_inv hw.1]
        have hd1 : DifferentiableAt ℝ (cc∘cF.symm) (cF (q x)) :=
          (hcc_cF_cd.differentiableOn (by simp)).differentiableAt
            (hVtrans_open.mem_nhds ⟨cF.map_source hqx_cF,by simpa [cF.left_inv hqx_cF] using hqx_cc⟩)
        have hd2 : DifferentiableAt ℝ (cF∘cc.symm) (cc (q x)):=by
          have hU2 : IsOpen (cc.target ∩ cc.symm ⁻¹' cF.source) :=
            cc.continuousOn_symm.isOpen_inter_preimage cc.open_target cF.open_source
          have hcd2 : ContDiffOn ℝ ∞ (cF∘cc.symm) (cc.target ∩ cc.symm ⁻¹' cF.source):=by
            have h1 : ContMDiffOn (𝓡 F.dim) (𝓡 F.dim) ∞ cc.symm (cc.target ∩ cc.symm ⁻¹' cF.source) :=
              (contMDiffOn_symm_of_mem_maximalAtlas hsub.codChart_mem_maximalAtlas).mono inter_subset_left
            have h2:=contMDiffOn_chart.comp h1 (fun _ hu=>hu.2)
            rwa [contMDiffOn_iff_contDiffOn] at h2
          exact (hcd2.differentiableOn (by simp)).differentiableAt
            (hU2.mem_nhds ⟨cc.map_source hqx_cc,by simpa [cc.left_inv hqx_cc] using hqx_cF⟩)
        have hcomp_id : HasFDerivAt ((cF∘cc.symm)∘(cc∘cF.symm))
            ((fderiv ℝ (cF∘cc.symm) (cc (q x))).comp (fderiv ℝ (cc∘cF.symm) (cF (q x))))
            (cF (q x)):=by
          have hd2' : HasFDerivAt (cF∘cc.symm) (fderiv ℝ (cF∘cc.symm) (cc (q x)))
              ((cc∘cF.symm) (cF (q x))):=by
            simp only [Function.comp_apply,cF.left_inv hqx_cF]
            exact hd2.hasFDerivAt
          exact hd2'.comp (cF (q x)) hd1.hasFDerivAt
        have huniq:=hcomp_id.unique ((hasFDerivAt_id (cF (q x))).congr_of_eventuallyEq hev_id)
        exact congrArg (fun L=>L (χ (q x)•ej)) huniq
    ·
      let U : Set E.space:=q ⁻¹' Kᶜ ∩ cE.source
      have hU_open : IsOpen U:=(hK_closed.isOpen_compl.preimage hq.contMDiff.continuous).inter cE.open_source
      refine ⟨U,hU_open.mem_nhds ⟨hqK,mem_chart_source _ x₀⟩,fun _=>0,?_,?_⟩
      · have htriv_inv : ContMDiffOn ((𝓡 E.dim).prod (𝓡 E.dim)) (𝓡 E.dim).tangent ∞
            triv.toOpenPartialHomeomorph.symm triv.target:=triv.contMDiffOn_symm
        have hpair : ContMDiffOn (𝓡 E.dim) ((𝓡 E.dim).prod (𝓡 E.dim)) ∞
            (fun x : E.space=>(x,(0 : EuclideanSpace ℝ (Fin E.dim)))) U :=
          contMDiffOn_id.prodMk contMDiffOn_const
        have hmaps : MapsTo (fun x : E.space=>(x,(0 : EuclideanSpace ℝ (Fin E.dim)))) U triv.target:=by
          intro x hx
          rw [TangentBundle.trivializationAt_target]
          exact ⟨hx.2,Set.mem_univ _⟩
        refine (htriv_inv.comp hpair hmaps).congr ?_
        intro x hx
        have hmem_src : (⟨x,(0 : TangentSpace (𝓡 E.dim) x)⟩ : TangentBundle (𝓡 E.dim) E.space)∈triv.source:=by
          rw [TangentBundle.trivializationAt_source];exact hx.2
        have h0eq : triv ⟨x,(0 : TangentSpace (𝓡 E.dim) x)⟩=(x,(0 : EuclideanSpace ℝ (Fin E.dim))):=by
          refine Prod.ext (triv.coe_fst hmem_src) ?_
          have h1 : (triv ⟨x,(0 : TangentSpace (𝓡 E.dim) x)⟩).2=triv.continuousLinearMapAt ℝ x 0:=by
            rw [Bundle.Trivialization.continuousLinearMapAt_apply,
              Bundle.Trivialization.linearMapAt_def_of_mem _
                (by simpa [triv,TangentBundle.trivializationAt_baseSet] using hx.2)]
            rfl
          rw [h1,map_zero]
        show (⟨x,(0 : TangentSpace (𝓡 E.dim) x)⟩ : TangentBundle (𝓡 E.dim) E.space) =
          triv.toOpenPartialHomeomorph.symm (x,0)
        rw [← h0eq]
        exact (triv.toOpenPartialHomeomorph.left_inv hmem_src).symm
      · intro x hx
        by_cases hxcF : q x∈cF.source
        · simp only [t,hxcF,↓reduceIte]
          show mfderiv (𝓡 E.dim) (𝓡 F.dim) (cF∘q) x 0=χ (q x)•ej
          rw [map_zero,hχ_zero_outside (q x) hx.1,zero_smul]
          rfl
        · simp [t,hxcF]
  obtain ⟨s,hs⟩:=exists_contMDiffSection_forall_mem_convex_of_local (𝓡 E.dim)
    (n:=(⊤ : ℕ∞)) (F_fiber:=EuclideanSpace ℝ (Fin E.dim))
    (TangentSpace (𝓡 E.dim)) t ht_convex ht_local
  refine ⟨fun x=>s x,s.contMDiff,?_⟩
  intro x hx_src hx_ball
  change q x∈cF.source at hx_src
  change cF (q x)∈Metric.ball z₀ R at hx_ball
  have hx : s x∈t x:=hs x
  simp only [t,hx_src,↓reduceIte] at hx
  have hχ1 : χ (q x)=1:=by
    simp only [χ,hx_src,↓reduceIte]
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx_ball)
  change mfderiv (𝓡 E.dim) (𝓡 F.dim) (cF∘q) x (s x)=ej
  rw [show mfderiv (𝓡 E.dim) (𝓡 F.dim) (cF∘q) x (s x)=χ (q x)•ej from hx,hχ1,one_smul]
private lemma eq_of_continuousAt_closure {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] {f g : α → β} {S : Set α} {s : α}
    (hf : ContinuousAt f s) (hg : ContinuousAt g s) (hs : s∈closure S) (heq : EqOn f g S) :
    f s=g s:=by
  by_contra hne
  obtain ⟨U,V,hU,hV,hfs,hgs,hdisj⟩:=t2_separation hne
  have hmem : f ⁻¹' U ∩ g ⁻¹' V∈nhds s :=
    Filter.inter_mem (hf.preimage_mem_nhds (hU.mem_nhds hfs)) (hg.preimage_mem_nhds (hV.mem_nhds hgs))
  obtain ⟨u,⟨huU,huV⟩,huS⟩:=mem_closure_iff_nhds.mp hs _ hmem
  have hfu : f u∈U:=huU
  rw [heq huS] at hfu
  exact Set.disjoint_left.mp hdisj hfu huV
lemma flow_coord_shift {E F : ClosedManifold} {q : E.space → F.space}
    (hq : ContMDiff (𝓡 E.dim) (𝓡 F.dim) ∞ q)
    (y₀ : F.space) (R : ℝ) (j : Fin F.dim)
    (V : (x : E.space) → TangentSpace (𝓡 E.dim) x)
    (hV_lift : ∀ x : E.space,q x∈(chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀).source →
      chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀ (q x) ∈
        Metric.ball (chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀ y₀) R →
      mfderiv (𝓡 E.dim) (𝓡 F.dim)
        (chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀∘q) x (V x) =
          EuclideanSpace.single j (1 : ℝ))
    (Φ : ℝ → E.space → E.space)
    (hΦ0 : ∀ x,Φ 0 x=x)
    (hΦic : ∀ x,IsMIntegralCurve (fun t=>Φ t x) V)
    (hΦcont : ∀ x,Continuous (fun t=>Φ t x))
    (hball_sub : Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀ y₀) R ⊆
      (chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀).target)
    (z : E.space) (hz_src : q z∈(chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀).source)
    (t : ℝ)
    (hseg : ∀ s∈Icc (min 0 t) (max 0 t),
      chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀ (q z)+s•EuclideanSpace.single j (1 : ℝ) ∈
        Metric.ball (chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀ y₀) R) :
    q (Φ t z)∈(chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀).source ∧
      chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀ (q (Φ t z)) =
        chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀ (q z)+t•EuclideanSpace.single j (1 : ℝ):=by
  let cF:=chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀
  let ej : EuclideanSpace ℝ (Fin F.dim):=EuclideanSpace.single j (1 : ℝ)
  let I : Set ℝ:=Icc (min 0 t) (max 0 t)
  have h0I : (0 : ℝ)∈I:=⟨min_le_left _ _,le_max_left _ _⟩
  have htI : t∈I:=⟨min_le_right _ _,le_max_right _ _⟩
  let S : Set ℝ:={ s∈I | q (Φ s z)∈cF.source∧cF (q (Φ s z))=cF (q z)+s•ej }
  have hS_sub : S⊆I:=fun _ hs=>hs.1
  have h0S : (0 : ℝ)∈S:=⟨h0I,by simpa [hΦ0] using hz_src,by simp [hΦ0]⟩
  have hS_closed : IsClosed S:=by
    rw [← closure_subset_iff_isClosed]
    intro s hs
    have hsI : s∈I:=isClosed_Icc.closure_subset (closure_mono hS_sub hs)
    have hlim : cF (q z)+s•ej∈Metric.ball (cF y₀) R:=hseg s hsI
    have hlim_tgt : cF (q z)+s•ej∈cF.target:=hball_sub (Metric.ball_subset_closedBall hlim)
    have h1 : ContinuousAt (fun u=>q (Φ u z)) s:=(hq.continuous.comp (hΦcont z)).continuousAt
    have hline : Continuous (fun u : ℝ=>cF (q z)+u•ej) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h2 : ContinuousAt (fun u=>cF.symm (cF (q z)+u•ej)) s :=
      ContinuousAt.comp (g:=cF.symm) (f:=fun u : ℝ=>cF (q z)+u•ej)
        (cF.continuousOn_symm.continuousAt (cF.open_target.mem_nhds hlim_tgt)) hline.continuousAt
    have heq_on : EqOn (fun u=>q (Φ u z)) (fun u=>cF.symm (cF (q z)+u•ej)) S:=by
      intro u hu
      dsimp only
      rw [← hu.2.2,cF.left_inv hu.2.1]
    have hq_eq : q (Φ s z)=cF.symm (cF (q z)+s•ej) :=
      eq_of_continuousAt_closure h1 h2 hs heq_on
    refine ⟨hsI,?_,?_⟩
    · rw [hq_eq];exact cF.map_target hlim_tgt
    · rw [hq_eq];exact cF.right_inv hlim_tgt
  have hloc : ∀ s₀∈S,∃ δ > 0,I ∩ Ioo (s₀ - δ) (s₀+δ)⊆S:=by
    intro s₀ hs₀
    let V0 : Set F.space:=cF.source ∩ cF ⁻¹' Metric.ball (cF y₀) R
    have hV0_open : IsOpen V0 :=
      cF.continuousOn_toFun.isOpen_inter_preimage cF.open_source Metric.isOpen_ball
    have hqs₀ : q (Φ s₀ z)∈V0:=by
      refine ⟨hs₀.2.1,?_⟩
      show cF (q (Φ s₀ z))∈Metric.ball (cF y₀) R
      rw [hs₀.2.2];exact hseg s₀ hs₀.1
    have hpre_open : IsOpen ((fun u=>q (Φ u z)) ⁻¹' V0) :=
      hV0_open.preimage (hq.continuous.comp (hΦcont z))
    obtain ⟨δ,hδpos,hδsub⟩:=Metric.isOpen_iff.mp hpre_open s₀ hqs₀
    refine ⟨δ,hδpos,fun u hu=>?_⟩
    have hball_u : ∀ w∈Ioo (s₀ - δ) (s₀+δ),q (Φ w z)∈V0:=fun w hw =>
      hδsub (by rw [Metric.mem_ball,Real.dist_eq,abs_lt];exact ⟨by linarith [hw.1],by linarith [hw.2]⟩)
    let g : ℝ → EuclideanSpace ℝ (Fin F.dim):=fun w=>cF (q (Φ w z)) - w•ej
    have hg_deriv : ∀ w∈Ioo (s₀ - δ) (s₀+δ),HasDerivAt g 0 w:=by
      intro w hw
      have hqw : q (Φ w z)∈V0:=hball_u w hw
      have hmd_cFq : MDifferentiableAt (𝓡 E.dim) (𝓡 F.dim) (cF∘q) (Φ w z) :=
        ((contMDiffOn_chart (I:=𝓡 F.dim) (x:=y₀) (n:=∞)).mdifferentiableOn (by simp)
          |>.mdifferentiableAt (cF.open_source.mem_nhds hqw.1)).comp (Φ w z)
          (hq.mdifferentiable (by simp) (Φ w z))
      have hmf:=(hmd_cFq.hasMFDerivAt).comp w (hΦic z w)
      have hval:=hV_lift (Φ w z) hqw.1 hqw.2
      have hmf_eq : HasDerivAt (fun u : ℝ=>cF (q (Φ u z))) ej w:=by
        let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin F.dim) :=
          (mfderiv (𝓡 E.dim) (𝓡 F.dim) (cF∘q) (Φ w z)).comp
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V (Φ w z)))
        have hf1 : HasFDerivAt (fun u : ℝ=>cF (q (Φ u z))) L w :=
          hasMFDerivAt_iff_hasFDerivAt.mp hmf
        have h1 : HasDerivAt (fun u : ℝ=>cF (q (Φ u z))) (L 1) w:=hf1.hasDerivAt
        have h2 : L 1=ej:=by
          show mfderiv (𝓡 E.dim) (𝓡 F.dim) (cF∘q) (Φ w z) ((1 : ℝ)•V (Φ w z))=ej
          rw [one_smul];exact hval
        rwa [h2] at h1
      have hlin : HasDerivAt (fun u : ℝ=>u•ej) ej w:=by
        simpa using (hasDerivAt_id w).smul_const ej
      have hsub : HasDerivAt (fun u : ℝ=>cF (q (Φ u z)) - u•ej) (ej - ej) w :=
        hmf_eq.sub hlin
      simpa [g] using hsub
    have hg_const : g u=g s₀ :=
      (convex_Ioo (s₀ - δ) (s₀+δ)).is_const_of_fderivWithin_eq_zero
        (fun w hw=>(hg_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw=>by
          rw [fderivWithin_of_isOpen isOpen_Ioo hw,(hg_deriv w hw).hasFDerivAt.fderiv]
          ext;simp)
        hu.2 ⟨by linarith,by linarith⟩
    have hu_eq : cF (q (Φ u z))=cF (q z)+u•ej:=by
      have h1 : cF (q (Φ u z)) - u•ej=cF (q (Φ s₀ z)) - s₀•ej:=hg_const
      rw [hs₀.2.2,add_sub_cancel_right] at h1
      exact eq_add_of_sub_eq h1
    exact ⟨hu.1,(hball_u u hu.2).1,hu_eq⟩
  choose δ hδpos hδsub using hloc
  let U : Set ℝ:=⋃ (s₀ : ℝ),⋃ (hs₀ : s₀∈S),Ioo (s₀ - δ s₀ hs₀) (s₀+δ s₀ hs₀)
  have hU_open : IsOpen U:=isOpen_iUnion fun _=>isOpen_iUnion fun _=>isOpen_Ioo
  have hSU : S=I ∩ U:=by
    ext u
    constructor
    · intro hu
      exact ⟨hu.1,Set.mem_iUnion.mpr ⟨u,Set.mem_iUnion.mpr ⟨hu,
        ⟨by linarith [hδpos u hu],by linarith [hδpos u hu]⟩⟩⟩⟩
    · rintro ⟨huI,huU⟩
      obtain ⟨s₀,hs₀⟩:=Set.mem_iUnion.mp huU
      obtain ⟨hs₀S,hu_ball⟩:=Set.mem_iUnion.mp hs₀
      exact hδsub s₀ hs₀S ⟨huI,hu_ball⟩
  have hI_conn : IsConnected I:=isConnected_Icc (le_trans (min_le_left 0 t) (le_max_left 0 t))
  have hS_eq_I : S=I:=by
    by_contra hne
    have hcomp_ne : (I ∩ Sᶜ).Nonempty:=by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      apply hne
      exact Subset.antisymm hS_sub fun u hu=>by
        by_contra huS
        exact Set.eq_empty_iff_forall_notMem.mp hem u ⟨hu,huS⟩
    have hcov : I⊆U ∪ Sᶜ:=fun u hu=>by
      by_cases huS : u∈S
      · left;rw [hSU] at huS;exact huS.2
      · right;exact huS
    have hdisj : I ∩ (U ∩ Sᶜ)=∅:=by
      ext u
      simp only [Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_empty_iff_false,iff_false,not_and]
      intro huI huU huS
      apply huS
      rw [hSU]
      exact ⟨huI,huU⟩
    have h1 : (I ∩ U).Nonempty:=⟨0,by rw [← hSU];exact h0S⟩
    exact absurd (hI_conn.isPreconnected U Sᶜ hU_open hS_closed.isOpen_compl hcov h1 hcomp_ne)
      (by rw [hdisj];exact Set.not_nonempty_empty)
  have htS : t∈S:=by rw [hS_eq_I];exact htI
  exact htS.2
private def flowFwd {d : ℕ} {α : Type} (Φ : Fin d → ℝ → α → α) :
    ℕ → EuclideanSpace ℝ (Fin d) → α → α
  | 0,_,x=>x
  | k+1,v,x=>if h : k < d then Φ ⟨k,h⟩ (v ⟨k,h⟩) (flowFwd Φ k v x) else flowFwd Φ k v x
private def flowBwd {d : ℕ} {α : Type} (Φ : Fin d → ℝ → α → α) :
    ℕ → EuclideanSpace ℝ (Fin d) → α → α
  | 0,_,x=>x
  | k+1,v,x=>if h : k < d then flowBwd Φ k v (Φ ⟨k,h⟩ (-v ⟨k,h⟩) x) else flowBwd Φ k v x
lemma ehresmann_local_transport {E F : ClosedManifold} {q : E.space → F.space}
    (hq : Manifold.IsSubmersion (𝓡 E.dim) (𝓡 F.dim) ∞ q) (y₀ : F.space) :
    ∃ (U : Set F.space) (fwd bwd : F.space → E.space → E.space),
      IsOpen U∧y₀∈U ∧
      ContMDiffOn ((𝓡 F.dim).prod (𝓡 E.dim)) (𝓡 E.dim) ∞ (fun p : F.space × E.space=>fwd p.1 p.2)
        (U ×ˢ Set.univ) ∧
      ContMDiffOn ((𝓡 F.dim).prod (𝓡 E.dim)) (𝓡 E.dim) ∞ (fun p : F.space × E.space=>bwd p.1 p.2)
        (U ×ˢ Set.univ) ∧
      (∀ y∈U,∀ x : E.space,bwd y (fwd y x)=x) ∧
      (∀ y∈U,∀ x : E.space,fwd y (bwd y x)=x) ∧
      (∀ y∈U,∀ x : E.space,q x=y₀ → q (fwd y x)=y) ∧
      (∀ y∈U,∀ e : E.space,q e=y → q (bwd y e)=y₀):=by
  let cF:=chartAt (EuclideanSpace ℝ (Fin F.dim)) y₀
  let z₀ : EuclideanSpace ℝ (Fin F.dim):=cF y₀
  have hz₀ : z₀∈cF.target:=cF.map_source (mem_chart_source _ y₀)
  obtain ⟨R₀,hR₀pos,hR₀sub⟩:=Metric.isOpen_iff.mp cF.open_target z₀ hz₀
  set R:=R₀ / 3 with hR_def
  have hRpos : 0 < R:=by linarith
  have hball_sub : Metric.closedBall z₀ (2 * R)⊆cF.target:=by
    intro w hw
    apply hR₀sub
    rw [Metric.mem_ball];rw [Metric.mem_closedBall] at hw;linarith
  have hball_sub1 : Metric.closedBall z₀ R⊆cF.target:=fun w hw =>
    hball_sub (Metric.closedBall_subset_closedBall (by linarith) hw)
  set ρ:=R / ((F.dim : ℝ)+1) with hρ_def
  have hρpos : 0 < ρ:=div_pos hRpos (by positivity)
  let Cube : Set (EuclideanSpace ℝ (Fin F.dim)) :=
    { w | ∀ j : Fin F.dim,|w j - z₀ j| < ρ }
  have hCube_open : IsOpen Cube:=by
    have h1 : Cube=⋂ j : Fin F.dim,{ w : EuclideanSpace ℝ (Fin F.dim) | |w j - z₀ j| < ρ }:=by
      ext w;simp [Cube]
    rw [h1]
    refine isOpen_iInter_of_finite fun j=>?_
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin F.dim)=>|w j - z₀ j|) :=
      ((PiLp.continuous_apply 2 _ j).sub continuous_const).abs
    exact isOpen_Iio.preimage hcont
  have hCube_sub_ball : Cube⊆Metric.ball z₀ R:=by
    intro w hw
    rw [Metric.mem_ball,dist_eq_norm,EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin F.dim,‖(w - z₀) j‖ ^ 2 ≤ (F.dim : ℝ) * ρ ^ 2:=by
      calc ∑ j : Fin F.dim,‖(w - z₀) j‖ ^ 2
          ≤ ∑ _j : Fin F.dim,ρ ^ 2:=by
            refine Finset.sum_le_sum fun j _=>?_
            have hj : |w j - z₀ j| < ρ:=hw j
            have hnorm : ‖(w - z₀) j‖=|w j - z₀ j|:=Real.norm_eq_abs _
            rw [hnorm]
            nlinarith [abs_nonneg (w j - z₀ j)]
        _=(F.dim : ℝ) * ρ ^ 2:=by simp
    have hlt : (F.dim : ℝ) * ρ ^ 2 < R ^ 2:=by
      have hpos : (0 : ℝ) < (F.dim : ℝ)+1:=by positivity
      have hsq : ρ ^ 2=R ^ 2 / ((F.dim : ℝ)+1) ^ 2:=by rw [hρ_def,div_pow]
      rw [hsq,mul_div_assoc',div_lt_iff₀ (sq_pos_of_pos hpos)]
      have h1 : (F.dim : ℝ) < ((F.dim : ℝ)+1) ^ 2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) F.dim]
      nlinarith [sq_pos_of_pos hRpos]
    calc Real.sqrt (∑ j : Fin F.dim,‖(w - z₀) j‖ ^ 2)
        < Real.sqrt (R ^ 2):=Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)
          (lt_of_le_of_lt hsum hlt)
      _=R:=Real.sqrt_sq (le_of_lt hRpos)
  let U : Set F.space:=cF.source ∩ cF ⁻¹' Cube
  have hU_open : IsOpen U:=cF.continuousOn_toFun.isOpen_inter_preimage cF.open_source hCube_open
  have hy₀_U : y₀∈U:=⟨mem_chart_source _ y₀,fun j=>by simpa [z₀] using hρpos⟩
  choose V hV_smooth hV_lift using fun j : Fin F.dim=>horizontal_lift hq y₀ R hRpos hball_sub j
  choose Φ hΦ_smooth hΦ_0 hΦ_add hΦ_ic using fun j : Fin F.dim =>
    MO20971.ODEFlow.compact_manifold_global_flow E (V j) (hV_smooth j)
  have hflowFwd_smooth : ∀ k : ℕ,ContMDiff ((𝓡 F.dim).prod (𝓡 E.dim)) (𝓡 E.dim) ∞
      (fun p : EuclideanSpace ℝ (Fin F.dim) × E.space=>flowFwd Φ k p.1 p.2):=by
    intro k
    induction k with
    | zero=>exact contMDiff_snd
    | succ k ih =>
      simp only [flowFwd]
      split_ifs with h
      · have hv : ContMDiff ((𝓡 F.dim).prod (𝓡 E.dim)) 𝓘(ℝ,ℝ) ∞
            (fun p : EuclideanSpace ℝ (Fin F.dim) × E.space=>p.1 ⟨k,h⟩):=by
          let L : EuclideanSpace ℝ (Fin F.dim) →L[ℝ] ℝ :=
            PiLp.proj 2 (fun _ : Fin F.dim=>ℝ) ⟨k,h⟩
          have hproj : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin F.dim)=>w ⟨k,h⟩) :=
            L.contDiff
          exact hproj.contMDiff.comp contMDiff_fst
        exact (hΦ_smooth ⟨k,h⟩).comp (hv.prodMk ih)
      · exact ih
  have hflowBwd_smooth : ∀ k : ℕ,ContMDiff ((𝓡 F.dim).prod (𝓡 E.dim)) (𝓡 E.dim) ∞
      (fun p : EuclideanSpace ℝ (Fin F.dim) × E.space=>flowBwd Φ k p.1 p.2):=by
    intro k
    induction k with
    | zero=>exact contMDiff_snd
    | succ k ih =>
      simp only [flowBwd]
      split_ifs with h
      · have hv : ContMDiff ((𝓡 F.dim).prod (𝓡 E.dim)) 𝓘(ℝ,ℝ) ∞
            (fun p : EuclideanSpace ℝ (Fin F.dim) × E.space=>-p.1 ⟨k,h⟩):=by
          let L : EuclideanSpace ℝ (Fin F.dim) →L[ℝ] ℝ :=
            PiLp.proj 2 (fun _ : Fin F.dim=>ℝ) ⟨k,h⟩
          have hproj : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin F.dim)=>-w ⟨k,h⟩) :=
            L.contDiff.neg
          exact hproj.contMDiff.comp contMDiff_fst
        have hstep : ContMDiff ((𝓡 F.dim).prod (𝓡 E.dim)) (𝓡 E.dim) ∞
            (fun p : EuclideanSpace ℝ (Fin F.dim) × E.space=>Φ ⟨k,h⟩ (-p.1 ⟨k,h⟩) p.2) :=
          (hΦ_smooth ⟨k,h⟩).comp (hv.prodMk contMDiff_snd)
        exact ih.comp (contMDiff_fst.prodMk hstep)
      · exact ih
  have hleft_inv : ∀ k v x,flowBwd Φ k v (flowFwd Φ k v x)=x:=by
    intro k v x
    induction k generalizing x with
    | zero=>rfl
    | succ k ih =>
      simp only [flowFwd,flowBwd]
      split_ifs with h
      · rw [← hΦ_add ⟨k,h⟩ (-v ⟨k,h⟩) (v ⟨k,h⟩),neg_add_cancel,hΦ_0]
        exact ih x
      · exact ih x
  have hright_inv : ∀ k v x,flowFwd Φ k v (flowBwd Φ k v x)=x:=by
    intro k v x
    induction k generalizing x with
    | zero=>rfl
    | succ k ih =>
      simp only [flowFwd,flowBwd]
      split_ifs with h
      · rw [ih (Φ ⟨k,h⟩ (-v ⟨k,h⟩) x),← hΦ_add ⟨k,h⟩ (v ⟨k,h⟩) (-v ⟨k,h⟩),
          add_neg_cancel,hΦ_0]
      · exact ih x
  have hfwd_coord : ∀ (k : ℕ),k ≤ F.dim → ∀ (v : EuclideanSpace ℝ (Fin F.dim)),
      (∀ j : Fin F.dim,|v j| < ρ) → ∀ x : E.space,q x=y₀ →
      q (flowFwd Φ k v x)∈cF.source ∧
        ∀ i : Fin F.dim,cF (q (flowFwd Φ k v x)) i=z₀ i+if i.val < k then v i else 0:=by
    intro k hk v hv x hqx
    induction k with
    | zero =>
      refine ⟨by rw [flowFwd,hqx];exact mem_chart_source _ y₀,fun i=>by simp [flowFwd,hqx,z₀]⟩
    | succ k ih =>
      have hk_lt : k < F.dim:=hk
      obtain ⟨hsrc_k,hcoord_k⟩:=ih (Nat.le_of_succ_le hk)
      let j : Fin F.dim:=⟨k,hk_lt⟩
      have hseg : ∀ s∈Icc (min 0 (v j)) (max 0 (v j)),
          cF (q (flowFwd Φ k v x))+s•EuclideanSpace.single j (1 : ℝ)∈Metric.ball z₀ R:=by
        intro s hs
        apply hCube_sub_ball
        intro i
        have hi_coord : (cF (q (flowFwd Φ k v x))+s•EuclideanSpace.single j (1 : ℝ)) i - z₀ i =
            (if i.val < k then v i else 0)+(if i=j then s else 0):=by
          simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,
            hcoord_k i]
          split_ifs<;>ring
        rw [hi_coord]
        by_cases hij : i=j
        · subst hij
          simp only [j,lt_self_iff_false,↓reduceIte,zero_add]
          have hs_abs : |s| ≤ |v j|:=by
            rw [abs_le]
            rcases le_total 0 (v j) with h0 | h0
            · rw [min_eq_left h0,max_eq_right h0] at hs
              rw [abs_of_nonneg h0];exact ⟨by linarith [hs.1],hs.2⟩
            · rw [min_eq_right h0,max_eq_left h0] at hs
              rw [abs_of_nonpos h0];exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
          exact lt_of_le_of_lt hs_abs (hv j)
        · simp only [hij,↓reduceIte,add_zero]
          split_ifs
          · exact hv i
          · simpa using hρpos
      obtain ⟨hsrc',hcoord'⟩:=flow_coord_shift hq.contMDiff y₀ R j (V j) (hV_lift j)
        (Φ j) (hΦ_0 j) (hΦ_ic j)
        (fun w=>(hΦ_smooth j).continuous.comp (continuous_id.prodMk continuous_const))
        hball_sub1 (flowFwd Φ k v x) hsrc_k (v j) hseg
      change cF (q (Φ j (v j) (flowFwd Φ k v x))) =
        cF (q (flowFwd Φ k v x))+v j•EuclideanSpace.single j (1 : ℝ) at hcoord'
      have hstep_eq : flowFwd Φ (k+1) v x=Φ j (v j) (flowFwd Φ k v x):=by
        simp [flowFwd,hk_lt,j]
      rw [hstep_eq]
      refine ⟨hsrc',fun i=>?_⟩
      rw [hcoord']
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,
        hcoord_k i]
      by_cases hij : i=j
      · subst hij;simp [j]
      · have hne : i.val≠k:=fun h=>hij (Fin.ext h)
        have hlt_iff : i.val < k+1↔i.val < k:=by omega
        simp [hij,hlt_iff]
  have hbwd_coord : ∀ (k : ℕ),k ≤ F.dim → ∀ (v : EuclideanSpace ℝ (Fin F.dim)),
      (∀ j : Fin F.dim,|v j| < ρ) → ∀ e : E.space,
      q e∈cF.source →
      (∀ i : Fin F.dim,cF (q e) i=z₀ i+if i.val < k then v i else 0) →
      q (flowBwd Φ k v e)=y₀:=by
    intro k hk v hv
    induction k with
    | zero =>
      intro e hsrc hcoord
      have h1 : cF (q e)=cF y₀:=by
        ext i;simpa [z₀] using hcoord i
      show q e=y₀
      rw [← cF.left_inv hsrc,h1,cF.left_inv (mem_chart_source _ y₀)]
    | succ k ih =>
      intro e hsrc hcoord
      have hk_lt : k < F.dim:=hk
      let j : Fin F.dim:=⟨k,hk_lt⟩
      have hseg : ∀ s∈Icc (min 0 (-v j)) (max 0 (-v j)),
          cF (q e)+s•EuclideanSpace.single j (1 : ℝ)∈Metric.ball z₀ R:=by
        intro s hs
        apply hCube_sub_ball
        intro i
        have hi_coord : (cF (q e)+s•EuclideanSpace.single j (1 : ℝ)) i - z₀ i =
            (if i.val < k+1 then v i else 0)+(if i=j then s else 0):=by
          simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,
            hcoord i]
          split_ifs<;>ring
        rw [hi_coord]
        by_cases hij : i=j
        · subst hij
          simp only [j,Nat.lt_succ_self,↓reduceIte]
          have hvs : |v j+s| ≤ |v j|:=by
            rw [abs_le]
            rcases le_total 0 (v j) with h0 | h0
            · have hneg : -v j ≤ 0:=neg_nonpos.mpr h0
              rw [min_eq_right hneg,max_eq_left hneg] at hs
              rw [abs_of_nonneg h0];exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
            · have hpos : 0 ≤ -v j:=neg_nonneg.mpr h0
              rw [min_eq_left hpos,max_eq_right hpos] at hs
              rw [abs_of_nonpos h0];exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
          exact lt_of_le_of_lt hvs (hv j)
        · simp only [hij,↓reduceIte,add_zero]
          split_ifs
          · exact hv i
          · simpa using hρpos
      obtain ⟨hsrc',hcoord'⟩:=flow_coord_shift hq.contMDiff y₀ R j (V j) (hV_lift j)
        (Φ j) (hΦ_0 j) (hΦ_ic j)
        (fun w=>(hΦ_smooth j).continuous.comp (continuous_id.prodMk continuous_const))
        hball_sub1 e hsrc (-v j) hseg
      change cF (q (Φ j (-v j) e)) =
        cF (q e)+(-v j)•EuclideanSpace.single j (1 : ℝ) at hcoord'
      have hstep_eq : flowBwd Φ (k+1) v e=flowBwd Φ k v (Φ j (-v j) e):=by
        simp [flowBwd,hk_lt,j]
      rw [hstep_eq]
      refine ih (Nat.le_of_succ_le hk) (Φ j (-v j) e) hsrc' fun i=>?_
      rw [hcoord']
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,
        hcoord i]
      by_cases hij : i=j
      · subst hij;simp [j]
      · have hne : i.val≠k:=fun h=>hij (Fin.ext h)
        have hlt_iff : i.val < k+1↔i.val < k:=by omega
        simp [hij,hlt_iff]
  let fwd : F.space → E.space → E.space:=fun y x=>flowFwd Φ F.dim (cF y - z₀) x
  let bwd : F.space → E.space → E.space:=fun y x=>flowBwd Φ F.dim (cF y - z₀) x
  have hcF_sub : ContMDiffOn ((𝓡 F.dim).prod (𝓡 E.dim)) ((𝓡 F.dim).prod (𝓡 E.dim)) ∞
      (fun p : F.space × E.space=>(cF p.1 - z₀,p.2)) (U ×ˢ Set.univ):=by
    have h1 : ContMDiffOn (𝓡 F.dim) (𝓡 F.dim) ∞ (fun y=>cF y - z₀) U :=
      (contMDiffOn_chart.mono inter_subset_left).sub contMDiffOn_const
    exact (h1.comp contMDiffOn_fst (fun _ hp=>hp.1)).prodMk contMDiffOn_snd
  refine ⟨U,fwd,bwd,hU_open,hy₀_U,
    (hflowFwd_smooth F.dim).comp_contMDiffOn hcF_sub,
    (hflowBwd_smooth F.dim).comp_contMDiffOn hcF_sub,
    fun y _ x=>hleft_inv F.dim (cF y - z₀) x,
    fun y _ x=>hright_inv F.dim (cF y - z₀) x,
    ?_,?_⟩
  · intro y hy x hqx
    obtain ⟨hsrc,hcoord⟩:=hfwd_coord F.dim le_rfl (cF y - z₀) hy.2 x hqx
    have h1 : cF (q (fwd y x))=cF y:=by
      ext i
      have hi:=hcoord i
      simp only [i.isLt,↓reduceIte,PiLp.sub_apply] at hi
      simpa using hi
    rw [← cF.left_inv hsrc,h1,cF.left_inv hy.1]
  · intro y hy e hqe
    refine hbwd_coord F.dim le_rfl (cF y - z₀) hy.2 e (by rw [hqe];exact hy.1) fun i=>?_
    simp [hqe,i.isLt]
theorem ehresmann_smoothBundle {B E F : ClosedManifold} {q : E.space → F.space}
    (hcrit : SubmersionCriterion B E F q) : SmoothBundle B E F q:=by
  obtain ⟨honto,hsub,hcomp_fib⟩:=hcrit
  have hModels_clopen : IsClopen { y : F.space | ∃ i : B.space → E.space,ModelsFiber B E F q y i }:=by
    let S : Set F.space:={ y : F.space | ∃ i : B.space → E.space,ModelsFiber B E F q y i }
    have hloc_iff : ∀ y₀ : F.space,∃ U : Set F.space,IsOpen U∧y₀∈U ∧
        ∀ y∈U,(y₀∈S↔y∈S):=by
      intro y₀
      obtain ⟨U,fwd,bwd,hU_open,hy₀_U,hfwd_sm,hbwd_sm,hlb,hrb,hqfwd,hqbwd⟩ :=
        ehresmann_local_transport hsub y₀
      refine ⟨U,hU_open,hy₀_U,fun y hy=>?_⟩
      have hfwd_y : ContMDiff (𝓡 E.dim) (𝓡 E.dim) ∞ (fwd y):=fun x =>
        (hfwd_sm.contMDiffAt ((hU_open.prod isOpen_univ).mem_nhds ⟨hy,Set.mem_univ x⟩)).comp x
          (contMDiffAt_const.prodMk contMDiffAt_id)
      have hbwd_y : ContMDiff (𝓡 E.dim) (𝓡 E.dim) ∞ (bwd y):=fun x =>
        (hbwd_sm.contMDiffAt ((hU_open.prod isOpen_univ).mem_nhds ⟨hy,Set.mem_univ x⟩)).comp x
          (contMDiffAt_const.prodMk contMDiffAt_id)
      let diffeo : Diffeomorph (𝓡 E.dim) (𝓡 E.dim) E.space E.space ∞ :=
        { toFun:=fwd y
          invFun:=bwd y
          left_inv:=hlb y hy
          right_inv:=hrb y hy
          contMDiff_toFun:=hfwd_y
          contMDiff_invFun:=hbwd_y }
      have hcomp_emb : ∀ (g : Diffeomorph (𝓡 E.dim) (𝓡 E.dim) E.space E.space ∞)
          (i : B.space → E.space),
          Manifold.IsSmoothEmbedding (𝓡 B.dim) (𝓡 E.dim) ∞ i →
          Manifold.IsSmoothEmbedding (𝓡 B.dim) (𝓡 E.dim) ∞ (g∘i):=by
        intro g i hi
        refine ⟨?_,g.toHomeomorph.isEmbedding.comp hi.isEmbedding⟩
        obtain ⟨Fc,_,_,himm⟩:=hi.isImmersion
        refine Manifold.IsImmersionOfComplement.isImmersion (F:=Fc) fun b=>?_
        have hia:=himm b
        let codG : OpenPartialHomeomorph E.space (EuclideanSpace ℝ (Fin E.dim)) :=
          g.symm.toHomeomorph.toOpenPartialHomeomorph.trans hia.codChart
        have hcodG_mem : codG∈IsManifold.maximalAtlas (𝓡 E.dim) ∞ E.space :=
          mem_maximalAtlas_of_contMDiffOn codG
            ((contMDiffOn_of_mem_maximalAtlas hia.codChart_mem_maximalAtlas).comp
              g.symm.contMDiff.contMDiffOn (fun _ hx=>hx.2))
            (g.contMDiff.comp_contMDiffOn
              ((contMDiffOn_symm_of_mem_maximalAtlas hia.codChart_mem_maximalAtlas).mono
                (fun _ hy=>hy.1)))
        refine Manifold.IsImmersionAtOfComplement.mk_of_charts hia.equiv hia.domChart codG
          hia.mem_domChart_source ⟨Set.mem_univ _,by simpa using hia.mem_codChart_source⟩
          hia.domChart_mem_maximalAtlas hcodG_mem ?_ ?_
        · intro x hx
          exact ⟨Set.mem_univ _,by simpa using hia.source_subset_preimage_source hx⟩
        · intro v hv
          have h1:=hia.writtenInCharts hv
          simpa [codG,OpenPartialHomeomorph.extend_coe] using h1
      constructor
      · rintro ⟨i,hi_emb,hi_rng⟩
        refine ⟨diffeo∘i,hcomp_emb diffeo i hi_emb,?_⟩
        ext e
        constructor
        · rintro ⟨b,rfl⟩
          have hqi : q (i b)=y₀:=by
            have : i b∈q ⁻¹' {y₀}:=by rw [← hi_rng];exact Set.mem_range_self b
            exact this
          exact hqfwd y hy (i b) hqi
        · intro hqe
          have hqb : q (bwd y e)=y₀:=hqbwd y hy e hqe
          have hmem : bwd y e∈Set.range i:=by rw [hi_rng];exact hqb
          obtain ⟨b,hb⟩:=hmem
          exact ⟨b,by show fwd y (i b)=e;rw [hb,hrb y hy e]⟩
      · rintro ⟨i,hi_emb,hi_rng⟩
        refine ⟨diffeo.symm∘i,hcomp_emb diffeo.symm i hi_emb,?_⟩
        ext e
        constructor
        · rintro ⟨b,rfl⟩
          have hqi : q (i b)=y:=by
            have : i b∈q ⁻¹' {y}:=by rw [← hi_rng];exact Set.mem_range_self b
            exact this
          exact hqbwd y hy (i b) hqi
        · intro hqe
          have hqf : q (fwd y e)=y:=hqfwd y hy e hqe
          have hmem : fwd y e∈Set.range i:=by rw [hi_rng];exact hqf
          obtain ⟨b,hb⟩:=hmem
          exact ⟨b,by show bwd y (i b)=e;rw [hb,hlb y hy e]⟩
    constructor
    · rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
      intro y₀ hy₀
      obtain ⟨U,hU_open,hy₀_U,hiff⟩:=hloc_iff y₀
      exact ⟨U,fun y hy hyS=>hy₀ ((hiff y hy).mpr hyS),hU_open,hy₀_U⟩
    · rw [isOpen_iff_forall_mem_open]
      intro y₀ hy₀
      obtain ⟨U,hU_open,hy₀_U,hiff⟩:=hloc_iff y₀
      exact ⟨U,fun y hy=>(hiff y hy).mp hy₀,hU_open,hy₀_U⟩
  have hall_fib : ∀ y : F.space,∃ i : B.space → E.space,ModelsFiber B E F q y i:=by
    intro x
    obtain ⟨y,hy_cc,i,hi⟩:=hcomp_fib x
    have hconn : IsConnected (connectedComponent x):=isConnected_connectedComponent
    have hdisj : connectedComponent x ⊆
        { z : F.space | ∃ i : B.space → E.space,ModelsFiber B E F q z i }:=by
      by_contra hnot
      rw [Set.not_subset] at hnot
      obtain ⟨w,hw_cc,hw_not⟩:=hnot
      have hcov : connectedComponent x ⊆
          { z | ∃ i,ModelsFiber B E F q z i } ∪ { z | ∃ i,ModelsFiber B E F q z i }ᶜ:=fun z _=>by
        by_cases hz : ∃ i,ModelsFiber B E F q z i
        · exact Or.inl hz
        · exact Or.inr hz
      have h1 : (connectedComponent x ∩ { z | ∃ i,ModelsFiber B E F q z i }).Nonempty :=
        ⟨y,hy_cc,i,hi⟩
      have h2 : (connectedComponent x ∩ { z | ∃ i,ModelsFiber B E F q z i }ᶜ).Nonempty :=
        ⟨w,hw_cc,hw_not⟩
      obtain ⟨z,_,hz1,hz2⟩:=hconn.isPreconnected _ _ hModels_clopen.2
        hModels_clopen.1.isOpen_compl hcov h1 h2
      exact hz2 hz1
    exact hdisj mem_connectedComponent
  have hchart_at : ∀ y₀ : F.space,
      ∃ (U : Set F.space)
        (ch : PartialDiffeomorph (𝓡 E.dim) ((𝓡 F.dim).prod (𝓡 B.dim)) E.space (F.space × B.space) ∞),
        IsOpen U∧y₀∈U∧ch.source=q ⁻¹' U∧ch.target=U ×ˢ Set.univ ∧
        ∀ e : E.space,q e∈U → (ch e).1=q e:=by
    intro y₀
    obtain ⟨U,fwd,bwd,hU_open,hy₀_U,hfwd_sm,hbwd_sm,hlb,hrb,hqfwd,hqbwd⟩ :=
      ehresmann_local_transport hsub y₀
    obtain ⟨i,hi_emb,hi_rng⟩:=hall_fib y₀
    have hB_ne : Nonempty B.space:=by
      obtain ⟨e₀,he₀⟩:=honto y₀
      have hmem : e₀∈Set.range i:=by rw [hi_rng];exact he₀
      obtain ⟨b₀,_⟩:=hmem
      exact ⟨b₀⟩
    have : Nonempty B.space:=hB_ne
    let invI : E.space → B.space:=Function.invFun i
    have hinvI_left : ∀ b : B.space,invI (i b)=b :=
      Function.leftInverse_invFun hi_emb.isEmbedding.injective
    have hinvI_right : ∀ e : E.space,q e=y₀ → i (invI e)=e:=fun e he =>
      Function.invFun_eq (by show e∈Set.range i;rw [hi_rng];exact he)
    have hqi : ∀ b : B.space,q (i b)=y₀:=fun b=>by
      have : i b∈q ⁻¹' {y₀}:=by rw [← hi_rng];exact Set.mem_range_self b
      exact this
    let toF : E.space → F.space × B.space:=fun e=>(q e,invI (bwd (q e) e))
    let invF : F.space × B.space → E.space:=fun p=>fwd p.1 (i p.2)
    have htoF_sm : ContMDiffOn (𝓡 E.dim) ((𝓡 F.dim).prod (𝓡 B.dim)) ∞ toF (q ⁻¹' U):=by
      refine hsub.contMDiff.contMDiffOn.prodMk ?_
      intro e he
      have hopen_src : IsOpen (q ⁻¹' U):=hU_open.preimage hsub.contMDiff.continuous
      let g : E.space → B.space:=fun x=>invI (bwd (q x) x)
      have hig_ev : ∀ᶠ x in nhds e,(i∘g) x=bwd (q x) x:=by
        filter_upwards [hopen_src.mem_nhds he] with x hx
        exact hinvI_right (bwd (q x) x) (hqbwd (q x) hx x rfl)
      have hbwd_q_at : ContMDiffAt (𝓡 E.dim) (𝓡 E.dim) ∞ (fun x=>bwd (q x) x) e :=
        ContMDiffAt.comp (g:=fun p : F.space × E.space=>bwd p.1 p.2)
          (f:=fun x : E.space=>(q x,x)) e
          (hbwd_sm.contMDiffAt ((hU_open.prod isOpen_univ).mem_nhds
            (show (q e,e)∈U ×ˢ Set.univ from ⟨he,Set.mem_univ e⟩)))
          (hsub.contMDiff.contMDiffAt.prodMk contMDiffAt_id)
      have hig_at : ContMDiffAt (𝓡 E.dim) (𝓡 E.dim) ∞ (i∘g) e :=
        hbwd_q_at.congr_of_eventuallyEq hig_ev
      have hg_cont : ContinuousAt g e:=by
        rw [hi_emb.isEmbedding.continuousAt_iff]
        exact hig_at.continuousAt
      have hg_cd : ContMDiffAt (𝓡 E.dim) (𝓡 B.dim) ∞ g e :=
        (ContMDiffAt.iff_comp_isImmersionAt (hi_emb.isImmersion.isImmersionAt (g e))).mpr
          ⟨hg_cont,hig_at⟩
      exact hg_cd.contMDiffWithinAt
    have hinvF_sm : ContMDiffOn ((𝓡 F.dim).prod (𝓡 B.dim)) (𝓡 E.dim) ∞ invF (U ×ˢ Set.univ):=by
      have harg : ContMDiffOn ((𝓡 F.dim).prod (𝓡 B.dim)) ((𝓡 F.dim).prod (𝓡 E.dim)) ∞
          (fun p : F.space × B.space=>(p.1,i p.2)) (U ×ˢ Set.univ) :=
        contMDiffOn_fst.prodMk (hi_emb.contMDiff.comp_contMDiffOn contMDiffOn_snd)
      exact hfwd_sm.comp harg (fun _ hp=>⟨hp.1,Set.mem_univ _⟩)
    let ch : PartialDiffeomorph (𝓡 E.dim) ((𝓡 F.dim).prod (𝓡 B.dim)) E.space (F.space × B.space) ∞ :=
      { toFun:=toF
        invFun:=invF
        source:=q ⁻¹' U
        target:=U ×ˢ Set.univ
        map_source':=fun _ he=>⟨he,Set.mem_univ _⟩
        map_target':=fun p hp=>by
          show q (fwd p.1 (i p.2))∈U
          rw [hqfwd p.1 hp.1 (i p.2) (hqi p.2)]
          exact hp.1
        left_inv':=fun e he=>by
          show fwd (q e) (i (invI (bwd (q e) e)))=e
          rw [hinvI_right (bwd (q e) e) (hqbwd (q e) he e rfl),hrb (q e) he e]
        right_inv':=fun p hp=>by
          have hq1 : q (fwd p.1 (i p.2))=p.1:=hqfwd p.1 hp.1 (i p.2) (hqi p.2)
          refine Prod.ext hq1 ?_
          show invI (bwd (q (fwd p.1 (i p.2))) (fwd p.1 (i p.2)))=p.2
          rw [hq1,hlb p.1 hp.1 (i p.2),hinvI_left]
        open_source:=hU_open.preimage hsub.contMDiff.continuous
        open_target:=hU_open.prod isOpen_univ
        contMDiffOn_toFun:=htoF_sm
        contMDiffOn_invFun:=hinvF_sm }
    exact ⟨U,ch,hU_open,hy₀_U,rfl,rfl,fun _ _=>rfl⟩
  choose U ch hU_open hcov hsrc htgt hover using hchart_at
  exact ⟨⟨honto,U,hU_open,hcov,ch,hsrc,htgt,hover⟩⟩
theorem conjunct1 :
    ∀ (F E B : ClosedManifold) (p : E.space → B.space),SmoothBundle F E B p →
      ((∃ q : E.space → F.space,SmoothBundle B E F q) ↔
       ∃ q : E.space → F.space,SubmersionCriterion B E F q):=by
  intro F E B p _
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q,smoothBundle_to_submersionCriterion hq⟩
  · rintro ⟨q,hq⟩
    exact ⟨q,ehresmann_smoothBundle hq⟩
lemma bundleAtlas_comp_isSubmersion {M X E' : ClosedManifold}
    {r : X.space → M.space} {p : E'.space → X.space}
    (Ar : BundleAtlas M X M r) (Ap : BundleAtlas M E' X p) :
    Manifold.IsSubmersion (𝓡 E'.dim) (𝓡 M.dim) ∞ (r∘p):=by
  refine Manifold.IsSubmersionOfComplement.isSubmersion
    (F:=EuclideanSpace ℝ (Fin M.dim) × EuclideanSpace ℝ (Fin M.dim)) ?_
  intro e
  let x:=p e
  let m:=r x
  have he : e∈(Ap.chart x).source:=by rw [Ap.source];exact Ap.covers x
  have hx : x∈(Ar.chart m).source:=by rw [Ar.source];exact Ar.covers m
  let cM1:=chartAt (EuclideanSpace ℝ (Fin M.dim)) m
  let cM2:=chartAt (EuclideanSpace ℝ (Fin M.dim)) (Ar.chart m x).2
  let cM3:=chartAt (EuclideanSpace ℝ (Fin M.dim)) (Ap.chart x e).2
  let h1 : OpenPartialHomeomorph E'.space (X.space × M.space) :=
    (Ap.chart x).toOpenPartialHomeomorph
  let h2 : OpenPartialHomeomorph (X.space × M.space) ((M.space × M.space) × M.space) :=
    (Ar.chart m).toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl M.space)
  let h3 : OpenPartialHomeomorph ((M.space × M.space) × M.space)
      ((EuclideanSpace ℝ (Fin M.dim) × EuclideanSpace ℝ (Fin M.dim)) × EuclideanSpace ℝ (Fin M.dim)) :=
    (cM1.prod cM2).prod cM3
  let assoc : ((EuclideanSpace ℝ (Fin M.dim) × EuclideanSpace ℝ (Fin M.dim)) ×
      EuclideanSpace ℝ (Fin M.dim)) ≃ₜ
      (EuclideanSpace ℝ (Fin M.dim) ×
        (EuclideanSpace ℝ (Fin M.dim) × EuclideanSpace ℝ (Fin M.dim))) :=
    Homeomorph.prodAssoc _ _ _
  let hE : OpenPartialHomeomorph E'.space
      (EuclideanSpace ℝ (Fin M.dim) ×
        (EuclideanSpace ℝ (Fin M.dim) × EuclideanSpace ℝ (Fin M.dim))) :=
    ((h1.trans h2).trans h3).trans assoc.toOpenPartialHomeomorph
  have hx_eq : (Ap.chart x e).1=x:=Ap.overBase x e (Ap.covers x)
  have hm_eq : (Ar.chart m x).1=m:=Ar.overBase m x (Ar.covers m)
  have he_src : e∈hE.source:=by
    refine ⟨⟨⟨he,?_⟩,?_⟩,Set.mem_univ _⟩
    · show (Ap.chart x e).1∈(Ar.chart m).source∧(Ap.chart x e).2∈Set.univ
      exact ⟨by rw [hx_eq];exact hx,Set.mem_univ _⟩
    · show ((Ar.chart m (Ap.chart x e).1).1∈cM1.source ∧
            (Ar.chart m (Ap.chart x e).1).2∈cM2.source) ∧
            (Ap.chart x e).2∈cM3.source
      rw [hx_eq,hm_eq]
      exact ⟨⟨mem_chart_source _ m,mem_chart_source _ (Ar.chart m x).2⟩,
        mem_chart_source _ (Ap.chart x e).2⟩
  let J:=(𝓡 M.dim).prod ((𝓡 M.dim).prod (𝓡 M.dim))
  have hE_md : ContMDiffOn (𝓡 E'.dim) J ∞ hE hE.source:=by
    have h1_md : ContMDiffOn (𝓡 E'.dim) ((𝓡 X.dim).prod (𝓡 M.dim)) ∞ h1 hE.source :=
      (Ap.chart x).contMDiffOn_toFun.mono (fun _ hz=>hz.1.1.1)
    have h2_md : ContMDiffOn ((𝓡 X.dim).prod (𝓡 M.dim)) (((𝓡 M.dim).prod (𝓡 M.dim)).prod (𝓡 M.dim)) ∞
        h2 h2.source :=
      (Ar.chart m).contMDiffOn_toFun.prodMap contMDiffOn_id
    have h12_md:=h2_md.comp h1_md (fun _ hz=>hz.1.1.2)
    have h3_md : ContMDiffOn (((𝓡 M.dim).prod (𝓡 M.dim)).prod (𝓡 M.dim))
        (((𝓡 M.dim).prod (𝓡 M.dim)).prod (𝓡 M.dim)) ∞ h3 h3.source :=
      ((contMDiffOn_chart (I:=𝓡 M.dim) (x:=m)).prodMap
        (contMDiffOn_chart (I:=𝓡 M.dim) (x:=(Ar.chart m x).2))).prodMap
        (contMDiffOn_chart (I:=𝓡 M.dim) (x:=(Ap.chart x e).2))
    have h123_md:=h3_md.comp h12_md (fun _ hz=>hz.1.2)
    have hassoc_md : ContMDiff (((𝓡 M.dim).prod (𝓡 M.dim)).prod (𝓡 M.dim)) J ∞ assoc :=
      (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
    exact hassoc_md.comp_contMDiffOn h123_md
  have hE_symm_md : ContMDiffOn J (𝓡 E'.dim) ∞ hE.symm hE.target:=by
    have hassoc_s : ContMDiff J (((𝓡 M.dim).prod (𝓡 M.dim)).prod (𝓡 M.dim)) ∞ assoc.symm :=
      (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)
    have h3_s : ContMDiffOn (((𝓡 M.dim).prod (𝓡 M.dim)).prod (𝓡 M.dim))
        (((𝓡 M.dim).prod (𝓡 M.dim)).prod (𝓡 M.dim)) ∞ h3.symm h3.target :=
      ((contMDiffOn_chart_symm (I:=𝓡 M.dim) (x:=m)).prodMap
        (contMDiffOn_chart_symm (I:=𝓡 M.dim) (x:=(Ar.chart m x).2))).prodMap
        (contMDiffOn_chart_symm (I:=𝓡 M.dim) (x:=(Ap.chart x e).2))
    have h2_s : ContMDiffOn (((𝓡 M.dim).prod (𝓡 M.dim)).prod (𝓡 M.dim))
        ((𝓡 X.dim).prod (𝓡 M.dim)) ∞ h2.symm h2.target :=
      (Ar.chart m).contMDiffOn_invFun.prodMap contMDiffOn_id
    have h1_s : ContMDiffOn ((𝓡 X.dim).prod (𝓡 M.dim)) (𝓡 E'.dim) ∞ h1.symm h1.target :=
      (Ap.chart x).contMDiffOn_invFun
    have ha3 : ContMDiffOn J (((𝓡 M.dim).prod (𝓡 M.dim)).prod (𝓡 M.dim)) ∞
        (h3.symm∘assoc.symm) hE.target :=
      h3_s.comp hassoc_s.contMDiffOn (fun _ hw=>hw.2.1)
    have ha32 : ContMDiffOn J ((𝓡 X.dim).prod (𝓡 M.dim)) ∞
        (h2.symm∘h3.symm∘assoc.symm) hE.target :=
      h2_s.comp ha3 (fun _ hw=>hw.2.2.1)
    exact h1_s.comp ha32 (fun _ hw=>hw.2.2.2)
  have hJ_ext : ∀ w : EuclideanSpace ℝ (Fin M.dim) ×
      (EuclideanSpace ℝ (Fin M.dim) × EuclideanSpace ℝ (Fin M.dim)),
      extChartAt J w=PartialEquiv.refl _ :=
    extChartAt_prod_refl (extChartAt_model_space_eq_id ℝ)
      (extChartAt_prod_refl (extChartAt_model_space_eq_id ℝ) (extChartAt_model_space_eq_id ℝ))
  obtain ⟨equiv,hdom_mem⟩:=chart_equiv_of_local_diffeo hJ_ext hE he_src hE_md hE_symm_md
  let domChart:=hE.trans equiv.symm.toHomeomorph.toOpenPartialHomeomorph
  refine Manifold.IsSubmersionAtOfComplement.mk_of_charts equiv domChart cM1
    ⟨he_src,Set.mem_univ _⟩ (mem_chart_source _ m) hdom_mem
    (IsManifold.subset_maximalAtlas (chart_mem_atlas _ m)) ?_ ?_
  · intro z hz
    have hz1 : z∈(Ap.chart x).source:=hz.1.1.1.1
    have hzp : p z∈Ap.U x:=by rwa [Ap.source] at hz1
    have hpz_eq : (Ap.chart x z).1=p z:=Ap.overBase x z hzp
    have hz2 : p z∈(Ar.chart m).source:=by
      have h' : (Ap.chart x z).1∈(Ar.chart m).source:=hz.1.1.1.2.1
      rwa [hpz_eq] at h'
    have hzr : r (p z)∈Ar.U m:=by rwa [Ar.source] at hz2
    have hrz_eq : (Ar.chart m (p z)).1=r (p z):=Ar.overBase m (p z) hzr
    have hz3 : (Ar.chart m (p z)).1∈cM1.source:=by
      have h' : (Ar.chart m (Ap.chart x z).1).1∈cM1.source:=hz.1.1.2.1.1
      rwa [hpz_eq] at h'
    rwa [hrz_eq] at hz3
  · intro v hv
    have hv_tgt : v∈domChart.target:=by simpa [OpenPartialHomeomorph.extend_target] using hv
    have hev : equiv v∈hE.target:=hv_tgt.2
    have hsymm : domChart.symm v=hE.symm (equiv v):=rfl
    have hmem1 : hE.symm (equiv v)∈(Ap.chart x).source:=(hE.map_target hev).1.1.1
    have hmemU1 : p (hE.symm (equiv v))∈Ap.U x:=by rwa [Ap.source] at hmem1
    have hover1 : p (hE.symm (equiv v))=(Ap.chart x (hE.symm (equiv v))).1 :=
      (Ap.overBase x _ hmemU1).symm
    have hri1 : Ap.chart x (hE.symm (equiv v)) =
        h2.symm (h3.symm (assoc.symm (equiv v))):=(Ap.chart x).right_inv hev.2.2.2
    have hmem2 : p (hE.symm (equiv v))∈(Ar.chart m).source:=by
      have h12 : (Ap.chart x (hE.symm (equiv v))).1∈(Ar.chart m).source :=
        (hE.map_target hev).1.1.2.1
      rwa [← hover1] at h12
    have hmemU2 : r (p (hE.symm (equiv v)))∈Ar.U m:=by rwa [Ar.source] at hmem2
    have hover2 : r (p (hE.symm (equiv v)))=(Ar.chart m (p (hE.symm (equiv v)))).1 :=
      (Ar.overBase m _ hmemU2).symm
    have hri2 : Ar.chart m (p (hE.symm (equiv v))) =
        (cM1.prod cM2).symm (assoc.symm (equiv v)).1:=by
      rw [hover1,hri1]
      exact (Ar.chart m).right_inv hev.2.2.1.1
    have hfst : ((cM1.prod cM2).symm (assoc.symm (equiv v)).1).1=cM1.symm (equiv v).1:=rfl
    have hcM1_ri : cM1 (cM1.symm (equiv v).1)=(equiv v).1:=cM1.right_inv hev.2.1.1.1
    show cM1 (r (p (domChart.symm v)))=(equiv v).1
    rw [hsymm,hover2,hri2,hfst,hcM1_ri]
theorem conjunct2 :
    ∀ (M X E' : ClosedManifold) (r : X.space → M.space) (p : E'.space → X.space),
      SmoothBundle M X M r → SmoothBundle M E' X p →
      (SmoothBundle X E' M (r∘p) ↔
        ∀ m : M.space,∃ n∈connectedComponent m,RestrictionHasTypeX M X E' r p n):=by
  intro M X E' r p hr hp
  obtain ⟨Ar⟩:=hr
  obtain ⟨Ap⟩:=hp
  constructor
  · rintro ⟨Arp⟩ m
    refine ⟨m,mem_connectedComponent,?_⟩
    let i : M.space → X.space:=fun z=>(Ar.chart m).symm (m,z)
    let j : X.space → E'.space:=fun x=>(Arp.chart m).symm (m,x)
    let s : X.space → M.space:=fun x=>(Ar.chart m (p (j x))).2
    have hi_model : ModelsFiber M X M r m i:=bundleAtlas_modelsFiber Ar m
    have hj_model : ModelsFiber X E' M (r∘p) m j:=bundleAtlas_modelsFiber Arp m
    have hrm_i : ∀ z : M.space,r (i z)=m:=fun z=>by
      have : i z∈r ⁻¹' {m}:=by rw [← hi_model.2];exact Set.mem_range_self z
      exact this
    have hrpm_j : ∀ x : X.space,(r∘p) (j x)=m:=fun x=>by
      have : j x∈(r∘p) ⁻¹' {m}:=by rw [← hj_model.2];exact Set.mem_range_self x
      exact this
    have hpj_mem : ∀ x : X.space,p (j x)∈(Ar.chart m).source:=by
      intro x
      rw [Ar.source]
      show r (p (j x))∈Ar.U m
      have h1 : r (p (j x))=m:=hrpm_j x
      rw [h1];exact Ar.covers m
    have hpj_eq : p∘j=i∘s:=by
      funext x
      have h1 : r (p (j x))=m:=hrpm_j x
      have hfst : (Ar.chart m (p (j x))).1=m:=by
        rw [Ar.overBase m (p (j x)) (by rw [h1];exact Ar.covers m),h1]
      show p (j x)=(Ar.chart m).symm (m,(Ar.chart m (p (j x))).2)
      have hpair : (m,(Ar.chart m (p (j x))).2)=Ar.chart m (p (j x)):=by
        ext;exact hfst.symm;rfl
      rw [hpair,pd_left_inv (Ar.chart m) (hpj_mem x)]
    have hs_onto : Function.Surjective s:=by
      intro z
      obtain ⟨e,he⟩:=Ap.onto (i z)
      have hrp : (r∘p) e=m:=by show r (p e)=m;rw [he];exact hrm_i z
      have he_rng : e∈Set.range j:=by rw [hj_model.2];exact hrp
      obtain ⟨x,hx⟩:=he_rng
      refine ⟨x,?_⟩
      have hmem : (m,z)∈(Ar.chart m).target:=by rw [Ar.target];exact ⟨Ar.covers m,Set.mem_univ _⟩
      show (Ar.chart m (p (j x))).2=z
      rw [hx,he]
      show (Ar.chart m ((Ar.chart m).symm (m,z))).2=z
      rw [pd_right_inv (Ar.chart m) hmem]
    have hi_sm : ContMDiff (𝓡 M.dim) (𝓡 X.dim) ∞ i:=hi_model.1.contMDiff
    have hj_sm : ContMDiff (𝓡 X.dim) (𝓡 E'.dim) ∞ j:=hj_model.1.contMDiff
    have hp_sm : ContMDiff (𝓡 E'.dim) (𝓡 X.dim) ∞ p:=bundleAtlas_contMDiff Ap
    have hs_sm : ContMDiff (𝓡 X.dim) (𝓡 M.dim) ∞ s:=by
      have h1 : ContMDiff (𝓡 X.dim) ((𝓡 M.dim).prod (𝓡 M.dim)) ∞
          (fun x=>Ar.chart m (p (j x))):=fun x =>
        ((Ar.chart m).contMDiffOn_toFun.contMDiffAt
          ((Ar.chart m).open_source.mem_nhds (hpj_mem x))).comp x
          (hp_sm.comp hj_sm).contMDiffAt
      exact contMDiff_snd.comp h1
    let Us : M.space → Set M.space:=fun z=>i ⁻¹' Ap.U (i z)
    have hUs_open : ∀ z,IsOpen (Us z):=fun z=>(Ap.isOpen (i z)).preimage hi_sm.continuous
    have hUs_cov : ∀ z,z∈Us z:=fun z=>Ap.covers (i z)
    let chs : ∀ z : M.space,
        PartialDiffeomorph (𝓡 X.dim) ((𝓡 M.dim).prod (𝓡 M.dim)) X.space (M.space × M.space) ∞ :=
      fun z =>
        { toFun:=fun x=>(s x,(Ap.chart (i z) (j x)).2)
          invFun:=fun q=>(Arp.chart m ((Ap.chart (i z)).symm (i q.1,q.2))).2
          source:=s ⁻¹' Us z
          target:=Us z ×ˢ Set.univ
          map_source':=fun _ hx=>⟨hx,Set.mem_univ _⟩
          map_target':=fun q hq=>by
            have hq_tgt : (i q.1,q.2)∈(Ap.chart (i z)).target:=by
              rw [Ap.target];exact ⟨hq.1,Set.mem_univ _⟩
            have he_src : (Ap.chart (i z)).symm (i q.1,q.2)∈(Ap.chart (i z)).source :=
              (Ap.chart (i z)).map_target hq_tgt
            have hp_eq : p ((Ap.chart (i z)).symm (i q.1,q.2))=i q.1:=by
              have hU : p ((Ap.chart (i z)).symm (i q.1,q.2))∈Ap.U (i z):=by
                rwa [Ap.source] at he_src
              have ho:=Ap.overBase (i z) _ hU
              rw [pd_right_inv (Ap.chart (i z)) hq_tgt] at ho
              exact ho.symm
            have hrp_eq : (r∘p) ((Ap.chart (i z)).symm (i q.1,q.2))=m:=by
              show r (p _)=m;rw [hp_eq];exact hrm_i q.1
            have he_arp : (Ap.chart (i z)).symm (i q.1,q.2)∈(Arp.chart m).source:=by
              rw [Arp.source];show (r∘p) _∈Arp.U m;rw [hrp_eq];exact Arp.covers m
            have hj_inv : j ((Arp.chart m ((Ap.chart (i z)).symm (i q.1,q.2))).2) =
                (Ap.chart (i z)).symm (i q.1,q.2):=by
              have hfst : (Arp.chart m ((Ap.chart (i z)).symm (i q.1,q.2))).1=m:=by
                rw [Arp.overBase m _ (by rw [hrp_eq];exact Arp.covers m),hrp_eq]
              show (Arp.chart m).symm (m,(Arp.chart m _).2)=_
              have hpair : (m,(Arp.chart m ((Ap.chart (i z)).symm (i q.1,q.2))).2) =
                  Arp.chart m ((Ap.chart (i z)).symm (i q.1,q.2)):=by
                ext;exact hfst.symm;rfl
              rw [hpair,pd_left_inv (Arp.chart m) he_arp]
            show s ((Arp.chart m ((Ap.chart (i z)).symm (i q.1,q.2))).2)∈Us z
            have hs_val : s ((Arp.chart m ((Ap.chart (i z)).symm (i q.1,q.2))).2)=q.1:=by
              show (Ar.chart m (p (j _))).2=q.1
              rw [hj_inv,hp_eq]
              have hmq : (m,q.1)∈(Ar.chart m).target:=by
                rw [Ar.target];exact ⟨Ar.covers m,Set.mem_univ _⟩
              show (Ar.chart m ((Ar.chart m).symm (m,q.1))).2=q.1
              rw [pd_right_inv (Ar.chart m) hmq]
            rw [hs_val];exact hq.1
          left_inv':=fun x hx=>by
            have hpx : p (j x)=i (s x):=congrFun hpj_eq x
            have hjx_src : j x∈(Ap.chart (i z)).source:=by
              rw [Ap.source];show p (j x)∈Ap.U (i z);rw [hpx];exact hx
            have hfst : (Ap.chart (i z) (j x)).1=i (s x):=by
              rw [Ap.overBase (i z) (j x) (by rw [hpx];exact hx),hpx]
            have hli : (Ap.chart (i z)).symm (i (s x),(Ap.chart (i z) (j x)).2)=j x:=by
              have hpair : (i (s x),(Ap.chart (i z) (j x)).2)=Ap.chart (i z) (j x):=by
                ext;exact hfst.symm;rfl
              rw [hpair,pd_left_inv (Ap.chart (i z)) hjx_src]
            show (Arp.chart m ((Ap.chart (i z)).symm (i (s x),(Ap.chart (i z) (j x)).2))).2=x
            rw [hli]
            have hmx : (m,x)∈(Arp.chart m).target:=by
              rw [Arp.target];exact ⟨Arp.covers m,Set.mem_univ _⟩
            show (Arp.chart m ((Arp.chart m).symm (m,x))).2=x
            rw [pd_right_inv (Arp.chart m) hmx]
          right_inv':=fun q hq=>by
            have hq_tgt : (i q.1,q.2)∈(Ap.chart (i z)).target:=by
              rw [Ap.target];exact ⟨hq.1,Set.mem_univ _⟩
            have he_src : (Ap.chart (i z)).symm (i q.1,q.2)∈(Ap.chart (i z)).source :=
              (Ap.chart (i z)).map_target hq_tgt
            have hp_eq : p ((Ap.chart (i z)).symm (i q.1,q.2))=i q.1:=by
              have hU : p ((Ap.chart (i z)).symm (i q.1,q.2))∈Ap.U (i z):=by
                rwa [Ap.source] at he_src
              have ho:=Ap.overBase (i z) _ hU
              rw [pd_right_inv (Ap.chart (i z)) hq_tgt] at ho
              exact ho.symm
            have hrp_eq : (r∘p) ((Ap.chart (i z)).symm (i q.1,q.2))=m:=by
              show r (p _)=m;rw [hp_eq];exact hrm_i q.1
            have he_arp : (Ap.chart (i z)).symm (i q.1,q.2)∈(Arp.chart m).source:=by
              rw [Arp.source];show (r∘p) _∈Arp.U m;rw [hrp_eq];exact Arp.covers m
            have hj_inv : j ((Arp.chart m ((Ap.chart (i z)).symm (i q.1,q.2))).2) =
                (Ap.chart (i z)).symm (i q.1,q.2):=by
              have hfst : (Arp.chart m ((Ap.chart (i z)).symm (i q.1,q.2))).1=m:=by
                rw [Arp.overBase m _ (by rw [hrp_eq];exact Arp.covers m),hrp_eq]
              show (Arp.chart m).symm (m,(Arp.chart m _).2)=_
              have hpair : (m,(Arp.chart m ((Ap.chart (i z)).symm (i q.1,q.2))).2) =
                  Arp.chart m ((Ap.chart (i z)).symm (i q.1,q.2)):=by
                ext;exact hfst.symm;rfl
              rw [hpair,pd_left_inv (Arp.chart m) he_arp]
            refine Prod.ext ?_ ?_
            · show (Ar.chart m (p (j _))).2=q.1
              rw [hj_inv,hp_eq]
              have hmq : (m,q.1)∈(Ar.chart m).target:=by
                rw [Ar.target];exact ⟨Ar.covers m,Set.mem_univ _⟩
              show (Ar.chart m ((Ar.chart m).symm (m,q.1))).2=q.1
              rw [pd_right_inv (Ar.chart m) hmq]
            · show (Ap.chart (i z) (j _)).2=q.2
              rw [hj_inv,pd_right_inv (Ap.chart (i z)) hq_tgt]
          open_source:=(hUs_open z).preimage hs_sm.continuous
          open_target:=(hUs_open z).prod isOpen_univ
          contMDiffOn_toFun:=by
            refine hs_sm.contMDiffOn.prodMk ?_
            have h1 : ContMDiffOn (𝓡 X.dim) ((𝓡 X.dim).prod (𝓡 M.dim)) ∞
                (fun x=>Ap.chart (i z) (j x)) (s ⁻¹' Us z) :=
              (Ap.chart (i z)).contMDiffOn_toFun.comp hj_sm.contMDiffOn (fun x hx=>by
                rw [Ap.source];show p (j x)∈Ap.U (i z)
                have hpx : p (j x)=i (s x):=congrFun hpj_eq x
                rw [hpx];exact hx)
            exact contMDiff_snd.comp_contMDiffOn h1
          contMDiffOn_invFun:=by
            have harg : ContMDiffOn ((𝓡 M.dim).prod (𝓡 M.dim)) ((𝓡 X.dim).prod (𝓡 M.dim)) ∞
                (fun q : M.space × M.space=>(i q.1,q.2)) (Us z ×ˢ Set.univ) :=
              (hi_sm.comp contMDiff_fst).contMDiffOn.prodMk contMDiffOn_snd
            have h1 : ContMDiffOn ((𝓡 M.dim).prod (𝓡 M.dim)) (𝓡 E'.dim) ∞
                (fun q : M.space × M.space=>(Ap.chart (i z)).symm (i q.1,q.2)) (Us z ×ˢ Set.univ) :=
              (Ap.chart (i z)).contMDiffOn_invFun.comp harg (fun _ hq=>by
                rw [Ap.target];exact ⟨hq.1,Set.mem_univ _⟩)
            have h2 : ContMDiffOn ((𝓡 M.dim).prod (𝓡 M.dim)) ((𝓡 M.dim).prod (𝓡 X.dim)) ∞
                (fun q : M.space × M.space=>Arp.chart m ((Ap.chart (i z)).symm (i q.1,q.2)))
                (Us z ×ˢ Set.univ):=by
              refine (Arp.chart m).contMDiffOn_toFun.comp h1 (fun q hq=>?_)
              have hq_tgt : (i q.1,q.2)∈(Ap.chart (i z)).target:=by
                rw [Ap.target];exact ⟨hq.1,Set.mem_univ _⟩
              have he_src : (Ap.chart (i z)).symm (i q.1,q.2)∈(Ap.chart (i z)).source :=
                (Ap.chart (i z)).map_target hq_tgt
              have hp_eq : p ((Ap.chart (i z)).symm (i q.1,q.2))=i q.1:=by
                have hU : p ((Ap.chart (i z)).symm (i q.1,q.2))∈Ap.U (i z):=by
                  rwa [Ap.source] at he_src
                have ho:=Ap.overBase (i z) _ hU
                rw [pd_right_inv (Ap.chart (i z)) hq_tgt] at ho
                exact ho.symm
              rw [Arp.source]
              show r (p _)∈Arp.U m
              rw [hp_eq,hrm_i q.1]
              exact Arp.covers m
            exact contMDiff_snd.comp_contMDiffOn h2 }
    exact ⟨i,j,s,hi_model,hj_model,
      ⟨⟨hs_onto,Us,hUs_open,hUs_cov,chs,fun _=>rfl,fun _=>rfl,fun _ _ _=>rfl⟩⟩,
      hpj_eq⟩
  · intro hrest
    apply ehresmann_smoothBundle
    refine ⟨Ar.onto.comp Ap.onto,bundleAtlas_comp_isSubmersion Ar Ap,fun m=>?_⟩
    obtain ⟨n,hn,i,j,s,_,hj,_,_⟩:=hrest m
    exact ⟨n,hn,j,hj⟩
end MO20971.Ehresmann
end
section
namespace MO20971.Hopf
open scoped Manifold ContDiff Topology
open Set OMA.S_mo_20971
instance instFactFinrankComplex : Fact (Module.finrank ℝ ℂ=1+1) :=
  ⟨by simp [Complex.finrank_real_complex]⟩
instance instFactFinrankR3 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) :=
  ⟨by simp⟩
instance instFactFinrankR4 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))=3+1) :=
  ⟨by simp⟩
instance instContMDiffMulComplex : ContMDiffMul 𝓘(ℝ,ℂ) ∞ ℂ :=
  ⟨MO20971.Ehresmann.contDiff_to_contMDiff_of_refl
    (MO20971.Ehresmann.extChartAt_prod_refl (extChartAt_model_space_eq_id ℝ) (extChartAt_model_space_eq_id ℝ))
    (extChartAt_model_space_eq_id ℝ)
    (contDiff_mul (𝕜:=ℝ) (𝔸:=ℂ))⟩
lemma contMDiffOn_codRestrict_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E=n+1)]
    {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {U : Set M} (hU : IsOpen U) {f : M → E} (hf : ContMDiffOn I 𝓘(ℝ,E) ∞ f U)
    {g : M → Metric.sphere (0 : E) 1} (hg : ∀ x∈U,(g x : E)=f x) :
    ContMDiffOn I (𝓡 n) ∞ g U:=by
  let V : TopologicalSpace.Opens M:=⟨U,hU⟩
  have hfV : ContMDiff I 𝓘(ℝ,E) ∞ (fun x : V=>f x.1):=fun x =>
    (hf.contMDiffAt (hU.mem_nhds x.2)).comp x contMDiff_subtype_val.contMDiffAt
  have hmem : ∀ x : V,f x.1∈Metric.sphere (0 : E) 1:=fun x=>by
    rw [← hg x.1 x.2];exact (g x.1).2
  have hgV : ContMDiff I (𝓡 n) ∞ (fun x : V=>g x.1):=by
    have hcr : ContMDiff I (𝓡 n) ∞ (Set.codRestrict (fun x : V=>f x.1) (Metric.sphere 0 1) hmem) :=
      hfV.codRestrict_sphere (n:=n) hmem
    have heq : (fun x : V=>g x.1)=Set.codRestrict (fun x : V=>f x.1) (Metric.sphere 0 1) hmem:=by
      funext x;exact Subtype.ext (hg x.1 x.2)
    rw [heq];exact hcr
  intro x hx
  have hat : ContMDiffAt I (𝓡 n) ∞ g x :=
    (contMDiffAt_subtype_iff (U:=V) (f:=g) (x:=⟨x,hx⟩)).mp (hgV ⟨x,hx⟩)
  exact hat.contMDiffWithinAt
lemma contMDiff_circle_zpow (k : ℤ) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle=>z ^ k):=by
  induction k using Int.induction_on with
  | zero =>
    simpa using (contMDiff_const (c:=(1 : Circle)))
  | succ n ih =>
    have h1 : (fun z : Circle=>z ^ ((n : ℤ)+1))=(fun z : Circle=>z ^ (n : ℤ) * z):=by
      funext z;rw [zpow_add_one]
    rw [h1]
    exact ih.mul contMDiff_id
  | pred n ih =>
    have h1 : (fun z : Circle=>z ^ (-(n : ℤ) - 1))=(fun z : Circle=>z ^ (-(n : ℤ)) * z⁻¹):=by
      funext z;rw [sub_eq_add_neg,zpow_add,zpow_neg_one]
    rw [h1]
    exact ih.mul contMDiff_id.inv
def cToR2 : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun:=fun z=>WithLp.toLp 2 ![z.re,z.im]
    invFun:=fun v=>Complex.mk (v 0) (v 1)
    left_inv:=fun z=>by apply Complex.ext<;>simp
    right_inv:=fun v=>by
      ext i
      fin_cases i<;>simp
    map_add':=fun z w=>by
      ext i
      fin_cases i<;>simp
    map_smul':=fun r z=>by
      ext i
      fin_cases i<;>simp
    continuous_toFun:=by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2=>ℝ)).comp ?_
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact Complex.continuous_re
      · exact Complex.continuous_im
    continuous_invFun:=by
      have hre : Continuous (fun v : EuclideanSpace ℝ (Fin 2)=>v 0) :=
        PiLp.continuous_apply 2 _ 0
      have him : Continuous (fun v : EuclideanSpace ℝ (Fin 2)=>v 1) :=
        PiLp.continuous_apply 2 _ 1
      have heq : (fun v : EuclideanSpace ℝ (Fin 2)=>Complex.mk (v 0) (v 1)) =
          fun v=>(v 0 : ℂ)+(v 1 : ℂ) * Complex.I:=by
        funext v;apply Complex.ext<;>simp
      rw [heq]
      exact (Complex.continuous_ofReal.comp hre).add
        ((Complex.continuous_ofReal.comp him).mul continuous_const) }
@[simp] lemma cToR2_apply_0 (z : ℂ) : (cToR2 z) 0=z.re:=rfl
@[simp] lemma cToR2_apply_1 (z : ℂ) : (cToR2 z) 1=z.im:=rfl
@[simp] lemma cToR2_symm_re (v : EuclideanSpace ℝ (Fin 2)) : (cToR2.symm v).re=v 0:=rfl
@[simp] lemma cToR2_symm_im (v : EuclideanSpace ℝ (Fin 2)) : (cToR2.symm v).im=v 1:=rfl
lemma contDiff_complex_normSq : ContDiff ℝ ∞ (fun z : ℂ=>Complex.normSq z):=by
  have h : (fun z : ℂ=>Complex.normSq z)=fun z=>z.re * z.re+z.im * z.im:=by
    funext z;simp [Complex.normSq_apply]
  rw [h]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
lemma contDiffOn_complex_norm : ContDiffOn ℝ ∞ (fun z : ℂ=>‖z‖) {z : ℂ | z≠0}:=by
  intro z hz
  have hns : Complex.normSq z≠0:=(Complex.normSq_pos.mpr hz).ne'
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ=>Real.sqrt (Complex.normSq w)) z :=
    contDiff_complex_normSq.contDiffAt.sqrt hns
  have heq : (fun w : ℂ=>Real.sqrt (Complex.normSq w))=fun w=>‖w‖:=by
    funext w;exact (Complex.norm_def w).symm
  rw [heq] at h1
  exact h1.contDiffWithinAt
def unitComplex (w : ℂ) : Circle :=
  if h : w=0 then 1
  else ⟨w / (‖w‖ : ℂ),by
    show w / (‖w‖ : ℂ)∈Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm,norm_div,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg w),div_self (norm_ne_zero_iff.mpr h)]⟩
lemma unitComplex_coe {w : ℂ} (hw : w≠0) : (unitComplex w : ℂ)=w / (‖w‖ : ℂ):=by
  simp [unitComplex,hw]
lemma unitComplex_mul_norm {w : ℂ} (hw : w≠0) : (unitComplex w : ℂ) * (‖w‖ : ℂ)=w:=by
  rw [unitComplex_coe hw,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))]
lemma unitComplex_ofReal_pos {r : ℝ} (hr : 0 < r) : unitComplex (r : ℂ)=1:=by
  apply Subtype.ext
  rw [unitComplex_coe (Complex.ofReal_ne_zero.mpr hr.ne'),Complex.norm_real,
    Real.norm_of_nonneg hr.le,div_self (Complex.ofReal_ne_zero.mpr hr.ne'),Circle.coe_one]
lemma unitComplex_mul {z w : ℂ} (hz : z≠0) (hw : w≠0) :
    unitComplex (z * w)=unitComplex z * unitComplex w:=by
  apply Subtype.ext
  rw [unitComplex_coe (mul_ne_zero hz hw),Circle.coe_mul,unitComplex_coe hz,unitComplex_coe hw,
    norm_mul,Complex.ofReal_mul,mul_div_mul_comm]
lemma unitComplex_circle (u : Circle) : unitComplex (u : ℂ)=u:=by
  apply Subtype.ext
  rw [unitComplex_coe (Circle.coe_ne_zero u),Circle.norm_coe,Complex.ofReal_one,div_one]
lemma unitComplex_star {w : ℂ} (hw : w≠0) : unitComplex (star w)=(unitComplex w)⁻¹:=by
  apply Subtype.ext
  rw [unitComplex_coe (star_ne_zero.mpr hw),Circle.coe_inv_eq_conj,unitComplex_coe hw]
  simp only [Complex.star_def,map_div₀,Complex.conj_ofReal,Complex.norm_conj]
lemma contMDiffOn_unitComplex :
    ContMDiffOn 𝓘(ℝ,ℂ) (𝓡 1) ∞ unitComplex {w : ℂ | w≠0}:=by
  have hopen : IsOpen ({w : ℂ | w≠0} : Set ℂ):=isOpen_ne
  refine contMDiffOn_codRestrict_sphere (E:=ℂ) (n:=1) hopen
    (f:=fun w : ℂ=>w / (‖w‖ : ℂ)) ?_ (fun w hw=>unitComplex_coe hw)
  rw [contMDiffOn_iff_contDiffOn]
  intro w hw
  have hnorm_at : ContDiffAt ℝ ∞ (fun z : ℂ=>(‖z‖ : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w
      (contDiffOn_complex_norm.contDiffAt (hopen.mem_nhds hw))
  have hinv : ContDiffAt ℝ ∞ (fun z : ℂ=>((‖z‖ : ℂ))⁻¹) w :=
    (contDiffAt_inv ℝ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))).comp w hnorm_at
  have hdiv : ContDiffAt ℝ ∞ (fun z : ℂ=>z / (‖z‖ : ℂ)) w:=by
    have heq : (fun z : ℂ=>z / (‖z‖ : ℂ))=fun z=>z * ((‖z‖ : ℂ))⁻¹ :=
      funext fun _=>div_eq_mul_inv _ _
    rw [heq]
    exact contDiffAt_id.mul hinv
  exact hdiv.contDiffWithinAt
abbrev S2Type:=Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
def S2 : ClosedManifold :=
  { dim:=2
    space:=S2Type
    smooth:=inferInstance
    hausdorff:=inferInstance
    countableBase:=inferInstance
    compact:=inferInstance }
def s2Z (p : S2Type) : ℝ:=p.val 0
def s2W (p : S2Type) : ℂ:=Complex.mk (p.val 1) (p.val 2)
lemma s2_normSq_sum (p : S2Type) : s2Z p ^ 2+Complex.normSq (s2W p)=1:=by
  have hnorm : ‖p.val‖=1:=by simp
  have hsq : ‖p.val‖ ^ 2=1:=by rw [hnorm,one_pow]
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _),
    Fin.sum_univ_three] at hsq
  simpa [s2Z,s2W,Complex.normSq_apply,sq,Real.norm_eq_abs,sq_abs,add_assoc] using hsq
def mkS2 (z : ℝ) (w : ℂ) (h : z ^ 2+Complex.normSq w=1) : S2Type :=
  ⟨WithLp.toLp 2 ![z,w.re,w.im],by
    rw [Metric.mem_sphere,dist_zero_right,EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3,‖(WithLp.toLp 2 ![z,w.re,w.im] : EuclideanSpace ℝ (Fin 3)) i‖ ^ 2=1:=by
      rw [Fin.sum_univ_three]
      simpa [Complex.normSq_apply,sq,Real.norm_eq_abs,sq_abs,add_assoc] using h
    rw [hsum,Real.sqrt_one]⟩
@[simp] lemma s2Z_mkS2 (z : ℝ) (w : ℂ) (h : z ^ 2+Complex.normSq w=1) :
    s2Z (mkS2 z w h)=z:=rfl
@[simp] lemma s2W_mkS2 (z : ℝ) (w : ℂ) (h : z ^ 2+Complex.normSq w=1) :
    s2W (mkS2 z w h)=w:=by apply Complex.ext<;>rfl
lemma s2_ext {p q : S2Type} (hz : s2Z p=s2Z q) (hw : s2W p=s2W q) : p=q:=by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hz
  · exact congrArg Complex.re hw
  · exact congrArg Complex.im hw
lemma contMDiff_s2Z : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ s2Z:=by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ:=PiLp.proj 2 (fun _ : Fin 3=>ℝ) 0
  exact L.contDiff.contMDiff.comp contMDiff_coe_sphere
lemma contMDiff_s2W : ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) ∞ s2W:=by
  let L1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ:=PiLp.proj 2 (fun _ : Fin 3=>ℝ) 1
  let L2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ:=PiLp.proj 2 (fun _ : Fin 3=>ℝ) 2
  have h1 : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun p : S2Type=>p.val 1) :=
    L1.contDiff.contMDiff.comp contMDiff_coe_sphere
  have h2 : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun p : S2Type=>p.val 2) :=
    L2.contDiff.contMDiff.comp contMDiff_coe_sphere
  have hpair : ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) ∞
      (fun p : S2Type=>(p.val 1 : ℂ)+(p.val 2 : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.contMDiff.comp h1).add
      ((Complex.ofRealCLM.contDiff.contMDiff.comp h2).mul contMDiff_const)
  have heq : s2W=fun p : S2Type=>(p.val 1 : ℂ)+(p.val 2 : ℂ) * Complex.I:=by
    funext p;apply Complex.ext<;>simp [s2W]
  rw [heq];exact hpair
def UPlus : Set S2Type:={ p | -1 < s2Z p }
def UMinus : Set S2Type:={ p | s2Z p < 1 }
lemma isOpen_UPlus : IsOpen UPlus:=isOpen_Ioi.preimage contMDiff_s2Z.continuous
lemma isOpen_UMinus : IsOpen UMinus:=isOpen_Iio.preimage contMDiff_s2Z.continuous
lemma UPlus_union_UMinus : UPlus ∪ UMinus=Set.univ:=by
  ext p;simp only [mem_union,UPlus,UMinus,mem_ofPred_eq,mem_univ,iff_true]
  by_contra h
  push Not at h
  linarith [h.1,h.2]
lemma s2W_ne_zero_of_inter {p : S2Type} (hp : p∈UPlus ∩ UMinus) : s2W p≠0:=by
  intro h0
  have hs:=s2_normSq_sum p
  rw [h0,map_zero,add_zero] at hs
  have h1 : -1 < s2Z p:=hp.1
  have h2 : s2Z p < 1:=hp.2
  nlinarith
def stPlusC (p : S2Type) : ℂ:=s2W p / ((1+s2Z p : ℝ) : ℂ)
def stMinusC (p : S2Type) : ℂ:=star (s2W p) / ((1 - s2Z p : ℝ) : ℂ)
def stPlusInvC (z : ℂ) : S2Type :=
  mkS2 ((1 - Complex.normSq z) / (1+Complex.normSq z))
    ((2 : ℂ) * z / ((1+Complex.normSq z : ℝ) : ℂ)) (by
      have hd : 1+Complex.normSq z≠0:=by linarith [Complex.normSq_nonneg z]
      rw [map_div₀,map_mul,Complex.normSq_ofNat,Complex.normSq_ofReal]
      field_simp [hd]
      ring)
def stMinusInvC (z : ℂ) : S2Type :=
  mkS2 ((Complex.normSq z - 1) / (1+Complex.normSq z))
    ((2 : ℂ) * star z / ((1+Complex.normSq z : ℝ) : ℂ)) (by
      have hd : 1+Complex.normSq z≠0:=by linarith [Complex.normSq_nonneg z]
      rw [map_div₀,map_mul,Complex.normSq_ofNat,Complex.normSq_ofReal,
        Complex.star_def,Complex.normSq_conj]
      field_simp [hd]
      ring)
lemma stPlusInvC_mem_UPlus (z : ℂ) : stPlusInvC z∈UPlus:=by
  show -1 < (1 - Complex.normSq z) / (1+Complex.normSq z)
  have hd : 0 < 1+Complex.normSq z:=by linarith [Complex.normSq_nonneg z]
  rw [lt_div_iff₀ hd];linarith
lemma stMinusInvC_mem_UMinus (z : ℂ) : stMinusInvC z∈UMinus:=by
  show (Complex.normSq z - 1) / (1+Complex.normSq z) < 1
  have hd : 0 < 1+Complex.normSq z:=by linarith [Complex.normSq_nonneg z]
  rw [div_lt_iff₀ hd];linarith
lemma stPlusC_stPlusInvC (z : ℂ) : stPlusC (stPlusInvC z)=z:=by
  have hd : 1+Complex.normSq z≠0:=by linarith [Complex.normSq_nonneg z]
  have hdC : ((1+Complex.normSq z : ℝ) : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hd
  simp only [stPlusC,stPlusInvC,s2Z_mkS2,s2W_mkS2]
  have h1 : (1 : ℝ)+(1 - Complex.normSq z) / (1+Complex.normSq z) =
      2 / (1+Complex.normSq z):=by field_simp [hd];ring
  rw [h1,Complex.ofReal_div,Complex.ofReal_ofNat]
  field_simp [hdC]
lemma stMinusC_stMinusInvC (z : ℂ) : stMinusC (stMinusInvC z)=z:=by
  have hd : 1+Complex.normSq z≠0:=by linarith [Complex.normSq_nonneg z]
  have hdC : ((1+Complex.normSq z : ℝ) : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hd
  simp only [stMinusC,stMinusInvC,s2Z_mkS2,s2W_mkS2,star_div₀,star_mul',
    Complex.star_def,starRingEnd_self_apply,map_ofNat,Complex.conj_ofReal]
  have h1 : (1 : ℝ) - (Complex.normSq z - 1) / (1+Complex.normSq z) =
      2 / (1+Complex.normSq z):=by field_simp [hd];ring
  rw [h1,Complex.ofReal_div,Complex.ofReal_ofNat]
  field_simp [hdC]
lemma stPlusInvC_stPlusC {p : S2Type} (hp : p∈UPlus) : stPlusInvC (stPlusC p)=p:=by
  have hpos : 0 < 1+s2Z p:=by linarith [show -1 < s2Z p from hp]
  have hne : 1+s2Z p≠0:=hpos.ne'
  have hs:=s2_normSq_sum p
  have hns : Complex.normSq (stPlusC p)=(1 - s2Z p) / (1+s2Z p):=by
    simp only [stPlusC,map_div₀,Complex.normSq_ofReal]
    have hw : Complex.normSq (s2W p)=(1 - s2Z p) * (1+s2Z p):=by nlinarith
    rw [hw];field_simp [hne]
  apply s2_ext
  · simp only [stPlusInvC,s2Z_mkS2,hns]
    field_simp [hne];ring
  · simp only [stPlusInvC,s2W_mkS2]
    rw [hns]
    have hdenom : (1 : ℝ)+(1 - s2Z p) / (1+s2Z p)=2 / (1+s2Z p):=by
      field_simp [hne];ring
    rw [hdenom,Complex.ofReal_div,Complex.ofReal_ofNat,stPlusC]
    have hneC : ((1+s2Z p : ℝ) : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hne
    field_simp [hneC]
lemma stMinusInvC_stMinusC {p : S2Type} (hp : p∈UMinus) : stMinusInvC (stMinusC p)=p:=by
  have hpos : 0 < 1 - s2Z p:=by linarith [show s2Z p < 1 from hp]
  have hne : 1 - s2Z p≠0:=hpos.ne'
  have hs:=s2_normSq_sum p
  have hns : Complex.normSq (stMinusC p)=(1+s2Z p) / (1 - s2Z p):=by
    simp only [stMinusC,map_div₀,Complex.star_def,Complex.normSq_conj,Complex.normSq_ofReal]
    have hw : Complex.normSq (s2W p)=(1 - s2Z p) * (1+s2Z p):=by nlinarith
    rw [hw];field_simp [hne]
  apply s2_ext
  · simp only [stMinusInvC,s2Z_mkS2,hns]
    field_simp [hne];ring
  · simp only [stMinusInvC,s2W_mkS2]
    rw [hns]
    have hdenom : (1 : ℝ)+(1+s2Z p) / (1 - s2Z p)=2 / (1 - s2Z p):=by
      field_simp [hne];ring
    rw [hdenom,Complex.ofReal_div,Complex.ofReal_ofNat,stMinusC]
    simp only [star_div₀,Complex.star_def,starRingEnd_self_apply,Complex.conj_ofReal]
    have hneC : ((1 - s2Z p : ℝ) : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hne
    field_simp [hneC]
lemma stMinusC_stPlusInvC {z : ℂ} (hz : z≠0) : stMinusC (stPlusInvC z)=z⁻¹:=by
  have hd : 1+Complex.normSq z≠0:=by linarith [Complex.normSq_nonneg z]
  have hdC : ((1+Complex.normSq z : ℝ) : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hd
  have hns : Complex.normSq z≠0:=(Complex.normSq_pos.mpr hz).ne'
  have hnsC : (Complex.normSq z : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hns
  simp only [stMinusC,stPlusInvC,s2Z_mkS2,s2W_mkS2,star_div₀,star_mul',Complex.star_def,
    map_ofNat,Complex.conj_ofReal]
  have h1 : (1 : ℝ) - (1 - Complex.normSq z) / (1+Complex.normSq z) =
      2 * Complex.normSq z / (1+Complex.normSq z):=by field_simp [hd];ring
  rw [h1,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hmul : z * (starRingEnd ℂ) z=(Complex.normSq z : ℂ):=Complex.mul_conj z
  field_simp [hdC,hnsC,hz]
  linear_combination hmul
lemma stPlusC_stMinusInvC {z : ℂ} (hz : z≠0) : stPlusC (stMinusInvC z)=z⁻¹:=by
  have hd : 1+Complex.normSq z≠0:=by linarith [Complex.normSq_nonneg z]
  have hdC : ((1+Complex.normSq z : ℝ) : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hd
  have hns : Complex.normSq z≠0:=(Complex.normSq_pos.mpr hz).ne'
  have hnsC : (Complex.normSq z : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hns
  simp only [stPlusC,stMinusInvC,s2Z_mkS2,s2W_mkS2,Complex.star_def]
  have h1 : (1 : ℝ)+(Complex.normSq z - 1) / (1+Complex.normSq z) =
      2 * Complex.normSq z / (1+Complex.normSq z):=by field_simp [hd];ring
  rw [h1,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hmul : z * (starRingEnd ℂ) z=(Complex.normSq z : ℂ):=Complex.mul_conj z
  field_simp [hdC,hnsC,hz]
  linear_combination hmul
lemma contMDiffOn_stPlusC : ContMDiffOn (𝓡 2) 𝓘(ℝ,ℂ) ∞ stPlusC UPlus:=by
  intro p hp
  have hden : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℂ) ∞ (fun q : S2Type=>((1+s2Z q : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp p
      (contMDiffAt_const.add contMDiff_s2Z.contMDiffAt)
  have hne : ((1+s2Z p : ℝ) : ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [show -1 < s2Z p from hp])
  have hinv : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun w : ℂ=>w⁻¹) ((1+s2Z p : ℝ) : ℂ) :=
    (contDiffAt_inv ℝ hne).contMDiffAt
  have hdiv : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℂ) ∞ (fun q : S2Type=>s2W q * (((1+s2Z q : ℝ) : ℂ))⁻¹) p :=
    contMDiff_s2W.contMDiffAt.mul (hinv.comp p hden)
  have heq : stPlusC=fun q : S2Type=>s2W q * (((1+s2Z q : ℝ) : ℂ))⁻¹ :=
    funext fun _=>div_eq_mul_inv _ _
  rw [heq]
  exact hdiv.contMDiffWithinAt
lemma contMDiffOn_stMinusC : ContMDiffOn (𝓡 2) 𝓘(ℝ,ℂ) ∞ stMinusC UMinus:=by
  intro p hp
  have hnum : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℂ) ∞ (fun q : S2Type=>star (s2W q)) p :=
    Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp p contMDiff_s2W.contMDiffAt
  have hden : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℂ) ∞ (fun q : S2Type=>((1 - s2Z q : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp p
      (contMDiffAt_const.sub contMDiff_s2Z.contMDiffAt)
  have hne : ((1 - s2Z p : ℝ) : ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [show s2Z p < 1 from hp])
  have hinv : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun w : ℂ=>w⁻¹) ((1 - s2Z p : ℝ) : ℂ) :=
    (contDiffAt_inv ℝ hne).contMDiffAt
  have hdiv : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℂ) ∞ (fun q : S2Type=>star (s2W q) * (((1 - s2Z q : ℝ) : ℂ))⁻¹) p :=
    hnum.mul (hinv.comp p hden)
  have heq : stMinusC=fun q : S2Type=>star (s2W q) * (((1 - s2Z q : ℝ) : ℂ))⁻¹ :=
    funext fun _=>div_eq_mul_inv _ _
  rw [heq]
  exact hdiv.contMDiffWithinAt
private lemma contDiff_mkR3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f0 f1 f2 : E → ℝ} (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2) :
    ContDiff ℝ ∞ (fun x : E=>(WithLp.toLp 2 ![f0 x,f1 x,f2 x] : EuclideanSpace ℝ (Fin 3))):=by
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3):=(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContDiff ℝ ∞ (fun x : E=>![f0 x,f1 x,f2 x]):=by
    rw [contDiff_pi]
    intro i;fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact e.contDiff.comp hpi
lemma contMDiff_stPlusInvC : ContMDiff 𝓘(ℝ,ℂ) (𝓡 2) ∞ stPlusInvC:=by
  have hd : ∀ z : ℂ,1+Complex.normSq z≠0:=fun z=>by linarith [Complex.normSq_nonneg z]
  have hd_cd : ContDiff ℝ ∞ (fun z : ℂ=>1+Complex.normSq z) :=
    contDiff_const.add contDiff_complex_normSq
  have h0 : ContDiff ℝ ∞ (fun z : ℂ=>(1 - Complex.normSq z) / (1+Complex.normSq z)) :=
    (contDiff_const.sub contDiff_complex_normSq).div hd_cd hd
  have h1 : ContDiff ℝ ∞ (fun z : ℂ=>(2 * z.re) / (1+Complex.normSq z)) :=
    (contDiff_const.mul Complex.reCLM.contDiff).div hd_cd hd
  have h2 : ContDiff ℝ ∞ (fun z : ℂ=>(2 * z.im) / (1+Complex.normSq z)) :=
    (contDiff_const.mul Complex.imCLM.contDiff).div hd_cd hd
  have hvec : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun z : ℂ=>(stPlusInvC z : EuclideanSpace ℝ (Fin 3))):=by
    have heq : (fun z : ℂ=>(stPlusInvC z : EuclideanSpace ℝ (Fin 3))) =
        fun z=>WithLp.toLp 2 ![(1 - Complex.normSq z) / (1+Complex.normSq z),
          (2 * z.re) / (1+Complex.normSq z),(2 * z.im) / (1+Complex.normSq z)]:=by
      funext z;ext i;fin_cases i
      · rfl
      · change ((2 : ℂ) * z / ((1+Complex.normSq z : ℝ) : ℂ)).re=2 * z.re / (1+Complex.normSq z)
        rw [Complex.div_ofReal_re];simp
      · change ((2 : ℂ) * z / ((1+Complex.normSq z : ℝ) : ℂ)).im=2 * z.im / (1+Complex.normSq z)
        rw [Complex.div_ofReal_im];simp
    rw [heq]
    exact (contDiff_mkR3 h0 h1 h2).contMDiff
  exact hvec.codRestrict_sphere (n:=2) (fun z=>(stPlusInvC z).2)
lemma contMDiff_stMinusInvC : ContMDiff 𝓘(ℝ,ℂ) (𝓡 2) ∞ stMinusInvC:=by
  have hd : ∀ z : ℂ,1+Complex.normSq z≠0:=fun z=>by linarith [Complex.normSq_nonneg z]
  have hd_cd : ContDiff ℝ ∞ (fun z : ℂ=>1+Complex.normSq z) :=
    contDiff_const.add contDiff_complex_normSq
  have h0 : ContDiff ℝ ∞ (fun z : ℂ=>(Complex.normSq z - 1) / (1+Complex.normSq z)) :=
    (contDiff_complex_normSq.sub contDiff_const).div hd_cd hd
  have h1 : ContDiff ℝ ∞ (fun z : ℂ=>(2 * z.re) / (1+Complex.normSq z)) :=
    (contDiff_const.mul Complex.reCLM.contDiff).div hd_cd hd
  have h2 : ContDiff ℝ ∞ (fun z : ℂ=>-(2 * z.im) / (1+Complex.normSq z)) :=
    (contDiff_const.mul Complex.imCLM.contDiff).neg.div hd_cd hd
  have hvec : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun z : ℂ=>(stMinusInvC z : EuclideanSpace ℝ (Fin 3))):=by
    have heq : (fun z : ℂ=>(stMinusInvC z : EuclideanSpace ℝ (Fin 3))) =
        fun z=>WithLp.toLp 2 ![(Complex.normSq z - 1) / (1+Complex.normSq z),
          (2 * z.re) / (1+Complex.normSq z),-(2 * z.im) / (1+Complex.normSq z)]:=by
      funext z;ext i;fin_cases i
      · rfl
      · change ((2 : ℂ) * star z / ((1+Complex.normSq z : ℝ) : ℂ)).re=2 * z.re / (1+Complex.normSq z)
        rw [Complex.div_ofReal_re];simp
      · change ((2 : ℂ) * star z / ((1+Complex.normSq z : ℝ) : ℂ)).im=-(2 * z.im) / (1+Complex.normSq z)
        rw [Complex.div_ofReal_im];simp [mul_neg]
    rw [heq]
    exact (contDiff_mkR3 h0 h1 h2).contMDiff
  exact hvec.codRestrict_sphere (n:=2) (fun z=>(stMinusInvC z).2)
def chartPlus : OpenPartialHomeomorph S2Type (EuclideanSpace ℝ (Fin 2)) :=
  { toFun:=fun p=>cToR2 (stPlusC p)
    invFun:=fun v=>stPlusInvC (cToR2.symm v)
    source:=UPlus
    target:=Set.univ
    map_source':=fun _ _=>Set.mem_univ _
    map_target':=fun v _=>stPlusInvC_mem_UPlus (cToR2.symm v)
    left_inv':=fun p hp=>by simp [stPlusInvC_stPlusC hp]
    right_inv':=fun v _=>by simp [stPlusC_stPlusInvC]
    open_source:=isOpen_UPlus
    open_target:=isOpen_univ
    continuousOn_toFun:=cToR2.continuous.comp_continuousOn contMDiffOn_stPlusC.continuousOn
    continuousOn_invFun:=(contMDiff_stPlusInvC.continuous.comp cToR2.symm.continuous).continuousOn }
def chartMinus : OpenPartialHomeomorph S2Type (EuclideanSpace ℝ (Fin 2)) :=
  { toFun:=fun p=>cToR2 (stMinusC p)
    invFun:=fun v=>stMinusInvC (cToR2.symm v)
    source:=UMinus
    target:=Set.univ
    map_source':=fun _ _=>Set.mem_univ _
    map_target':=fun v _=>stMinusInvC_mem_UMinus (cToR2.symm v)
    left_inv':=fun p hp=>by simp [stMinusInvC_stMinusC hp]
    right_inv':=fun v _=>by simp [stMinusC_stMinusInvC]
    open_source:=isOpen_UMinus
    open_target:=isOpen_univ
    continuousOn_toFun:=cToR2.continuous.comp_continuousOn contMDiffOn_stMinusC.continuousOn
    continuousOn_invFun:=(contMDiff_stMinusInvC.continuous.comp cToR2.symm.continuous).continuousOn }
lemma chartPlus_mem_maximalAtlas :
    chartPlus∈IsManifold.maximalAtlas (𝓡 2) ∞ S2Type :=
  MO20971.Ehresmann.mem_maximalAtlas_of_contMDiffOn (E:=S2) chartPlus
    (cToR2.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_stPlusC)
    (contMDiff_stPlusInvC.comp cToR2.symm.contDiff.contMDiff).contMDiffOn
lemma chartMinus_mem_maximalAtlas :
    chartMinus∈IsManifold.maximalAtlas (𝓡 2) ∞ S2Type :=
  MO20971.Ehresmann.mem_maximalAtlas_of_contMDiffOn (E:=S2) chartMinus
    (cToR2.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_stMinusC)
    (contMDiff_stMinusInvC.comp cToR2.symm.contDiff.contMDiff).contMDiffOn
def s2Open : Bool → Set S2Type
  | true=>UPlus
  | false=>UMinus
def s2Chart : Bool → OpenPartialHomeomorph S2Type (EuclideanSpace ℝ (Fin 2))
  | true=>chartPlus
  | false=>chartMinus
lemma isOpen_s2Open (b : Bool) : IsOpen (s2Open b):=by
  cases b
  · exact isOpen_UMinus
  · exact isOpen_UPlus
lemma s2Chart_source (b : Bool) : (s2Chart b).source=s2Open b:=by
  cases b<;>rfl
lemma s2Chart_target (b : Bool) : (s2Chart b).target=Set.univ:=by
  cases b<;>rfl
lemma s2Chart_mem_maximalAtlas (b : Bool) :
    s2Chart b∈IsManifold.maximalAtlas (𝓡 2) ∞ S2Type:=by
  cases b
  · exact chartMinus_mem_maximalAtlas
  · exact chartPlus_mem_maximalAtlas
lemma exists_s2Open_mem (p : S2Type) : ∃ b : Bool,p∈s2Open b:=by
  have h : p∈UPlus ∪ UMinus:=by rw [UPlus_union_UMinus];exact Set.mem_univ p
  rcases h with hp | hp
  · exact ⟨true,hp⟩
  · exact ⟨false,hp⟩
def rotS2 (u : Circle) (p : S2Type) : S2Type :=
  mkS2 (s2Z p) ((u : ℂ) * s2W p) (by
    rw [map_mul,Circle.normSq_coe,one_mul]
    exact s2_normSq_sum p)
@[simp] lemma s2Z_rotS2 (u : Circle) (p : S2Type) : s2Z (rotS2 u p)=s2Z p:=rfl
@[simp] lemma s2W_rotS2 (u : Circle) (p : S2Type) : s2W (rotS2 u p)=(u : ℂ) * s2W p:=by
  simp [rotS2]
lemma rotS2_one (p : S2Type) : rotS2 1 p=p:=by
  apply s2_ext<;>simp [rotS2]
lemma rotS2_mul (u v : Circle) (p : S2Type) : rotS2 (u * v) p=rotS2 u (rotS2 v p):=by
  apply s2_ext
  · rfl
  · simp [rotS2,Circle.coe_mul,mul_assoc]
lemma rotS2_mem_s2Open_iff (b : Bool) (u : Circle) (p : S2Type) :
    rotS2 u p∈s2Open b↔p∈s2Open b:=by
  cases b<;>simp [s2Open,UPlus,UMinus]
lemma stPlusC_rotS2 (u : Circle) (p : S2Type) : stPlusC (rotS2 u p)=(u : ℂ) * stPlusC p:=by
  simp [stPlusC,mul_div_assoc]
lemma stMinusC_rotS2 (u : Circle) (p : S2Type) : stMinusC (rotS2 u p)=(u⁻¹ : Circle) * stMinusC p:=by
  simp only [stMinusC,s2W_rotS2,s2Z_rotS2,star_mul',Complex.star_def,
    ← Circle.coe_inv_eq_conj,mul_div_assoc]
lemma contMDiff_rotS2 :
    ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 2) ∞ (fun x : Circle × S2Type=>rotS2 x.1 x.2):=by
  have hu : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ,ℂ) ∞ (fun x : Circle × S2Type=>(x.1 : ℂ)) :=
    (contMDiff_coe_sphere (E:=ℂ) (n:=1)).comp contMDiff_fst
  have hz : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (fun x : Circle × S2Type=>s2Z x.2) :=
    contMDiff_s2Z.comp contMDiff_snd
  have hw : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ,ℂ) ∞ (fun x : Circle × S2Type=>(x.1 : ℂ) * s2W x.2) :=
    hu.mul (contMDiff_s2W.comp contMDiff_snd)
  have hvec : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : Circle × S2Type=>(rotS2 x.1 x.2 : EuclideanSpace ℝ (Fin 3))):=by
    let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
    have hre : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (fun x : Circle × S2Type=>((x.1 : ℂ) * s2W x.2).re) :=
      Complex.reCLM.contDiff.contMDiff.comp hw
    have him : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (fun x : Circle × S2Type=>((x.1 : ℂ) * s2W x.2).im) :=
      Complex.imCLM.contDiff.contMDiff.comp hw
    have hpi : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ,Fin 3 → ℝ) ∞
        (fun x : Circle × S2Type=>![s2Z x.2,((x.1 : ℂ) * s2W x.2).re,((x.1 : ℂ) * s2W x.2).im]):=by
      rw [contMDiff_pi_space]
      intro i;fin_cases i
      · exact hz
      · exact hre
      · exact him
    exact e.contDiff.contMDiff.comp hpi
  exact hvec.codRestrict_sphere (fun x=>(rotS2 x.1 x.2).2)
def s3Alpha (x : S3) : ℂ:=Complex.mk (x.val 0) (x.val 1)
def s3Beta (x : S3) : ℂ:=Complex.mk (x.val 2) (x.val 3)
lemma s3_normSq_sum (x : S3) : Complex.normSq (s3Alpha x)+Complex.normSq (s3Beta x)=1:=by
  have hnorm : ‖x.val‖=1:=by simp
  have hsq : ‖x.val‖ ^ 2=1:=by rw [hnorm,one_pow]
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _),
    Fin.sum_univ_four] at hsq
  simpa [s3Alpha,s3Beta,Complex.normSq_apply,sq,Real.norm_eq_abs,sq_abs,add_assoc] using hsq
def mkS3 (α β : ℂ) (h : Complex.normSq α+Complex.normSq β=1) : S3 :=
  ⟨WithLp.toLp 2 ![α.re,α.im,β.re,β.im],by
    rw [Metric.mem_sphere,dist_zero_right,EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 4,‖(WithLp.toLp 2 ![α.re,α.im,β.re,β.im] : EuclideanSpace ℝ (Fin 4)) i‖ ^ 2=1:=by
      rw [Fin.sum_univ_four]
      simpa [Complex.normSq_apply,sq,Real.norm_eq_abs,sq_abs,add_assoc] using h
    rw [hsum,Real.sqrt_one]⟩
@[simp] lemma s3Alpha_mkS3 (α β : ℂ) (h : Complex.normSq α+Complex.normSq β=1) :
    s3Alpha (mkS3 α β h)=α:=by apply Complex.ext<;>rfl
@[simp] lemma s3Beta_mkS3 (α β : ℂ) (h : Complex.normSq α+Complex.normSq β=1) :
    s3Beta (mkS3 α β h)=β:=by apply Complex.ext<;>rfl
lemma s3_ext {x y : S3} (hα : s3Alpha x=s3Alpha y) (hβ : s3Beta x=s3Beta y) : x=y:=by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact congrArg Complex.re hα
  · exact congrArg Complex.im hα
  · exact congrArg Complex.re hβ
  · exact congrArg Complex.im hβ
lemma contMDiff_s3Alpha : ContMDiff (𝓡 3) 𝓘(ℝ,ℂ) ∞ s3Alpha:=by
  let L0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ:=PiLp.proj 2 (fun _ : Fin 4=>ℝ) 0
  let L1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ:=PiLp.proj 2 (fun _ : Fin 4=>ℝ) 1
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun x : S3=>x.val 0) :=
    L0.contDiff.contMDiff.comp contMDiff_coe_sphere
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun x : S3=>x.val 1) :=
    L1.contDiff.contMDiff.comp contMDiff_coe_sphere
  have heq : s3Alpha=fun x : S3=>(x.val 0 : ℂ)+(x.val 1 : ℂ) * Complex.I:=by
    funext x;apply Complex.ext<;>simp [s3Alpha]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.contMDiff.comp h0).add
    ((Complex.ofRealCLM.contDiff.contMDiff.comp h1).mul contMDiff_const)
lemma contMDiff_s3Beta : ContMDiff (𝓡 3) 𝓘(ℝ,ℂ) ∞ s3Beta:=by
  let L2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ:=PiLp.proj 2 (fun _ : Fin 4=>ℝ) 2
  let L3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ:=PiLp.proj 2 (fun _ : Fin 4=>ℝ) 3
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun x : S3=>x.val 2) :=
    L2.contDiff.contMDiff.comp contMDiff_coe_sphere
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun x : S3=>x.val 3) :=
    L3.contDiff.contMDiff.comp contMDiff_coe_sphere
  have heq : s3Beta=fun x : S3=>(x.val 2 : ℂ)+(x.val 3 : ℂ) * Complex.I:=by
    funext x;apply Complex.ext<;>simp [s3Beta]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.contMDiff.comp h2).add
    ((Complex.ofRealCLM.contDiff.contMDiff.comp h3).mul contMDiff_const)
def rotS3 (z w : Circle) (x : S3) : S3 :=
  mkS3 ((z : ℂ) * s3Alpha x) ((w : ℂ) * s3Beta x) (by
    rw [map_mul,map_mul,Circle.normSq_coe,Circle.normSq_coe,one_mul,one_mul]
    exact s3_normSq_sum x)
@[simp] lemma s3Alpha_rotS3 (z w : Circle) (x : S3) : s3Alpha (rotS3 z w x)=(z : ℂ) * s3Alpha x:=by
  simp [rotS3]
@[simp] lemma s3Beta_rotS3 (z w : Circle) (x : S3) : s3Beta (rotS3 z w x)=(w : ℂ) * s3Beta x:=by
  simp [rotS3]
lemma rotated_iff_eq_rotS3 (x y : S3) (z w : Circle) : Rotated x y z w↔y=rotS3 z w x:=by
  constructor
  · rintro ⟨h1,h2⟩
    exact s3_ext (by rw [s3Alpha_rotS3];exact h1) (by rw [s3Beta_rotS3];exact h2)
  · rintro rfl
    exact ⟨s3Alpha_rotS3 z w x,s3Beta_rotS3 z w x⟩
lemma rotS3_one (x : S3) : rotS3 1 1 x=x:=by
  apply s3_ext<;>simp
lemma rotS3_mul (z₁ w₁ z₂ w₂ : Circle) (x : S3) :
    rotS3 (z₁ * z₂) (w₁ * w₂) x=rotS3 z₁ w₁ (rotS3 z₂ w₂ x):=by
  apply s3_ext<;>simp [Circle.coe_mul,mul_assoc]
lemma contMDiff_rotS3 :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : (Circle × Circle) × S3=>rotS3 p.1.1 p.1.2 p.2):=by
  have hz : ContMDiff (((𝓡 1).prod (𝓡 1)).prod (𝓡 3)) 𝓘(ℝ,ℂ) ∞
      (fun p : (Circle × Circle) × S3=>(p.1.1 : ℂ)) :=
    (contMDiff_coe_sphere (E:=ℂ) (n:=1)).comp (contMDiff_fst.comp contMDiff_fst)
  have hw : ContMDiff (((𝓡 1).prod (𝓡 1)).prod (𝓡 3)) 𝓘(ℝ,ℂ) ∞
      (fun p : (Circle × Circle) × S3=>(p.1.2 : ℂ)) :=
    (contMDiff_coe_sphere (E:=ℂ) (n:=1)).comp (contMDiff_snd.comp contMDiff_fst)
  have hα:=hz.mul (contMDiff_s3Alpha.comp contMDiff_snd)
  have hβ:=hw.mul (contMDiff_s3Beta.comp contMDiff_snd)
  let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContMDiff (((𝓡 1).prod (𝓡 1)).prod (𝓡 3)) 𝓘(ℝ,Fin 4 → ℝ) ∞
      (fun p : (Circle × Circle) × S3 =>
        ![((p.1.1 : ℂ) * s3Alpha p.2).re,((p.1.1 : ℂ) * s3Alpha p.2).im,
          ((p.1.2 : ℂ) * s3Beta p.2).re,((p.1.2 : ℂ) * s3Beta p.2).im]):=by
    rw [contMDiff_pi_space]
    intro i;fin_cases i
    · exact Complex.reCLM.contDiff.contMDiff.comp hα
    · exact Complex.imCLM.contDiff.contMDiff.comp hα
    · exact Complex.reCLM.contDiff.contMDiff.comp hβ
    · exact Complex.imCLM.contDiff.contMDiff.comp hβ
  have hvec : ContMDiff (((𝓡 1).prod (𝓡 1)).prod (𝓡 3)) 𝓘(ℝ,EuclideanSpace ℝ (Fin 4)) ∞
      (fun p : (Circle × Circle) × S3=>(rotS3 p.1.1 p.1.2 p.2 : EuclideanSpace ℝ (Fin 4))) :=
    e.contDiff.contMDiff.comp hpi
  exact hvec.codRestrict_sphere (fun p=>(rotS3 p.1.1 p.1.2 p.2).2)
def hopf (x : S3) : S2Type :=
  mkS2 (Complex.normSq (s3Alpha x) - Complex.normSq (s3Beta x))
    ((2 : ℂ) * (star (s3Alpha x) * s3Beta x)) (by
      have hs:=s3_normSq_sum x
      rw [map_mul,Complex.normSq_ofNat,map_mul,Complex.star_def,Complex.normSq_conj]
      nlinarith)
@[simp] lemma s2Z_hopf (x : S3) :
    s2Z (hopf x)=Complex.normSq (s3Alpha x) - Complex.normSq (s3Beta x):=rfl
@[simp] lemma s2W_hopf (x : S3) :
    s2W (hopf x)=(2 : ℂ) * (star (s3Alpha x) * s3Beta x):=by simp [hopf]
lemma hopf_rotS3 (v u : Circle) (x : S3) :
    hopf (rotS3 v (u * v) x)=rotS2 u (hopf x):=by
  apply s2_ext
  · simp [map_mul,Circle.normSq_coe]
  · simp only [s2W_hopf,s2W_rotS2,s3Alpha_rotS3,s3Beta_rotS3,Circle.coe_mul,star_mul']
    have hv : star (v : ℂ) * (v : ℂ)=1:=by
      rw [Complex.star_def,← Circle.coe_inv_eq_conj,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one]
    calc (2 : ℂ) * (star (v : ℂ) * star (s3Alpha x) * ((u : ℂ) * (v : ℂ) * s3Beta x))
        = (u : ℂ) * ((2 : ℂ) * (star (s3Alpha x) * s3Beta x)) * (star (v : ℂ) * (v : ℂ)):=by ring
      _=(u : ℂ) * ((2 : ℂ) * (star (s3Alpha x) * s3Beta x)):=by rw [hv,mul_one]
lemma hopf_rotS3_diag (u : Circle) (x : S3) : hopf (rotS3 u u x)=hopf x:=by
  have h:=hopf_rotS3 u 1 x
  simpa [rotS2_one] using h
lemma contMDiff_hopf : ContMDiff (𝓡 3) (𝓡 2) ∞ hopf:=by
  have hα:=contMDiff_s3Alpha
  have hβ:=contMDiff_s3Beta
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun x : S3=>Complex.normSq (s3Alpha x) - Complex.normSq (s3Beta x)) :=
    (contDiff_complex_normSq.contMDiff.comp hα).sub (contDiff_complex_normSq.contMDiff.comp hβ)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ,ℂ) ∞ (fun x : S3=>(2 : ℂ) * (star (s3Alpha x) * s3Beta x)) :=
    contMDiff_const.mul ((Complex.conjCLE.contDiff.contMDiff.comp hα).mul hβ)
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContMDiff (𝓡 3) 𝓘(ℝ,Fin 3 → ℝ) ∞
      (fun x : S3=>![Complex.normSq (s3Alpha x) - Complex.normSq (s3Beta x),
        ((2 : ℂ) * (star (s3Alpha x) * s3Beta x)).re,
        ((2 : ℂ) * (star (s3Alpha x) * s3Beta x)).im]):=by
    rw [contMDiff_pi_space]
    intro i;fin_cases i
    · exact hz
    · exact Complex.reCLM.contDiff.contMDiff.comp hw
    · exact Complex.imCLM.contDiff.contMDiff.comp hw
  have hvec : ContMDiff (𝓡 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : S3=>(hopf x : EuclideanSpace ℝ (Fin 3))) :=
    e.contDiff.contMDiff.comp hpi
  exact hvec.codRestrict_sphere (fun x=>(hopf x).2)
lemma one_add_s2Z_hopf (x : S3) : 1+s2Z (hopf x)=2 * Complex.normSq (s3Alpha x):=by
  have hs:=s3_normSq_sum x;simp only [s2Z_hopf];linarith
lemma one_sub_s2Z_hopf (x : S3) : 1 - s2Z (hopf x)=2 * Complex.normSq (s3Beta x):=by
  have hs:=s3_normSq_sum x;simp only [s2Z_hopf];linarith
lemma hopf_mem_UPlus_iff (x : S3) : hopf x∈UPlus↔s3Alpha x≠0:=by
  simp only [UPlus,mem_ofPred_eq]
  have h:=one_add_s2Z_hopf x
  constructor
  · intro hgt h0
    rw [h0,map_zero,mul_zero] at h
    linarith
  · intro hne
    have hpos : 0 < Complex.normSq (s3Alpha x):=Complex.normSq_pos.mpr hne
    linarith
lemma hopf_mem_UMinus_iff (x : S3) : hopf x∈UMinus↔s3Beta x≠0:=by
  simp only [UMinus,mem_ofPred_eq]
  have h:=one_sub_s2Z_hopf x
  constructor
  · intro hlt h0
    rw [h0,map_zero,mul_zero] at h
    linarith
  · intro hne
    have hpos : 0 < Complex.normSq (s3Beta x):=Complex.normSq_pos.mpr hne
    linarith
lemma stPlusC_hopf {x : S3} (hα : s3Alpha x≠0) :
    stPlusC (hopf x)=s3Beta x / s3Alpha x:=by
  simp only [stPlusC,s2W_hopf,one_add_s2Z_hopf]
  have hns : (Complex.normSq (s3Alpha x) : ℂ)=s3Alpha x * star (s3Alpha x) :=
    (Complex.mul_conj (s3Alpha x)).symm
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,hns]
  have hstar : star (s3Alpha x)≠0:=star_ne_zero.mpr hα
  field_simp [hα,hstar]
lemma stMinusC_hopf {x : S3} (hβ : s3Beta x≠0) :
    stMinusC (hopf x)=s3Alpha x / s3Beta x:=by
  simp only [stMinusC,s2W_hopf,one_sub_s2Z_hopf,star_mul',Complex.star_def,
    starRingEnd_self_apply,map_ofNat]
  have hns : (Complex.normSq (s3Beta x) : ℂ)=s3Beta x * (starRingEnd ℂ) (s3Beta x) :=
    (Complex.mul_conj (s3Beta x)).symm
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,hns]
  have hstar : (starRingEnd ℂ) (s3Beta x)≠0:=star_ne_zero.mpr hβ
  field_simp [hβ,hstar]
def stPlusToS3 (z : ℂ) : S3 :=
  mkS3 ((1 / Real.sqrt (1+Complex.normSq z) : ℝ) : ℂ)
    (z / ((Real.sqrt (1+Complex.normSq z) : ℝ) : ℂ)) (by
      have hd : 0 < 1+Complex.normSq z:=by linarith [Complex.normSq_nonneg z]
      have hsq : Real.sqrt (1+Complex.normSq z) * Real.sqrt (1+Complex.normSq z) =
          1+Complex.normSq z:=Real.mul_self_sqrt hd.le
      rw [Complex.normSq_ofReal,map_div₀,Complex.normSq_ofReal,div_mul_div_comm,one_mul,hsq]
      field_simp [hd.ne'])
def stMinusToS3 (z : ℂ) : S3 :=
  mkS3 (z / ((Real.sqrt (1+Complex.normSq z) : ℝ) : ℂ))
    ((1 / Real.sqrt (1+Complex.normSq z) : ℝ) : ℂ) (by
      have hd : 0 < 1+Complex.normSq z:=by linarith [Complex.normSq_nonneg z]
      have hsq : Real.sqrt (1+Complex.normSq z) * Real.sqrt (1+Complex.normSq z) =
          1+Complex.normSq z:=Real.mul_self_sqrt hd.le
      rw [Complex.normSq_ofReal,map_div₀,Complex.normSq_ofReal,div_mul_div_comm,one_mul,hsq]
      field_simp [hd.ne'];ring)
lemma hopf_stPlusToS3 (z : ℂ) : hopf (stPlusToS3 z)=stPlusInvC z:=by
  have hd : 0 < 1+Complex.normSq z:=by linarith [Complex.normSq_nonneg z]
  have hspos : 0 < Real.sqrt (1+Complex.normSq z):=Real.sqrt_pos.mpr hd
  apply s2_ext
  · simp only [s2Z_hopf,stPlusToS3,s3Alpha_mkS3,s3Beta_mkS3,stPlusInvC,s2Z_mkS2,
      Complex.normSq_ofReal,map_div₀]
    have hsq : Real.sqrt (1+Complex.normSq z) * Real.sqrt (1+Complex.normSq z) =
        1+Complex.normSq z:=Real.mul_self_sqrt hd.le
    rw [div_mul_div_comm,one_mul,hsq]
    field_simp [hd.ne']
  · simp only [s2W_hopf,stPlusToS3,s3Alpha_mkS3,s3Beta_mkS3,stPlusInvC,s2W_mkS2,
      Complex.star_def,Complex.conj_ofReal]
    have hsq : ((Real.sqrt (1+Complex.normSq z) : ℝ) : ℂ) * ((Real.sqrt (1+Complex.normSq z) : ℝ) : ℂ) =
        ((1+Complex.normSq z : ℝ) : ℂ):=by
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt hd.le]
    rw [Complex.ofReal_div,Complex.ofReal_one]
    have hsC : ((Real.sqrt (1+Complex.normSq z) : ℝ) : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hspos.ne'
    have hdC : ((1+Complex.normSq z : ℝ) : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hd.ne'
    field_simp [hsC,hdC]
    rw [← hsq];ring
lemma hopf_stMinusToS3 (z : ℂ) : hopf (stMinusToS3 z)=stMinusInvC z:=by
  have hd : 0 < 1+Complex.normSq z:=by linarith [Complex.normSq_nonneg z]
  have hspos : 0 < Real.sqrt (1+Complex.normSq z):=Real.sqrt_pos.mpr hd
  apply s2_ext
  · simp only [s2Z_hopf,stMinusToS3,s3Alpha_mkS3,s3Beta_mkS3,stMinusInvC,s2Z_mkS2,
      Complex.normSq_ofReal,map_div₀]
    have hsq : Real.sqrt (1+Complex.normSq z) * Real.sqrt (1+Complex.normSq z) =
        1+Complex.normSq z:=Real.mul_self_sqrt hd.le
    rw [div_mul_div_comm,one_mul,hsq]
    field_simp [hd.ne']
  · simp only [s2W_hopf,stMinusToS3,s3Alpha_mkS3,s3Beta_mkS3,stMinusInvC,s2W_mkS2,
      star_div₀,Complex.star_def,Complex.conj_ofReal]
    have hsq : ((Real.sqrt (1+Complex.normSq z) : ℝ) : ℂ) * ((Real.sqrt (1+Complex.normSq z) : ℝ) : ℂ) =
        ((1+Complex.normSq z : ℝ) : ℂ):=by
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt hd.le]
    rw [Complex.ofReal_div,Complex.ofReal_one]
    have hsC : ((Real.sqrt (1+Complex.normSq z) : ℝ) : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hspos.ne'
    have hdC : ((1+Complex.normSq z : ℝ) : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hd.ne'
    field_simp [hsC,hdC]
    rw [← hsq];ring
private lemma contDiff_sqrt_one_add_normSq :
    ContDiff ℝ ∞ (fun z : ℂ=>Real.sqrt (1+Complex.normSq z)):=by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (contDiff_const.add contDiff_complex_normSq).contDiffAt.sqrt
    (by linarith [Complex.normSq_nonneg z])
lemma contMDiff_stPlusToS3 : ContMDiff 𝓘(ℝ,ℂ) (𝓡 3) ∞ stPlusToS3:=by
  have hs_ne : ∀ z : ℂ,Real.sqrt (1+Complex.normSq z)≠0:=fun z =>
    (Real.sqrt_pos.mpr (by linarith [Complex.normSq_nonneg z])).ne'
  have hs:=contDiff_sqrt_one_add_normSq
  let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContDiff ℝ ∞ (fun z : ℂ =>
      ![1 / Real.sqrt (1+Complex.normSq z),(0 : ℝ),
        z.re / Real.sqrt (1+Complex.normSq z),z.im / Real.sqrt (1+Complex.normSq z)]):=by
    rw [contDiff_pi]
    intro i;fin_cases i
    · exact contDiff_const.div hs hs_ne
    · exact contDiff_const
    · exact Complex.reCLM.contDiff.div hs hs_ne
    · exact Complex.imCLM.contDiff.div hs hs_ne
  have hvec : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 4)) ∞
      (fun z : ℂ=>(stPlusToS3 z : EuclideanSpace ℝ (Fin 4))):=by
    have heq : (fun z : ℂ=>(stPlusToS3 z : EuclideanSpace ℝ (Fin 4))) =
        fun z=>e ![1 / Real.sqrt (1+Complex.normSq z),(0 : ℝ),
          z.re / Real.sqrt (1+Complex.normSq z),z.im / Real.sqrt (1+Complex.normSq z)]:=by
      funext z;ext i;fin_cases i <;>
        simp [stPlusToS3,mkS3,e,Complex.div_ofReal_re,Complex.div_ofReal_im]
    rw [heq];exact (e.contDiff.comp hpi).contMDiff
  exact hvec.codRestrict_sphere (fun z=>(stPlusToS3 z).2)
lemma contMDiff_stMinusToS3 : ContMDiff 𝓘(ℝ,ℂ) (𝓡 3) ∞ stMinusToS3:=by
  have hs_ne : ∀ z : ℂ,Real.sqrt (1+Complex.normSq z)≠0:=fun z =>
    (Real.sqrt_pos.mpr (by linarith [Complex.normSq_nonneg z])).ne'
  have hs:=contDiff_sqrt_one_add_normSq
  let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContDiff ℝ ∞ (fun z : ℂ =>
      ![z.re / Real.sqrt (1+Complex.normSq z),z.im / Real.sqrt (1+Complex.normSq z),
        1 / Real.sqrt (1+Complex.normSq z),(0 : ℝ)]):=by
    rw [contDiff_pi]
    intro i;fin_cases i
    · exact Complex.reCLM.contDiff.div hs hs_ne
    · exact Complex.imCLM.contDiff.div hs hs_ne
    · exact contDiff_const.div hs hs_ne
    · exact contDiff_const
  have hvec : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 4)) ∞
      (fun z : ℂ=>(stMinusToS3 z : EuclideanSpace ℝ (Fin 4))):=by
    have heq : (fun z : ℂ=>(stMinusToS3 z : EuclideanSpace ℝ (Fin 4))) =
        fun z=>e ![z.re / Real.sqrt (1+Complex.normSq z),z.im / Real.sqrt (1+Complex.normSq z),
          1 / Real.sqrt (1+Complex.normSq z),(0 : ℝ)]:=by
      funext z;ext i;fin_cases i <;>
        simp [stMinusToS3,mkS3,e,Complex.div_ofReal_re,Complex.div_ofReal_im]
    rw [heq];exact (e.contDiff.comp hpi).contMDiff
  exact hvec.codRestrict_sphere (fun z=>(stMinusToS3 z).2)
def secPlus (p : S2Type) : S3:=stPlusToS3 (stPlusC p)
def secMinus (p : S2Type) : S3:=stMinusToS3 (stMinusC p)
def gaugePlus (x : S3) : Circle:=unitComplex (s3Alpha x)
def gaugeMinus (x : S3) : Circle:=unitComplex (s3Beta x)
def hopfCocycle (p : S2Type) : Circle:=unitComplex (s2W p)
lemma hopf_secPlus {p : S2Type} (hp : p∈UPlus) : hopf (secPlus p)=p:=by
  rw [secPlus,hopf_stPlusToS3,stPlusInvC_stPlusC hp]
lemma hopf_secMinus {p : S2Type} (hp : p∈UMinus) : hopf (secMinus p)=p:=by
  rw [secMinus,hopf_stMinusToS3,stMinusInvC_stMinusC hp]
lemma contMDiffOn_secPlus : ContMDiffOn (𝓡 2) (𝓡 3) ∞ secPlus UPlus :=
  contMDiff_stPlusToS3.comp_contMDiffOn contMDiffOn_stPlusC
lemma contMDiffOn_secMinus : ContMDiffOn (𝓡 2) (𝓡 3) ∞ secMinus UMinus :=
  contMDiff_stMinusToS3.comp_contMDiffOn contMDiffOn_stMinusC
lemma contMDiffOn_gaugePlus : ContMDiffOn (𝓡 3) (𝓡 1) ∞ gaugePlus (hopf ⁻¹' UPlus) :=
  contMDiffOn_unitComplex.comp contMDiff_s3Alpha.contMDiffOn
    (fun x hx=>(hopf_mem_UPlus_iff x).mp hx)
lemma contMDiffOn_gaugeMinus : ContMDiffOn (𝓡 3) (𝓡 1) ∞ gaugeMinus (hopf ⁻¹' UMinus) :=
  contMDiffOn_unitComplex.comp contMDiff_s3Beta.contMDiffOn
    (fun x hx=>(hopf_mem_UMinus_iff x).mp hx)
lemma contMDiffOn_hopfCocycle : ContMDiffOn (𝓡 2) (𝓡 1) ∞ hopfCocycle (UPlus ∩ UMinus) :=
  contMDiffOn_unitComplex.comp contMDiff_s2W.contMDiffOn (fun _ hp=>s2W_ne_zero_of_inter hp)
lemma rotS3_gaugePlus_secPlus {x : S3} (hx : hopf x∈UPlus) :
    rotS3 (gaugePlus x) (gaugePlus x) (secPlus (hopf x))=x:=by
  have hα : s3Alpha x≠0:=(hopf_mem_UPlus_iff x).mp hx
  have hnorm_pos : 0 < ‖s3Alpha x‖:=norm_pos_iff.mpr hα
  have hsqrt : Real.sqrt (1+Complex.normSq (s3Beta x / s3Alpha x))=(‖s3Alpha x‖)⁻¹:=by
    have hns : Complex.normSq (s3Alpha x)≠0:=(Complex.normSq_pos.mpr hα).ne'
    have h1 : 1+Complex.normSq (s3Beta x / s3Alpha x)=(Complex.normSq (s3Alpha x))⁻¹:=by
      rw [map_div₀]
      have hs:=s3_normSq_sum x
      field_simp [hns];linarith
    rw [h1,Real.sqrt_inv,← Complex.norm_def]
  apply s3_ext
  · simp only [s3Alpha_rotS3,secPlus,stPlusC_hopf hα,stPlusToS3,s3Alpha_mkS3,hsqrt,
      one_div,inv_inv,gaugePlus]
    exact unitComplex_mul_norm hα
  · simp only [s3Beta_rotS3,secPlus,stPlusC_hopf hα,stPlusToS3,s3Beta_mkS3,hsqrt,
      gaugePlus]
    have h1 : (unitComplex (s3Alpha x) : ℂ) * (s3Beta x / s3Alpha x / ((‖s3Alpha x‖⁻¹ : ℝ) : ℂ)) =
        ((unitComplex (s3Alpha x) : ℂ) * (‖s3Alpha x‖ : ℂ)) * (s3Beta x / s3Alpha x):=by
      rw [Complex.ofReal_inv,div_inv_eq_mul];ring
    rw [h1,unitComplex_mul_norm hα,mul_div_cancel₀ _ hα]
lemma rotS3_gaugeMinus_secMinus {x : S3} (hx : hopf x∈UMinus) :
    rotS3 (gaugeMinus x) (gaugeMinus x) (secMinus (hopf x))=x:=by
  have hβ : s3Beta x≠0:=(hopf_mem_UMinus_iff x).mp hx
  have hsqrt : Real.sqrt (1+Complex.normSq (s3Alpha x / s3Beta x))=(‖s3Beta x‖)⁻¹:=by
    have hns : Complex.normSq (s3Beta x)≠0:=(Complex.normSq_pos.mpr hβ).ne'
    have h1 : 1+Complex.normSq (s3Alpha x / s3Beta x)=(Complex.normSq (s3Beta x))⁻¹:=by
      rw [map_div₀]
      have hs:=s3_normSq_sum x
      field_simp [hns];linarith
    rw [h1,Real.sqrt_inv,← Complex.norm_def]
  apply s3_ext
  · simp only [s3Alpha_rotS3,secMinus,stMinusC_hopf hβ,stMinusToS3,s3Alpha_mkS3,hsqrt,
      gaugeMinus]
    have h1 : (unitComplex (s3Beta x) : ℂ) * (s3Alpha x / s3Beta x / ((‖s3Beta x‖⁻¹ : ℝ) : ℂ)) =
        ((unitComplex (s3Beta x) : ℂ) * (‖s3Beta x‖ : ℂ)) * (s3Alpha x / s3Beta x):=by
      rw [Complex.ofReal_inv,div_inv_eq_mul];ring
    rw [h1,unitComplex_mul_norm hβ,mul_div_cancel₀ _ hβ]
  · simp only [s3Beta_rotS3,secMinus,stMinusC_hopf hβ,stMinusToS3,s3Beta_mkS3,hsqrt,
      one_div,inv_inv,gaugeMinus]
    exact unitComplex_mul_norm hβ
lemma gaugePlus_rotS3 {x : S3} (hx : hopf x∈UPlus) (u w : Circle) :
    gaugePlus (rotS3 u w x)=u * gaugePlus x:=by
  have hα : s3Alpha x≠0:=(hopf_mem_UPlus_iff x).mp hx
  simp only [gaugePlus,s3Alpha_rotS3]
  rw [unitComplex_mul (Circle.coe_ne_zero u) hα,unitComplex_circle]
lemma gaugeMinus_rotS3 {x : S3} (hx : hopf x∈UMinus) (u w : Circle) :
    gaugeMinus (rotS3 u w x)=w * gaugeMinus x:=by
  have hβ : s3Beta x≠0:=(hopf_mem_UMinus_iff x).mp hx
  simp only [gaugeMinus,s3Beta_rotS3]
  rw [unitComplex_mul (Circle.coe_ne_zero w) hβ,unitComplex_circle]
lemma gaugePlus_secPlus (p : S2Type) : gaugePlus (secPlus p)=1:=by
  simp only [gaugePlus,secPlus,stPlusToS3,s3Alpha_mkS3]
  exact unitComplex_ofReal_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith [Complex.normSq_nonneg (stPlusC p)])))
lemma gaugeMinus_secMinus (p : S2Type) : gaugeMinus (secMinus p)=1:=by
  simp only [gaugeMinus,secMinus,stMinusToS3,s3Beta_mkS3]
  exact unitComplex_ofReal_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith [Complex.normSq_nonneg (stMinusC p)])))
lemma gaugeMinus_eq_cocycle_mul_gaugePlus {x : S3} (hx : hopf x∈UPlus ∩ UMinus) :
    gaugeMinus x=hopfCocycle (hopf x) * gaugePlus x:=by
  have hα : s3Alpha x≠0:=(hopf_mem_UPlus_iff x).mp hx.1
  have hβ : s3Beta x≠0:=(hopf_mem_UMinus_iff x).mp hx.2
  have hstarα : star (s3Alpha x)≠0:=star_ne_zero.mpr hα
  have h2 : (2 : ℂ)≠0:=two_ne_zero
  simp only [hopfCocycle,s2W_hopf,gaugePlus,gaugeMinus]
  rw [unitComplex_mul h2 (mul_ne_zero hstarα hβ),
    show (2 : ℂ)=((2 : ℝ) : ℂ) from rfl,unitComplex_ofReal_pos (by norm_num : (0 : ℝ) < 2),
    one_mul,unitComplex_mul hstarα hβ,unitComplex_star hα,mul_assoc,
    mul_comm (unitComplex (s3Beta x)),← mul_assoc,inv_mul_cancel,one_mul]
lemma hopf_surjective : Function.Surjective hopf:=by
  intro p
  obtain ⟨b,hb⟩:=exists_s2Open_mem p
  cases b
  · exact ⟨secMinus p,hopf_secMinus hb⟩
  · exact ⟨secPlus p,hopf_secPlus hb⟩
lemma hopf_eq_iff (x y : S3) : hopf x=hopf y↔∃ u : Circle,Rotated x y u u:=by
  constructor
  · intro h
    obtain ⟨b,hb⟩:=exists_s2Open_mem (hopf x)
    cases b
    · have hy : hopf y∈UMinus:=by rw [← h];exact hb
      refine ⟨gaugeMinus y * (gaugeMinus x)⁻¹,?_⟩
      rw [rotated_iff_eq_rotS3]
      calc y=rotS3 (gaugeMinus y) (gaugeMinus y) (secMinus (hopf y)) :=
              (rotS3_gaugeMinus_secMinus hy).symm
        _=rotS3 (gaugeMinus y * (gaugeMinus x)⁻¹ * gaugeMinus x)
              (gaugeMinus y * (gaugeMinus x)⁻¹ * gaugeMinus x) (secMinus (hopf x)):=by
              rw [h,mul_assoc,inv_mul_cancel,mul_one]
        _=rotS3 (gaugeMinus y * (gaugeMinus x)⁻¹) (gaugeMinus y * (gaugeMinus x)⁻¹)
              (rotS3 (gaugeMinus x) (gaugeMinus x) (secMinus (hopf x))):=by
              rw [rotS3_mul]
        _=rotS3 (gaugeMinus y * (gaugeMinus x)⁻¹) (gaugeMinus y * (gaugeMinus x)⁻¹) x:=by
              rw [rotS3_gaugeMinus_secMinus hb]
    · have hy : hopf y∈UPlus:=by rw [← h];exact hb
      refine ⟨gaugePlus y * (gaugePlus x)⁻¹,?_⟩
      rw [rotated_iff_eq_rotS3]
      calc y=rotS3 (gaugePlus y) (gaugePlus y) (secPlus (hopf y)) :=
              (rotS3_gaugePlus_secPlus hy).symm
        _=rotS3 (gaugePlus y * (gaugePlus x)⁻¹ * gaugePlus x)
              (gaugePlus y * (gaugePlus x)⁻¹ * gaugePlus x) (secPlus (hopf x)):=by
              rw [h,mul_assoc,inv_mul_cancel,mul_one]
        _=rotS3 (gaugePlus y * (gaugePlus x)⁻¹) (gaugePlus y * (gaugePlus x)⁻¹)
              (rotS3 (gaugePlus x) (gaugePlus x) (secPlus (hopf x))):=by
              rw [rotS3_mul]
        _=rotS3 (gaugePlus y * (gaugePlus x)⁻¹) (gaugePlus y * (gaugePlus x)⁻¹) x:=by
              rw [rotS3_gaugePlus_secPlus hb]
  · rintro ⟨u,hu⟩
    rw [rotated_iff_eq_rotS3] at hu
    rw [hu,hopf_rotS3_diag]
def secBool : Bool → S2Type → S3
  | true=>secPlus
  | false=>secMinus
def gaugeBool : Bool → S3 → Circle
  | true=>gaugePlus
  | false=>gaugeMinus
def cocycleBool : Bool → Bool → S2Type → Circle
  | true,true,_=>1
  | false,false,_=>1
  | true,false,p=>hopfCocycle p
  | false,true,p=>(hopfCocycle p)⁻¹
lemma hopf_secBool (b : Bool) {p : S2Type} (hp : p∈s2Open b) : hopf (secBool b p)=p:=by
  cases b
  · exact hopf_secMinus hp
  · exact hopf_secPlus hp
lemma contMDiffOn_secBool (b : Bool) : ContMDiffOn (𝓡 2) (𝓡 3) ∞ (secBool b) (s2Open b):=by
  cases b
  · exact contMDiffOn_secMinus
  · exact contMDiffOn_secPlus
lemma contMDiffOn_gaugeBool (b : Bool) : ContMDiffOn (𝓡 3) (𝓡 1) ∞ (gaugeBool b) (hopf ⁻¹' s2Open b):=by
  cases b
  · exact contMDiffOn_gaugeMinus
  · exact contMDiffOn_gaugePlus
lemma contMDiffOn_cocycleBool (b₁ b₂ : Bool) :
    ContMDiffOn (𝓡 2) (𝓡 1) ∞ (cocycleBool b₁ b₂) (s2Open b₁ ∩ s2Open b₂):=by
  cases b₁<;>cases b₂
  · exact contMDiffOn_const
  · exact (contMDiffOn_hopfCocycle.mono (fun _ hp=>⟨hp.2,hp.1⟩)).inv
  · exact contMDiffOn_hopfCocycle
  · exact contMDiffOn_const
lemma rotS3_gaugeBool_secBool (b : Bool) {x : S3} (hx : hopf x∈s2Open b) :
    rotS3 (gaugeBool b x) (gaugeBool b x) (secBool b (hopf x))=x:=by
  cases b
  · exact rotS3_gaugeMinus_secMinus hx
  · exact rotS3_gaugePlus_secPlus hx
lemma gaugeBool_secBool (b : Bool) (p : S2Type) : gaugeBool b (secBool b p)=1:=by
  cases b
  · exact gaugeMinus_secMinus p
  · exact gaugePlus_secPlus p
lemma gaugeBool_rotS3_diag (b : Bool) {x : S3} (hx : hopf x∈s2Open b) (u : Circle) :
    gaugeBool b (rotS3 u u x)=u * gaugeBool b x:=by
  cases b
  · exact gaugeMinus_rotS3 hx u u
  · exact gaugePlus_rotS3 hx u u
lemma gaugeBool_rotS3_eq (b : Bool) {p : S2Type} (hp : p∈s2Open b) (u : Circle) :
    gaugeBool b (rotS3 u u (secBool b p))=u:=by
  rw [gaugeBool_rotS3_diag b (by rw [hopf_secBool b hp];exact hp),gaugeBool_secBool,mul_one]
lemma gaugeBool_trans (b₁ b₂ : Bool) {x : S3} (h1 : hopf x∈s2Open b₁) (h2 : hopf x∈s2Open b₂) :
    gaugeBool b₂ x=cocycleBool b₁ b₂ (hopf x) * gaugeBool b₁ x:=by
  cases b₁<;>cases b₂
  · simp [cocycleBool]
  · have h:=gaugeMinus_eq_cocycle_mul_gaugePlus ⟨h2,h1⟩
    simp only [gaugeBool,cocycleBool]
    rw [h,← mul_assoc,inv_mul_cancel,one_mul]
  · exact gaugeMinus_eq_cocycle_mul_gaugePlus ⟨h1,h2⟩
  · simp [cocycleBool]
lemma cocycleBool_trans (b₁ b₂ b₃ : Bool) (p : S2Type) :
    cocycleBool b₁ b₃ p=cocycleBool b₂ b₃ p * cocycleBool b₁ b₂ p:=by
  cases b₁<;>cases b₂<;>cases b₃<;>simp [cocycleBool]
end MO20971.Hopf
end
section
namespace MO20971.Hirzebruch
open scoped Manifold ContDiff Topology Classical
open Set OMA.S_mo_20971 MO20971.Hopf
lemma secondCountable_of_finite_charts {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [SecondCountableTopology E] {ι : Type*} [Finite ι]
    (ch : ι → OpenPartialHomeomorph X E) (hcov : ∀ x : X,∃ i : ι,x∈(ch i).source) :
    SecondCountableTopology X:=by
  obtain ⟨ℬ,hℬ_cnt,_,hℬ_basis⟩:=TopologicalSpace.exists_countable_basis E
  let ℬX : Set (Set X):=⋃ i : ι,(fun U=>(ch i).source ∩ (ch i) ⁻¹' U) '' ℬ
  have hℬX_cnt : ℬX.Countable:=Set.countable_iUnion fun i=>hℬ_cnt.image _
  have hℬX_basis : TopologicalSpace.IsTopologicalBasis ℬX:=by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro V hV
      obtain ⟨i,U,hU,rfl⟩:=by simpa [ℬX] using hV
      exact (ch i).continuousOn_toFun.isOpen_inter_preimage (ch i).open_source (hℬ_basis.isOpen hU)
    · intro x W hxW hW
      obtain ⟨i,hxi⟩:=hcov x
      have hopenE : IsOpen ((ch i).target ∩ (ch i).symm ⁻¹' W) :=
        (ch i).continuousOn_symm.isOpen_inter_preimage (ch i).open_target hW
      have hmemE : ch i x∈(ch i).target ∩ (ch i).symm ⁻¹' W :=
        ⟨(ch i).map_source hxi,by simpa [(ch i).left_inv hxi] using hxW⟩
      obtain ⟨U,hUℬ,hmemU,hUsub⟩:=hℬ_basis.exists_subset_of_mem_open hmemE hopenE
      refine ⟨(ch i).source ∩ (ch i) ⁻¹' U,?_,⟨hxi,hmemU⟩,?_⟩
      · exact Set.mem_iUnion.mpr ⟨i,U,hUℬ,rfl⟩
      · intro y hy
        have h1:=hUsub hy.2
        have h2 : (ch i).symm (ch i y)∈W:=h1.2
        rwa [(ch i).left_inv hy.1] at h2
  exact ⟨⟨ℬX,hℬX_cnt,hℬX_basis.eq_generateFrom⟩⟩
def r2ProdToR4 :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  { toFun:=fun p=>WithLp.toLp 2 ![p.1 0,p.1 1,p.2 0,p.2 1]
    invFun:=fun v=>(WithLp.toLp 2 ![v 0,v 1],WithLp.toLp 2 ![v 2,v 3])
    left_inv:=fun p=>by
      refine Prod.ext ?_ ?_<;>(ext i;fin_cases i<;>rfl)
    right_inv:=fun v=>by
      ext i;fin_cases i<;>rfl
    map_add':=fun p q=>by
      ext i;fin_cases i<;>simp
    map_smul':=fun r p=>by
      ext i;fin_cases i<;>simp
    continuous_toFun:=by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 4=>ℝ)).comp ?_
      rw [continuous_pi_iff]
      intro i;fin_cases i
      · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
      · exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst
      · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
      · exact (PiLp.continuous_apply 2 _ 1).comp continuous_snd
    continuous_invFun:=by
      refine Continuous.prodMk ?_ ?_
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 2=>ℝ)).comp ?_
        rw [continuous_pi_iff]
        intro i;fin_cases i
        · exact PiLp.continuous_apply 2 _ 0
        · exact PiLp.continuous_apply 2 _ 1
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 2=>ℝ)).comp ?_
        rw [continuous_pi_iff]
        intro i;fin_cases i
        · exact PiLp.continuous_apply 2 _ 2
        · exact PiLp.continuous_apply 2 _ 3 }
def SameOrbit2 (k : ℤ) (x y : S3 × S3) : Prop :=
  ∃ u v : Circle,Rotated x.1 y.1 u u∧Rotated x.2 y.2 v (u ^ k * v)
lemma sameOrbit2_equiv (k : ℤ) : Equivalence (SameOrbit2 k):=by
  refine ⟨?_,?_,?_⟩
  · intro x
    refine ⟨1,1,?_,?_⟩
    · rw [rotated_iff_eq_rotS3,rotS3_one]
    · rw [rotated_iff_eq_rotS3,one_zpow,one_mul,rotS3_one]
  · rintro x y ⟨u,v,h1,h2⟩
    rw [rotated_iff_eq_rotS3] at h1 h2
    refine ⟨u⁻¹,v⁻¹,?_,?_⟩
    · rw [rotated_iff_eq_rotS3,h1,← rotS3_mul,inv_mul_cancel,rotS3_one]
    · rw [rotated_iff_eq_rotS3,h2,← rotS3_mul,inv_mul_cancel]
      have hmul : (u⁻¹) ^ k * v⁻¹ * (u ^ k * v)=1:=by
        rw [inv_zpow]
        calc (u ^ k)⁻¹ * v⁻¹ * (u ^ k * v)
            = ((u ^ k)⁻¹ * u ^ k) * (v⁻¹ * v):=by
              rw [mul_assoc (u ^ k)⁻¹,mul_left_comm v⁻¹,← mul_assoc]
          _=1:=by rw [inv_mul_cancel,inv_mul_cancel,one_mul]
      rw [hmul,rotS3_one]
  · rintro x y z ⟨u₁,v₁,h1,h2⟩ ⟨u₂,v₂,h3,h4⟩
    rw [rotated_iff_eq_rotS3] at h1 h2 h3 h4
    refine ⟨u₂ * u₁,v₂ * v₁,?_,?_⟩
    · rw [rotated_iff_eq_rotS3,h3,h1,← rotS3_mul]
    · rw [rotated_iff_eq_rotS3,h4,h2,← rotS3_mul]
      have hmul : (u₂ * u₁) ^ k * (v₂ * v₁)=u₂ ^ k * v₂ * (u₁ ^ k * v₁):=by
        rw [mul_zpow,mul_assoc (u₂ ^ k),mul_left_comm (u₁ ^ k),← mul_assoc]
      rw [hmul]
def SameOrbit2Setoid (k : ℤ) : Setoid (S3 × S3) :=
  ⟨SameOrbit2 k,sameOrbit2_equiv k⟩
def XSpace (k : ℤ) : Type:=Quotient (SameOrbit2Setoid k)
instance (k : ℤ) : TopologicalSpace (XSpace k) :=
  instTopologicalSpaceQuotient
def qX (k : ℤ) : S3 × S3 → XSpace k:=Quotient.mk (SameOrbit2Setoid k)
lemma qX_surjective (k : ℤ) : Function.Surjective (qX k):=Quotient.mk_surjective
lemma continuous_qX (k : ℤ) : Continuous (qX k):=continuous_quot_mk
lemma qX_eq_iff (k : ℤ) (x y : S3 × S3) : qX k x=qX k y↔SameOrbit2 k x y :=
  Quotient.eq (r:=SameOrbit2Setoid k)
instance (k : ℤ) : CompactSpace (XSpace k):=by
  rw [← isCompact_univ_iff,← (qX_surjective k).range_eq]
  exact isCompact_range (continuous_qX k)
def projX (k : ℤ) : XSpace k → S2Type :=
  Quotient.lift (fun x : S3 × S3=>hopf x.1) (by
    rintro x y ⟨u,_,h1,_⟩
    rw [rotated_iff_eq_rotS3] at h1
    rw [h1,hopf_rotS3_diag])
@[simp] lemma projX_qX (k : ℤ) (x : S3 × S3) : projX k (qX k x)=hopf x.1:=rfl
lemma continuous_projX (k : ℤ) : Continuous (projX k) :=
  continuous_quot_lift _ (contMDiff_hopf.continuous.comp continuous_fst)
lemma surjective_projX (k : ℤ) : Function.Surjective (projX k):=fun p=>by
  obtain ⟨x,hx⟩:=hopf_surjective p
  exact ⟨qX k (x,x),hx⟩
def xOpen (k : ℤ) (b : Bool) : Set (XSpace k):=projX k ⁻¹' s2Open b
lemma isOpen_xOpen (k : ℤ) (b : Bool) : IsOpen (xOpen k b) :=
  (isOpen_s2Open b).preimage (continuous_projX k)
def xTrivTo (k : ℤ) (b : Bool) : XSpace k → S2Type × S2Type :=
  Quotient.lift
    (fun x : S3 × S3 =>
      if hopf x.1∈s2Open b then
        (hopf x.1,rotS2 ((gaugeBool b x.1)⁻¹ ^ k) (hopf x.2))
      else (hopf x.1,hopf x.1))
    (by
      rintro x y ⟨u,v,h1,h2⟩
      rw [rotated_iff_eq_rotS3] at h1 h2
      have hh1 : hopf y.1=hopf x.1:=by rw [h1,hopf_rotS3_diag]
      simp only [hh1]
      split_ifs with hmem
      · refine Prod.ext rfl ?_
        have hg : gaugeBool b y.1=u * gaugeBool b x.1:=by
          rw [h1];exact gaugeBool_rotS3_diag b hmem u
        have hh2 : hopf y.2=rotS2 (u ^ k) (hopf x.2):=by
          rw [h2];exact hopf_rotS3 v (u ^ k) x.2
        rw [hg,hh2,← rotS2_mul]
        congr 1
        rw [mul_inv,mul_zpow,inv_zpow,inv_zpow,mul_right_comm,mul_comm (u ^ k)⁻¹,
          mul_inv_cancel,one_mul]
      · rfl)
lemma xTrivTo_qX_of_mem (k : ℤ) (b : Bool) {x : S3 × S3} (hx : hopf x.1∈s2Open b) :
    xTrivTo k b (qX k x)=(hopf x.1,rotS2 ((gaugeBool b x.1)⁻¹ ^ k) (hopf x.2)):=by
  show (if hopf x.1∈s2Open b then _ else _)=_
  simp [hx]
lemma xTrivTo_fst (k : ℤ) (b : Bool) (ξ : XSpace k) : (xTrivTo k b ξ).1=projX k ξ:=by
  obtain ⟨x,rfl⟩:=qX_surjective k ξ
  by_cases hx : hopf x.1∈s2Open b
  · rw [xTrivTo_qX_of_mem k b hx];rfl
  · show (if hopf x.1∈s2Open b then (hopf x.1,rotS2 ((gaugeBool b x.1)⁻¹ ^ k) (hopf x.2))
      else (hopf x.1,hopf x.1)).1=hopf x.1
    simp [hx]
def xTrivInv (k : ℤ) (b : Bool) (pq : S2Type × S2Type) : XSpace k :=
  if pq.2∈UPlus then qX k (secBool b pq.1,secPlus pq.2)
  else qX k (secBool b pq.1,secMinus pq.2)
lemma xTrivInv_eq_secBool (k : ℤ) (b₁ b₂ : Bool) {p q : S2Type} (hq : q∈s2Open b₂) :
    xTrivInv k b₁ (p,q)=qX k (secBool b₁ p,secBool b₂ q):=by
  simp only [xTrivInv]
  split_ifs with hqP
  · cases b₂
    · rw [qX_eq_iff]
      refine ⟨1,(hopfCocycle q)⁻¹,?_,?_⟩
      · rw [rotated_iff_eq_rotS3,rotS3_one]
      · rw [rotated_iff_eq_rotS3,one_zpow,one_mul]
        have hsec : hopf (secPlus q)=q:=hopf_secPlus hqP
        have hmem : hopf (secPlus q)∈UPlus ∩ UMinus:=by rw [hsec];exact ⟨hqP,hq⟩
        have hg : gaugeMinus (secPlus q)=hopfCocycle q:=by
          rw [gaugeMinus_eq_cocycle_mul_gaugePlus hmem,hsec,gaugePlus_secPlus,mul_one]
        have h1 : rotS3 (hopfCocycle q) (hopfCocycle q) (secMinus q)=secPlus q:=by
          have:=rotS3_gaugeMinus_secMinus hmem.2
          rwa [hg,hsec] at this
        calc secMinus q=rotS3 (hopfCocycle q)⁻¹ (hopfCocycle q)⁻¹
              (rotS3 (hopfCocycle q) (hopfCocycle q) (secMinus q)):=by
                rw [← rotS3_mul,inv_mul_cancel,rotS3_one]
          _=rotS3 (hopfCocycle q)⁻¹ (hopfCocycle q)⁻¹ (secPlus q):=by rw [h1]
    · rfl
  · cases b₂
    · rfl
    · exact absurd hq hqP
lemma xTrivTo_xTrivInv (k : ℤ) (b : Bool) {p : S2Type} (q : S2Type) (hp : p∈s2Open b) :
    xTrivTo k b (xTrivInv k b (p,q))=(p,q):=by
  obtain ⟨b₂,hb₂⟩:=exists_s2Open_mem q
  rw [xTrivInv_eq_secBool k b b₂ hb₂]
  have h1 : hopf (secBool b p)=p:=hopf_secBool b hp
  rw [xTrivTo_qX_of_mem k b (by rw [h1];exact hp),h1,gaugeBool_secBool,inv_one,one_zpow,
    rotS2_one,hopf_secBool b₂ hb₂]
lemma xTrivInv_xTrivTo (k : ℤ) (b : Bool) {ξ : XSpace k} (hξ : ξ∈xOpen k b) :
    xTrivInv k b (xTrivTo k b ξ)=ξ:=by
  obtain ⟨x,rfl⟩:=qX_surjective k ξ
  have hx : hopf x.1∈s2Open b:=hξ
  rw [xTrivTo_qX_of_mem k b hx]
  set q:=rotS2 ((gaugeBool b x.1)⁻¹ ^ k) (hopf x.2)
  obtain ⟨b₂,hb₂⟩:=exists_s2Open_mem q
  rw [xTrivInv_eq_secBool k b b₂ hb₂,qX_eq_iff]
  set u:=gaugeBool b x.1
  have hhopf2 : hopf (secBool b₂ q)=hopf (rotS3 1 (u⁻¹ ^ k) x.2):=by
    rw [hopf_secBool b₂ hb₂]
    have h3:=hopf_rotS3 (1 : Circle) (u⁻¹ ^ k) x.2
    rw [mul_one] at h3
    exact h3.symm
  obtain ⟨v,hv⟩:=(hopf_eq_iff (secBool b₂ q) (rotS3 1 (u⁻¹ ^ k) x.2)).mp hhopf2
  rw [rotated_iff_eq_rotS3] at hv
  refine ⟨u,v,?_,?_⟩
  · rw [rotated_iff_eq_rotS3]
    exact (rotS3_gaugeBool_secBool b hx).symm
  · rw [rotated_iff_eq_rotS3]
    calc x.2=rotS3 1 (u ^ k) (rotS3 1 (u⁻¹ ^ k) x.2):=by
            rw [← rotS3_mul,one_mul,inv_zpow,mul_inv_cancel,rotS3_one]
      _=rotS3 1 (u ^ k) (rotS3 v v (secBool b₂ q)):=by rw [hv]
      _=rotS3 v (u ^ k * v) (secBool b₂ q):=by rw [← rotS3_mul,one_mul]
lemma xTrivTo_xTrivInv_trans (k : ℤ) (b₁ b₂ : Bool) {p : S2Type} (q : S2Type)
    (h1 : p∈s2Open b₁) (h2 : p∈s2Open b₂) :
    xTrivTo k b₂ (xTrivInv k b₁ (p,q)) =
      (p,rotS2 ((cocycleBool b₁ b₂ p)⁻¹ ^ k) q):=by
  obtain ⟨b₃,hb₃⟩:=exists_s2Open_mem q
  rw [xTrivInv_eq_secBool k b₁ b₃ hb₃]
  have hp : hopf (secBool b₁ p)=p:=hopf_secBool b₁ h1
  rw [xTrivTo_qX_of_mem k b₂ (by rw [hp];exact h2),hp,hopf_secBool b₃ hb₃]
  have hg : gaugeBool b₂ (secBool b₁ p)=cocycleBool b₁ b₂ p:=by
    rw [gaugeBool_trans b₁ b₂ (by rw [hp];exact h1) (by rw [hp];exact h2),
      hp,gaugeBool_secBool,mul_one]
  rw [hg]
lemma continuousOn_xTrivTo (k : ℤ) (b : Bool) : ContinuousOn (xTrivTo k b) (xOpen k b):=by
  rw [continuousOn_open_iff (isOpen_xOpen k b)]
  intro U hU
  have hpre_open : IsOpen (qX k ⁻¹' (xOpen k b ∩ xTrivTo k b ⁻¹' U)):=by
    have hdom_open : IsOpen ((hopf ⁻¹' s2Open b) ×ˢ (Set.univ : Set S3)) :=
      ((isOpen_s2Open b).preimage contMDiff_hopf.continuous).prod isOpen_univ
    let f : S3 × S3 → S2Type × S2Type :=
      fun x=>(hopf x.1,rotS2 ((gaugeBool b x.1)⁻¹ ^ k) (hopf x.2))
    have hf_cont : ContinuousOn f ((hopf ⁻¹' s2Open b) ×ˢ (Set.univ : Set S3)):=by
      have h1 : ContMDiffOn ((𝓡 3).prod (𝓡 3)) (𝓡 2) ∞ (fun x : S3 × S3=>hopf x.1)
          ((hopf ⁻¹' s2Open b) ×ˢ Set.univ) :=
        (contMDiff_hopf.comp contMDiff_fst).contMDiffOn
      have hg : ContMDiffOn ((𝓡 3).prod (𝓡 3)) (𝓡 1) ∞ (fun x : S3 × S3=>(gaugeBool b x.1)⁻¹ ^ k)
          ((hopf ⁻¹' s2Open b) ×ˢ Set.univ) :=
        (contMDiff_circle_zpow k).comp_contMDiffOn
          ((contMDiffOn_gaugeBool b).comp contMDiffOn_fst (fun _ hx=>hx.1)).inv
      have h2 : ContMDiffOn ((𝓡 3).prod (𝓡 3)) (𝓡 2) ∞
          (fun x : S3 × S3=>rotS2 ((gaugeBool b x.1)⁻¹ ^ k) (hopf x.2))
          ((hopf ⁻¹' s2Open b) ×ˢ Set.univ) :=
        contMDiff_rotS2.comp_contMDiffOn (hg.prodMk (contMDiff_hopf.comp contMDiff_snd).contMDiffOn)
      exact (h1.prodMk h2).continuousOn
    have heq : qX k ⁻¹' (xOpen k b ∩ xTrivTo k b ⁻¹' U) =
        ((hopf ⁻¹' s2Open b) ×ˢ (Set.univ : Set S3)) ∩ f ⁻¹' U:=by
      ext x
      simp only [mem_preimage,mem_inter_iff,xOpen,projX_qX,mem_prod,mem_univ,and_true]
      constructor
      · rintro ⟨hx,hU'⟩
        refine ⟨hx,?_⟩
        rwa [xTrivTo_qX_of_mem k b hx] at hU'
      · rintro ⟨hx,hU'⟩
        refine ⟨hx,?_⟩
        rwa [xTrivTo_qX_of_mem k b hx]
    rw [heq]
    exact hf_cont.isOpen_inter_preimage hdom_open hU
  exact isOpen_coinduced.mpr hpre_open
lemma continuousOn_xTrivInv (k : ℤ) (b : Bool) :
    ContinuousOn (xTrivInv k b) (s2Open b ×ˢ Set.univ):=by
  intro pq hpq
  obtain ⟨b₂,hb₂⟩:=exists_s2Open_mem pq.2
  have hopen : IsOpen (s2Open b ×ˢ s2Open b₂):=(isOpen_s2Open b).prod (isOpen_s2Open b₂)
  have hcont_loc : ContinuousOn (fun r : S2Type × S2Type=>qX k (secBool b r.1,secBool b₂ r.2))
      (s2Open b ×ˢ s2Open b₂) :=
    (continuous_qX k).comp_continuousOn
      ((contMDiffOn_secBool b).continuousOn.prodMap (contMDiffOn_secBool b₂).continuousOn)
  have hcont_at : ContinuousAt (fun r : S2Type × S2Type=>qX k (secBool b r.1,secBool b₂ r.2)) pq :=
    hcont_loc.continuousAt (hopen.mem_nhds ⟨hpq.1,hb₂⟩)
  have hev : (fun r : S2Type × S2Type=>qX k (secBool b r.1,secBool b₂ r.2)) =ᶠ[nhds pq] xTrivInv k b:=by
    filter_upwards [hopen.mem_nhds ⟨hpq.1,hb₂⟩] with r hr
    exact (xTrivInv_eq_secBool k b b₂ hr.2).symm
  exact (hcont_at.congr hev).continuousWithinAt
def xChart (k : ℤ) (b₁ b₂ : Bool) : OpenPartialHomeomorph (XSpace k) (EuclideanSpace ℝ (Fin 4)) :=
  { toFun:=fun ξ=>r2ProdToR4 (s2Chart b₁ (xTrivTo k b₁ ξ).1,s2Chart b₂ (xTrivTo k b₁ ξ).2)
    invFun:=fun v =>
      xTrivInv k b₁ ((s2Chart b₁).symm (r2ProdToR4.symm v).1,(s2Chart b₂).symm (r2ProdToR4.symm v).2)
    source:=xOpen k b₁ ∩ xTrivTo k b₁ ⁻¹' (s2Open b₁ ×ˢ s2Open b₂)
    target:=Set.univ
    map_source':=fun _ _=>Set.mem_univ _
    map_target':=fun v _=>by
      have h1 : (s2Chart b₁).symm (r2ProdToR4.symm v).1∈s2Open b₁:=by
        rw [← s2Chart_source b₁]
        exact (s2Chart b₁).map_target (by rw [s2Chart_target b₁];exact Set.mem_univ _)
      have h2 : (s2Chart b₂).symm (r2ProdToR4.symm v).2∈s2Open b₂:=by
        rw [← s2Chart_source b₂]
        exact (s2Chart b₂).map_target (by rw [s2Chart_target b₂];exact Set.mem_univ _)
      have ht:=xTrivTo_xTrivInv k b₁ ((s2Chart b₂).symm (r2ProdToR4.symm v).2) h1
      refine ⟨?_,?_⟩
      · show projX k _∈s2Open b₁
        rw [← xTrivTo_fst k b₁,ht];exact h1
      · show xTrivTo k b₁ _∈s2Open b₁ ×ˢ s2Open b₂
        rw [ht];exact ⟨h1,h2⟩
    left_inv':=fun ξ hξ=>by
      have h1 : (xTrivTo k b₁ ξ).1∈(s2Chart b₁).source:=by
        rw [s2Chart_source];exact hξ.2.1
      have h2 : (xTrivTo k b₁ ξ).2∈(s2Chart b₂).source:=by
        rw [s2Chart_source];exact hξ.2.2
      simp only [r2ProdToR4.symm_apply_apply,(s2Chart b₁).left_inv h1,(s2Chart b₂).left_inv h2]
      exact xTrivInv_xTrivTo k b₁ hξ.1
    right_inv':=fun v _=>by
      have h1 : (s2Chart b₁).symm (r2ProdToR4.symm v).1∈s2Open b₁:=by
        rw [← s2Chart_source b₁]
        exact (s2Chart b₁).map_target (by rw [s2Chart_target b₁];exact Set.mem_univ _)
      rw [xTrivTo_xTrivInv k b₁ _ h1]
      have hr1 : (s2Chart b₁) ((s2Chart b₁).symm (r2ProdToR4.symm v).1)=(r2ProdToR4.symm v).1 :=
        (s2Chart b₁).right_inv (by rw [s2Chart_target b₁];exact Set.mem_univ _)
      have hr2 : (s2Chart b₂) ((s2Chart b₂).symm (r2ProdToR4.symm v).2)=(r2ProdToR4.symm v).2 :=
        (s2Chart b₂).right_inv (by rw [s2Chart_target b₂];exact Set.mem_univ _)
      rw [hr1,hr2,Prod.mk.eta,r2ProdToR4.apply_symm_apply]
    open_source :=
      (continuousOn_xTrivTo k b₁).isOpen_inter_preimage (isOpen_xOpen k b₁)
        ((isOpen_s2Open b₁).prod (isOpen_s2Open b₂))
    open_target:=isOpen_univ
    continuousOn_toFun:=by
      have hp1 : ContinuousOn (fun p : S2Type × S2Type=>s2Chart b₁ p.1) (s2Open b₁ ×ˢ s2Open b₂) :=
        (s2Chart b₁).continuousOn_toFun.comp continuousOn_fst (fun _ hp=>by rw [s2Chart_source];exact hp.1)
      have hp2 : ContinuousOn (fun p : S2Type × S2Type=>s2Chart b₂ p.2) (s2Open b₁ ×ˢ s2Open b₂) :=
        (s2Chart b₂).continuousOn_toFun.comp continuousOn_snd (fun _ hp=>by rw [s2Chart_source];exact hp.2)
      have h1 : ContinuousOn (fun p : S2Type × S2Type=>r2ProdToR4 (s2Chart b₁ p.1,s2Chart b₂ p.2))
          (s2Open b₁ ×ˢ s2Open b₂) :=
        r2ProdToR4.continuous.comp_continuousOn (hp1.prodMk hp2)
      exact h1.comp ((continuousOn_xTrivTo k b₁).mono inter_subset_left) (fun _ hξ=>hξ.2)
    continuousOn_invFun:=by
      have h1 : Continuous (fun v : EuclideanSpace ℝ (Fin 4) =>
          ((s2Chart b₁).symm (r2ProdToR4.symm v).1,(s2Chart b₂).symm (r2ProdToR4.symm v).2)):=by
        have hc1 : Continuous (s2Chart b₁).symm:=by
          rw [← continuousOn_univ,← s2Chart_target b₁]
          exact (s2Chart b₁).continuousOn_symm
        have hc2 : Continuous (s2Chart b₂).symm:=by
          rw [← continuousOn_univ,← s2Chart_target b₂]
          exact (s2Chart b₂).continuousOn_symm
        exact (hc1.comp (continuous_fst.comp r2ProdToR4.symm.continuous)).prodMk
          (hc2.comp (continuous_snd.comp r2ProdToR4.symm.continuous))
      refine (continuousOn_xTrivInv k b₁).comp h1.continuousOn (fun v _=>?_)
      refine ⟨?_,Set.mem_univ _⟩
      rw [← s2Chart_source b₁]
      exact (s2Chart b₁).map_target (by rw [s2Chart_target b₁];exact Set.mem_univ _) }
lemma exists_xChart_mem (k : ℤ) (ξ : XSpace k) :
    ∃ b : Bool × Bool,ξ∈(xChart k b.1 b.2).source:=by
  obtain ⟨b₁,hb₁⟩:=exists_s2Open_mem (projX k ξ)
  obtain ⟨b₂,hb₂⟩:=exists_s2Open_mem (xTrivTo k b₁ ξ).2
  refine ⟨(b₁,b₂),hb₁,?_,hb₂⟩
  rw [xTrivTo_fst];exact hb₁
instance (k : ℤ) : T2Space (XSpace k):=by
  constructor
  intro ξ₁ ξ₂ hne
  by_cases hp : projX k ξ₁=projX k ξ₂
  · obtain ⟨b,hb⟩:=exists_s2Open_mem (projX k ξ₁)
    have h1 : ξ₁∈xOpen k b:=hb
    have h2 : ξ₂∈xOpen k b:=by show projX k ξ₂∈s2Open b;rw [← hp];exact hb
    have hne' : xTrivTo k b ξ₁≠xTrivTo k b ξ₂:=fun heq=>hne (by
      rw [← xTrivInv_xTrivTo k b h1,← xTrivInv_xTrivTo k b h2,heq])
    obtain ⟨U,V,hU,hV,h1U,h2V,hdisj⟩:=t2_separation hne'
    refine ⟨xOpen k b ∩ xTrivTo k b ⁻¹' U,xOpen k b ∩ xTrivTo k b ⁻¹' V,
      (continuousOn_xTrivTo k b).isOpen_inter_preimage (isOpen_xOpen k b) hU,
      (continuousOn_xTrivTo k b).isOpen_inter_preimage (isOpen_xOpen k b) hV,
      ⟨h1,h1U⟩,⟨h2,h2V⟩,?_⟩
    rw [Set.disjoint_left]
    intro ξ hξ1 hξ2
    exact Set.disjoint_left.mp hdisj hξ1.2 hξ2.2
  · obtain ⟨U,V,hU,hV,h1U,h2V,hdisj⟩:=t2_separation hp
    exact ⟨projX k ⁻¹' U,projX k ⁻¹' V,hU.preimage (continuous_projX k),
      hV.preimage (continuous_projX k),h1U,h2V,hdisj.preimage (projX k)⟩
instance (k : ℤ) : SecondCountableTopology (XSpace k) :=
  secondCountable_of_finite_charts (fun b : Bool × Bool=>xChart k b.1 b.2) (exists_xChart_mem k)
def xChartIdx (k : ℤ) (ξ : XSpace k) : Bool × Bool :=
  let b₁ : Bool:=if projX k ξ∈UPlus then true else false
  let b₂ : Bool:=if (xTrivTo k b₁ ξ).2∈UPlus then true else false
  (b₁,b₂)
lemma mem_xChart_xChartIdx (k : ℤ) (ξ : XSpace k) :
    ξ∈(xChart k (xChartIdx k ξ).1 (xChartIdx k ξ).2).source:=by
  let b₁ : Bool:=(xChartIdx k ξ).1
  have hb₁ : projX k ξ∈s2Open b₁:=by
    change projX k ξ∈s2Open (if projX k ξ∈UPlus then true else false)
    split_ifs with h
    · exact h
    · have hu : projX k ξ∈UPlus ∪ UMinus:=by rw [UPlus_union_UMinus];exact Set.mem_univ _
      exact hu.resolve_left h
  have hb₂ : (xTrivTo k b₁ ξ).2∈s2Open (xChartIdx k ξ).2:=by
    change (xTrivTo k b₁ ξ).2∈s2Open (if (xTrivTo k b₁ ξ).2∈UPlus then true else false)
    split_ifs with h
    · exact h
    · have hu : (xTrivTo k b₁ ξ).2∈UPlus ∪ UMinus:=by rw [UPlus_union_UMinus];exact Set.mem_univ _
      exact hu.resolve_left h
  exact ⟨hb₁,by rw [xTrivTo_fst];exact hb₁,hb₂⟩
instance (k : ℤ) : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (XSpace k) where
  atlas:=Set.range (fun b : Bool × Bool=>xChart k b.1 b.2)
  chartAt ξ:=xChart k (xChartIdx k ξ).1 (xChartIdx k ξ).2
  mem_chart_source ξ:=mem_xChart_xChartIdx k ξ
  chart_mem_atlas ξ:=Set.mem_range_self (xChartIdx k ξ)
lemma contDiffOn_xChart_trans (k : ℤ) (b₁ b₂ c₁ c₂ : Bool) :
    ContDiffOn ℝ ∞ (xChart k c₁ c₂∘(xChart k b₁ b₂).symm)
      ((xChart k b₁ b₂).symm ⁻¹' (xChart k c₁ c₂).source):=by
  let S : Set (EuclideanSpace ℝ (Fin 4)):=(xChart k b₁ b₂).symm ⁻¹' (xChart k c₁ c₂).source
  let pOf : EuclideanSpace ℝ (Fin 4) → S2Type:=fun v=>(s2Chart b₁).symm (r2ProdToR4.symm v).1
  let qOf : EuclideanSpace ℝ (Fin 4) → S2Type:=fun v=>(s2Chart b₂).symm (r2ProdToR4.symm v).2
  have hpOf_sm : ContMDiff (𝓡 4) (𝓡 2) ∞ pOf:=by
    have h1 : ContMDiff (𝓡 2) (𝓡 2) ∞ (s2Chart b₁).symm:=by
      rw [← contMDiffOn_univ,← s2Chart_target b₁]
      exact contMDiffOn_symm_of_mem_maximalAtlas (s2Chart_mem_maximalAtlas b₁)
    let L1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).comp
        (r2ProdToR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] _)
    exact h1.comp L1.contDiff.contMDiff
  have hqOf_sm : ContMDiff (𝓡 4) (𝓡 2) ∞ qOf:=by
    have h1 : ContMDiff (𝓡 2) (𝓡 2) ∞ (s2Chart b₂).symm:=by
      rw [← contMDiffOn_univ,← s2Chart_target b₂]
      exact contMDiffOn_symm_of_mem_maximalAtlas (s2Chart_mem_maximalAtlas b₂)
    let L2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).comp
        (r2ProdToR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] _)
    exact h1.comp L2.contDiff.contMDiff
  have hpOf_b₁ : ∀ v : EuclideanSpace ℝ (Fin 4),pOf v∈s2Open b₁:=fun v=>by
    rw [← s2Chart_source b₁]
    exact (s2Chart b₁).map_target (by rw [s2Chart_target b₁];exact Set.mem_univ _)
  have hS_p : ∀ v∈S,pOf v∈s2Open c₁:=fun v hv=>by
    have hmem : (xChart k b₁ b₂).symm v∈xOpen k c₁:=hv.1
    have htr : xTrivTo k b₁ ((xChart k b₁ b₂).symm v)=(pOf v,qOf v) :=
      xTrivTo_xTrivInv k b₁ (qOf v) (hpOf_b₁ v)
    have hpr : projX k ((xChart k b₁ b₂).symm v)=pOf v:=by
      rw [← xTrivTo_fst k b₁,htr]
    simpa [xOpen,hpr] using hmem
  let qTrans : EuclideanSpace ℝ (Fin 4) → S2Type :=
    fun v=>rotS2 ((cocycleBool b₁ c₁ (pOf v))⁻¹ ^ k) (qOf v)
  have hS_q : ∀ v∈S,qTrans v∈s2Open c₂:=fun v hv=>by
    have htr:=xTrivTo_xTrivInv_trans k b₁ c₁ (qOf v) (hpOf_b₁ v) (hS_p v hv)
    have hmem : xTrivTo k c₁ ((xChart k b₁ b₂).symm v)∈s2Open c₁ ×ˢ s2Open c₂:=hv.2
    change xTrivTo k c₁ (xTrivInv k b₁ (pOf v,qOf v))∈_ at hmem
    rw [htr] at hmem
    exact hmem.2
  have hcoc_sm : ContMDiffOn (𝓡 4) (𝓡 1) ∞ (fun v=>(cocycleBool b₁ c₁ (pOf v))⁻¹ ^ k) S :=
    (contMDiff_circle_zpow k).comp_contMDiffOn
      ((contMDiffOn_cocycleBool b₁ c₁).comp hpOf_sm.contMDiffOn (fun v hv=>⟨hpOf_b₁ v,hS_p v hv⟩)).inv
  have hqTrans_sm : ContMDiffOn (𝓡 4) (𝓡 2) ∞ qTrans S :=
    contMDiff_rotS2.comp_contMDiffOn (hcoc_sm.prodMk hqOf_sm.contMDiffOn)
  have hc1_sm : ContMDiffOn (𝓡 4) (𝓡 2) ∞ (fun v=>s2Chart c₁ (pOf v)) S :=
    (contMDiffOn_of_mem_maximalAtlas (s2Chart_mem_maximalAtlas c₁)).comp hpOf_sm.contMDiffOn
      (fun v hv=>by rw [s2Chart_source];exact hS_p v hv)
  have hc2_sm : ContMDiffOn (𝓡 4) (𝓡 2) ∞ (fun v=>s2Chart c₂ (qTrans v)) S :=
    (contMDiffOn_of_mem_maximalAtlas (s2Chart_mem_maximalAtlas c₂)).comp hqTrans_sm
      (fun v hv=>by rw [s2Chart_source];exact hS_q v hv)
  have hr24 : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ r2ProdToR4 :=
    MO20971.Ehresmann.contDiff_to_contMDiff_of_refl
      (MO20971.Ehresmann.extChartAt_prod_refl (extChartAt_model_space_eq_id ℝ) (extChartAt_model_space_eq_id ℝ))
      (extChartAt_model_space_eq_id ℝ) r2ProdToR4.contDiff
  have hmd : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (fun v=>r2ProdToR4 (s2Chart c₁ (pOf v),s2Chart c₂ (qTrans v))) S :=
    hr24.comp_contMDiffOn (hc1_sm.prodMk hc2_sm)
  have hcongr : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (xChart k c₁ c₂∘(xChart k b₁ b₂).symm) S:=by
    refine hmd.congr fun v hv=>?_
    change r2ProdToR4 (s2Chart c₁ (xTrivTo k c₁ (xTrivInv k b₁ (pOf v,qOf v))).1,
      s2Chart c₂ (xTrivTo k c₁ (xTrivInv k b₁ (pOf v,qOf v))).2)=_
    rw [xTrivTo_xTrivInv_trans k b₁ c₁ (qOf v) (hpOf_b₁ v) (hS_p v hv)]
  exact contMDiffOn_iff_contDiffOn.mp hcongr
instance (k : ℤ) : IsManifold (𝓡 4) ∞ (XSpace k) where
  compatible:=by
    rintro e₁ e₂ ⟨⟨b₁,b₂⟩,rfl⟩ ⟨⟨c₁,c₂⟩,rfl⟩
    have h1:=contDiffOn_xChart_trans k b₁ b₂ c₁ c₂
    have h2:=contDiffOn_xChart_trans k c₁ c₂ b₁ b₂
    exact ⟨by simpa [contDiffPregroupoid,OpenPartialHomeomorph.trans_source,
              OpenPartialHomeomorph.symm_source,xChart] using h1,
           by simpa [contDiffPregroupoid,OpenPartialHomeomorph.trans_target,
              OpenPartialHomeomorph.symm_target,xChart] using h2⟩
def XManifold (k : ℤ) : ClosedManifold :=
  { dim:=4
    space:=XSpace k
    smooth:=inferInstance
    hausdorff:=inferInstance
    countableBase:=inferInstance
    compact:=inferInstance }
lemma contMDiffOn_xTrivTo (k : ℤ) (b : Bool) :
    ContMDiffOn (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ (xTrivTo k b) (xOpen k b):=by
  intro ξ hξ
  obtain ⟨⟨c₁,c₂⟩,hξc⟩:=exists_xChart_mem k ξ
  have hopen : IsOpen ((xChart k c₁ c₂).source ∩ xOpen k b) :=
    (xChart k c₁ c₂).open_source.inter (isOpen_xOpen k b)
  let V : Set (EuclideanSpace ℝ (Fin 4)):=(xChart k c₁ c₂).symm ⁻¹' xOpen k b
  have hV_open : IsOpen V:=(isOpen_xOpen k b).preimage (by
    rw [← continuousOn_univ]
    exact (xChart k c₁ c₂).continuousOn_symm)
  let pOf : EuclideanSpace ℝ (Fin 4) → S2Type:=fun v=>(s2Chart c₁).symm (r2ProdToR4.symm v).1
  let qOf : EuclideanSpace ℝ (Fin 4) → S2Type:=fun v=>(s2Chart c₂).symm (r2ProdToR4.symm v).2
  have hpOf_sm : ContMDiff (𝓡 4) (𝓡 2) ∞ pOf:=by
    have h1 : ContMDiff (𝓡 2) (𝓡 2) ∞ (s2Chart c₁).symm:=by
      rw [← contMDiffOn_univ,← s2Chart_target c₁]
      exact contMDiffOn_symm_of_mem_maximalAtlas (s2Chart_mem_maximalAtlas c₁)
    let L1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).comp
        (r2ProdToR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] _)
    exact h1.comp L1.contDiff.contMDiff
  have hqOf_sm : ContMDiff (𝓡 4) (𝓡 2) ∞ qOf:=by
    have h1 : ContMDiff (𝓡 2) (𝓡 2) ∞ (s2Chart c₂).symm:=by
      rw [← contMDiffOn_univ,← s2Chart_target c₂]
      exact contMDiffOn_symm_of_mem_maximalAtlas (s2Chart_mem_maximalAtlas c₂)
    let L2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).comp
        (r2ProdToR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] _)
    exact h1.comp L2.contDiff.contMDiff
  have hpOf_c₁ : ∀ v,pOf v∈s2Open c₁:=fun v=>by
    rw [← s2Chart_source c₁]
    exact (s2Chart c₁).map_target (by rw [s2Chart_target c₁];exact Set.mem_univ _)
  have hVp : ∀ v∈V,pOf v∈s2Open b:=fun v hv=>by
    have htr:=xTrivTo_xTrivInv k c₁ (qOf v) (hpOf_c₁ v)
    have hpr : projX k ((xChart k c₁ c₂).symm v)=pOf v:=by rw [← xTrivTo_fst k c₁];exact congrArg Prod.fst htr
    simpa [V,xOpen,hpr] using hv
  have hcoc_sm : ContMDiffOn (𝓡 4) (𝓡 1) ∞ (fun v=>(cocycleBool c₁ b (pOf v))⁻¹ ^ k) V :=
    (contMDiff_circle_zpow k).comp_contMDiffOn
      ((contMDiffOn_cocycleBool c₁ b).comp hpOf_sm.contMDiffOn (fun v hv=>⟨hpOf_c₁ v,hVp v hv⟩)).inv
  have hloc_sm : ContMDiffOn (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞
      (fun v=>(pOf v,rotS2 ((cocycleBool c₁ b (pOf v))⁻¹ ^ k) (qOf v))) V :=
    hpOf_sm.contMDiffOn.prodMk (contMDiff_rotS2.comp_contMDiffOn (hcoc_sm.prodMk hqOf_sm.contMDiffOn))
  have hch_mem : xChart k c₁ c₂∈IsManifold.maximalAtlas (𝓡 4) ∞ (XSpace k) :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self (c₁,c₂))
  have hcomp_at : ContMDiffAt (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞
      (fun η=>(pOf (xChart k c₁ c₂ η),rotS2 ((cocycleBool c₁ b (pOf (xChart k c₁ c₂ η)))⁻¹ ^ k)
        (qOf (xChart k c₁ c₂ η)))) ξ :=
    (hloc_sm.contMDiffAt (hV_open.mem_nhds (by
      show (xChart k c₁ c₂).symm (xChart k c₁ c₂ ξ)∈xOpen k b
      rw [(xChart k c₁ c₂).left_inv hξc];exact hξ))).comp ξ
      ((contMDiffOn_of_mem_maximalAtlas hch_mem).contMDiffAt ((xChart k c₁ c₂).open_source.mem_nhds hξc))
  have hev : ∀ᶠ η in nhds ξ,xTrivTo k b η =
      (pOf (xChart k c₁ c₂ η),rotS2 ((cocycleBool c₁ b (pOf (xChart k c₁ c₂ η)))⁻¹ ^ k)
        (qOf (xChart k c₁ c₂ η))):=by
    filter_upwards [hopen.mem_nhds ⟨hξc,hξ⟩] with η hη
    have hinv : xTrivInv k c₁ (pOf (xChart k c₁ c₂ η),qOf (xChart k c₁ c₂ η))=η :=
      (xChart k c₁ c₂).left_inv hη.1
    have hp_b : pOf (xChart k c₁ c₂ η)∈s2Open b:=by
      have htr:=xTrivTo_xTrivInv k c₁ (qOf (xChart k c₁ c₂ η)) (hpOf_c₁ (xChart k c₁ c₂ η))
      have hpr : projX k η=pOf (xChart k c₁ c₂ η):=by
        conv_lhs=>rw [← hinv]
        rw [← xTrivTo_fst k c₁]
        exact congrArg Prod.fst htr
      rw [← hpr];exact hη.2
    conv_lhs=>rw [← hinv]
    exact xTrivTo_xTrivInv_trans k c₁ b (qOf (xChart k c₁ c₂ η)) (hpOf_c₁ _) hp_b
  exact (hcomp_at.congr_of_eventuallyEq hev).contMDiffWithinAt
lemma contMDiffOn_xTrivInv (k : ℤ) (b : Bool) :
    ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ (xTrivInv k b) (s2Open b ×ˢ Set.univ):=by
  intro pq hpq
  obtain ⟨b₂,hb₂⟩:=exists_s2Open_mem pq.2
  have hopen : IsOpen (s2Open b ×ˢ s2Open b₂):=(isOpen_s2Open b).prod (isOpen_s2Open b₂)
  have hch_mem : xChart k b b₂∈IsManifold.maximalAtlas (𝓡 4) ∞ (XSpace k) :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self (b,b₂))
  have hsymm : ContMDiff (𝓡 4) (𝓡 4) ∞ (xChart k b b₂).symm:=by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_symm_of_mem_maximalAtlas hch_mem
  have hr24 : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ r2ProdToR4 :=
    MO20971.Ehresmann.contDiff_to_contMDiff_of_refl
      (MO20971.Ehresmann.extChartAt_prod_refl (extChartAt_model_space_eq_id ℝ) (extChartAt_model_space_eq_id ℝ))
      (extChartAt_model_space_eq_id ℝ) r2ProdToR4.contDiff
  have hc_prod : ContMDiffOn ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun r : S2Type × S2Type=>(s2Chart b r.1,s2Chart b₂ r.2)) (s2Open b ×ˢ s2Open b₂) :=
    ((contMDiffOn_of_mem_maximalAtlas (s2Chart_mem_maximalAtlas b)).mono (by rw [s2Chart_source])).prodMap
      ((contMDiffOn_of_mem_maximalAtlas (s2Chart_mem_maximalAtlas b₂)).mono (by rw [s2Chart_source]))
  have hcomp : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞
      (fun r : S2Type × S2Type=>(xChart k b b₂).symm (r2ProdToR4 (s2Chart b r.1,s2Chart b₂ r.2)))
      (s2Open b ×ˢ s2Open b₂) :=
    hsymm.comp_contMDiffOn (hr24.comp_contMDiffOn hc_prod)
  have hcongr : ∀ r∈s2Open b ×ˢ s2Open b₂,
      xTrivInv k b r=(xChart k b b₂).symm (r2ProdToR4 (s2Chart b r.1,s2Chart b₂ r.2)):=by
    intro r hr
    show xTrivInv k b r=xTrivInv k b
      ((s2Chart b).symm (r2ProdToR4.symm (r2ProdToR4 (s2Chart b r.1,s2Chart b₂ r.2))).1,
       (s2Chart b₂).symm (r2ProdToR4.symm (r2ProdToR4 (s2Chart b r.1,s2Chart b₂ r.2))).2)
    rw [r2ProdToR4.symm_apply_apply,(s2Chart b).left_inv (by rw [s2Chart_source];exact hr.1),
      (s2Chart b₂).left_inv (by rw [s2Chart_source];exact hr.2)]
  exact ((hcomp.congr hcongr).contMDiffAt (hopen.mem_nhds ⟨hpq.1,hb₂⟩)).contMDiffWithinAt
def xBundleChart (k : ℤ) (b : Bool) :
    PartialDiffeomorph (𝓡 4) ((𝓡 2).prod (𝓡 2)) (XSpace k) (S2Type × S2Type) ∞ :=
  { toFun:=xTrivTo k b
    invFun:=xTrivInv k b
    source:=xOpen k b
    target:=s2Open b ×ˢ Set.univ
    map_source':=fun ξ hξ=>⟨by rw [xTrivTo_fst];exact hξ,Set.mem_univ _⟩
    map_target':=fun pq hpq=>by
      show projX k (xTrivInv k b (pq.1,pq.2))∈s2Open b
      rw [← xTrivTo_fst k b,xTrivTo_xTrivInv k b pq.2 hpq.1];exact hpq.1
    left_inv':=fun _ hξ=>xTrivInv_xTrivTo k b hξ
    right_inv':=fun pq hpq=>xTrivTo_xTrivInv k b pq.2 hpq.1
    open_source:=isOpen_xOpen k b
    open_target:=(isOpen_s2Open b).prod isOpen_univ
    contMDiffOn_toFun:=contMDiffOn_xTrivTo k b
    contMDiffOn_invFun:=contMDiffOn_xTrivInv k b }
theorem hirzebruch_smoothBundle (k : ℤ) : SmoothBundle S2 (XManifold k) S2 (projX k):=by
  let bOf : S2Type → Bool:=fun p=>if p∈UPlus then true else false
  have hbOf : ∀ p : S2Type,p∈s2Open (bOf p):=fun p=>by
    simp only [bOf]
    split_ifs with h
    · exact h
    · have hu : p∈UPlus ∪ UMinus:=by rw [UPlus_union_UMinus];exact Set.mem_univ _
      exact hu.resolve_left h
  exact ⟨{
    onto:=surjective_projX k
    U:=fun p=>s2Open (bOf p)
    isOpen:=fun p=>isOpen_s2Open (bOf p)
    covers:=hbOf
    chart:=fun p=>xBundleChart k (bOf p)
    source:=fun _=>rfl
    target:=fun _=>rfl
    overBase:=fun p ξ _=>xTrivTo_fst k (bOf p) ξ }⟩
theorem hirzebruch_zero_diffeo_prod :
    Nonempty (Diffeomorph (𝓡 4) ((𝓡 2).prod (𝓡 2)) (XSpace 0) (S2Type × S2Type) ∞):=by
  let toF : XSpace 0 → S2Type × S2Type :=
    Quotient.lift (fun x : S3 × S3=>(hopf x.1,hopf x.2)) (by
      rintro x y ⟨u,v,h1,h2⟩
      rw [rotated_iff_eq_rotS3] at h1 h2
      rw [zpow_zero,one_mul] at h2
      rw [h1,h2,hopf_rotS3_diag,hopf_rotS3_diag])
  let invF : S2Type × S2Type → XSpace 0:=fun pq =>
    if pq.1∈UPlus then xTrivInv 0 true pq else xTrivInv 0 false pq
  have htoF_eq : ∀ b : Bool,∀ ξ∈xOpen 0 b,toF ξ=xTrivTo 0 b ξ:=by
    intro b ξ hξ
    obtain ⟨x,rfl⟩:=qX_surjective 0 ξ
    rw [xTrivTo_qX_of_mem 0 b hξ,zpow_zero,rotS2_one];rfl
  have hinvF_eq : ∀ b : Bool,∀ pq∈s2Open b ×ˢ (Set.univ : Set S2Type),
      invF pq=xTrivInv 0 b pq:=by
    intro b pq hpq
    simp only [invF]
    split_ifs with hp
    · cases b
      · have h1:=xTrivTo_xTrivInv_trans 0 true false pq.2 hp hpq.1
        rw [zpow_zero,rotS2_one] at h1
        have hmem : xTrivInv 0 true pq∈xOpen 0 false:=by
          show projX 0 _∈s2Open false
          rw [← xTrivTo_fst 0 false,h1];exact hpq.1
        rw [← xTrivInv_xTrivTo 0 false hmem,h1]
      · rfl
    · cases b
      · rfl
      · exact absurd hpq.1 hp
  have htoF_sm : ContMDiff (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ toF:=by
    intro ξ
    obtain ⟨b,hb⟩:=exists_s2Open_mem (projX 0 ξ)
    have hat : ContMDiffAt (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ (xTrivTo 0 b) ξ :=
      (contMDiffOn_xTrivTo 0 b).contMDiffAt ((isOpen_xOpen 0 b).mem_nhds hb)
    refine hat.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_xOpen 0 b).mem_nhds hb] with η hη
    exact htoF_eq b η hη
  have hinvF_sm : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ invF:=by
    intro pq
    obtain ⟨b,hb⟩:=exists_s2Open_mem pq.1
    have hat : ContMDiffAt ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ (xTrivInv 0 b) pq :=
      (contMDiffOn_xTrivInv 0 b).contMDiffAt (((isOpen_s2Open b).prod isOpen_univ).mem_nhds ⟨hb,Set.mem_univ _⟩)
    refine hat.congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_s2Open b).prod isOpen_univ).mem_nhds ⟨hb,Set.mem_univ _⟩] with r hr
    exact hinvF_eq b r hr
  refine ⟨{
    toFun:=toF
    invFun:=invF
    left_inv:=fun ξ=>by
      obtain ⟨b,hb⟩:=exists_s2Open_mem (projX 0 ξ)
      rw [htoF_eq b ξ hb,hinvF_eq b _ ⟨by rw [xTrivTo_fst];exact hb,Set.mem_univ _⟩,
        xTrivInv_xTrivTo 0 b hb]
    right_inv:=fun pq=>by
      obtain ⟨b,hb⟩:=exists_s2Open_mem pq.1
      rw [hinvF_eq b pq ⟨hb,Set.mem_univ _⟩]
      have hmem : xTrivInv 0 b pq∈xOpen 0 b:=by
        show projX 0 _∈s2Open b
        rw [← xTrivTo_fst 0 b,xTrivTo_xTrivInv 0 b pq.2 hb];exact hb
      rw [htoF_eq b _ hmem,xTrivTo_xTrivInv 0 b pq.2 hb]
    contMDiff_toFun:=htoF_sm
    contMDiff_invFun:=hinvF_sm }⟩
def su2One : S3:=mkS3 1 0 (by simp)
def su2Mul (g h : S3) : S3 :=
  mkS3 (s3Alpha g * s3Alpha h - star (s3Beta g) * s3Beta h)
    (s3Beta g * s3Alpha h+star (s3Alpha g) * s3Beta h) (by
      have hg:=s3_normSq_sum g
      have hh:=s3_normSq_sum h
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im] at hg hh ⊢
      nlinarith)
def su2Inv (g : S3) : S3 :=
  mkS3 (star (s3Alpha g)) (-s3Beta g) (by
    rw [Complex.star_def,Complex.normSq_conj,Complex.normSq_neg]
    exact s3_normSq_sum g)
lemma su2Mul_one (g : S3) : su2Mul g su2One=g:=by
  apply s3_ext<;>simp [su2Mul,su2One]
lemma su2One_mul (g : S3) : su2Mul su2One g=g:=by
  apply s3_ext<;>simp [su2Mul,su2One]
lemma su2Mul_assoc (g h k : S3) : su2Mul (su2Mul g h) k=su2Mul g (su2Mul h k):=by
  apply s3_ext<;>simp only [su2Mul,s3Alpha_mkS3,s3Beta_mkS3,star_sub,star_add,star_mul',
    Complex.star_def,starRingEnd_self_apply]<;>ring
lemma su2Inv_mul (g : S3) : su2Mul (su2Inv g) g=su2One:=by
  have hg:=s3_normSq_sum g
  apply s3_ext
  · simp only [su2Mul,su2Inv,su2One,s3Alpha_mkS3,s3Beta_mkS3,star_neg,neg_mul,sub_neg_eq_add]
    have h1 : star (s3Alpha g) * s3Alpha g=(Complex.normSq (s3Alpha g) : ℂ):=by
      rw [mul_comm,Complex.star_def,Complex.mul_conj]
    have h2 : star (s3Beta g) * s3Beta g=(Complex.normSq (s3Beta g) : ℂ):=by
      rw [mul_comm,Complex.star_def,Complex.mul_conj]
    rw [h1,h2,← Complex.ofReal_add,hg,Complex.ofReal_one]
  · simp only [su2Mul,su2Inv,su2One,s3Alpha_mkS3,s3Beta_mkS3,Complex.star_def,
      starRingEnd_self_apply]
    ring
lemma su2Mul_inv (g : S3) : su2Mul g (su2Inv g)=su2One:=by
  have hinv2 : su2Inv (su2Inv g)=g:=by
    apply s3_ext<;>simp [su2Inv]
  calc su2Mul g (su2Inv g)=su2Mul (su2Inv (su2Inv g)) (su2Inv g):=by rw [hinv2]
    _=su2One:=su2Inv_mul (su2Inv g)
def su2PowNat (g : S3) : ℕ → S3
  | 0=>su2One
  | n+1=>su2Mul (su2PowNat g n) g
def su2Pow (g : S3) : ℤ → S3
  | Int.ofNat n=>su2PowNat g n
  | Int.negSucc n=>su2Inv (su2PowNat g (n+1))
lemma su2PowNat_mul_comm (g : S3) (n : ℕ) : su2Mul g (su2PowNat g n)=su2Mul (su2PowNat g n) g:=by
  induction n with
  | zero=>simp [su2PowNat,su2Mul_one,su2One_mul]
  | succ n ih=>rw [su2PowNat,← su2Mul_assoc,ih,su2Mul_assoc]
lemma su2PowNat_inv (g : S3) (n : ℕ) : su2Mul (su2Inv (su2PowNat g n)) (su2PowNat g n)=su2One :=
  su2Inv_mul _
lemma su2Pow_neg (g : S3) (m : ℤ) : su2Pow g (-m)=su2Inv (su2Pow g m):=by
  cases m with
  | ofNat n =>
    cases n with
    | zero =>
      apply s3_ext<;>simp [su2Pow,su2PowNat,su2One,su2Inv]
    | succ n=>rfl
  | negSucc n =>
    change su2PowNat g (n+1)=su2Inv (su2Inv (su2PowNat g (n+1)))
    apply s3_ext<;>simp [su2Inv]
lemma su2Pow_mul_inv (g : S3) (m : ℤ) : su2Mul (su2Pow g (-m)) (su2Pow g m)=su2One:=by
  rw [su2Pow_neg,su2Inv_mul]
lemma su2Mul_pow_neg (g : S3) (m : ℤ) : su2Mul (su2Pow g m) (su2Pow g (-m))=su2One:=by
  rw [su2Pow_neg,su2Mul_inv]
def su2Diag (u : Circle) : S3:=mkS3 (u : ℂ) 0 (by simp [Circle.normSq_coe])
lemma su2Mul_diag (u v : Circle) : su2Mul (su2Diag u) (su2Diag v)=su2Diag (u * v):=by
  apply s3_ext<;>simp [su2Mul,su2Diag,Circle.coe_mul]
lemma su2Inv_diag (u : Circle) : su2Inv (su2Diag u)=su2Diag u⁻¹:=by
  apply s3_ext
  · simp only [su2Inv,su2Diag,s3Alpha_mkS3,Complex.star_def,Circle.coe_inv_eq_conj]
  · simp [su2Inv,su2Diag]
lemma su2Pow_diag (u : Circle) (m : ℤ) : su2Pow (su2Diag u) m=su2Diag (u ^ m):=by
  have hnat : ∀ n : ℕ,su2PowNat (su2Diag u) n=su2Diag (u ^ n):=by
    intro n;induction n with
    | zero=>apply s3_ext<;>simp [su2PowNat,su2One,su2Diag]
    | succ n ih=>rw [su2PowNat,ih,su2Mul_diag,pow_succ]
  cases m with
  | ofNat n=>exact hnat n
  | negSucc n =>
    change su2Inv (su2PowNat (su2Diag u) (n+1))=su2Diag (u ^ Int.negSucc n)
    rw [hnat (n+1),su2Inv_diag,zpow_negSucc]
lemma contMDiff_su2Mul :
    ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ (fun p : S3 × S3=>su2Mul p.1 p.2):=by
  have ha1 : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ,ℂ) ∞ (fun p : S3 × S3=>s3Alpha p.1) :=
    contMDiff_s3Alpha.comp contMDiff_fst
  have hb1 : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ,ℂ) ∞ (fun p : S3 × S3=>s3Beta p.1) :=
    contMDiff_s3Beta.comp contMDiff_fst
  have ha2 : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ,ℂ) ∞ (fun p : S3 × S3=>s3Alpha p.2) :=
    contMDiff_s3Alpha.comp contMDiff_snd
  have hb2 : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ,ℂ) ∞ (fun p : S3 × S3=>s3Beta p.2) :=
    contMDiff_s3Beta.comp contMDiff_snd
  have hα:=(ha1.mul ha2).sub ((Complex.conjCLE.contDiff.contMDiff.comp hb1).mul hb2)
  have hβ:=(hb1.mul ha2).add ((Complex.conjCLE.contDiff.contMDiff.comp ha1).mul hb2)
  let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ,Fin 4 → ℝ) ∞
      (fun p : S3 × S3=>![(s3Alpha (su2Mul p.1 p.2)).re,(s3Alpha (su2Mul p.1 p.2)).im,
        (s3Beta (su2Mul p.1 p.2)).re,(s3Beta (su2Mul p.1 p.2)).im]):=by
    rw [contMDiff_pi_space]
    intro i;fin_cases i
    · exact Complex.reCLM.contDiff.contMDiff.comp hα
    · exact Complex.imCLM.contDiff.contMDiff.comp hα
    · exact Complex.reCLM.contDiff.contMDiff.comp hβ
    · exact Complex.imCLM.contDiff.contMDiff.comp hβ
  have hvec : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ,EuclideanSpace ℝ (Fin 4)) ∞
      (fun p : S3 × S3=>(su2Mul p.1 p.2 : EuclideanSpace ℝ (Fin 4))) :=
    e.contDiff.contMDiff.comp hpi
  exact hvec.codRestrict_sphere (n:=3) (fun p=>(su2Mul p.1 p.2).2)
lemma contMDiff_su2Inv : ContMDiff (𝓡 3) (𝓡 3) ∞ su2Inv:=by
  have hα:=Complex.conjCLE.contDiff.contMDiff.comp contMDiff_s3Alpha
  have hβ:=contMDiff_s3Beta.neg
  let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContMDiff (𝓡 3) 𝓘(ℝ,Fin 4 → ℝ) ∞
      (fun g : S3=>![(s3Alpha (su2Inv g)).re,(s3Alpha (su2Inv g)).im,
        (s3Beta (su2Inv g)).re,(s3Beta (su2Inv g)).im]):=by
    rw [contMDiff_pi_space]
    intro i;fin_cases i
    · exact Complex.reCLM.contDiff.contMDiff.comp hα
    · exact Complex.imCLM.contDiff.contMDiff.comp hα
    · exact Complex.reCLM.contDiff.contMDiff.comp hβ
    · exact Complex.imCLM.contDiff.contMDiff.comp hβ
  have hvec : ContMDiff (𝓡 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 4)) ∞
      (fun g : S3=>(su2Inv g : EuclideanSpace ℝ (Fin 4))) :=
    e.contDiff.contMDiff.comp hpi
  exact hvec.codRestrict_sphere (n:=3) (fun g=>(su2Inv g).2)
lemma contMDiff_su2Pow (m : ℤ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun g : S3=>su2Pow g m):=by
  have hnat : ∀ n : ℕ,ContMDiff (𝓡 3) (𝓡 3) ∞ (fun g : S3=>su2PowNat g n):=by
    intro n;induction n with
    | zero=>exact contMDiff_const
    | succ n ih=>exact contMDiff_su2Mul.comp (ih.prodMk contMDiff_id)
  cases m with
  | ofNat n=>exact hnat n
  | negSucc n=>exact contMDiff_su2Inv.comp (hnat (n+1))
private lemma su2Act_hopf_eq (g x : S3) :
    s2Z (hopf (su2Mul g x)) =
      (Complex.normSq (s3Alpha g) - Complex.normSq (s3Beta g)) * s2Z (hopf x) -
        2 * (s3Alpha g * s3Beta g * star (s2W (hopf x))).re ∧
    s2W (hopf (su2Mul g x)) =
      2 * star (s3Alpha g) * s3Beta g * (s2Z (hopf x) : ℂ) +
        (star (s3Alpha g)) ^ 2 * s2W (hopf x) - (s3Beta g) ^ 2 * star (s2W (hopf x)):=by
  constructor
  · simp only [s2Z_hopf,s2W_hopf,su2Mul,s3Alpha_mkS3,s3Beta_mkS3,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.re_ofNat,Complex.im_ofNat]
    ring
  · apply Complex.ext <;>
    · simp only [s2Z_hopf,s2W_hopf,su2Mul,s3Alpha_mkS3,s3Beta_mkS3,sq,
        Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.re_ofNat,Complex.im_ofNat,Complex.normSq_apply]
      ring
def su2Act (g : S3) (p : S2Type) : S2Type :=
  mkS2
    ((Complex.normSq (s3Alpha g) - Complex.normSq (s3Beta g)) * s2Z p -
      2 * (s3Alpha g * s3Beta g * star (s2W p)).re)
    (2 * star (s3Alpha g) * s3Beta g * (s2Z p : ℂ) +
      (star (s3Alpha g)) ^ 2 * s2W p - (s3Beta g) ^ 2 * star (s2W p))
    (by
      obtain ⟨x,rfl⟩:=hopf_surjective p
      obtain ⟨hz,hw⟩:=su2Act_hopf_eq g x
      rw [← hz,← hw]
      exact s2_normSq_sum (hopf (su2Mul g x)))
lemma hopf_su2Mul (g x : S3) : hopf (su2Mul g x)=su2Act g (hopf x):=by
  obtain ⟨hz,hw⟩:=su2Act_hopf_eq g x
  exact s2_ext hz hw
lemma su2Act_one (p : S2Type) : su2Act su2One p=p:=by
  obtain ⟨x,rfl⟩:=hopf_surjective p
  rw [← hopf_su2Mul,su2One_mul]
lemma su2Act_mul (g h : S3) (p : S2Type) : su2Act (su2Mul g h) p=su2Act g (su2Act h p):=by
  obtain ⟨x,rfl⟩:=hopf_surjective p
  rw [← hopf_su2Mul,← hopf_su2Mul,← hopf_su2Mul,su2Mul_assoc]
lemma su2Act_diag (u : Circle) (p : S2Type) : su2Act (su2Diag u) p=rotS2 (u⁻¹ ^ (2 : ℤ)) p:=by
  apply s2_ext
  · simp [su2Act,su2Diag,Circle.normSq_coe]
  · simp only [su2Act,s2W_mkS2,su2Diag,s3Alpha_mkS3,s3Beta_mkS3,mul_zero,zero_mul,
      zero_add,zero_pow (by norm_num : 2≠0),sub_zero,s2W_rotS2]
    congr 1
    rw [Complex.star_def,← Circle.coe_inv_eq_conj,sq,← Circle.coe_mul,
      show (u⁻¹ ^ (2 : ℤ))=u⁻¹ * u⁻¹ by norm_cast;rw [sq]]
lemma contMDiff_su2Act :
    ContMDiff ((𝓡 3).prod (𝓡 2)) (𝓡 2) ∞ (fun q : S3 × S2Type=>su2Act q.1 q.2):=by
  have ha : ContMDiff ((𝓡 3).prod (𝓡 2)) 𝓘(ℝ,ℂ) ∞ (fun q : S3 × S2Type=>s3Alpha q.1) :=
    contMDiff_s3Alpha.comp contMDiff_fst
  have hb : ContMDiff ((𝓡 3).prod (𝓡 2)) 𝓘(ℝ,ℂ) ∞ (fun q : S3 × S2Type=>s3Beta q.1) :=
    contMDiff_s3Beta.comp contMDiff_fst
  have hz : ContMDiff ((𝓡 3).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (fun q : S3 × S2Type=>s2Z q.2) :=
    contMDiff_s2Z.comp contMDiff_snd
  have hw : ContMDiff ((𝓡 3).prod (𝓡 2)) 𝓘(ℝ,ℂ) ∞ (fun q : S3 × S2Type=>s2W q.2) :=
    contMDiff_s2W.comp contMDiff_snd
  have ha_star:=Complex.conjCLE.contDiff.contMDiff.comp ha
  have hw_star:=Complex.conjCLE.contDiff.contMDiff.comp hw
  have hz' : ContMDiff ((𝓡 3).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (fun q : S3 × S2Type=>s2Z (su2Act q.1 q.2)) :=
    (((contDiff_complex_normSq.contMDiff.comp ha).sub
        (contDiff_complex_normSq.contMDiff.comp hb)).mul hz).sub
      (contMDiff_const.mul (Complex.reCLM.contDiff.contMDiff.comp ((ha.mul hb).mul hw_star)))
  have hw' : ContMDiff ((𝓡 3).prod (𝓡 2)) 𝓘(ℝ,ℂ) ∞ (fun q : S3 × S2Type=>s2W (su2Act q.1 q.2)):=by
    have ht1 : ContMDiff ((𝓡 3).prod (𝓡 2)) 𝓘(ℝ,ℂ) ∞
        (fun q : S3 × S2Type=>(2 : ℂ) * star (s3Alpha q.1) * s3Beta q.1 * (s2Z q.2 : ℂ)) :=
      (((contMDiff_const (c:=(2 : ℂ))).mul ha_star).mul hb).mul
        (Complex.ofRealCLM.contDiff.contMDiff.comp hz)
    have ht2:=(ha_star.mul ha_star).mul hw
    have ht3:=(hb.mul hb).mul hw_star
    have heq : (fun q : S3 × S2Type=>s2W (su2Act q.1 q.2)) =
        fun q=>(2 * star (s3Alpha q.1) * s3Beta q.1 * (s2Z q.2 : ℂ) +
          (star (s3Alpha q.1) * star (s3Alpha q.1)) * s2W q.2) -
          (s3Beta q.1 * s3Beta q.1) * star (s2W q.2):=by
      funext q;simp [su2Act,sq]
    rw [heq]
    exact (ht1.add ht2).sub ht3
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContMDiff ((𝓡 3).prod (𝓡 2)) 𝓘(ℝ,Fin 3 → ℝ) ∞
      (fun q : S3 × S2Type=>![s2Z (su2Act q.1 q.2),(s2W (su2Act q.1 q.2)).re,
        (s2W (su2Act q.1 q.2)).im]):=by
    rw [contMDiff_pi_space]
    intro i;fin_cases i
    · exact hz'
    · exact Complex.reCLM.contDiff.contMDiff.comp hw'
    · exact Complex.imCLM.contDiff.contMDiff.comp hw'
  have hvec : ContMDiff ((𝓡 3).prod (𝓡 2)) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : S3 × S2Type=>(su2Act q.1 q.2 : EuclideanSpace ℝ (Fin 3))) :=
    e.contDiff.contMDiff.comp hpi
  exact hvec.codRestrict_sphere (n:=2) (fun q=>(su2Act q.1 q.2).2)
def clutchAngle (p : S2Type) : ℝ :=
  (Real.pi / 2) * Real.smoothTransition (1 - 2 * s2Z p)
lemma contMDiff_clutchAngle : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ clutchAngle:=by
  have hlin : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun p : S2Type=>1 - 2 * s2Z p) :=
    contMDiff_const.sub (contMDiff_const.mul contMDiff_s2Z)
  have hst : ContDiff ℝ ∞ Real.smoothTransition:=Real.smoothTransition.contDiff (n:=(⊤ : ℕ∞))
  exact contMDiff_const.mul (hst.contMDiff.comp hlin)
lemma clutchAngle_of_ge_half {p : S2Type} (hp : (1 : ℝ) / 2 ≤ s2Z p) : clutchAngle p=0:=by
  simp only [clutchAngle]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]
lemma clutchAngle_of_nonpos {p : S2Type} (hp : s2Z p ≤ 0) : clutchAngle p=Real.pi / 2:=by
  simp only [clutchAngle]
  rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]
def clutchSU2 (p : S2Type) : S3 :=
  if p∈UMinus then
    mkS3 ((Real.sin (clutchAngle p) : ℝ) * (hopfCocycle p : ℂ))
      ((Real.cos (clutchAngle p) : ℝ) : ℂ) (by
        rw [map_mul,Complex.normSq_ofReal,Circle.normSq_coe,mul_one,Complex.normSq_ofReal]
        have h:=Real.sin_sq_add_cos_sq (clutchAngle p)
        simpa [sq] using h)
  else
    mkS3 0 1 (by simp)
lemma clutchSU2_of_ge_half {p : S2Type} (hp : (1 : ℝ) / 2 ≤ s2Z p) :
    clutchSU2 p=mkS3 0 1 (by simp):=by
  have ha:=clutchAngle_of_ge_half hp
  simp only [clutchSU2]
  split_ifs
  · apply s3_ext<;>simp [ha]
  · rfl
lemma clutchSU2_of_nonpos {p : S2Type} (hp : s2Z p ≤ 0) :
    clutchSU2 p=su2Diag (hopfCocycle p):=by
  have hUM : p∈UMinus:=by show s2Z p < 1;linarith
  have ha:=clutchAngle_of_nonpos hp
  simp only [clutchSU2,hUM,↓reduceIte]
  apply s3_ext<;>simp [ha,su2Diag]
lemma contMDiffOn_clutchSU2 : ContMDiffOn (𝓡 2) (𝓡 3) ∞ clutchSU2 UPlus:=by
  intro p hp
  by_cases hhalf : (1 : ℝ) / 2 < s2Z p
  · have hopen : IsOpen ({ q : S2Type | (1 : ℝ) / 2 < s2Z q }) :=
      isOpen_Ioi.preimage contMDiff_s2Z.continuous
    have hev : ∀ᶠ q in nhds p,clutchSU2 q=mkS3 0 1 (by simp):=by
      filter_upwards [hopen.mem_nhds hhalf] with q hq
      exact clutchSU2_of_ge_half (le_of_lt hq)
    exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt
  · have hUM : p∈UMinus:=by show s2Z p < 1;linarith
    have hopen : IsOpen (UPlus ∩ UMinus):=isOpen_UPlus.inter isOpen_UMinus
    have hsin : ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) ∞ (fun q : S2Type=>((Real.sin (clutchAngle q) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.contMDiff.comp (Real.contDiff_sin.contMDiff.comp contMDiff_clutchAngle)
    have hcos : ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) ∞ (fun q : S2Type=>((Real.cos (clutchAngle q) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.contMDiff.comp (Real.contDiff_cos.contMDiff.comp contMDiff_clutchAngle)
    have hcoc : ContMDiffOn (𝓡 2) 𝓘(ℝ,ℂ) ∞ (fun q : S2Type=>(hopfCocycle q : ℂ)) (UPlus ∩ UMinus) :=
      (contMDiff_coe_sphere (E:=ℂ) (n:=1)).comp_contMDiffOn contMDiffOn_hopfCocycle
    have hα:=hsin.contMDiffOn.mul hcoc
    let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv
    have hpi : ContMDiffOn (𝓡 2) 𝓘(ℝ,Fin 4 → ℝ) ∞
        (fun q : S2Type=>![(((Real.sin (clutchAngle q) : ℝ) : ℂ) * (hopfCocycle q : ℂ)).re,
          (((Real.sin (clutchAngle q) : ℝ) : ℂ) * (hopfCocycle q : ℂ)).im,
          ((Real.cos (clutchAngle q) : ℝ) : ℂ).re,((Real.cos (clutchAngle q) : ℝ) : ℂ).im])
        (UPlus ∩ UMinus):=by
      rw [contMDiffOn_pi_space]
      intro i;fin_cases i
      · exact Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn hα
      · exact Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn hα
      · exact Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn hcos.contMDiffOn
      · exact Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn hcos.contMDiffOn
    have hvec : ContMDiffOn (𝓡 2) 𝓘(ℝ,EuclideanSpace ℝ (Fin 4)) ∞
        (fun q : S2Type=>e ![(((Real.sin (clutchAngle q) : ℝ) : ℂ) * (hopfCocycle q : ℂ)).re,
          (((Real.sin (clutchAngle q) : ℝ) : ℂ) * (hopfCocycle q : ℂ)).im,
          ((Real.cos (clutchAngle q) : ℝ) : ℂ).re,((Real.cos (clutchAngle q) : ℝ) : ℂ).im])
        (UPlus ∩ UMinus) :=
      e.contDiff.contMDiff.comp_contMDiffOn hpi
    have hcl : ContMDiffOn (𝓡 2) (𝓡 3) ∞ clutchSU2 (UPlus ∩ UMinus) :=
      contMDiffOn_codRestrict_sphere (n:=3) hopen hvec (fun q hq=>by
        simp [clutchSU2,hq.2,mkS3,e])
    exact (hcl.contMDiffAt (hopen.mem_nhds ⟨hp,hUM⟩)).contMDiffWithinAt
private def shiftMap (k₁ k₂ m : ℤ) (ξ : XSpace k₁) : XSpace k₂ :=
  if projX k₁ ξ∈UPlus then
    let pq:=xTrivTo k₁ true ξ
    xTrivInv k₂ true (pq.1,su2Act (su2Pow (clutchSU2 pq.1) m) pq.2)
  else
    xTrivInv k₂ false (xTrivTo k₁ false ξ)
private lemma shiftMap_eq_plus (k₁ k₂ m : ℤ) {ξ : XSpace k₁} (hξ : ξ∈xOpen k₁ true) :
    shiftMap k₁ k₂ m ξ =
      xTrivInv k₂ true ((xTrivTo k₁ true ξ).1,
        su2Act (su2Pow (clutchSU2 (xTrivTo k₁ true ξ).1) m) (xTrivTo k₁ true ξ).2):=by
  simp [shiftMap,show projX k₁ ξ∈UPlus from hξ]
private lemma shiftMap_eq_minus (k₁ k₂ m : ℤ) (hk : k₁=k₂+2 * m)
    {ξ : XSpace k₁} (hneg : s2Z (projX k₁ ξ) < 0) :
    shiftMap k₁ k₂ m ξ=xTrivInv k₂ false (xTrivTo k₁ false ξ):=by
  have hUM : projX k₁ ξ∈UMinus:=by show s2Z (projX k₁ ξ) < 1;linarith
  by_cases hUP : projX k₁ ξ∈UPlus
  · rw [shiftMap_eq_plus k₁ k₂ m hUP]
    set p:=projX k₁ ξ
    have hfst : (xTrivTo k₁ true ξ).1=p:=xTrivTo_fst k₁ true ξ
    set qP:=(xTrivTo k₁ true ξ).2
    have hcl : clutchSU2 p=su2Diag (hopfCocycle p):=clutchSU2_of_nonpos (le_of_lt hneg)
    have hact : su2Act (su2Pow (clutchSU2 p) m) qP=rotS2 ((hopfCocycle p)⁻¹ ^ (2 * m)) qP:=by
      rw [hcl,su2Pow_diag,su2Act_diag]
      congr 1
      rw [inv_zpow,inv_zpow,← zpow_mul,mul_comm m 2]
    have htr1 : xTrivTo k₁ false ξ=(p,rotS2 ((hopfCocycle p)⁻¹ ^ k₁) qP):=by
      have h:=xTrivTo_xTrivInv_trans k₁ true false qP hUP hUM
      have hinv : xTrivInv k₁ true (p,qP)=ξ:=by
        rw [← hfst];exact xTrivInv_xTrivTo k₁ true hUP
      rw [hinv] at h
      simpa [cocycleBool] using h
    have htr2 : xTrivTo k₂ false (xTrivInv k₂ true (p,su2Act (su2Pow (clutchSU2 p) m) qP)) =
        xTrivTo k₁ false ξ:=by
      rw [xTrivTo_xTrivInv_trans k₂ true false (su2Act (su2Pow (clutchSU2 p) m) qP) hUP hUM,hact,htr1]
      refine Prod.ext rfl ?_
      simp only [cocycleBool,← rotS2_mul,← zpow_add,hk]
    have hmem : xTrivInv k₂ true (p,su2Act (su2Pow (clutchSU2 p) m) qP)∈xOpen k₂ false:=by
      show projX k₂ _∈UMinus
      rw [← xTrivTo_fst k₂ false,htr2,xTrivTo_fst];exact hUM
    rw [hfst,← xTrivInv_xTrivTo k₂ false hmem,htr2]
  · simp [shiftMap,hUP]
private lemma contMDiff_shiftMap (k₁ k₂ m : ℤ) (hk : k₁=k₂+2 * m) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (shiftMap k₁ k₂ m):=by
  have hfiber_sm : ContMDiffOn ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun pq : S2Type × S2Type=>(pq.1,su2Act (su2Pow (clutchSU2 pq.1) m) pq.2))
      (UPlus ×ˢ Set.univ):=by
    have hg : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡 3) ∞
        (fun pq : S2Type × S2Type=>su2Pow (clutchSU2 pq.1) m) (UPlus ×ˢ Set.univ) :=
      (contMDiff_su2Pow m).comp_contMDiffOn
        (contMDiffOn_clutchSU2.comp contMDiffOn_fst (fun _ hpq=>hpq.1))
    have hsnd : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞
        (fun pq : S2Type × S2Type=>pq.2) (UPlus ×ˢ Set.univ):=contMDiffOn_snd
    have hp : ContMDiffOn ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 2)) ∞
        (fun pq : S2Type × S2Type=>(su2Pow (clutchSU2 pq.1) m,pq.2)) (UPlus ×ˢ Set.univ) :=
      hg.prodMk hsnd
    have hact : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞
        (fun pq : S2Type × S2Type=>su2Act (su2Pow (clutchSU2 pq.1) m) pq.2) (UPlus ×ˢ Set.univ) :=
      fun pq hpq =>
        ContMDiffAt.comp_contMDiffWithinAt pq
          (g:=fun q : S3 × S2Type=>su2Act q.1 q.2)
          (f:=fun r : S2Type × S2Type=>(su2Pow (clutchSU2 r.1) m,r.2))
          (contMDiff_su2Act (su2Pow (clutchSU2 pq.1) m,pq.2)) (hp pq hpq)
    have hfst : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞
        (fun pq : S2Type × S2Type=>pq.1) (UPlus ×ˢ Set.univ):=contMDiffOn_fst
    exact hfst.prodMk hact
  intro ξ
  by_cases hUP : projX k₁ ξ∈UPlus
  · have htr_sm : ContMDiffOn (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ (xTrivTo k₁ true) (xOpen k₁ true) :=
      contMDiffOn_xTrivTo k₁ true
    have harg_sm : ContMDiffOn (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞
        (fun η : XSpace k₁=>((xTrivTo k₁ true η).1,
          su2Act (su2Pow (clutchSU2 (xTrivTo k₁ true η).1) m) (xTrivTo k₁ true η).2))
        (xOpen k₁ true) :=
      hfiber_sm.comp htr_sm
        (fun η hη=>⟨by show (xTrivTo k₁ true η).1∈UPlus;rw [xTrivTo_fst];exact hη,Set.mem_univ _⟩)
    have hcomp_sm : ContMDiffOn (𝓡 4) (𝓡 4) ∞
        (fun η=>xTrivInv k₂ true ((xTrivTo k₁ true η).1,
          su2Act (su2Pow (clutchSU2 (xTrivTo k₁ true η).1) m) (xTrivTo k₁ true η).2))
        (xOpen k₁ true) :=
      (contMDiffOn_xTrivInv k₂ true).comp harg_sm
        (fun η hη=>⟨by show (xTrivTo k₁ true η).1∈UPlus;rw [xTrivTo_fst];exact hη,Set.mem_univ _⟩)
    refine (hcomp_sm.contMDiffAt ((isOpen_xOpen k₁ true).mem_nhds hUP)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_xOpen k₁ true).mem_nhds hUP] with η hη
    exact shiftMap_eq_plus k₁ k₂ m hη
  · have hneg : s2Z (projX k₁ ξ) < 0:=by
      have hnot : ¬ (-1 < s2Z (projX k₁ ξ)):=hUP
      linarith
    have hopen : IsOpen ({ η : XSpace k₁ | s2Z (projX k₁ η) < 0 }) :=
      isOpen_Iio.preimage (contMDiff_s2Z.continuous.comp (continuous_projX k₁))
    have hsub : { η : XSpace k₁ | s2Z (projX k₁ η) < 0 }⊆xOpen k₁ false:=fun η hη=>by
      show s2Z (projX k₁ η) < 1;linarith [show s2Z (projX k₁ η) < 0 from hη]
    have hcomp_sm : ContMDiffOn (𝓡 4) (𝓡 4) ∞
        (fun η=>xTrivInv k₂ false (xTrivTo k₁ false η)) (xOpen k₁ false) :=
      (contMDiffOn_xTrivInv k₂ false).comp (contMDiffOn_xTrivTo k₁ false)
        (fun η hη=>⟨by show (xTrivTo k₁ false η).1∈UMinus;rw [xTrivTo_fst];exact hη,Set.mem_univ _⟩)
    refine (hcomp_sm.contMDiffAt ((isOpen_xOpen k₁ false).mem_nhds (hsub hneg))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hneg] with η hη
    exact shiftMap_eq_minus k₁ k₂ m hk hη
theorem hirzebruch_shift_two (k m : ℤ) :
    Nonempty (Diffeomorph (𝓡 4) (𝓡 4) (XSpace (k+2 * m)) (XSpace k) ∞):=by
  have hk1 : k+2 * m=k+2 * m:=rfl
  have hk2 : k=(k+2 * m)+2 * (-m):=by ring
  refine ⟨{
    toFun:=shiftMap (k+2 * m) k m
    invFun:=shiftMap k (k+2 * m) (-m)
    left_inv:=fun ξ=>by
      by_cases hUP : projX (k+2 * m) ξ∈UPlus
      · rw [shiftMap_eq_plus (k+2 * m) k m hUP]
        set p:=(xTrivTo (k+2 * m) true ξ).1
        set q:=(xTrivTo (k+2 * m) true ξ).2
        have hp : p∈UPlus:=by rw [show p=projX (k+2 * m) ξ from xTrivTo_fst _ _ _];exact hUP
        have hmem : xTrivInv k true (p,su2Act (su2Pow (clutchSU2 p) m) q)∈xOpen k true:=by
          show projX k _∈UPlus
          rw [← xTrivTo_fst k true,xTrivTo_xTrivInv k true _ hp];exact hp
        rw [shiftMap_eq_plus k (k+2 * m) (-m) hmem,xTrivTo_xTrivInv k true _ hp,
          ← su2Act_mul,su2Pow_mul_inv,su2Act_one]
        exact xTrivInv_xTrivTo (k+2 * m) true hUP
      · have hneg : s2Z (projX (k+2 * m) ξ) < 0:=by
          have hnot : ¬ (-1 < s2Z (projX (k+2 * m) ξ)):=hUP
          linarith
        have hUM : projX (k+2 * m) ξ∈UMinus:=by show s2Z (projX (k+2 * m) ξ) < 1;linarith
        rw [shiftMap_eq_minus (k+2 * m) k m hk1 hneg]
        have hneg2 : s2Z (projX k (xTrivInv k false (xTrivTo (k+2 * m) false ξ))) < 0:=by
          rw [← xTrivTo_fst k false,
            xTrivTo_xTrivInv k false _ (by rw [xTrivTo_fst];exact hUM),xTrivTo_fst]
          exact hneg
        rw [shiftMap_eq_minus k (k+2 * m) (-m) hk2 hneg2,
          xTrivTo_xTrivInv k false _ (by rw [xTrivTo_fst];exact hUM),
          xTrivInv_xTrivTo (k+2 * m) false hUM]
    right_inv:=fun ξ=>by
      by_cases hUP : projX k ξ∈UPlus
      · rw [shiftMap_eq_plus k (k+2 * m) (-m) hUP]
        set p:=(xTrivTo k true ξ).1
        set q:=(xTrivTo k true ξ).2
        have hp : p∈UPlus:=by rw [show p=projX k ξ from xTrivTo_fst _ _ _];exact hUP
        have hmem : xTrivInv (k+2 * m) true (p,su2Act (su2Pow (clutchSU2 p) (-m)) q) ∈
            xOpen (k+2 * m) true:=by
          show projX (k+2 * m) _∈UPlus
          rw [← xTrivTo_fst (k+2 * m) true,xTrivTo_xTrivInv (k+2 * m) true _ hp];exact hp
        rw [shiftMap_eq_plus (k+2 * m) k m hmem,xTrivTo_xTrivInv (k+2 * m) true _ hp,
          ← su2Act_mul,su2Mul_pow_neg,su2Act_one]
        exact xTrivInv_xTrivTo k true hUP
      · have hneg : s2Z (projX k ξ) < 0:=by
          have hnot : ¬ (-1 < s2Z (projX k ξ)):=hUP
          linarith
        have hUM : projX k ξ∈UMinus:=by show s2Z (projX k ξ) < 1;linarith
        rw [shiftMap_eq_minus k (k+2 * m) (-m) hk2 hneg]
        have hneg2 : s2Z (projX (k+2 * m) (xTrivInv (k+2 * m) false (xTrivTo k false ξ))) < 0:=by
          rw [← xTrivTo_fst (k+2 * m) false,
            xTrivTo_xTrivInv (k+2 * m) false _ (by rw [xTrivTo_fst];exact hUM),xTrivTo_fst]
          exact hneg
        rw [shiftMap_eq_minus (k+2 * m) k m hk1 hneg2,
          xTrivTo_xTrivInv (k+2 * m) false _ (by rw [xTrivTo_fst];exact hUM),
          xTrivInv_xTrivTo k false hUM]
    contMDiff_toFun:=contMDiff_shiftMap (k+2 * m) k m hk1
    contMDiff_invFun:=contMDiff_shiftMap k (k+2 * m) (-m) hk2 }⟩
theorem hirzebruch_diffeo_of_even {k : ℤ} (hk : Even k) :
    Nonempty (Diffeomorph (𝓡 4) ((𝓡 2).prod (𝓡 2)) (XSpace k) (S2Type × S2Type) ∞):=by
  obtain ⟨m,hm⟩:=hk
  have heq : k=0+2 * m:=by omega
  subst heq
  obtain ⟨e1⟩:=hirzebruch_shift_two 0 m
  obtain ⟨e2⟩:=hirzebruch_zero_diffeo_prod
  exact ⟨e1.trans e2⟩
theorem hirzebruch_diffeo_one_of_odd {k : ℤ} (hk : ¬ Even k) :
    Nonempty (Diffeomorph (𝓡 4) (𝓡 4) (XSpace k) (XSpace 1) ∞):=by
  have hodd : Odd k:=Int.not_even_iff_odd.mp hk
  obtain ⟨m,hm⟩:=hodd
  have heq : k=1+2 * m:=by omega
  subst heq
  exact hirzebruch_shift_two 1 m
end MO20971.Hirzebruch
end
section
namespace MO20971.SpinCover
open scoped Matrix ComplexConjugate Topology
open Set Filter
def dot6 (u v : Fin 6 → ℝ) : ℝ:=∑ i : Fin 6,u i * v i
lemma dot6_comm (u v : Fin 6 → ℝ) : dot6 u v=dot6 v u:=by
  simp only [dot6,mul_comm]
lemma dot6_add_left (u₁ u₂ v : Fin 6 → ℝ) : dot6 (u₁+u₂) v=dot6 u₁ v+dot6 u₂ v:=by
  simp only [dot6,Pi.add_apply,add_mul,Finset.sum_add_distrib]
lemma dot6_sub_left (u₁ u₂ v : Fin 6 → ℝ) : dot6 (u₁ - u₂) v=dot6 u₁ v - dot6 u₂ v:=by
  simp only [dot6,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
lemma dot6_smul_left (c : ℝ) (u v : Fin 6 → ℝ) : dot6 (c•u) v=c * dot6 u v:=by
  simp only [dot6,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
lemma dot6_smul_right (c : ℝ) (u v : Fin 6 → ℝ) : dot6 u (c•v)=c * dot6 u v:=by
  rw [dot6_comm,dot6_smul_left,dot6_comm]
lemma dot6_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 6 → ℝ) (v : Fin 6 → ℝ) :
    dot6 (∑ j∈s,f j) v=∑ j∈s,dot6 (f j) v:=by
  induction s using Finset.cons_induction with
  | empty=>simp [dot6]
  | cons a s ha ih=>rw [Finset.sum_cons,dot6_add_left,ih,Finset.sum_cons]
lemma dot6_self_nonneg (u : Fin 6 → ℝ) : 0 ≤ dot6 u u :=
  Finset.sum_nonneg fun _ _=>mul_self_nonneg _
lemma dot6_self_eq_zero_iff (u : Fin 6 → ℝ) : dot6 u u=0↔u=0:=by
  constructor
  · intro h
    funext i
    have hge : ∀ j∈(Finset.univ : Finset (Fin 6)),0 ≤ u j * u j:=fun j _=>mul_self_nonneg _
    have hi:=(Finset.sum_eq_zero_iff_of_nonneg hge).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl;simp [dot6]
lemma dot6_mulVec_orth {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Qᵀ * Q=1) (u v : Fin 6 → ℝ) :
    dot6 (Q.mulVec u) (Q.mulVec v)=dot6 u v:=by
  have h1 : dot6 (Q.mulVec u) (Q.mulVec v)=dotProduct (Q.mulVec u) (Q.mulVec v):=rfl
  rw [h1,Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,hQ,Matrix.vecMul_one]
  rfl
lemma continuous_dot6 {α : Type*} [TopologicalSpace α] {u v : α → Fin 6 → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun a=>dot6 (u a) (v a)) :=
  continuous_finsetSum _ fun i _=>((continuous_apply i).comp hu).mul ((continuous_apply i).comp hv)
def gsVecAux (v : Fin 6 → Fin 6 → ℝ) : ℕ → Fin 6 → ℝ
  | 0=>(Real.sqrt (dot6 (v 0) (v 0)))⁻¹•v 0
  | k+1 =>
    if hk : k+1 < 6 then
      let w:=v ⟨k+1,hk⟩ - ∑ j : Fin (k+1),dot6 (v ⟨k+1,hk⟩) (gsVecAux v j.1)•gsVecAux v j.1
      (Real.sqrt (dot6 w w))⁻¹•w
    else 0
def gsPreAux (v : Fin 6 → Fin 6 → ℝ) : (k : ℕ) → k < 6 → Fin 6 → ℝ
  | 0,_=>v 0
  | k+1,hk =>
    v ⟨k+1,hk⟩ - ∑ j : Fin (k+1),dot6 (v ⟨k+1,hk⟩) (gsVecAux v j.1)•gsVecAux v j.1
lemma gsVecAux_eq_normalize (v : Fin 6 → Fin 6 → ℝ) (k : ℕ) (hk : k < 6) :
    gsVecAux v k=(Real.sqrt (dot6 (gsPreAux v k hk) (gsPreAux v k hk)))⁻¹•gsPreAux v k hk:=by
  cases k with
  | zero=>simp [gsVecAux,gsPreAux]
  | succ k=>simp [gsVecAux,gsPreAux,hk]
def gsCol (B : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j=>gsVecAux (fun c r=>B r c) j.1 i
def gsRow (A : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (gsCol Aᵀ)ᵀ
lemma gsVecAux_mem_span (v : Fin 6 → Fin 6 → ℝ) (k : ℕ) (hk : k < 6) :
    gsVecAux v k∈Submodule.span ℝ (Set.image v { j : Fin 6 | j.1 ≤ k }):=by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [gsVecAux_eq_normalize v k hk]
    refine Submodule.smul_mem _ _ ?_
    cases k with
    | zero =>
      exact Submodule.subset_span ⟨0,show (0 : Fin 6).1 ≤ 0 from le_rfl,rfl⟩
    | succ k =>
      simp only [gsPreAux]
      refine Submodule.sub_mem _
        (Submodule.subset_span ⟨⟨k+1,hk⟩,show (⟨k+1,hk⟩ : Fin 6).1 ≤ k+1 from le_rfl,rfl⟩) ?_
      refine Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ ?_
      have hj_lt : j.1 < 6:=lt_trans j.2 hk
      have hsub : Set.image v { i : Fin 6 | i.1 ≤ j.1 }⊆Set.image v { i : Fin 6 | i.1 ≤ k+1 } :=
        Set.image_mono fun i hi=>le_trans hi (Nat.le_of_lt j.2)
      exact Submodule.span_mono hsub (ih j.1 j.2 hj_lt)
lemma gsPreAux_ne_zero_of_linIndep {v : Fin 6 → Fin 6 → ℝ} (hv : LinearIndependent ℝ v)
    (k : ℕ) (hk : k < 6) : gsPreAux v k hk≠0:=by
  cases k with
  | zero =>
    exact hv.ne_zero 0
  | succ k =>
    intro h0
    simp only [gsPreAux,sub_eq_zero] at h0
    have hmem : v ⟨k+1,hk⟩∈Submodule.span ℝ (v '' { j : Fin 6 | j.1 < k+1 }):=by
      rw [h0]
      refine Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ ?_
      have hj_lt : j.1 < 6:=lt_trans j.2 hk
      have hsub : v '' { i : Fin 6 | i.1 ≤ j.1 }⊆v '' { i : Fin 6 | i.1 < k+1 } :=
        Set.image_mono fun i hi=>lt_of_le_of_lt hi j.2
      exact Submodule.span_mono hsub (gsVecAux_mem_span v j.1 hj_lt)
    have hsub2 : ({ j : Fin 6 | j.1 < k+1 } : Set (Fin 6))⊆(Set.univ \ {⟨k+1,hk⟩}):=by
      intro j hj
      refine ⟨Set.mem_univ j,?_⟩
      intro heq
      rw [Set.mem_singleton_iff] at heq
      subst heq
      exact lt_irrefl (k+1) (show k+1 < k+1 from hj)
    have hmem2 : v ⟨k+1,hk⟩∈Submodule.span ℝ (v '' (Set.univ \ {⟨k+1,hk⟩})) :=
      Submodule.span_mono (Set.image_mono hsub2) hmem
    exact linearIndependent_iff_notMem_span.mp hv ⟨k+1,hk⟩ hmem2
lemma gsVecAux_orthonormal {v : Fin 6 → Fin 6 → ℝ} (hv : LinearIndependent ℝ v) :
    ∀ k,k < 6 → dot6 (gsVecAux v k) (gsVecAux v k)=1 ∧
      ∀ j,j < k → dot6 (gsVecAux v k) (gsVecAux v j)=0:=by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hne : gsPreAux v k hk≠0:=gsPreAux_ne_zero_of_linIndep hv k hk
    have hpos : 0 < dot6 (gsPreAux v k hk) (gsPreAux v k hk) :=
      lt_of_le_of_ne (dot6_self_nonneg _) (Ne.symm (mt (dot6_self_eq_zero_iff _).mp hne))
    have hnorm : dot6 (gsVecAux v k) (gsVecAux v k)=1:=by
      rw [gsVecAux_eq_normalize v k hk,dot6_smul_left,dot6_smul_right]
      have hsq : Real.sqrt (dot6 (gsPreAux v k hk) (gsPreAux v k hk)) *
          Real.sqrt (dot6 (gsPreAux v k hk) (gsPreAux v k hk)) =
          dot6 (gsPreAux v k hk) (gsPreAux v k hk):=Real.mul_self_sqrt hpos.le
      have hsne : Real.sqrt (dot6 (gsPreAux v k hk) (gsPreAux v k hk))≠0:=(Real.sqrt_pos.mpr hpos).ne'
      calc (Real.sqrt (dot6 (gsPreAux v k hk) (gsPreAux v k hk)))⁻¹ *
            ((Real.sqrt (dot6 (gsPreAux v k hk) (gsPreAux v k hk)))⁻¹ *
              dot6 (gsPreAux v k hk) (gsPreAux v k hk))
          = (Real.sqrt (dot6 (gsPreAux v k hk) (gsPreAux v k hk)))⁻¹ *
            ((Real.sqrt (dot6 (gsPreAux v k hk) (gsPreAux v k hk)))⁻¹ *
              (Real.sqrt (dot6 (gsPreAux v k hk) (gsPreAux v k hk)) *
                Real.sqrt (dot6 (gsPreAux v k hk) (gsPreAux v k hk)))):=by rw [hsq]
        _=1:=by field_simp [hsne]
    refine ⟨hnorm,fun j hj=>?_⟩
    cases k with
    | zero=>omega
    | succ k =>
      rw [gsVecAux_eq_normalize v (k+1) hk,dot6_smul_left]
      suffices h0 : dot6 (gsPreAux v (k+1) hk) (gsVecAux v j)=0 by rw [h0,mul_zero]
      simp only [gsPreAux,dot6_sub_left,dot6_sum_left]
      have hsum : ∑ i : Fin (k+1),
          dot6 (dot6 (v ⟨k+1,hk⟩) (gsVecAux v i.1)•gsVecAux v i.1) (gsVecAux v j) =
          dot6 (v ⟨k+1,hk⟩) (gsVecAux v j):=by
        rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin (k+1))]
        · rw [dot6_smul_left,(ih j hj (lt_trans hj hk)).1,mul_one]
        · intro i _ hine
          rw [dot6_smul_left]
          have hne_val : i.1≠j:=fun h=>hine (Fin.ext h)
          have horth : dot6 (gsVecAux v i.1) (gsVecAux v j)=0:=by
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · rw [dot6_comm];exact (ih j hj (lt_trans hj hk)).2 i.1 hlt
            · exact (ih i.1 i.2 (lt_trans i.2 hk)).2 j hgt
          rw [horth,mul_zero]
        · intro hmem;exact absurd (Finset.mem_univ _) hmem
      rw [hsum,sub_self]
lemma linIndep_cols_of_det_ne_zero {B : Matrix (Fin 6) (Fin 6) ℝ} (hdet : B.det≠0) :
    LinearIndependent ℝ (fun c r : Fin 6=>B r c):=by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmul : B.mulVec g=0:=by
    funext r
    have hr:=congrFun hg r
    simpa [Matrix.mulVec,dotProduct,mul_comm] using hr
  by_contra hne
  have hg0 : g≠0:=fun h=>hne (fun i=>congrFun h i)
  exact hdet ((Matrix.exists_mulVec_eq_zero_iff.mp ⟨g,hg0,hmul⟩))
lemma gsCol_orth {B : Matrix (Fin 6) (Fin 6) ℝ} (hdet : B.det≠0) :
    (gsCol B)ᵀ * gsCol B=1:=by
  have hli:=linIndep_cols_of_det_ne_zero hdet
  have horth:=gsVecAux_orthonormal hli
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,gsCol,Matrix.of_apply,Matrix.one_apply]
  change dot6 (gsVecAux (fun c r=>B r c) i.1) (gsVecAux (fun c r=>B r c) j.1)=_
  by_cases hij : i=j
  · subst hij;simp [(horth i.1 i.2).1]
  · simp only [hij,↓reduceIte]
    have hne : i.1≠j.1:=fun h=>hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [dot6_comm];exact (horth j.1 j.2).2 i.1 hlt
    · exact (horth i.1 i.2).2 j.1 hgt
lemma gsVecAux_mulVec_orth {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Qᵀ * Q=1)
    (v : Fin 6 → Fin 6 → ℝ) (k : ℕ) :
    gsVecAux (fun c=>Q.mulVec (v c)) k=Q.mulVec (gsVecAux v k):=by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      simp only [gsVecAux,dot6_mulVec_orth hQ,Matrix.mulVec_smul]
    | succ k =>
      simp only [gsVecAux]
      split_ifs with hk
      · have hsum : ∑ j : Fin (k+1),
            dot6 (Q.mulVec (v ⟨k+1,hk⟩)) (gsVecAux (fun c=>Q.mulVec (v c)) j.1) •
              gsVecAux (fun c=>Q.mulVec (v c)) j.1 =
            Q.mulVec (∑ j : Fin (k+1),
              dot6 (v ⟨k+1,hk⟩) (gsVecAux v j.1)•gsVecAux v j.1):=by
          rw [Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun j _=>?_
          rw [ih j.1 j.2,dot6_mulVec_orth hQ,Matrix.mulVec_smul]
        have hw : Q.mulVec (v ⟨k+1,hk⟩) -
            ∑ j : Fin (k+1),
              dot6 (Q.mulVec (v ⟨k+1,hk⟩)) (gsVecAux (fun c=>Q.mulVec (v c)) j.1) •
                gsVecAux (fun c=>Q.mulVec (v c)) j.1 =
            Q.mulVec (v ⟨k+1,hk⟩ -
              ∑ j : Fin (k+1),dot6 (v ⟨k+1,hk⟩) (gsVecAux v j.1)•gsVecAux v j.1):=by
          rw [hsum,Matrix.mulVec_sub]
        rw [hw,dot6_mulVec_orth hQ,Matrix.mulVec_smul]
      · simp [Matrix.mulVec_zero]
lemma gsCol_mul_orth_left {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Qᵀ * Q=1)
    (B : Matrix (Fin 6) (Fin 6) ℝ) : gsCol (Q * B)=Q * gsCol B:=by
  ext i j
  have hcols : (fun c r : Fin 6=>(Q * B) r c)=fun c=>Q.mulVec (fun r=>B r c):=by
    funext c r;simp [Matrix.mul_apply,Matrix.mulVec,dotProduct]
  simp only [gsCol,Matrix.of_apply,hcols,gsVecAux_mulVec_orth hQ]
  rfl
lemma gsRow_orth {A : Matrix (Fin 6) (Fin 6) ℝ} (hdet : A.det≠0) :
    (gsRow A)ᵀ * gsRow A=1:=by
  have hdetT : Aᵀ.det≠0:=by rwa [Matrix.det_transpose]
  have h1 : (gsCol Aᵀ)ᵀ * gsCol Aᵀ=1:=gsCol_orth hdetT
  have hmul : gsRow A * (gsRow A)ᵀ=1:=by
    simp only [gsRow,Matrix.transpose_transpose]
    exact h1
  exact mul_eq_one_comm.mp hmul
lemma gsRow_mul_orth_right {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Qᵀ * Q=1)
    (A : Matrix (Fin 6) (Fin 6) ℝ) : gsRow (A * Q)=gsRow A * Q:=by
  have hQT : Qᵀᵀ * Qᵀ=1:=by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hQ
  simp only [gsRow,Matrix.transpose_mul,gsCol_mul_orth_left hQT,Matrix.transpose_transpose]
lemma continuous_gsRow_comp {α : Type*} [TopologicalSpace α]
    {A : α → Matrix (Fin 6) (Fin 6) ℝ} (hA : Continuous A) (hdet : ∀ a,(A a).det≠0) :
    Continuous (fun a=>gsRow (A a)):=by
  let v : α → Fin 6 → Fin 6 → ℝ:=fun a c r=>(A a)ᵀ r c
  have hv_cont : ∀ c : Fin 6,Continuous (fun a=>v a c):=fun c =>
    continuous_pi fun r=>(continuous_apply c).comp ((continuous_apply r).comp
      (hA.matrix_transpose))
  have hgs_cont : ∀ k : ℕ,Continuous (fun a=>gsVecAux (v a) k):=by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 6
      · have hpre_cont : Continuous (fun a=>gsPreAux (v a) k hk):=by
          cases k with
          | zero=>exact hv_cont 0
          | succ k =>
            refine (hv_cont ⟨k+1,hk⟩).sub ?_
            exact continuous_finsetSum _ fun j _ =>
              (continuous_dot6 (hv_cont ⟨k+1,hk⟩) (ih j.1 j.2)).smul (ih j.1 j.2)
        have hne : ∀ a,Real.sqrt (dot6 (gsPreAux (v a) k hk) (gsPreAux (v a) k hk))≠0:=by
          intro a
          have hli:=linIndep_cols_of_det_ne_zero (by rw [Matrix.det_transpose];exact hdet a)
          have h0:=gsPreAux_ne_zero_of_linIndep hli k hk
          exact (Real.sqrt_pos.mpr (lt_of_le_of_ne (dot6_self_nonneg _)
            (Ne.symm (mt (dot6_self_eq_zero_iff _).mp h0)))).ne'
        have heq : (fun a=>gsVecAux (v a) k) =
            fun a=>(Real.sqrt (dot6 (gsPreAux (v a) k hk) (gsPreAux (v a) k hk)))⁻¹ •
              gsPreAux (v a) k hk:=funext fun a=>gsVecAux_eq_normalize (v a) k hk
        rw [heq]
        exact ((Real.continuous_sqrt.comp (continuous_dot6 hpre_cont hpre_cont)).inv₀ hne).smul hpre_cont
      · cases k with
        | zero=>omega
        | succ k =>
          have heq : (fun a=>gsVecAux (v a) (k+1))=fun _=>0:=by
            funext a;simp [gsVecAux,hk]
          rw [heq];exact continuous_const
  refine continuous_pi fun i=>continuous_pi fun j=>?_
  exact (continuous_apply j).comp (hgs_cont i.1)
def vecToM (v : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    match i.1,j.1 with
    | 0,1=>Complex.mk (v 0) (v 1)
    | 0,2=>Complex.mk (v 2) (v 3)
    | 0,3=>Complex.mk (v 4) (v 5)
    | 1,0=>-Complex.mk (v 0) (v 1)
    | 1,2=>conj (Complex.mk (v 4) (v 5))
    | 1,3=>-conj (Complex.mk (v 2) (v 3))
    | 2,0=>-Complex.mk (v 2) (v 3)
    | 2,1=>-conj (Complex.mk (v 4) (v 5))
    | 2,3=>conj (Complex.mk (v 0) (v 1))
    | 3,0=>-Complex.mk (v 4) (v 5)
    | 3,1=>conj (Complex.mk (v 2) (v 3))
    | 3,2=>-conj (Complex.mk (v 0) (v 1))
    | _,_=>0
def mToVec (M : Matrix (Fin 4) (Fin 4) ℂ) : Fin 6 → ℝ :=
  fun i =>
    match i.1 with
    | 0=>(M 0 1).re
    | 1=>(M 0 1).im
    | 2=>(M 0 2).re
    | 3=>(M 0 2).im
    | 4=>(M 0 3).re
    | _=>(M 0 3).im
def InV (M : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  Mᵀ=-M∧M 2 3=conj (M 0 1)∧M 3 1=conj (M 0 2)∧M 1 2=conj (M 0 3)
lemma vecToM_inV (v : Fin 6 → ℝ) : InV (vecToM v):=by
  refine ⟨?_,by simp [vecToM],by simp [vecToM],by simp [vecToM]⟩
  ext i j
  fin_cases i<;>fin_cases j<;>simp [vecToM]
lemma vecToM_mToVec {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : InV M) : vecToM (mToVec M)=M:=by
  obtain ⟨hskew,h23,h31,h12⟩:=hM
  have hdiag : ∀ i : Fin 4,M i i=0:=fun i=>by
    have h:=congrFun (congrFun hskew i) i
    simp only [Matrix.transpose_apply,Matrix.neg_apply] at h
    have h2 : (2 : ℂ) * M i i=0:=by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hji : ∀ i j : Fin 4,M j i=-M i j:=fun i j=>by
    have h:=congrFun (congrFun hskew i) j
    simpa [Matrix.transpose_apply,Matrix.neg_apply] using h
  ext i j
  fin_cases i<;>fin_cases j<;>dsimp only
  · simp [vecToM,hdiag 0]
  · apply Complex.ext<;>simp [vecToM,mToVec]
  · apply Complex.ext<;>simp [vecToM,mToVec]
  · apply Complex.ext<;>simp [vecToM,mToVec]
  · change _=M 1 0;rw [hji 0 1];apply Complex.ext<;>simp [vecToM,mToVec]
  · simp [vecToM,hdiag 1]
  · change _=M 1 2;rw [h12];apply Complex.ext<;>simp [vecToM,mToVec]
  · change _=M 1 3;rw [hji 3 1,h31];apply Complex.ext<;>simp [vecToM,mToVec]
  · change _=M 2 0;rw [hji 0 2];apply Complex.ext<;>simp [vecToM,mToVec]
  · change _=M 2 1;rw [hji 1 2,h12];apply Complex.ext<;>simp [vecToM,mToVec]
  · simp [vecToM,hdiag 2]
  · change _=M 2 3;rw [h23];apply Complex.ext<;>simp [vecToM,mToVec]
  · change _=M 3 0;rw [hji 0 3];apply Complex.ext<;>simp [vecToM,mToVec]
  · change _=M 3 1;rw [h31];apply Complex.ext<;>simp [vecToM,mToVec]
  · change _=M 3 2;rw [hji 2 3,h23];apply Complex.ext<;>simp [vecToM,mToVec]
  · simp [vecToM,hdiag 3]
lemma mToVec_vecToM (v : Fin 6 → ℝ) : mToVec (vecToM v)=v:=by
  funext i;fin_cases i<;>simp [mToVec,vecToM]
lemma vecToM_add (u v : Fin 6 → ℝ) : vecToM (u+v)=vecToM u+vecToM v:=by
  ext i j;fin_cases i<;>fin_cases j<;>apply Complex.ext<;>simp [vecToM]<;>ring
lemma vecToM_smul (c : ℝ) (v : Fin 6 → ℝ) : vecToM (c•v)=(c : ℂ)•vecToM v:=by
  ext i j;fin_cases i<;>fin_cases j<;>apply Complex.ext<;>simp [vecToM]
lemma mToVec_add (M N : Matrix (Fin 4) (Fin 4) ℂ) : mToVec (M+N)=mToVec M+mToVec N:=by
  funext i;fin_cases i<;>simp [mToVec]
lemma mToVec_smul (c : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    mToVec ((c : ℂ)•M)=c•mToVec M:=by
  funext i;fin_cases i<;>simp [mToVec]
lemma inV_add {M N : Matrix (Fin 4) (Fin 4) ℂ} (hM : InV M) (hN : InV N) : InV (M+N):=by
  refine ⟨by rw [Matrix.transpose_add,hM.1,hN.1,neg_add],?_,?_,?_⟩ <;>
    simp [hM.2.1,hN.2.1,hM.2.2.1,hN.2.2.1,hM.2.2.2,hN.2.2.2]
lemma inV_smul (c : ℝ) {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : InV M) : InV ((c : ℂ)•M):=by
  refine ⟨by rw [Matrix.transpose_smul,hM.1,smul_neg],?_,?_,?_⟩ <;>
    simp [hM.2.1,hM.2.2.1,hM.2.2.2]
lemma inV_isClosed : IsClosed { M : Matrix (Fin 4) (Fin 4) ℂ | InV M }:=by
  have h1 : IsClosed { M : Matrix (Fin 4) (Fin 4) ℂ | Mᵀ=-M } :=
    isClosed_eq continuous_id.matrix_transpose continuous_neg
  have h2 : IsClosed { M : Matrix (Fin 4) (Fin 4) ℂ | M 2 3=conj (M 0 1) } :=
    isClosed_eq ((continuous_apply 3).comp (continuous_apply 2))
      (Complex.continuous_conj.comp ((continuous_apply 1).comp (continuous_apply 0)))
  have h3 : IsClosed { M : Matrix (Fin 4) (Fin 4) ℂ | M 3 1=conj (M 0 2) } :=
    isClosed_eq ((continuous_apply 1).comp (continuous_apply 3))
      (Complex.continuous_conj.comp ((continuous_apply 2).comp (continuous_apply 0)))
  have h4 : IsClosed { M : Matrix (Fin 4) (Fin 4) ℂ | M 1 2=conj (M 0 3) } :=
    isClosed_eq ((continuous_apply 2).comp (continuous_apply 1))
      (Complex.continuous_conj.comp ((continuous_apply 3).comp (continuous_apply 0)))
  exact h1.inter (h2.inter (h3.inter h4))
def piMat (U : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j=>mToVec (U * vecToM (Pi.single j 1) * Uᵀ) i
lemma piMat_mulVec (U : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 6 → ℝ) :
    (piMat U).mulVec v=mToVec (U * vecToM v * Uᵀ):=by
  have hv : v=∑ j : Fin 6,v j•Pi.single j (1 : ℝ):=by
    funext i;simp [Finset.sum_apply,Pi.single_apply]
  have hvec : vecToM v=∑ j : Fin 6,(v j : ℂ)•vecToM (Pi.single j 1):=by
    conv_lhs=>rw [hv]
    clear hv
    suffices ∀ (s : Finset (Fin 6)),
        vecToM (∑ j∈s,v j•Pi.single j (1 : ℝ))=∑ j∈s,(v j : ℂ)•vecToM (Pi.single j 1) from
      this Finset.univ
    intro s;induction s using Finset.cons_induction with
    | empty=>ext i j;fin_cases i<;>fin_cases j<;>apply Complex.ext<;>simp [vecToM]
    | cons a s ha ih=>rw [Finset.sum_cons,vecToM_add,vecToM_smul,ih,Finset.sum_cons]
  have hM : U * vecToM v * Uᵀ=∑ j : Fin 6,(v j : ℂ)•(U * vecToM (Pi.single j 1) * Uᵀ):=by
    rw [hvec,Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _=>?_
    rw [Matrix.mul_smul,Matrix.smul_mul]
  rw [hM]
  have hmSum : ∀ (s : Finset (Fin 6)) (f : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ),
      mToVec (∑ j∈s,f j)=∑ j∈s,mToVec (f j):=by
    intro s f;induction s using Finset.cons_induction with
    | empty=>funext i;fin_cases i<;>simp [mToVec]
    | cons a s ha ih=>rw [Finset.sum_cons,mToVec_add,ih,Finset.sum_cons]
  rw [hmSum]
  funext i
  simp only [Matrix.mulVec,dotProduct,piMat,Matrix.of_apply,Finset.sum_apply,mToVec_smul,
    Pi.smul_apply,smul_eq_mul,mul_comm]
def IsSpin6 (U : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  Uᴴ * U=1 ∧
  (∀ M : Matrix (Fin 4) (Fin 4) ℂ,InV M → InV (U * M * Uᵀ)) ∧
  (∀ M : Matrix (Fin 4) (Fin 4) ℂ,InV M → InV (Uᴴ * M * Uᴴᵀ))
lemma isSpin6_one : IsSpin6 1 :=
  ⟨by simp,fun _ hM=>by simpa using hM,fun _ hM=>by simpa using hM⟩
lemma isSpin6_mul {U V : Matrix (Fin 4) (Fin 4) ℂ} (hU : IsSpin6 U) (hV : IsSpin6 V) :
    IsSpin6 (U * V):=by
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hU.1,Matrix.one_mul,hV.1]
  · intro M hM
    have h:=hU.2.1 (V * M * Vᵀ) (hV.2.1 M hM)
    simpa [Matrix.transpose_mul,Matrix.mul_assoc] using h
  · intro M hM
    have h:=hV.2.2 (Uᴴ * M * Uᴴᵀ) (hU.2.2 M hM)
    simpa [Matrix.conjTranspose_mul,Matrix.transpose_mul,Matrix.mul_assoc] using h
lemma isSpin6_conjTranspose {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : IsSpin6 U) : IsSpin6 Uᴴ:=by
  have hUU : U * Uᴴ=1:=mul_eq_one_comm.mp hU.1
  exact ⟨by simpa using hUU,hU.2.2,by simpa using hU.2.1⟩
lemma piMat_one : piMat 1=1:=by
  ext i j
  simp only [piMat,Matrix.of_apply,Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one,
    mToVec_vecToM,Matrix.one_apply,Pi.single_apply]
lemma piMat_mul {U V : Matrix (Fin 4) (Fin 4) ℂ} (hV : IsSpin6 V) :
    piMat (U * V)=piMat U * piMat V:=by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [piMat_mulVec,← Matrix.mulVec_mulVec,piMat_mulVec,piMat_mulVec,
    vecToM_mToVec (hV.2.1 _ (vecToM_inV _)),Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
lemma piMat_conjTranspose {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : IsSpin6 U) :
    piMat Uᴴ * piMat U=1:=by
  rw [← piMat_mul hU,hU.1,piMat_one]
lemma piMat_ker {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : IsSpin6 U) (hpi : piMat U=1) :
    U=1∨U=-1:=by
  have hactV : ∀ M : Matrix (Fin 4) (Fin 4) ℂ,InV M → U * M * Uᵀ=M:=by
    intro M hM
    have h1 : mToVec (U * vecToM (mToVec M) * Uᵀ)=mToVec M:=by
      rw [← piMat_mulVec,hpi,Matrix.one_mulVec]
    rw [vecToM_mToVec hM] at h1
    rw [← vecToM_mToVec (hU.2.1 M hM),h1,vecToM_mToVec hM]
  have hactSkew : ∀ M : Matrix (Fin 4) (Fin 4) ℂ,Mᵀ=-M → U * M * Uᵀ=M:=by
    intro M hM
    let M1 : Matrix (Fin 4) (Fin 4) ℂ:=fun i j =>
      match i.1,j.1 with
      | 0,1=>(M 0 1+conj (M 2 3)) / 2
      | 0,2=>(M 0 2+conj (M 3 1)) / 2
      | 0,3=>(M 0 3+conj (M 1 2)) / 2
      | 1,0=>-(M 0 1+conj (M 2 3)) / 2
      | 1,2=>(conj (M 0 3)+M 1 2) / 2
      | 1,3=>-(conj (M 0 2)+M 3 1) / 2
      | 2,0=>-(M 0 2+conj (M 3 1)) / 2
      | 2,1=>-(conj (M 0 3)+M 1 2) / 2
      | 2,3=>(conj (M 0 1)+M 2 3) / 2
      | 3,0=>-(M 0 3+conj (M 1 2)) / 2
      | 3,1=>(conj (M 0 2)+M 3 1) / 2
      | 3,2=>-(conj (M 0 1)+M 2 3) / 2
      | _,_=>0
    let M2 : Matrix (Fin 4) (Fin 4) ℂ:=fun i j =>
      match i.1,j.1 with
      | 0,1=>(M 0 1 - conj (M 2 3)) / (2 * Complex.I)
      | 0,2=>(M 0 2 - conj (M 3 1)) / (2 * Complex.I)
      | 0,3=>(M 0 3 - conj (M 1 2)) / (2 * Complex.I)
      | 1,0=>-(M 0 1 - conj (M 2 3)) / (2 * Complex.I)
      | 1,2=>(conj (M 0 3) - M 1 2) / (-2 * Complex.I)
      | 1,3=>-(conj (M 0 2) - M 3 1) / (-2 * Complex.I)
      | 2,0=>-(M 0 2 - conj (M 3 1)) / (2 * Complex.I)
      | 2,1=>-(conj (M 0 3) - M 1 2) / (-2 * Complex.I)
      | 2,3=>(conj (M 0 1) - M 2 3) / (-2 * Complex.I)
      | 3,0=>-(M 0 3 - conj (M 1 2)) / (2 * Complex.I)
      | 3,1=>(conj (M 0 2) - M 3 1) / (-2 * Complex.I)
      | 3,2=>-(conj (M 0 1) - M 2 3) / (-2 * Complex.I)
      | _,_=>0
    have hM1 : InV M1:=by
      refine ⟨?_,?_,?_,?_⟩
      · ext i j
        simp only [Matrix.transpose_apply,Matrix.neg_apply]
        fin_cases i<;>fin_cases j<;>simp only [M1]<;>ring
      · change (conj (M 0 1)+M 2 3) / 2=conj ((M 0 1+conj (M 2 3)) / 2)
        simp only [map_div₀,map_add,map_ofNat,starRingEnd_self_apply]
      · change (conj (M 0 2)+M 3 1) / 2=conj ((M 0 2+conj (M 3 1)) / 2)
        simp only [map_div₀,map_add,map_ofNat,starRingEnd_self_apply]
      · change (conj (M 0 3)+M 1 2) / 2=conj ((M 0 3+conj (M 1 2)) / 2)
        simp only [map_div₀,map_add,map_ofNat,starRingEnd_self_apply]
    have hM2 : InV M2:=by
      refine ⟨?_,?_,?_,?_⟩
      · ext i j
        simp only [Matrix.transpose_apply,Matrix.neg_apply]
        fin_cases i<;>fin_cases j<;>simp only [M2]<;>ring
      · change (conj (M 0 1) - M 2 3) / (-2 * Complex.I)=conj ((M 0 1 - conj (M 2 3)) / (2 * Complex.I))
        simp only [map_div₀,map_sub,map_mul,map_ofNat,Complex.conj_I,starRingEnd_self_apply];ring
      · change (conj (M 0 2) - M 3 1) / (-2 * Complex.I)=conj ((M 0 2 - conj (M 3 1)) / (2 * Complex.I))
        simp only [map_div₀,map_sub,map_mul,map_ofNat,Complex.conj_I,starRingEnd_self_apply];ring
      · change (conj (M 0 3) - M 1 2) / (-2 * Complex.I)=conj ((M 0 3 - conj (M 1 2)) / (2 * Complex.I))
        simp only [map_div₀,map_sub,map_mul,map_ofNat,Complex.conj_I,starRingEnd_self_apply];ring
    have hdiag : ∀ i : Fin 4,M i i=0:=fun i=>by
      have h:=congrFun (congrFun hM i) i
      simp only [Matrix.transpose_apply,Matrix.neg_apply] at h
      have h2 : (2 : ℂ) * M i i=0:=by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hji : ∀ i j : Fin 4,M j i=-M i j:=fun i j=>by
      have h:=congrFun (congrFun hM i) j
      simpa [Matrix.transpose_apply,Matrix.neg_apply] using h
    have hdecomp : M=M1+Complex.I•M2:=by
      have hI : Complex.I≠0:=Complex.I_ne_zero
      ext i j;fin_cases i<;>fin_cases j
      · change M 0 0=0+Complex.I * 0;simp [hdiag 0]
      · change M 0 1=(M 0 1+conj (M 2 3)) / 2+Complex.I * ((M 0 1 - conj (M 2 3)) / (2 * Complex.I));field_simp [hI];ring
      · change M 0 2=(M 0 2+conj (M 3 1)) / 2+Complex.I * ((M 0 2 - conj (M 3 1)) / (2 * Complex.I));field_simp [hI];ring
      · change M 0 3=(M 0 3+conj (M 1 2)) / 2+Complex.I * ((M 0 3 - conj (M 1 2)) / (2 * Complex.I));field_simp [hI];ring
      · change M 1 0=-(M 0 1+conj (M 2 3)) / 2+Complex.I * (-(M 0 1 - conj (M 2 3)) / (2 * Complex.I));rw [hji 0 1];field_simp [hI];ring
      · change M 1 1=0+Complex.I * 0;simp [hdiag 1]
      · change M 1 2=(conj (M 0 3)+M 1 2) / 2+Complex.I * ((conj (M 0 3) - M 1 2) / (-2 * Complex.I));field_simp [hI];ring
      · change M 1 3=-(conj (M 0 2)+M 3 1) / 2+Complex.I * (-(conj (M 0 2) - M 3 1) / (-2 * Complex.I));rw [hji 3 1];field_simp [hI];ring
      · change M 2 0=-(M 0 2+conj (M 3 1)) / 2+Complex.I * (-(M 0 2 - conj (M 3 1)) / (2 * Complex.I));rw [hji 0 2];field_simp [hI];ring
      · change M 2 1=-(conj (M 0 3)+M 1 2) / 2+Complex.I * (-(conj (M 0 3) - M 1 2) / (-2 * Complex.I));rw [hji 1 2];field_simp [hI];ring
      · change M 2 2=0+Complex.I * 0;simp [hdiag 2]
      · change M 2 3=(conj (M 0 1)+M 2 3) / 2+Complex.I * ((conj (M 0 1) - M 2 3) / (-2 * Complex.I));field_simp [hI];ring
      · change M 3 0=-(M 0 3+conj (M 1 2)) / 2+Complex.I * (-(M 0 3 - conj (M 1 2)) / (2 * Complex.I));rw [hji 0 3];field_simp [hI];ring
      · change M 3 1=(conj (M 0 2)+M 3 1) / 2+Complex.I * ((conj (M 0 2) - M 3 1) / (-2 * Complex.I));field_simp [hI];ring
      · change M 3 2=-(conj (M 0 1)+M 2 3) / 2+Complex.I * (-(conj (M 0 1) - M 2 3) / (-2 * Complex.I));rw [hji 2 3];field_simp [hI];ring
      · change M 3 3=0+Complex.I * 0;simp [hdiag 3]
    rw [hdecomp,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      hactV M1 hM1,hactV M2 hM2]
  have hUT_conj : Uᵀ * U.map conj=1:=by
    have h1:=congrArg Matrix.transpose hU.1
    rw [Matrix.transpose_mul,Matrix.transpose_one] at h1
    exact h1
  have hUM : ∀ M : Matrix (Fin 4) (Fin 4) ℂ,Mᵀ=-M → U * M=M * U.map conj:=by
    intro M hM
    calc U * M=(U * M * Uᵀ) * U.map conj:=by rw [Matrix.mul_assoc,hUT_conj,Matrix.mul_one]
      _=M * U.map conj:=by rw [hactSkew M hM]
  have hex_fin4 : ∀ j k : Fin 4,j≠k → ∃ i : Fin 4,i≠j∧i≠k:=by decide
  have hoff : ∀ j k : Fin 4,j≠k → U j k=0:=by
    intro j k hjk
    obtain ⟨i,hij,hik⟩:=hex_fin4 j k hjk
    let E : Matrix (Fin 4) (Fin 4) ℂ:=Matrix.single i k 1 - Matrix.single k i 1
    have hE : Eᵀ=-E:=by
      ext a b;simp only [E,Matrix.transpose_apply,Matrix.neg_apply,Matrix.sub_apply,
        Matrix.single_apply];split_ifs<;>simp_all
    have hji_eq:=congrFun (congrFun (hUM E hE) j) i
    simp only [Matrix.mul_apply,E,Matrix.sub_apply,Matrix.single_apply,Finset.sum_sub_distrib,
      mul_sub,sub_mul] at hji_eq
    have hlhs : ∑ x : Fin 4,U j x * (if i=x∧k=i then (1 : ℂ) else 0) -
        ∑ x : Fin 4,U j x * (if k=x∧True then (1 : ℂ) else 0)=-U j k:=by
      have h1 : ∀ x : Fin 4,U j x * (if i=x∧k=i then (1 : ℂ) else 0)=0:=fun x=>by
        rw [if_neg (fun h=>hik h.2.symm),mul_zero]
      have h2 : ∑ x : Fin 4,U j x * (if k=x∧True then (1 : ℂ) else 0)=U j k:=by
        rw [Finset.sum_eq_single k]
        · rw [if_pos ⟨rfl,trivial⟩,mul_one]
        · intro x _ hxk;rw [if_neg (fun h=>hxk h.1.symm),mul_zero]
        · intro hmem;exact absurd (Finset.mem_univ k) hmem
      rw [Finset.sum_eq_zero (fun x _=>h1 x),h2,zero_sub]
    have hrhs : ∑ x : Fin 4,(if i=j∧k=x then (1 : ℂ) else 0) * (U.map conj) x i -
        ∑ x : Fin 4,(if k=j∧i=x then (1 : ℂ) else 0) * (U.map conj) x i=0:=by
      have h1 : ∀ x : Fin 4,(if i=j∧k=x then (1 : ℂ) else 0) * (U.map conj) x i=0 :=
        fun x=>by rw [if_neg (fun h=>hij h.1),zero_mul]
      have h2 : ∀ x : Fin 4,(if k=j∧i=x then (1 : ℂ) else 0) * (U.map conj) x i=0 :=
        fun x=>by rw [if_neg (fun h=>hjk h.1.symm),zero_mul]
      rw [Finset.sum_eq_zero (fun x _=>h1 x),Finset.sum_eq_zero (fun x _=>h2 x),sub_zero]
    rw [hlhs,hrhs] at hji_eq
    exact neg_eq_zero.mp hji_eq
  have hprod : ∀ a b : Fin 4,a≠b → U a a * U b b=1:=by
    intro a b hab
    let E : Matrix (Fin 4) (Fin 4) ℂ:=Matrix.single a b 1 - Matrix.single b a 1
    have hE : Eᵀ=-E:=by
      ext r c;simp only [E,Matrix.transpose_apply,Matrix.neg_apply,Matrix.sub_apply,
        Matrix.single_apply];split_ifs<;>simp_all
    have heq:=congrFun (congrFun (hactSkew E hE) a) b
    have hdiag_act : (U * E * Uᵀ) a b=U a a * U b b:=by
      simp only [Matrix.mul_apply,Matrix.transpose_apply,E,Matrix.sub_apply,Matrix.single_apply]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp [hab]
        · intro x _ hxa;simp [hoff a x hxa.symm]
        · intro hmem;exact absurd (Finset.mem_univ a) hmem
      · intro y _ hyb;simp [hoff b y hyb.symm]
      · intro hmem;exact absurd (Finset.mem_univ b) hmem
    rw [hdiag_act] at heq
    simpa [E,hab] using heq
  have h01:=hprod 0 1 (by decide)
  have h02:=hprod 0 2 (by decide)
  have h12:=hprod 1 2 (by decide)
  have h03:=hprod 0 3 (by decide)
  have hsq : U 0 0 * U 0 0=1:=by
    have h1 : (U 0 0 * U 0 0) * (U 1 1 * U 2 2)=(U 0 0 * U 1 1) * (U 0 0 * U 2 2):=by ring
    rw [h12,h01,h02,mul_one,mul_one] at h1
    exact h1
  have hpm : U 0 0=1∨U 0 0=-1:=sq_eq_one_iff.mp (by simpa [sq] using hsq)
  rcases hpm with h1 | h1
  · left
    ext i j
    by_cases hij : i=j
    · subst hij
      fin_cases i
      · simpa using h1
      · rw [h1,one_mul] at h01;simpa using h01
      · rw [h1,one_mul] at h02;simpa using h02
      · rw [h1,one_mul] at h03;simpa using h03
    · simp [hoff i j hij,hij]
  · right
    ext i j
    by_cases hij : i=j
    · subst hij
      fin_cases i
      · simpa using h1
      · rw [h1,neg_one_mul] at h01;simpa using neg_eq_iff_eq_neg.mp h01
      · rw [h1,neg_one_mul] at h02;simpa using neg_eq_iff_eq_neg.mp h02
      · rw [h1,neg_one_mul] at h03;simpa using neg_eq_iff_eq_neg.mp h03
    · simp [hoff i j hij,hij]
def FMat (n : ℕ) (𝕜 : Type*):=Matrix (Fin n) (Fin n) 𝕜
def FMat.toMat {n : ℕ} {𝕜 : Type*} (A : FMat n 𝕜) : Matrix (Fin n) (Fin n) 𝕜:=A
def FMat.ofMat {n : ℕ} {𝕜 : Type*} (A : Matrix (Fin n) (Fin n) 𝕜) : FMat n 𝕜:=A
section FMatInstances
open scoped Matrix.Norms.Frobenius
instance instFMatNormedRingR (n : ℕ) : NormedRing (FMat n ℝ):=Matrix.frobeniusNormedRing
instance instFMatNormedAlgRR (n : ℕ) : NormedAlgebra ℝ (FMat n ℝ):=Matrix.frobeniusNormedAlgebra
instance instFMatNormedAlgQR (n : ℕ) : NormedAlgebra ℚ (FMat n ℝ):=Matrix.frobeniusNormedAlgebra
instance instFMatNormedRingC (n : ℕ) : NormedRing (FMat n ℂ):=Matrix.frobeniusNormedRing
instance instFMatNormedAlgRC (n : ℕ) : NormedAlgebra ℝ (FMat n ℂ):=Matrix.frobeniusNormedAlgebra
instance instFMatNormedAlgQC (n : ℕ) : NormedAlgebra ℚ (FMat n ℂ):=Matrix.frobeniusNormedAlgebra
instance instFMatNormedAlgCC (n : ℕ) : NormedAlgebra ℂ (FMat n ℂ):=Matrix.frobeniusNormedAlgebra
instance instFMatNormedSpaceR (n : ℕ) : NormedSpace ℝ (FMat n ℝ):=NormedAlgebra.toNormedSpace _
instance instFMatNormedSpaceRC (n : ℕ) : NormedSpace ℝ (FMat n ℂ):=NormedAlgebra.toNormedSpace _
private lemma fmat6_norm_def (A : FMat 6 ℝ) :
    ‖A‖=Real.sqrt (∑ i : Fin 6,∑ j : Fin 6,‖A.toMat i j‖ ^ 2):=by
  change ‖A.toMat‖=_
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
private lemma fmat6_norm_transpose (A : FMat 6 ℝ) :
    ‖FMat.ofMat A.toMatᵀ‖=‖A‖ :=
  Matrix.frobenius_norm_transpose A.toMat
end FMatInstances
private def fmatToPiR (n : ℕ) : FMat n ℝ ≃ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun:=FMat.toMat
  invFun:=FMat.ofMat
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
private def fmatToPiC (n : ℕ) : FMat n ℂ ≃ₗ[ℝ] (Fin n → Fin n → ℂ) where
  toFun:=FMat.toMat
  invFun:=FMat.ofMat
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
local instance instFMatFiniteR (n : ℕ) : FiniteDimensional ℝ (FMat n ℝ) :=
  Module.Finite.equiv (fmatToPiR n).symm
local instance instFMatFiniteC (n : ℕ) : FiniteDimensional ℝ (FMat n ℂ) :=
  Module.Finite.equiv (fmatToPiC n).symm
local instance instFMatCompleteR (n : ℕ) : CompleteSpace (FMat n ℝ) :=
  FiniteDimensional.complete ℝ (FMat n ℝ)
local instance instFMatCompleteC (n : ℕ) : CompleteSpace (FMat n ℂ) :=
  FiniteDimensional.complete ℝ (FMat n ℂ)
private lemma continuous_fmatToMatR (n : ℕ) :
    Continuous (FMat.toMat : FMat n ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  (fmatToPiR n).toLinearMap.continuous_of_finiteDimensional
private lemma continuous_fmatOfMatR (n : ℕ) :
    Continuous (FMat.ofMat : Matrix (Fin n) (Fin n) ℝ → FMat n ℝ) :=
  (fmatToPiR n).symm.toLinearMap.continuous_of_finiteDimensional
private lemma continuous_fmatToMatC (n : ℕ) :
    Continuous (FMat.toMat : FMat n ℂ → Matrix (Fin n) (Fin n) ℂ) :=
  (fmatToPiC n).toLinearMap.continuous_of_finiteDimensional
private lemma continuous_fmatOfMatC (n : ℕ) :
    Continuous (FMat.ofMat : Matrix (Fin n) (Fin n) ℂ → FMat n ℂ) :=
  (fmatToPiC n).symm.toLinearMap.continuous_of_finiteDimensional
private def fmatT4CLM : FMat 4 ℂ →L[ℝ] FMat 4 ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun:=fun A=>FMat.ofMat A.toMatᵀ
      map_add':=fun A B=>Matrix.transpose_add A.toMat B.toMat
      map_smul':=fun r A=>by
        show FMat.ofMat ((r•A.toMat)ᵀ)=r•FMat.ofMat A.toMatᵀ
        exact Matrix.transpose_smul r A.toMat }
private def fmatH4CLM : FMat 4 ℂ →L[ℝ] FMat 4 ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun:=fun A=>FMat.ofMat A.toMatᴴ
      map_add':=fun A B=>Matrix.conjTranspose_add A.toMat B.toMat
      map_smul':=fun r A=>by
        change (r•A.toMat)ᴴ=r•A.toMatᴴ
        ext i j
        simp [Matrix.conjTranspose_apply,Complex.real_smul] }
private def fmatT6CLM : FMat 6 ℝ →L[ℝ] FMat 6 ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun:=fun A=>FMat.ofMat A.toMatᵀ
      map_add':=fun A B=>Matrix.transpose_add A.toMat B.toMat
      map_smul':=fun r A=>Matrix.transpose_smul r A.toMat }
def psi (S : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    match i.1,j.1 with
    | 0,0=>Complex.mk 0 ((-S 0 1 - S 2 3 - S 4 5) / 2)
    | 1,1=>Complex.mk 0 ((-S 0 1+S 2 3+S 4 5) / 2)
    | 2,2=>Complex.mk 0 ((S 0 1 - S 2 3+S 4 5) / 2)
    | 3,3=>Complex.mk 0 ((S 0 1+S 2 3 - S 4 5) / 2)
    | 0,1=>Complex.mk ((S 2 4 - S 3 5) / 2) ((S 2 5+S 3 4) / 2)
    | 0,2=>Complex.mk ((-S 0 4+S 1 5) / 2) ((-S 0 5 - S 1 4) / 2)
    | 0,3=>Complex.mk ((S 0 2 - S 1 3) / 2) ((S 0 3+S 1 2) / 2)
    | 1,2=>Complex.mk ((S 0 2+S 1 3) / 2) ((-S 0 3+S 1 2) / 2)
    | 1,3=>Complex.mk ((S 0 4+S 1 5) / 2) ((-S 0 5+S 1 4) / 2)
    | 2,3=>Complex.mk ((S 2 4+S 3 5) / 2) ((-S 2 5+S 3 4) / 2)
    | 1,0=>-conj (Complex.mk ((S 2 4 - S 3 5) / 2) ((S 2 5+S 3 4) / 2))
    | 2,0=>-conj (Complex.mk ((-S 0 4+S 1 5) / 2) ((-S 0 5 - S 1 4) / 2))
    | 2,1=>-conj (Complex.mk ((S 0 2+S 1 3) / 2) ((-S 0 3+S 1 2) / 2))
    | 3,0=>-conj (Complex.mk ((S 0 2 - S 1 3) / 2) ((S 0 3+S 1 2) / 2))
    | 3,1=>-conj (Complex.mk ((S 0 4+S 1 5) / 2) ((-S 0 5+S 1 4) / 2))
    | 3,2=>-conj (Complex.mk ((S 2 4+S 3 5) / 2) ((-S 2 5+S 3 4) / 2))
    | _,_=>0
lemma continuous_psi : Continuous psi:=by
  have hentry : ∀ i j : Fin 6,Continuous (fun S : Matrix (Fin 6) (Fin 6) ℝ=>S i j) :=
    fun i j=>(continuous_apply j).comp (continuous_apply i)
  have hmk : ∀ {f g : Matrix (Fin 6) (Fin 6) ℝ → ℝ},Continuous f → Continuous g →
      Continuous (fun S=>Complex.mk (f S) (g S)):=by
    intro f g hf hg
    have heq : (fun S=>Complex.mk (f S) (g S)) =
        fun S=>(f S : ℂ)+(g S : ℂ) * Complex.I:=by
      funext S;apply Complex.ext<;>simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp hf).add
      ((Complex.continuous_ofReal.comp hg).mul continuous_const)
  refine continuous_pi fun i=>continuous_pi fun j=>?_
  fin_cases i<;>fin_cases j<;>dsimp only [psi]
  all_goals exact hmk (by fun_prop) (by fun_prop)
lemma psi_skewAdjoint (S : Matrix (Fin 6) (Fin 6) ℝ) : (psi S)ᴴ=-psi S:=by
  ext i j
  fin_cases i<;>fin_cases j<;>apply Complex.ext<;>simp [psi]
lemma psi_dpi_vec {S : Matrix (Fin 6) (Fin 6) ℝ} (hS : Sᵀ=-S) (v : Fin 6 → ℝ) :
    psi S * vecToM v+vecToM v * (psi S)ᵀ=vecToM (S.mulVec v):=by
  let R:=psi S * vecToM v+vecToM v * (psi S)ᵀ
  have hdiag : ∀ i : Fin 6,S i i=0:=fun i=>by
    have h:=congrFun (congrFun hS i) i
    simp only [Matrix.transpose_apply,Matrix.neg_apply] at h
    linarith
  have hji : ∀ i j : Fin 6,S j i=-S i j:=fun i j=>by
    have h:=congrFun (congrFun hS i) j
    simpa [Matrix.transpose_apply,Matrix.neg_apply] using h
  have hR_skew : Rᵀ=-R:=by
    simp only [R,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,
      (vecToM_inV v).1,Matrix.neg_mul,Matrix.mul_neg]
    abel
  have hR_inV : InV R:=by
    have hf3 : ((3 : Fin 4) : ℕ)=3:=rfl
    refine ⟨hR_skew,?_,?_,?_⟩ <;>
    · apply Complex.ext <;>
        simp only [R,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four,
          psi,vecToM,Fin.val_zero,Fin.val_one,Fin.val_two,hf3,
          Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
          Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
          Complex.zero_re,Complex.zero_im]<;>ring
  have hvec : mToVec R=S.mulVec v:=by
    have hf3 : ((3 : Fin 4) : ℕ)=3:=rfl
    have hf63 : ((3 : Fin 6) : ℕ)=3:=rfl
    have hf64 : ((4 : Fin 6) : ℕ)=4:=rfl
    have hf65 : ((5 : Fin 6) : ℕ)=5:=rfl
    funext i
    fin_cases i
    · change mToVec R 0=(S.mulVec v) 0
      simp only [mToVec,R,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
        Fin.sum_univ_four,Matrix.mulVec,dotProduct,Fin.sum_univ_six,psi,vecToM,
        Fin.val_zero,Fin.val_one,Fin.val_two,hf3,
        Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.neg_re,
        Complex.neg_im,Complex.zero_re,Complex.zero_im,hdiag 0];ring
    · change mToVec R 1=(S.mulVec v) 1
      simp only [mToVec,R,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
        Fin.sum_univ_four,Matrix.mulVec,dotProduct,Fin.sum_univ_six,psi,vecToM,
        Fin.val_zero,Fin.val_one,Fin.val_two,hf3,
        Complex.add_im,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,
        Complex.neg_im,Complex.zero_re,Complex.zero_im,hdiag 1,hji 0 1];ring
    · change mToVec R 2=(S.mulVec v) 2
      simp only [mToVec,R,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
        Fin.sum_univ_four,Matrix.mulVec,dotProduct,Fin.sum_univ_six,psi,vecToM,
        Fin.val_zero,Fin.val_one,Fin.val_two,hf3,
        Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.neg_re,
        Complex.neg_im,Complex.zero_re,Complex.zero_im,hdiag 2,hji 0 2,hji 1 2];ring
    · change mToVec R 3=(S.mulVec v) 3
      simp only [mToVec,R,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
        Fin.sum_univ_four,Matrix.mulVec,dotProduct,Fin.sum_univ_six,psi,vecToM,
        Fin.val_zero,Fin.val_one,Fin.val_two,hf3,hf63,
        Complex.add_im,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,
        Complex.neg_im,Complex.zero_re,Complex.zero_im,hdiag 3,hji 0 3,hji 1 3,hji 2 3];ring
    · change mToVec R 4=(S.mulVec v) 4
      simp only [mToVec,R,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
        Fin.sum_univ_four,Matrix.mulVec,dotProduct,Fin.sum_univ_six,psi,vecToM,
        Fin.val_zero,Fin.val_one,Fin.val_two,hf3,hf64,
        Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.neg_re,
        Complex.neg_im,Complex.zero_re,Complex.zero_im,hdiag 4,hji 0 4,hji 1 4,hji 2 4,hji 3 4];ring
    · change mToVec R 5=(S.mulVec v) 5
      simp only [mToVec,R,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
        Fin.sum_univ_four,Matrix.mulVec,dotProduct,Fin.sum_univ_six,psi,vecToM,
        Fin.val_zero,Fin.val_one,Fin.val_two,hf3,hf65,
        Complex.add_im,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,
        Complex.neg_im,Complex.zero_re,Complex.zero_im,hdiag 5,hji 0 5,hji 1 5,hji 2 5,hji 3 5,hji 4 5];ring
  change R=vecToM (S.mulVec v)
  rw [← vecToM_mToVec hR_inV,hvec]
lemma hasDerivAt_exp_of_commute {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    {g : ℝ → 𝔸} {g' : 𝔸} {t : ℝ}
    (hg : HasDerivAt g g' t) (hcomm : ∀ᶠ s in nhds t,Commute (g t) (g s)) :
    HasDerivAt (fun s=>NormedSpace.exp (g s)) (NormedSpace.exp (g t) * g') t:=by
  have hexp0 : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (ContinuousLinearMap.id ℝ 𝔸) 0:=by
    have hfp:=(NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂:=ℝ) (𝔸:=𝔸)).hasFDerivAt
    have hcur : continuousMultilinearCurryFin1 ℝ 𝔸 𝔸 (NormedSpace.expSeries ℝ 𝔸 1) =
        ContinuousLinearMap.id ℝ 𝔸:=by
      ext x
      change (NormedSpace.expSeries ℝ 𝔸 1) (fun _=>x)=x
      rw [NormedSpace.expSeries_apply_eq]
      simp
    rwa [hcur] at hfp
  have hsub : HasDerivAt (fun s=>g s - g t) g' t:=by
    simpa using hg.sub_const (g t)
  have hcomp : HasDerivAt (fun s=>NormedSpace.exp (g s - g t)) g' t:=by
    have hexp0' : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (ContinuousLinearMap.id ℝ 𝔸) (g t - g t):=by
      simpa [sub_self] using hexp0
    exact hexp0'.comp_hasDerivAt t hsub
  have hmul : HasDerivAt (fun s=>NormedSpace.exp (g t) * NormedSpace.exp (g s - g t))
      (NormedSpace.exp (g t) * g') t :=
    hcomp.const_mul (NormedSpace.exp (g t))
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [hcomm] with s hs
  rw [← NormedSpace.exp_add_of_commute (hs.sub_right rfl),add_sub_cancel]
lemma piMat_exp_psi {S : Matrix (Fin 6) (Fin 6) ℝ} (hS : Sᵀ=-S) :
    IsSpin6 (NormedSpace.exp (FMat.ofMat (psi S))).toMat ∧
      piMat (NormedSpace.exp (FMat.ofMat (psi S))).toMat =
        (NormedSpace.exp (FMat.ofMat S)).toMat:=by
  have hexp_act : ∀ (T : Matrix (Fin 6) (Fin 6) ℝ),Tᵀ=-T → ∀ v : Fin 6 → ℝ,
      (NormedSpace.exp (FMat.ofMat (psi T))).toMat * vecToM v *
        (NormedSpace.exp (FMat.ofMat (psi T))).toMatᵀ =
        vecToM ((NormedSpace.exp (FMat.ofMat T)).toMat.mulVec v):=by
    intro T hT v
    let Tf : FMat 6 ℝ:=FMat.ofMat T
    let X : FMat 4 ℂ:=FMat.ofMat (psi T)
    let γ : ℝ → FMat 4 ℂ:=fun t=>NormedSpace.exp ((-t)•X)
    let γT : ℝ → FMat 4 ℂ:=fun t=>fmatT4CLM (γ t)
    let Lv : FMat 6 ℝ →L[ℝ] FMat 4 ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun:=fun B=>FMat.ofMat (vecToM (B.toMat.mulVec v))
          map_add':=fun A B=>by
            change vecToM ((A.toMat+B.toMat).mulVec v) =
              vecToM (A.toMat.mulVec v)+vecToM (B.toMat.mulVec v)
            rw [Matrix.add_mulVec,vecToM_add]
          map_smul':=fun r A=>by
            change vecToM ((r•A.toMat).mulVec v)=r•vecToM (A.toMat.mulVec v)
            rw [Matrix.smul_mulVec,vecToM_smul]
            ext i j;simp [Complex.real_smul] }
    let V : ℝ → FMat 4 ℂ:=fun t=>Lv (NormedSpace.exp (t•Tf))
    let F : ℝ → FMat 4 ℂ:=fun t=>γ t * V t * γT t
    have hγ_deriv : ∀ t : ℝ,HasDerivAt γ (γ t * (-X)) t:=fun t=>by
      have h1 : HasDerivAt (fun s : ℝ=>(-s)•X) ((-1 : ℝ)•X) t :=
        (hasDerivAt_id t).neg.smul_const X
      have h1' : HasDerivAt (fun s : ℝ=>(-s)•X) (-X) t:=by
        simpa only [neg_one_smul] using h1
      exact hasDerivAt_exp_of_commute h1'
        (Filter.Eventually.of_forall fun s=>((Commute.refl X).smul_left (-t)).smul_right (-s))
    have hγT_deriv : ∀ t : ℝ,HasDerivAt γT ((-fmatT4CLM X) * γT t) t:=fun t=>by
      have h1 : HasDerivAt γT (fmatT4CLM (γ t * (-X))) t :=
        fmatT4CLM.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      have h2 : fmatT4CLM (γ t * (-X))=(-fmatT4CLM X) * γT t:=by
        change ((γ t).toMat * (-X.toMat))ᵀ=-(X.toMatᵀ) * (γ t).toMatᵀ
        rw [Matrix.transpose_mul,Matrix.transpose_neg]
      rwa [h2] at h1
    have hV_deriv : ∀ t : ℝ,HasDerivAt V (X * V t+V t * fmatT4CLM X) t:=fun t=>by
      have ht1 : HasDerivAt (fun s : ℝ=>s•Tf) ((1 : ℝ)•Tf) t :=
        (hasDerivAt_id t).smul_const Tf
      have ht1' : HasDerivAt (fun s : ℝ=>s•Tf) Tf t:=by simpa only [one_smul] using ht1
      have hexpT : HasDerivAt (fun s : ℝ=>NormedSpace.exp (s•Tf))
          (NormedSpace.exp (t•Tf) * Tf) t :=
        hasDerivAt_exp_of_commute ht1'
          (Filter.Eventually.of_forall fun s=>((Commute.refl Tf).smul_left t).smul_right s)
      have hcommT : NormedSpace.exp (t•Tf) * Tf=Tf * NormedSpace.exp (t•Tf) :=
        ((Commute.refl Tf).smul_left t).exp_left
      have h1 : HasDerivAt V (Lv (NormedSpace.exp (t•Tf) * Tf)) t :=
        Lv.hasFDerivAt.comp_hasDerivAt t hexpT
      have h2 : Lv (NormedSpace.exp (t•Tf) * Tf)=X * V t+V t * fmatT4CLM X:=by
        rw [hcommT]
        change vecToM ((T * (NormedSpace.exp (t•Tf)).toMat).mulVec v) =
          psi T * vecToM ((NormedSpace.exp (t•Tf)).toMat.mulVec v) +
            vecToM ((NormedSpace.exp (t•Tf)).toMat.mulVec v) * (psi T)ᵀ
        rw [← Matrix.mulVec_mulVec,← psi_dpi_vec hT]
      rwa [h2] at h1
    have hF_deriv : ∀ t : ℝ,HasDerivAt F 0 t:=fun t=>by
      have h1 : HasDerivAt F
          ((γ t * (-X) * V t+γ t * (X * V t+V t * fmatT4CLM X)) * γT t +
            γ t * V t * ((-fmatT4CLM X) * γT t)) t :=
        ((hγ_deriv t).mul (hV_deriv t)).mul (hγT_deriv t)
      have hzero : (γ t * (-X) * V t+γ t * (X * V t+V t * fmatT4CLM X)) * γT t +
          γ t * V t * ((-fmatT4CLM X) * γT t)=0:=by
        simp only [mul_add,add_mul,mul_neg,neg_mul,mul_assoc]
        abel
      rwa [hzero] at h1
    have hF_const : F 1=F 0:=is_const_of_deriv_eq_zero (fun t=>(hF_deriv t).differentiableAt)
      (fun t=>(hF_deriv t).deriv) 1 0
    have hF0 : F 0=FMat.ofMat (vecToM v):=by
      have h1 : γ 0=1:=by simp [γ,NormedSpace.exp_zero]
      have h2 : γT 0=1:=by
        show FMat.ofMat (γ 0).toMatᵀ=1
        rw [h1];exact Matrix.transpose_one
      have h3 : V 0=FMat.ofMat (vecToM v):=by
        show FMat.ofMat (vecToM ((NormedSpace.exp ((0 : ℝ)•Tf)).toMat.mulVec v))=_
        rw [zero_smul,NormedSpace.exp_zero]
        change vecToM ((1 : Matrix (Fin 6) (Fin 6) ℝ).mulVec v)=vecToM v
        rw [Matrix.one_mulVec]
      simp [F,h1,h2,h3]
    have hF1 : F 1=NormedSpace.exp (-X) *
        FMat.ofMat (vecToM ((NormedSpace.exp Tf).toMat.mulVec v)) *
        fmatT4CLM (NormedSpace.exp (-X)):=by
      simp only [F,γ,γT,V,one_smul,neg_one_smul]
      rfl
    rw [hF1,hF0] at hF_const
    have hcancelL : NormedSpace.exp X * NormedSpace.exp (-X)=1:=by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl X)),add_neg_cancel,
        NormedSpace.exp_zero]
    have hcancelR : fmatT4CLM (NormedSpace.exp (-X)) * fmatT4CLM (NormedSpace.exp X)=1:=by
      change (NormedSpace.exp (-X)).toMatᵀ * (NormedSpace.exp X).toMatᵀ=1
      rw [← Matrix.transpose_mul]
      change (NormedSpace.exp X * NormedSpace.exp (-X)).toMatᵀ=1
      rw [hcancelL];exact Matrix.transpose_one
    have hres : NormedSpace.exp X * FMat.ofMat (vecToM v) * fmatT4CLM (NormedSpace.exp X) =
        FMat.ofMat (vecToM ((NormedSpace.exp Tf).toMat.mulVec v)):=by
      calc NormedSpace.exp X * FMat.ofMat (vecToM v) * fmatT4CLM (NormedSpace.exp X)
          = NormedSpace.exp X *
              (NormedSpace.exp (-X) * FMat.ofMat (vecToM ((NormedSpace.exp Tf).toMat.mulVec v)) *
                fmatT4CLM (NormedSpace.exp (-X))) * fmatT4CLM (NormedSpace.exp X):=by
              rw [← hF_const]
        _=(NormedSpace.exp X * NormedSpace.exp (-X)) *
              FMat.ofMat (vecToM ((NormedSpace.exp Tf).toMat.mulVec v)) *
              (fmatT4CLM (NormedSpace.exp (-X)) * fmatT4CLM (NormedSpace.exp X)):=by
              simp only [mul_assoc]
        _=FMat.ofMat (vecToM ((NormedSpace.exp Tf).toMat.mulVec v)):=by
              rw [hcancelL,hcancelR,one_mul,mul_one]
    exact congrArg FMat.toMat hres
  have hunitF : fmatH4CLM (NormedSpace.exp (FMat.ofMat (psi S))) *
      NormedSpace.exp (FMat.ofMat (psi S))=1:=by
    let X : FMat 4 ℂ:=FMat.ofMat (psi S)
    let η : ℝ → FMat 4 ℂ:=fun t=>NormedSpace.exp (t•X)
    let h : ℝ → FMat 4 ℂ:=fun t=>fmatH4CLM (η t) * η t
    have hX_skew : fmatH4CLM X=-X:=psi_skewAdjoint S
    have hη_deriv : ∀ t : ℝ,HasDerivAt η (η t * X) t:=fun t=>by
      have h1 : HasDerivAt (fun s : ℝ=>s•X) ((1 : ℝ)•X) t:=(hasDerivAt_id t).smul_const X
      have h1' : HasDerivAt (fun s : ℝ=>s•X) X t:=by simpa only [one_smul] using h1
      exact hasDerivAt_exp_of_commute h1'
        (Filter.Eventually.of_forall fun s=>((Commute.refl X).smul_left t).smul_right s)
    have hcomm : ∀ t : ℝ,η t * X=X * η t:=fun t =>
      ((Commute.refl X).smul_left t).exp_left
    have hh_deriv : ∀ t : ℝ,HasDerivAt h 0 t:=fun t=>by
      have hH_d : HasDerivAt (fun s=>fmatH4CLM (η s)) (fmatH4CLM (η t * X)) t :=
        fmatH4CLM.hasFDerivAt.comp_hasDerivAt t (hη_deriv t)
      have h1 : HasDerivAt h (fmatH4CLM (η t * X) * η t+fmatH4CLM (η t) * (η t * X)) t :=
        hH_d.mul (hη_deriv t)
      have hH_mul : fmatH4CLM (η t * X)=fmatH4CLM (η t) * (-X):=by
        rw [hcomm t]
        change (X.toMat * (η t).toMat)ᴴ=(η t).toMatᴴ * (-X.toMat)
        rw [Matrix.conjTranspose_mul,show X.toMat=psi S from rfl,psi_skewAdjoint S]
      have hzero : fmatH4CLM (η t * X) * η t+fmatH4CLM (η t) * (η t * X)=0:=by
        rw [hH_mul,hcomm t,mul_assoc,← mul_add,neg_mul,neg_add_cancel,mul_zero]
      rwa [hzero] at h1
    have hconst : h 1=h 0:=is_const_of_deriv_eq_zero (fun t=>(hh_deriv t).differentiableAt)
      (fun t=>(hh_deriv t).deriv) 1 0
    have h0 : h 0=1:=by
      have he0 : η 0=1:=by simp [η,NormedSpace.exp_zero]
      have hH1 : fmatH4CLM 1=1:=Matrix.conjTranspose_one
      simp [h,he0,hH1]
    have h1 : h 1=fmatH4CLM (NormedSpace.exp X) * NormedSpace.exp X:=by simp [h,η]
    rw [h1,h0] at hconst
    exact hconst
  have hunit : (NormedSpace.exp (FMat.ofMat (psi S))).toMatᴴ *
      (NormedSpace.exp (FMat.ofMat (psi S))).toMat=1:=hunitF
  have hconj_eq : (NormedSpace.exp (FMat.ofMat (psi S))).toMatᴴ =
      (NormedSpace.exp (FMat.ofMat (psi (-S)))).toMat:=by
    have hneg_psi : FMat.ofMat (psi (-S))=-FMat.ofMat (psi S):=by
      show psi (-S)=-psi S
      ext i j;fin_cases i<;>fin_cases j<;>apply Complex.ext<;>simp [psi]<;>ring
    rw [hneg_psi]
    have hmul2 : NormedSpace.exp (FMat.ofMat (psi S)) * NormedSpace.exp (-FMat.ofMat (psi S))=1:=by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),add_neg_cancel,
        NormedSpace.exp_zero]
    have hres : fmatH4CLM (NormedSpace.exp (FMat.ofMat (psi S))) =
        NormedSpace.exp (-FMat.ofMat (psi S)):=by
      calc fmatH4CLM (NormedSpace.exp (FMat.ofMat (psi S)))
          = fmatH4CLM (NormedSpace.exp (FMat.ofMat (psi S))) *
              (NormedSpace.exp (FMat.ofMat (psi S)) * NormedSpace.exp (-FMat.ofMat (psi S))):=by
              rw [hmul2,mul_one]
        _=(fmatH4CLM (NormedSpace.exp (FMat.ofMat (psi S))) *
              NormedSpace.exp (FMat.ofMat (psi S))) * NormedSpace.exp (-FMat.ofMat (psi S)):=by
              rw [mul_assoc]
        _=NormedSpace.exp (-FMat.ofMat (psi S)):=by rw [hunitF,one_mul]
    exact congrArg FMat.toMat hres
  have hnegS : (-S)ᵀ=-(-S):=by rw [Matrix.transpose_neg,hS]
  have hspin : IsSpin6 (NormedSpace.exp (FMat.ofMat (psi S))).toMat:=by
    refine ⟨hunit,fun M hM=>?_,fun M hM=>?_⟩
    · rw [← vecToM_mToVec hM,hexp_act S hS]
      exact vecToM_inV _
    · rw [← vecToM_mToVec hM,hconj_eq,hexp_act (-S) hnegS]
      exact vecToM_inV _
  refine ⟨hspin,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [piMat_mulVec,hexp_act S hS,mToVec_vecToM]
def matLogF (B : FMat 6 ℝ) : FMat 6 ℝ :=
  - ∑' k : ℕ,((k+1 : ℝ)⁻¹ : ℝ)•(1 - B) ^ (k+1)
lemma norm_pow_succ_le {𝔸 : Type*} [NormedRing 𝔸] (X : 𝔸) (k : ℕ) :
    ‖X ^ (k+1)‖ ≤ ‖X‖ ^ (k+1) :=
  norm_pow_le' X (Nat.succ_pos k)
lemma matLogF_summable {B : FMat 6 ℝ} (hB : ‖(1 : FMat 6 ℝ) - B‖ < 1 / 2) :
    Summable (fun k : ℕ=>((k+1 : ℝ)⁻¹ : ℝ)•((1 : FMat 6 ℝ) - B) ^ (k+1)):=by
  refine Summable.of_norm_bounded (g:=fun k : ℕ=>((1 : ℝ) / 2) ^ (k+1))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective) fun k=>?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hinv : ((k+1 : ℝ))⁻¹ ≤ 1:=inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  calc ((k+1 : ℝ))⁻¹ * ‖(1 - B) ^ (k+1)‖
      ≤ 1 * ‖1 - B‖ ^ (k+1):=mul_le_mul hinv (norm_pow_succ_le _ k) (norm_nonneg _) zero_le_one
    _ ≤ ((1 : ℝ) / 2) ^ (k+1):=by
        rw [one_mul];exact pow_le_pow_left₀ (norm_nonneg _) hB.le _
lemma continuousOn_matLogF :
    ContinuousOn matLogF { B : FMat 6 ℝ | ‖(1 : FMat 6 ℝ) - B‖ < 1 / 6 }:=by
  let U : Set (FMat 6 ℝ):={ B | ‖(1 : FMat 6 ℝ) - B‖ < 1 / 6 }
  have hunif : TendstoUniformlyOn
      (fun n B=>∑ k∈Finset.range n,((k+1 : ℝ)⁻¹ : ℝ)•(1 - B) ^ (k+1))
      (fun B=>∑' k : ℕ,((k+1 : ℝ)⁻¹ : ℝ)•(1 - B) ^ (k+1)) atTop U:=by
    refine tendstoUniformlyOn_tsum_nat
      (u:=fun k : ℕ=>((1 : ℝ) / 6) ^ (k+1))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective)
      fun k B hB=>?_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hinv : ((k+1 : ℝ))⁻¹ ≤ 1:=inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    calc ((k+1 : ℝ))⁻¹ * ‖(1 - B) ^ (k+1)‖
        ≤ 1 * ‖1 - B‖ ^ (k+1):=mul_le_mul hinv (norm_pow_succ_le _ k) (norm_nonneg _) zero_le_one
      _ ≤ ((1 : ℝ) / 6) ^ (k+1):=by
          rw [one_mul];exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hB) _
  have hpart : ∀ n : ℕ,ContinuousOn
      (fun B : FMat 6 ℝ=>∑ k∈Finset.range n,((k+1 : ℝ)⁻¹ : ℝ)•(1 - B) ^ (k+1)) U :=
    fun n=>(by fun_prop : Continuous fun B : FMat 6 ℝ =>
      ∑ k∈Finset.range n,((k+1 : ℝ)⁻¹ : ℝ)•(1 - B) ^ (k+1)).continuousOn
  have hcont : ContinuousOn (fun B=>∑' k : ℕ,((k+1 : ℝ)⁻¹ : ℝ)•(1 - B) ^ (k+1)) U :=
    hunif.continuousOn (Filter.Eventually.of_forall hpart).frequently
  exact hcont.neg
lemma norm_matLogF_le {B : FMat 6 ℝ} (hB : ‖(1 : FMat 6 ℝ) - B‖ < 1 / 6) :
    ‖matLogF B‖ ≤ 1 / 5:=by
  simp only [matLogF,norm_neg]
  have hsum_geom : Summable (fun k : ℕ=>((1 : ℝ) / 6) ^ (k+1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  have hle : ‖∑' k : ℕ,((k+1 : ℝ)⁻¹ : ℝ)•(1 - B) ^ (k+1)‖ ≤
      ∑' k : ℕ,((1 : ℝ) / 6) ^ (k+1):=by
    refine le_trans (norm_tsum_le_tsum_norm (matLogF_summable (lt_trans hB (by norm_num))).norm) ?_
    refine Summable.tsum_le_tsum (fun k=>?_)
      (matLogF_summable (lt_trans hB (by norm_num))).norm hsum_geom
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hinv : ((k+1 : ℝ))⁻¹ ≤ 1:=inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    calc ((k+1 : ℝ))⁻¹ * ‖(1 - B) ^ (k+1)‖
        ≤ 1 * ‖1 - B‖ ^ (k+1):=mul_le_mul hinv (norm_pow_succ_le _ k) (norm_nonneg _) zero_le_one
      _ ≤ ((1 : ℝ) / 6) ^ (k+1):=by
          rw [one_mul];exact pow_le_pow_left₀ (norm_nonneg _) hB.le _
  have hval : ∑' k : ℕ,((1 : ℝ) / 6) ^ (k+1)=1 / 5:=by
    have h1 : (fun k : ℕ=>((1 : ℝ) / 6) ^ (k+1))=fun k=>((1 : ℝ) / 6) * ((1 : ℝ) / 6) ^ k :=
      funext fun k=>by rw [pow_succ']
    rw [h1,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  linarith
lemma exp_matLogF {B : FMat 6 ℝ} (hB : ‖(1 : FMat 6 ℝ) - B‖ < 1 / 6) :
    NormedSpace.exp (matLogF B)=B:=by
  let X : FMat 6 ℝ:=1 - B
  have hX : ‖X‖ < 1 / 6:=hB
  let g : ℝ → FMat 6 ℝ :=
    fun t=>∑' k : ℕ,(((k+1 : ℝ)⁻¹ * t ^ (k+1)) : ℝ)•X ^ (k+1)
  let g' : ℝ → FMat 6 ℝ :=
    fun t=>∑' k : ℕ,(t ^ k : ℝ)•X ^ (k+1)
  have hI_open : IsOpen (Ioo (-1 : ℝ) 2):=isOpen_Ioo
  have hI_conn : IsPreconnected (Ioo (-1 : ℝ) 2):=isPreconnected_Ioo
  have hg_deriv : ∀ t∈Ioo (-1 : ℝ) 2,HasDerivAt g (g' t) t:=by
    intro t ht
    refine hasDerivAt_tsum_of_isPreconnected (𝕜:=ℝ) (F:=FMat 6 ℝ)
      (g:=fun k s=>(((k+1 : ℝ)⁻¹ * s ^ (k+1)) : ℝ)•X ^ (k+1))
      (g':=fun k s=>(s ^ k : ℝ)•X ^ (k+1))
      (u:=fun k : ℕ=>((1 : ℝ) / 3) ^ (k+1))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective)
      hI_open hI_conn (fun k s _=>?_) (fun k s hs=>?_) (y₀:=0) (by norm_num) ?_ ht
    · have h1 : HasDerivAt (fun r : ℝ=>((k+1 : ℝ)⁻¹ * r ^ (k+1))) (s ^ k) s:=by
        have hp:=(hasDerivAt_pow (k+1) s).const_mul ((k+1 : ℝ)⁻¹)
        have hne : (k+1 : ℝ)≠0:=by positivity
        simpa [Nat.cast_add,Nat.cast_one,← mul_assoc,inv_mul_cancel₀ hne] using hp
      exact h1.smul_const (X ^ (k+1))
    · rw [norm_smul,Real.norm_eq_abs,abs_pow]
      have hs_abs : |s| ≤ 2:=by rw [abs_le];constructor<;>linarith [hs.1,hs.2]
      calc |s| ^ k * ‖X ^ (k+1)‖
          ≤ 2 ^ k * ‖X‖ ^ (k+1) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg s) hs_abs k) (norm_pow_succ_le X k)
              (norm_nonneg _) (by positivity)
        _ ≤ 2 ^ k * ((1 : ℝ) / 6) ^ (k+1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg X) hX.le _) (by positivity)
        _ ≤ ((1 : ℝ) / 3) ^ (k+1):=by
            have hpow : (2 : ℝ) ^ k * ((1 : ℝ) / 6) ^ (k+1)=(1 / 6) * ((1 : ℝ) / 3) ^ k:=by
              rw [pow_succ',mul_left_comm,← mul_pow];norm_num
            rw [hpow,pow_succ']
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · simp only [zero_pow (Nat.succ_ne_zero _),mul_zero,zero_smul]
      exact summable_zero
  have hg_summable : ∀ s∈Ioo (-1 : ℝ) 2,
      Summable (fun k : ℕ=>(((k+1 : ℝ)⁻¹ * s ^ (k+1)) : ℝ)•X ^ (k+1)):=by
    intro s hs
    have hs_abs : |s| ≤ 2:=by rw [abs_le];constructor<;>linarith [hs.1,hs.2]
    refine Summable.of_norm_bounded (g:=fun k : ℕ=>((1 : ℝ) / 3) ^ (k+1))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective) fun k=>?_
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (inv_nonneg.mpr (by positivity)),abs_pow]
    have hinv : ((k+1 : ℝ))⁻¹ ≤ 1:=inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    calc ((k+1 : ℝ))⁻¹ * |s| ^ (k+1) * ‖X ^ (k+1)‖
        ≤ 1 * 2 ^ (k+1) * ((1 : ℝ) / 6) ^ (k+1):=by
          refine mul_le_mul (mul_le_mul hinv (pow_le_pow_left₀ (abs_nonneg s) hs_abs _) (by positivity) zero_le_one)
            (le_trans (norm_pow_succ_le X k) (pow_le_pow_left₀ (norm_nonneg X) hX.le _))
            (norm_nonneg _) (by positivity)
      _=((1 : ℝ) / 3) ^ (k+1):=by rw [one_mul,← mul_pow];norm_num
  have hg'_summable : ∀ t∈Ioo (-1 : ℝ) 2,
      Summable (fun k : ℕ=>(t ^ k : ℝ)•X ^ (k+1)):=by
    intro t ht
    have ht_abs : |t| ≤ 2:=by rw [abs_le];constructor<;>linarith [ht.1,ht.2]
    refine Summable.of_norm_bounded (g:=fun k : ℕ=>((1 : ℝ) / 3) ^ (k+1))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective) fun k=>?_
    rw [norm_smul,Real.norm_eq_abs,abs_pow]
    calc |t| ^ k * ‖X ^ (k+1)‖
        ≤ 2 ^ k * ((1 : ℝ) / 6) ^ (k+1) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht_abs k)
            (le_trans (norm_pow_succ_le X k) (pow_le_pow_left₀ (norm_nonneg X) hX.le _))
            (norm_nonneg _) (by positivity)
      _ ≤ ((1 : ℝ) / 3) ^ (k+1):=by
          have hpow : (2 : ℝ) ^ k * ((1 : ℝ) / 6) ^ (k+1)=(1 / 6) * ((1 : ℝ) / 3) ^ k:=by
            rw [pow_succ',mul_left_comm,← mul_pow];norm_num
          rw [hpow,pow_succ']
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hcomm_X : ∀ s∈Ioo (-1 : ℝ) 2,∀ m : ℕ,Commute (g s) (X ^ m):=by
    intro s hs m
    let mulL:=ContinuousLinearMap.mul ℝ (FMat 6 ℝ) (X ^ m)
    let mulR:=(ContinuousLinearMap.mul ℝ (FMat 6 ℝ)).flip (X ^ m)
    exact (mulR.map_tsum (hg_summable s hs)).trans ((tsum_congr fun k=>by
      simp only [mulR,mulL,ContinuousLinearMap.flip_apply,ContinuousLinearMap.mul_apply',
        smul_mul_assoc,mul_smul_comm]
      exact congrArg _ (Commute.pow_pow_self X (k+1) m).eq).trans (mulL.map_tsum (hg_summable s hs)).symm)
  have hcomm_g : ∀ t∈Ioo (-1 : ℝ) 2,∀ s∈Ioo (-1 : ℝ) 2,Commute (g t) (g s):=by
    intro t ht s hs
    let mulL:=ContinuousLinearMap.mul ℝ (FMat 6 ℝ) (g t)
    let mulR:=(ContinuousLinearMap.mul ℝ (FMat 6 ℝ)).flip (g t)
    exact (mulL.map_tsum (hg_summable s hs)).trans ((tsum_congr fun k=>by
      simp only [mulR,mulL,ContinuousLinearMap.flip_apply,ContinuousLinearMap.mul_apply',
        smul_mul_assoc,mul_smul_comm]
      exact congrArg _ (hcomm_X t ht (k+1)).eq).trans (mulR.map_tsum (hg_summable s hs)).symm)
  have htelescope : ∀ t∈Ioo (-1 : ℝ) 2,g' t * (1 - t•X)=X:=by
    intro t ht
    rw [mul_sub,mul_one]
    let mulR:=(ContinuousLinearMap.mul ℝ (FMat 6 ℝ)).flip (t•X)
    have h1 : g' t * (t•X)=∑' k : ℕ,(t ^ (k+1) : ℝ)•X ^ (k+2) :=
      (mulR.map_tsum (hg'_summable t ht)).trans (tsum_congr fun k=>by
        simp only [mulR,ContinuousLinearMap.flip_apply,ContinuousLinearMap.mul_apply',
          smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ,mul_comm t (t ^ k)])
    have h2 : g' t=X+∑' k : ℕ,(t ^ (k+1) : ℝ)•X ^ (k+2):=by
      have h0:=(hg'_summable t ht).tsum_eq_zero_add
      simp only [pow_zero,one_smul,zero_add,pow_one] at h0
      exact h0
    rw [h1,h2,add_sub_cancel_right]
  let h : ℝ → FMat 6 ℝ:=fun t=>NormedSpace.exp (g t) * (1 - t•X)
  have hh_deriv : ∀ t∈Ioo (-1 : ℝ) 2,HasDerivAt h 0 t:=by
    intro t ht
    have hexp_d : HasDerivAt (fun s=>NormedSpace.exp (g s)) (NormedSpace.exp (g t) * g' t) t :=
      hasDerivAt_exp_of_commute (hg_deriv t ht)
        (Filter.eventually_of_mem (hI_open.mem_nhds ht) fun s hs=>hcomm_g t ht s hs)
    have hlin_d : HasDerivAt (fun s : ℝ=>(1 : FMat 6 ℝ) - s•X) (-X) t:=by
      have h0 : HasDerivAt (fun s : ℝ=>(1 : FMat 6 ℝ) - s•X) (0 - (1 : ℝ)•X) t :=
        (hasDerivAt_const t (1 : FMat 6 ℝ)).sub ((hasDerivAt_id t).smul_const X)
      simpa only [zero_sub,one_smul] using h0
    have hmul_d : HasDerivAt h
        (NormedSpace.exp (g t) * g' t * (1 - t•X)+NormedSpace.exp (g t) * (-X)) t :=
      hexp_d.mul hlin_d
    have hzero : NormedSpace.exp (g t) * g' t * (1 - t•X)+NormedSpace.exp (g t) * (-X)=0:=by
      rw [mul_assoc,htelescope t ht,mul_neg,add_neg_cancel]
    rwa [hzero] at hmul_d
  have hh_const : h 1=h 0 :=
    (convex_Ioo (-1 : ℝ) 2).is_const_of_fderivWithin_eq_zero
      (fun t ht=>(hh_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht=>by
        rw [fderivWithin_of_isOpen hI_open ht,(hh_deriv t ht).hasFDerivAt.fderiv]
        ext;simp)
      (by norm_num : (1 : ℝ)∈Ioo (-1 : ℝ) 2) (by norm_num : (0 : ℝ)∈Ioo (-1 : ℝ) 2)
  have hg0 : g 0=0:=by
    simp [g,zero_pow (Nat.succ_ne_zero _)]
  have hg1 : g 1=-matLogF B:=by
    simp [g,matLogF,X]
  have hh0 : h 0=1:=by simp [h,hg0,NormedSpace.exp_zero]
  have hh1 : h 1=NormedSpace.exp (-matLogF B) * B:=by
    simp [h,hg1,X]
  rw [hh1,hh0] at hh_const
  calc NormedSpace.exp (matLogF B)
      = NormedSpace.exp (matLogF B) * 1:=(mul_one _).symm
    _=NormedSpace.exp (matLogF B) * (NormedSpace.exp (-matLogF B) * B):=by rw [← hh_const]
    _=(NormedSpace.exp (matLogF B) * NormedSpace.exp (-matLogF B)) * B:=by rw [mul_assoc]
    _=B:=by
        rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),add_neg_cancel,
          NormedSpace.exp_zero,one_mul]
lemma exp_eq_one_imp_zeroF {S : FMat 6 ℝ}
    (hS : ‖S‖ ≤ 1 / 2) (hexp : NormedSpace.exp S=1) : S=0:=by
  have hsum : Summable (fun k : ℕ=>((k.factorial : ℝ)⁻¹ : ℝ)•S ^ k):=by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable' (𝕂:=ℝ) S
  have htsum : NormedSpace.exp S=∑' k : ℕ,((k.factorial : ℝ)⁻¹ : ℝ)•S ^ k:=by
    rw [NormedSpace.exp_eq_tsum (𝕂:=ℝ)]
  have hsplit1:=hsum.tsum_eq_zero_add
  have hsum1 : Summable (fun k : ℕ=>((Nat.factorial (k+1) : ℝ)⁻¹ : ℝ)•S ^ (k+1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsplit2:=hsum1.tsum_eq_zero_add
  have hsum2 : Summable (fun k : ℕ=>((Nat.factorial (k+2) : ℝ)⁻¹ : ℝ)•S ^ (k+2)) :=
    (summable_nat_add_iff 1).mpr hsum1
  have hS_eq : S=- ∑' k : ℕ,((Nat.factorial (k+2) : ℝ)⁻¹ : ℝ)•S ^ (k+2):=by
    simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul] at hsplit1
    simp only [zero_add,Nat.factorial_one,Nat.cast_one,inv_one,pow_one,one_smul] at hsplit2
    have h1 : (1 : FMat 6 ℝ) =
        1+(S+∑' k : ℕ,((Nat.factorial (k+2) : ℝ)⁻¹ : ℝ)•S ^ (k+2)) :=
      calc (1 : FMat 6 ℝ)=NormedSpace.exp S:=hexp.symm
        _=∑' k : ℕ,((k.factorial : ℝ)⁻¹ : ℝ)•S ^ k:=htsum
        _=1+∑' k : ℕ,((Nat.factorial (k+1) : ℝ)⁻¹ : ℝ)•S ^ (k+1):=hsplit1
        _=1+(S+∑' k : ℕ,((Nat.factorial (k+2) : ℝ)⁻¹ : ℝ)•S ^ (k+2)) :=
              congrArg (1+·) hsplit2
    have h2 : S+∑' k : ℕ,((Nat.factorial (k+2) : ℝ)⁻¹ : ℝ)•S ^ (k+2)=0 :=
      add_left_cancel (a:=(1 : FMat 6 ℝ)) (by simpa using h1.symm)
    exact eq_neg_of_add_eq_zero_left h2
  have hgeom : Summable (fun k : ℕ=>((1 : ℝ) / 2) * ‖S‖ ^ 2 * ((1 : ℝ) / 2) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm_le : ‖S‖ ≤ ∑' k : ℕ,((1 : ℝ) / 2) * ‖S‖ ^ 2 * ((1 : ℝ) / 2) ^ k:=by
    conv_lhs=>rw [hS_eq,norm_neg]
    refine le_trans (norm_tsum_le_tsum_norm hsum2.norm) ?_
    refine Summable.tsum_le_tsum (fun k=>?_) hsum2.norm hgeom
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hfac : (2 : ℝ) ≤ (Nat.factorial (k+2) : ℝ):=by
      exact_mod_cast Nat.le_trans (by decide : 2 ≤ Nat.factorial 2) (Nat.factorial_le (by omega))
    have hinv : ((Nat.factorial (k+2) : ℝ))⁻¹ ≤ 1 / 2:=by
      rw [one_div];exact inv_anti₀ (by norm_num) hfac
    have hpow : ‖S ^ (k+2)‖ ≤ ‖S‖ ^ 2 * ((1 : ℝ) / 2) ^ k:=by
      calc ‖S ^ (k+2)‖ ≤ ‖S‖ ^ (k+2):=norm_pow_succ_le S (k+1)
        _=‖S‖ ^ 2 * ‖S‖ ^ k:=by rw [← pow_add,add_comm]
        _ ≤ ‖S‖ ^ 2 * ((1 : ℝ) / 2) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg S) hS k) (sq_nonneg _)
    calc ((Nat.factorial (k+2) : ℝ))⁻¹ * ‖S ^ (k+2)‖
        ≤ (1 / 2) * (‖S‖ ^ 2 * ((1 : ℝ) / 2) ^ k) :=
          mul_le_mul hinv hpow (norm_nonneg _) (by norm_num)
      _=(1 / 2) * ‖S‖ ^ 2 * ((1 : ℝ) / 2) ^ k:=by ring
  have hsum_val : ∑' k : ℕ,((1 : ℝ) / 2) * ‖S‖ ^ 2 * ((1 : ℝ) / 2) ^ k=‖S‖ ^ 2:=by
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  rw [hsum_val] at hnorm_le
  have hzero : ‖S‖=0:=by nlinarith [norm_nonneg S]
  exact norm_eq_zero.mp hzero
lemma matLogF_transpose {B : FMat 6 ℝ} (hB : ‖(1 : FMat 6 ℝ) - B‖ < 1 / 6) :
    fmatT6CLM (matLogF B)=matLogF (fmatT6CLM B):=by
  simp only [matLogF,map_neg]
  congr 1
  rw [fmatT6CLM.map_tsum (matLogF_summable (lt_trans hB (by norm_num)))]
  refine tsum_congr fun k=>?_
  have hpowT : ∀ n : ℕ,fmatT6CLM ((1 - B) ^ n)=(1 - fmatT6CLM B) ^ n:=fun n=>by
    induction n with
    | zero=>exact Matrix.transpose_one
    | succ n ih =>
      rw [pow_succ,pow_succ']
      have h1B : fmatT6CLM (1 - B)=1 - fmatT6CLM B:=by
        change ((1 : Matrix (Fin 6) (Fin 6) ℝ) - B.toMat)ᵀ=1 - B.toMatᵀ
        rw [Matrix.transpose_sub,Matrix.transpose_one]
      have hmulT : fmatT6CLM ((1 - B) ^ n * (1 - B))=fmatT6CLM (1 - B) * fmatT6CLM ((1 - B) ^ n):=by
        change (((1 - B) ^ n).toMat * (1 - B).toMat)ᵀ=(1 - B).toMatᵀ * ((1 - B) ^ n).toMatᵀ
        exact Matrix.transpose_mul _ _
      rw [hmulT,h1B,ih]
  rw [map_smul,hpowT]
lemma matLogF_skew_of_orth {B : Matrix (Fin 6) (Fin 6) ℝ}
    (hO : Bᵀ * B=1) (hB : ‖(1 : FMat 6 ℝ) - FMat.ofMat B‖ < 1 / 6) :
    (matLogF (FMat.ofMat B)).toMatᵀ=-(matLogF (FMat.ofMat B)).toMat:=by
  let Bf : FMat 6 ℝ:=FMat.ofMat B
  let BfT : FMat 6 ℝ:=fmatT6CLM Bf
  have hBBT : B * Bᵀ=1:=mul_eq_one_comm.mp hO
  have hO' : BfT * Bf=1:=hO
  have hBBT' : Bf * BfT=1:=hBBT
  have hBT : ‖(1 : FMat 6 ℝ) - BfT‖ < 1 / 6:=by
    have heq : (1 : FMat 6 ℝ) - BfT=FMat.ofMat ((1 : FMat 6 ℝ) - Bf).toMatᵀ:=by
      change (1 : Matrix (Fin 6) (Fin 6) ℝ) - Bᵀ=((1 : Matrix (Fin 6) (Fin 6) ℝ) - B)ᵀ
      simp
    rw [heq,fmat6_norm_transpose]
    exact hB
  have hcomm_sub : Commute ((1 : FMat 6 ℝ) - Bf) (1 - BfT):=by
    show (1 - Bf) * (1 - BfT)=(1 - BfT) * (1 - Bf)
    simp only [mul_sub,sub_mul,one_mul,mul_one,hBBT',hO']
    abel
  have hcomm_log : Commute (matLogF Bf) (matLogF BfT):=by
    have hsumB:=matLogF_summable (lt_trans hB (by norm_num))
    have hsumBT:=matLogF_summable (lt_trans hBT (by norm_num))
    have h1 : ∀ m : ℕ,Commute (matLogF Bf) ((1 - BfT) ^ m):=fun m=>by
      simp only [matLogF,Commute.neg_left_iff]
      let mulL:=ContinuousLinearMap.mul ℝ (FMat 6 ℝ) ((1 - BfT) ^ m)
      let mulR:=(ContinuousLinearMap.mul ℝ (FMat 6 ℝ)).flip ((1 - BfT) ^ m)
      exact (mulR.map_tsum hsumB).trans ((tsum_congr fun k=>by
        simp only [mulR,mulL,ContinuousLinearMap.flip_apply,ContinuousLinearMap.mul_apply',
          smul_mul_assoc,mul_smul_comm]
        exact congrArg _ (hcomm_sub.pow_pow (k+1) m).eq).trans (mulL.map_tsum hsumB).symm)
    show matLogF Bf * matLogF BfT=matLogF BfT * matLogF Bf
    rw [show matLogF BfT=- ∑' k : ℕ,((k+1 : ℝ)⁻¹ : ℝ)•(1 - BfT) ^ (k+1) from rfl,
      mul_neg,neg_mul]
    congr 1
    let mulL:=ContinuousLinearMap.mul ℝ (FMat 6 ℝ) (matLogF Bf)
    let mulR:=(ContinuousLinearMap.mul ℝ (FMat 6 ℝ)).flip (matLogF Bf)
    exact (mulL.map_tsum hsumBT).trans ((tsum_congr fun k=>by
      simp only [mulR,mulL,ContinuousLinearMap.flip_apply,ContinuousLinearMap.mul_apply',
        smul_mul_assoc,mul_smul_comm]
      exact congrArg _ (h1 (k+1)).eq).trans (mulR.map_tsum hsumBT).symm)
  let S : FMat 6 ℝ:=matLogF Bf+fmatT6CLM (matLogF Bf)
  have hS_norm : ‖S‖ ≤ 1 / 2:=by
    calc ‖matLogF Bf+fmatT6CLM (matLogF Bf)‖
        ≤ ‖matLogF Bf‖+‖fmatT6CLM (matLogF Bf)‖:=norm_add_le _ _
      _=‖matLogF Bf‖+‖matLogF Bf‖:=by rw [show fmatT6CLM (matLogF Bf)=FMat.ofMat (matLogF Bf).toMatᵀ from rfl,
            fmat6_norm_transpose]
      _ ≤ 1 / 5+1 / 5:=add_le_add (norm_matLogF_le hB) (norm_matLogF_le hB)
      _ ≤ 1 / 2:=by norm_num
  have hS_exp : NormedSpace.exp S=1:=by
    have hcomm : Commute (matLogF Bf) (fmatT6CLM (matLogF Bf)):=by
      rw [matLogF_transpose hB];exact hcomm_log
    change NormedSpace.exp (matLogF Bf+fmatT6CLM (matLogF Bf))=1
    rw [NormedSpace.exp_add_of_commute hcomm,matLogF_transpose hB,exp_matLogF hB,exp_matLogF hBT,
      hBBT']
  have hS0:=exp_eq_one_imp_zeroF hS_norm hS_exp
  have hneg : fmatT6CLM (matLogF Bf)=-matLogF Bf:=eq_neg_of_add_eq_zero_right hS0
  exact congrArg FMat.toMat hneg
def localSection (B : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (NormedSpace.exp (FMat.ofMat (psi (matLogF (FMat.ofMat B)).toMat))).toMat
lemma continuousOn_localSection :
    ContinuousOn localSection
      { B : Matrix (Fin 6) (Fin 6) ℝ | ‖(1 : FMat 6 ℝ) - FMat.ofMat B‖ < 1 / 6 }:=by
  have h1 : ContinuousOn (fun B : Matrix (Fin 6) (Fin 6) ℝ=>matLogF (FMat.ofMat B))
      { B | ‖(1 : FMat 6 ℝ) - FMat.ofMat B‖ < 1 / 6 } :=
    continuousOn_matLogF.comp (continuous_fmatOfMatR 6).continuousOn (fun _ hB=>hB)
  have h2 : ContinuousOn (fun B : Matrix (Fin 6) (Fin 6) ℝ =>
      FMat.ofMat (psi (matLogF (FMat.ofMat B)).toMat))
      { B | ‖(1 : FMat 6 ℝ) - FMat.ofMat B‖ < 1 / 6 } :=
    ((continuous_fmatOfMatC 4).comp (continuous_psi.comp (continuous_fmatToMatR 6))).comp_continuousOn h1
  exact ((continuous_fmatToMatC 4).comp (NormedSpace.exp_continuous (𝔸:=FMat 4 ℂ))).comp_continuousOn h2
lemma localSection_spec {B : Matrix (Fin 6) (Fin 6) ℝ}
    (hO : Bᵀ * B=1) (hB : ‖(1 : FMat 6 ℝ) - FMat.ofMat B‖ < 1 / 6) :
    IsSpin6 (localSection B)∧piMat (localSection B)=B:=by
  have hskew:=matLogF_skew_of_orth hO hB
  obtain ⟨hspin,hpi⟩:=piMat_exp_psi hskew
  refine ⟨hspin,?_⟩
  rw [localSection,hpi]
  exact congrArg FMat.toMat (exp_matLogF hB)
private def stepLift (A : ℂ → Matrix (Fin 6) (Fin 6) ℝ) (pt : ℕ → ℂ → ℂ)
    (U₀ : Matrix (Fin 4) (Fin 4) ℂ) : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ
  | 0,_=>U₀
  | k+1,z=>stepLift A pt U₀ k z * localSection ((A (pt k z))ᵀ * A (pt (k+1) z))
lemma lift_disk {A : ℂ → Matrix (Fin 6) (Fin 6) ℝ} (hA_cont : Continuous A)
    (hA_orth : ∀ z,(A z)ᵀ * A z=1)
    {z₀ : ℂ} (_hz₀ : z₀∈Metric.closedBall (0 : ℂ) 1)
    {U₀ : Matrix (Fin 4) (Fin 4) ℂ} (hU₀_spin : IsSpin6 U₀) (hU₀_pi : piMat U₀=A z₀) :
    ∃ L : ℂ → Matrix (Fin 4) (Fin 4) ℂ,
      ContinuousOn L (Metric.closedBall (0 : ℂ) 1) ∧
      ∀ z∈Metric.closedBall (0 : ℂ) 1,IsSpin6 (L z)∧piMat (L z)=A z:=by
  let D : Set ℂ:=Metric.closedBall (0 : ℂ) 1
  let K : Set (ℝ × ℂ):=Icc (0 : ℝ) 1 ×ˢ D
  have hK_compact : IsCompact K:=isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)
  let γ : ℝ × ℂ → ℂ:=fun p=>((1 - p.1 : ℝ) : ℂ) * z₀+(p.1 : ℂ) * p.2
  have hγ_cont : Continuous γ :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)
  have hB_bound : ∃ C > (0 : ℝ),∀ p∈K,‖FMat.ofMat (A (γ p))ᵀ‖ ≤ C:=by
    have hnorm_cont : Continuous (fun p : ℝ × ℂ=>‖FMat.ofMat (A (γ p))ᵀ‖) :=
      continuous_norm.comp ((continuous_fmatOfMatR 6).comp (hA_cont.comp hγ_cont).matrix_transpose)
    have hcomp : IsCompact ((fun p : ℝ × ℂ=>‖FMat.ofMat (A (γ p))ᵀ‖) '' K) :=
      hK_compact.image hnorm_cont
    obtain ⟨M,hM⟩:=hcomp.isBounded.subset_closedBall 0
    refine ⟨max M 1,by positivity,fun p hp=>?_⟩
    have h1:=hM ⟨p,hp,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact le_trans h1 (le_max_left M 1)
  obtain ⟨C,hCpos,hCbound⟩:=hB_bound
  have hentry_δ : ∀ ij : Fin 6 × Fin 6,∃ δ > (0 : ℝ),∀ p∈K,∀ q∈K,dist p q < δ →
      |A (γ p) ij.1 ij.2 - A (γ q) ij.1 ij.2| < 1 / (36 * C):=by
    intro ij
    have hcont_ij : Continuous (fun p : ℝ × ℂ=>A (γ p) ij.1 ij.2) :=
      (continuous_apply ij.2).comp ((continuous_apply ij.1).comp (hA_cont.comp hγ_cont))
    have hunif_ij:=Metric.uniformContinuousOn_iff.mp
      (hK_compact.uniformContinuousOn_of_continuous hcont_ij.continuousOn)
    obtain ⟨δ,hδpos,hδ⟩:=hunif_ij (1 / (36 * C)) (by positivity)
    exact ⟨δ,hδpos,fun p hp q hq hdist=>by simpa [Real.dist_eq] using hδ p hp q hq hdist⟩
  choose δij hδij_pos hδij using hentry_δ
  let δ : ℝ:=Finset.univ.inf' Finset.univ_nonempty δij
  have hδpos : 0 < δ:=(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ij _=>hδij_pos ij
  have hδ : ∀ p∈K,∀ q∈K,dist p q < δ → ‖FMat.ofMat (A (γ p) - A (γ q))‖ < 1 / (6 * C):=by
    intro p hp q hq hdist
    rw [fmat6_norm_def]
    have hsum_lt : ∑ i : Fin 6,∑ j : Fin 6,‖(A (γ p) - A (γ q)) i j‖ ^ 2 <
        (1 / (6 * C)) ^ 2:=by
      have hent : ∀ i j : Fin 6,‖(A (γ p) - A (γ q)) i j‖ ^ 2 < (1 / (36 * C)) ^ 2:=by
        intro i j
        have hle : δ ≤ δij (i,j):=Finset.inf'_le δij (Finset.mem_univ (i,j))
        have hlt:=hδij (i,j) p hp q hq (lt_of_lt_of_le hdist hle)
        rw [Matrix.sub_apply,Real.norm_eq_abs]
        nlinarith [abs_nonneg (A (γ p) i j - A (γ q) i j)]
      calc ∑ i : Fin 6,∑ j : Fin 6,‖(A (γ p) - A (γ q)) i j‖ ^ 2
          < ∑ _i : Fin 6,∑ _j : Fin 6,(1 / (36 * C)) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _=>hent i j
        _=36 * (1 / (36 * C)) ^ 2:=by simp;ring
        _=(1 / (6 * C)) ^ 2:=by field_simp [hCpos.ne'];ring
    have hnonneg : 0 ≤ ∑ i : Fin 6,∑ j : Fin 6,‖(A (γ p) - A (γ q)) i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _
    calc Real.sqrt (∑ i : Fin 6,∑ j : Fin 6,‖(A (γ p) - A (γ q)) i j‖ ^ 2)
        < Real.sqrt ((1 / (6 * C)) ^ 2):=Real.sqrt_lt_sqrt hnonneg hsum_lt
      _=1 / (6 * C):=Real.sqrt_sq (by positivity)
  obtain ⟨N,hN⟩:=exists_nat_gt (1 / δ)
  have hNpos : 0 < N:=by
    by_contra h0
    have hN0 : N=0:=by omega
    rw [hN0,Nat.cast_zero] at hN
    linarith [div_pos zero_lt_one hδpos]
  let pt : ℕ → ℂ → ℂ:=fun k z=>γ ((k : ℝ) / (N : ℝ),z)
  have hstep_small : ∀ k : ℕ,k < N → ∀ z∈D,
      ‖(1 : FMat 6 ℝ) - FMat.ofMat ((A (pt k z))ᵀ * A (pt (k+1) z))‖ < 1 / 6:=by
    intro k hk z hz
    have ht1 : (k : ℝ) / (N : ℝ)∈Icc (0 : ℝ) 1 :=
      ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast le_of_lt hk)⟩
    have ht2 : ((k+1 : ℕ) : ℝ) / (N : ℝ)∈Icc (0 : ℝ) 1 :=
      ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
    have hdist : dist ((k : ℝ) / (N : ℝ),z) (((k+1 : ℕ) : ℝ) / (N : ℝ),z) < δ:=by
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq]
      have hdiff : (k : ℝ) / (N : ℝ) - ((k+1 : ℕ) : ℝ) / (N : ℝ)=-(1 / (N : ℝ)):=by
        push_cast;ring
      rw [hdiff,abs_neg,abs_of_pos (by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (N : ℝ) * δ:=(div_lt_iff₀ hδpos).mp hN
      linarith
    have hAdist : ‖FMat.ofMat (A (pt k z) - A (pt (k+1) z))‖ < 1 / (6 * C) :=
      hδ _ ⟨ht1,hz⟩ _ ⟨ht2,hz⟩ hdist
    have heq : (1 : FMat 6 ℝ) - FMat.ofMat ((A (pt k z))ᵀ * A (pt (k+1) z)) =
        FMat.ofMat (A (pt k z))ᵀ * FMat.ofMat (A (pt k z) - A (pt (k+1) z)):=by
      change (1 : Matrix (Fin 6) (Fin 6) ℝ) - (A (pt k z))ᵀ * A (pt (k+1) z) =
        (A (pt k z))ᵀ * (A (pt k z) - A (pt (k+1) z))
      rw [mul_sub,hA_orth (pt k z)]
    rw [heq]
    calc ‖FMat.ofMat (A (pt k z))ᵀ * FMat.ofMat (A (pt k z) - A (pt (k+1) z))‖
        ≤ ‖FMat.ofMat (A (pt k z))ᵀ‖ * ‖FMat.ofMat (A (pt k z) - A (pt (k+1) z))‖:=norm_mul_le _ _
      _ ≤ C * ‖FMat.ofMat (A (pt k z) - A (pt (k+1) z))‖ :=
          mul_le_mul_of_nonneg_right (hCbound _ ⟨ht1,hz⟩) (norm_nonneg _)
      _ < C * (1 / (6 * C)):=mul_lt_mul_of_pos_left hAdist hCpos
      _=1 / 6:=by field_simp [hCpos.ne']
  have hstep_ok : ∀ k : ℕ,k ≤ N →
      ContinuousOn (stepLift A pt U₀ k) D ∧
      ∀ z∈D,IsSpin6 (stepLift A pt U₀ k z)∧piMat (stepLift A pt U₀ k z)=A (pt k z):=by
    intro k hk
    induction k with
    | zero =>
      refine ⟨continuousOn_const,fun z _=>⟨hU₀_spin,?_⟩⟩
      have hpt0 : pt 0 z=z₀:=by simp [pt,γ]
      rw [stepLift,hpt0];exact hU₀_pi
    | succ k ih =>
      obtain ⟨hcont_k,hspec_k⟩:=ih (Nat.le_of_succ_le hk)
      have hstep_cont : ContinuousOn (fun z=>localSection ((A (pt k z))ᵀ * A (pt (k+1) z))) D:=by
        have harg : Continuous (fun z : ℂ=>(A (pt k z))ᵀ * A (pt (k+1) z)) :=
          ((hA_cont.comp (hγ_cont.comp (continuous_const.prodMk continuous_id))).matrix_transpose).mul
            (hA_cont.comp (hγ_cont.comp (continuous_const.prodMk continuous_id)))
        exact continuousOn_localSection.comp harg.continuousOn (fun z hz=>hstep_small k hk z hz)
      refine ⟨hcont_k.mul hstep_cont,fun z hz=>?_⟩
      obtain ⟨hspin_k,hpi_k⟩:=hspec_k z hz
      have hB_orth : ((A (pt k z))ᵀ * A (pt (k+1) z))ᵀ * ((A (pt k z))ᵀ * A (pt (k+1) z))=1:=by
        rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,
          ← Matrix.mul_assoc (A (pt k z)),mul_eq_one_comm.mp (hA_orth (pt k z)),
          Matrix.one_mul,hA_orth (pt (k+1) z)]
      obtain ⟨hspin_s,hpi_s⟩:=localSection_spec hB_orth (hstep_small k hk z hz)
      refine ⟨isSpin6_mul hspin_k hspin_s,?_⟩
      rw [stepLift,piMat_mul hspin_s,hpi_k,hpi_s,← Matrix.mul_assoc,
        mul_eq_one_comm.mp (hA_orth (pt k z)),Matrix.one_mul]
  obtain ⟨hcontN,hspecN⟩:=hstep_ok N le_rfl
  refine ⟨stepLift A pt U₀ N,hcontN,fun z hz=>?_⟩
  have hptN : pt N z=z:=by
    have hNne : (N : ℂ)≠0:=Nat.cast_ne_zero.mpr hNpos.ne'
    simp [pt,γ,div_self hNne]
  simpa [hptN] using hspecN z hz
def Q_loop (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j =>
    match i.1,j.1 with
    | 0,0=>Real.cos (Real.pi - 2 * θ)
    | 0,1=>-Real.sin (Real.pi - 2 * θ)
    | 1,0=>Real.sin (Real.pi - 2 * θ)
    | 1,1=>Real.cos (Real.pi - 2 * θ)
    | 2,2=>Real.cos (-θ)
    | 2,3=>-Real.sin (-θ)
    | 3,2=>Real.sin (-θ)
    | 3,3=>Real.cos (-θ)
    | 4,4=>1
    | 5,5=>1
    | _,_=>0
lemma Q_loop_orth (θ : ℝ) : (Q_loop θ)ᵀ * Q_loop θ=1:=by
  have h1:=Real.sin_sq_add_cos_sq (2 * θ)
  have h2:=Real.sin_sq_add_cos_sq θ
  have hf3 : ((3 : Fin 6) : ℕ)=3:=rfl
  have hf4 : ((4 : Fin 6) : ℕ)=4:=rfl
  have hf5 : ((5 : Fin 6) : ℕ)=5:=rfl
  ext i j
  fin_cases i<;>fin_cases j <;>
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_six,Q_loop,
      Matrix.one_apply,Fin.val_zero,Fin.val_one,Fin.val_two,hf3,hf4,hf5] <;>
    norm_num <;>
    nlinarith
def U_loop (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun i =>
    match i.1 with
    | 0=>Complex.exp ((((Real.pi - 3 * θ) / 2 : ℝ) : ℂ) * Complex.I)
    | 1=>Complex.exp ((((Real.pi - θ) / 2 : ℝ) : ℂ) * Complex.I)
    | 2=>Complex.exp ((((θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I)
    | _=>Complex.exp ((((3 * θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I)
lemma continuous_U_loop : Continuous U_loop:=by
  refine continuous_pi fun i=>continuous_pi fun j=>?_
  by_cases hij : i=j
  · subst hij
    fin_cases i<;>dsimp only <;>
      simp only [U_loop,Matrix.diagonal_apply_eq] <;>
      fun_prop
  · simp [U_loop,Matrix.diagonal_apply_ne _ hij]
    exact continuous_const
private lemma conj_exp_real_mul_I (r : ℝ) :
    conj (Complex.exp ((r : ℂ) * Complex.I))=Complex.exp ((-(r : ℂ)) * Complex.I):=by
  rw [← Complex.exp_conj]
  simp [map_mul,Complex.conj_ofReal,Complex.conj_I]
lemma isSpin6_U_loop (θ : ℝ) : IsSpin6 (U_loop θ):=by
  have hunit : (U_loop θ)ᴴ * U_loop θ=1:=by
    ext i j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
    by_cases hij : i=j
    · subst hij
      rw [Finset.sum_eq_single i]
      · fin_cases i<;>dsimp only <;>
          simp only [U_loop,Matrix.diagonal_apply_eq,Complex.star_def,conj_exp_real_mul_I,
            ← Complex.exp_add,← add_mul,neg_add_cancel,zero_mul,Complex.exp_zero,↓reduceIte]
      · intro k _ hki;simp [U_loop,Matrix.diagonal_apply_ne _ hki]
      · intro hmem;exact absurd (Finset.mem_univ i) hmem
    · simp only [hij,↓reduceIte]
      refine Finset.sum_eq_zero fun k _=>?_
      by_cases hki : k=i
      · subst hki;simp [U_loop,Matrix.diagonal_apply_ne _ hij]
      · simp [U_loop,Matrix.diagonal_apply_ne _ hki]
  have hdiag_inV : ∀ (d : Fin 4 → ℝ),d 0+d 1+d 2+d 3=0 →
      ∀ M : Matrix (Fin 4) (Fin 4) ℂ,InV M →
        InV (Matrix.diagonal (fun i=>Complex.exp ((d i : ℂ) * Complex.I)) * M *
          (Matrix.diagonal (fun i=>Complex.exp ((d i : ℂ) * Complex.I)))ᵀ):=by
    intro d hsum M hM
    let D:=Matrix.diagonal (fun i=>Complex.exp ((d i : ℂ) * Complex.I))
    have hent : ∀ i j : Fin 4,(D * M * Dᵀ) i j =
        Complex.exp (((d i+d j : ℝ) : ℂ) * Complex.I) * M i j:=fun i j=>by
      simp only [D,Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul,
        Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
    refine ⟨?_,?_,?_,?_⟩
    · ext i j
      rw [Matrix.transpose_apply,Matrix.neg_apply,hent j i,hent i j,
        add_comm (d j) (d i)]
      have hsk:=congrFun (congrFun hM.1 i) j
      simp only [Matrix.transpose_apply,Matrix.neg_apply] at hsk
      rw [hsk,mul_neg]
    · rw [hent 2 3,hent 0 1,hM.2.1,map_mul,conj_exp_real_mul_I]
      congr 2
      have : d 2+d 3=-(d 0+d 1):=by linarith
      rw [this,Complex.ofReal_neg]
    · rw [hent 3 1,hent 0 2,hM.2.2.1,map_mul,conj_exp_real_mul_I]
      congr 2
      have : d 3+d 1=-(d 0+d 2):=by linarith
      rw [this,Complex.ofReal_neg]
    · rw [hent 1 2,hent 0 3,hM.2.2.2,map_mul,conj_exp_real_mul_I]
      congr 2
      have : d 1+d 2=-(d 0+d 3):=by linarith
      rw [this,Complex.ofReal_neg]
  let d0 : Fin 4 → ℝ:=fun i =>
    match i.1 with
    | 0=>(Real.pi - 3 * θ) / 2
    | 1=>(Real.pi - θ) / 2
    | 2=>(θ - Real.pi) / 2
    | _=>(3 * θ - Real.pi) / 2
  have hU_eq : U_loop θ=Matrix.diagonal (fun i : Fin 4=>Complex.exp ((d0 i : ℂ) * Complex.I)):=by
    ext i j;by_cases hij : i=j
    · subst hij;fin_cases i<;>rfl
    · simp [U_loop,Matrix.diagonal_apply_ne _ hij]
  have hUH_eq : (U_loop θ)ᴴ=Matrix.diagonal (fun i : Fin 4=>Complex.exp (((-d0 i : ℝ) : ℂ) * Complex.I)):=by
    rw [hU_eq]
    ext i j;by_cases hij : i=j
    · subst hij
      simp only [Matrix.conjTranspose_apply,Matrix.diagonal_apply_eq,Complex.star_def,
        conj_exp_real_mul_I,Complex.ofReal_neg]
    · simp [Matrix.conjTranspose_apply,Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  refine ⟨hunit,fun M hM=>?_,fun M hM=>?_⟩
  · rw [hU_eq]
    exact hdiag_inV d0 (by
      change (Real.pi - 3 * θ) / 2+(Real.pi - θ) / 2+(θ - Real.pi) / 2+(3 * θ - Real.pi) / 2=0
      ring) M hM
  · rw [hUH_eq]
    exact hdiag_inV (fun i=>-d0 i) (by
      change -((Real.pi - 3 * θ) / 2)+-((Real.pi - θ) / 2)+-((θ - Real.pi) / 2)+-((3 * θ - Real.pi) / 2)=0
      ring) M hM
lemma piMat_U_loop (θ : ℝ) : piMat (U_loop θ)=Q_loop θ:=by
  have hexp : ∀ a b : ℝ,Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp (((a+b : ℝ) : ℂ) * Complex.I):=fun a b=>by
    rw [← Complex.exp_add,Complex.ofReal_add,add_mul]
  have h01 : ((Real.pi - 3 * θ) / 2 : ℝ)+((Real.pi - θ) / 2 : ℝ)=Real.pi - 2 * θ:=by ring
  have h02 : ((Real.pi - 3 * θ) / 2 : ℝ)+((θ - Real.pi) / 2 : ℝ)=-θ:=by ring
  have h03 : ((Real.pi - 3 * θ) / 2 : ℝ)+((3 * θ - Real.pi) / 2 : ℝ)=0:=by ring
  have hf3 : ((3 : Fin 4) : ℕ)=3:=rfl
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [piMat_mulVec]
  have hent : ∀ v : Fin 6 → ℝ,
      (U_loop θ * vecToM v * (U_loop θ)ᵀ) 0 1 =
        Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I) * Complex.mk (v 0) (v 1) ∧
      (U_loop θ * vecToM v * (U_loop θ)ᵀ) 0 2 =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * Complex.mk (v 2) (v 3) ∧
      (U_loop θ * vecToM v * (U_loop θ)ᵀ) 0 3=Complex.mk (v 4) (v 5):=fun v=>by
    refine ⟨?_,?_,?_⟩
    · simp only [U_loop,Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul,vecToM,
        Fin.val_zero,Fin.val_one]
      rw [mul_right_comm,hexp,h01]
    · simp only [U_loop,Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul,vecToM,
        Fin.val_zero,Fin.val_two]
      rw [mul_right_comm,hexp,h02]
    · simp only [U_loop,Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul,vecToM,
        Fin.val_zero,hf3]
      rw [mul_right_comm,hexp,h03]
      simp
  funext i
  have hmulv : (Q_loop θ).mulVec (Pi.single j 1) i=Q_loop θ i j:=by
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  rw [hmulv]
  have hexp01 : Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I) =
      Complex.mk (Real.cos (Real.pi - 2 * θ)) (Real.sin (Real.pi - 2 * θ)) :=
    Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
  have hexp02 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      Complex.mk (Real.cos (-θ)) (Real.sin (-θ)) :=
    Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
  have hent1 : ∀ v : Fin 6 → ℝ,(U_loop θ * vecToM v * (U_loop θ)ᵀ) 0 1 =
      Complex.mk (Real.cos (Real.pi - 2 * θ)) (Real.sin (Real.pi - 2 * θ)) * Complex.mk (v 0) (v 1) :=
    fun v=>by rw [(hent v).1,hexp01]
  have hent2 : ∀ v : Fin 6 → ℝ,(U_loop θ * vecToM v * (U_loop θ)ᵀ) 0 2 =
      Complex.mk (Real.cos (-θ)) (Real.sin (-θ)) * Complex.mk (v 2) (v 3) :=
    fun v=>by rw [(hent v).2.1,hexp02]
  have hent3 : ∀ v : Fin 6 → ℝ,(U_loop θ * vecToM v * (U_loop θ)ᵀ) 0 3 =
      Complex.mk (v 4) (v 5) :=
    fun v=>(hent v).2.2
  fin_cases i<;>fin_cases j <;>
    simp [mToVec,Q_loop,hent1,hent2,hent3]
lemma U_loop_two_pi_ne : U_loop (2 * Real.pi) 0 0≠U_loop 0 0 0:=by
  change Complex.exp ((((Real.pi - 3 * (2 * Real.pi)) / 2 : ℝ) : ℂ) * Complex.I) ≠
    Complex.exp ((((Real.pi - 3 * (0 : ℝ)) / 2 : ℝ) : ℂ) * Complex.I)
  have h1 : (Real.pi - 3 * (2 * Real.pi)) / 2=-(5 * Real.pi / 2):=by ring
  have h2 : (Real.pi - 3 * (0 : ℝ)) / 2=Real.pi / 2:=by ring
  rw [h1,h2,Complex.exp_mul_I,Complex.exp_mul_I]
  have hcos1 : Real.cos (-(5 * Real.pi / 2))=0:=by
    rw [Real.cos_neg,show (5 * Real.pi / 2 : ℝ)=Real.pi / 2+2 * Real.pi by ring,
      Real.cos_add_two_pi,Real.cos_pi_div_two]
  have hsin1 : Real.sin (-(5 * Real.pi / 2))=-1:=by
    rw [Real.sin_neg,show (5 * Real.pi / 2 : ℝ)=Real.pi / 2+2 * Real.pi by ring,
      Real.sin_add_two_pi,Real.sin_pi_div_two]
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin,hcos1,hsin1,
    ← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_pi_div_two,Real.sin_pi_div_two]
  intro heq
  have him:=congrArg Complex.im heq
  simp at him
  norm_num at him
theorem no_framed_loop_fill
    (M_plus M_minus : ℂ → Matrix (Fin 6) (Fin 6) ℝ)
    (hMp_cont : Continuous M_plus) (hMm_cont : Continuous M_minus)
    (hMp_inv : ∀ z,(M_plus z).det≠0) (hMm_inv : ∀ z,(M_minus z).det≠0)
    (hgluing : ∀ θ : ℝ,M_plus (Complex.exp ((θ : ℂ) * Complex.I)) =
      M_minus (Complex.exp ((-(θ : ℂ)) * Complex.I)) * Q_loop θ) :
    False:=by
  let Pp : ℂ → Matrix (Fin 6) (Fin 6) ℝ:=fun z=>gsRow (M_plus z)
  let Pm : ℂ → Matrix (Fin 6) (Fin 6) ℝ:=fun z=>gsRow (M_minus z)
  have hPp_cont : Continuous Pp:=continuous_gsRow_comp hMp_cont hMp_inv
  have hPm_cont : Continuous Pm:=continuous_gsRow_comp hMm_cont hMm_inv
  have hPp_orth : ∀ z,(Pp z)ᵀ * Pp z=1:=fun z=>gsRow_orth (hMp_inv z)
  have hPm_orth : ∀ z,(Pm z)ᵀ * Pm z=1:=fun z=>gsRow_orth (hMm_inv z)
  have hP_glue : ∀ θ : ℝ,Pp (Complex.exp ((θ : ℂ) * Complex.I)) =
      Pm (Complex.exp ((-(θ : ℂ)) * Complex.I)) * Q_loop θ:=fun θ=>by
    simp only [Pp,Pm,hgluing θ,gsRow_mul_orth_right (Q_loop_orth θ)]
  let Ap : ℂ → Matrix (Fin 6) (Fin 6) ℝ:=fun z=>(Pm 0)ᵀ * Pp z
  let Am : ℂ → Matrix (Fin 6) (Fin 6) ℝ:=fun z=>(Pm 0)ᵀ * Pm z
  have hAp_cont : Continuous Ap:=continuous_const.mul hPp_cont
  have hAm_cont : Continuous Am:=continuous_const.mul hPm_cont
  have hAp_orth : ∀ z,(Ap z)ᵀ * Ap z=1:=fun z=>by
    simp only [Ap,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (Pm 0),mul_eq_one_comm.mp (hPm_orth 0),Matrix.one_mul,hPp_orth z]
  have hAm_orth : ∀ z,(Am z)ᵀ * Am z=1:=fun z=>by
    simp only [Am,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (Pm 0),mul_eq_one_comm.mp (hPm_orth 0),Matrix.one_mul,hPm_orth z]
  have hAm0 : Am 0=1:=hPm_orth 0
  have hA_glue : ∀ θ : ℝ,Ap (Complex.exp ((θ : ℂ) * Complex.I)) =
      Am (Complex.exp ((-(θ : ℂ)) * Complex.I)) * Q_loop θ:=fun θ=>by
    simp only [Ap,Am,hP_glue θ,Matrix.mul_assoc]
  obtain ⟨Lm,hLm_cont,hLm_spec⟩:=lift_disk hAm_cont hAm_orth
    (Metric.mem_closedBall_self zero_le_one) isSpin6_one (by rw [piMat_one,hAm0])
  have h1D : (1 : ℂ)∈Metric.closedBall (0 : ℂ) 1:=by simp
  obtain ⟨hLm1_spin,hLm1_pi⟩:=hLm_spec 1 h1D
  have hU0_spin : IsSpin6 (Lm 1 * U_loop 0):=isSpin6_mul hLm1_spin (isSpin6_U_loop 0)
  have hU0_pi : piMat (Lm 1 * U_loop 0)=Ap 1:=by
    rw [piMat_mul (isSpin6_U_loop 0),hLm1_pi,piMat_U_loop 0]
    have hg0:=hA_glue 0
    simpa using hg0.symm
  obtain ⟨Lp,hLp_cont,hLp_spec⟩:=lift_disk hAp_cont hAp_orth h1D hU0_spin hU0_pi
  let ε : ℝ → Matrix (Fin 4) (Fin 4) ℂ:=fun θ =>
    (Lp (Complex.exp ((θ : ℂ) * Complex.I)))ᴴ * Lm (Complex.exp ((-(θ : ℂ)) * Complex.I)) * U_loop θ
  have hexp_mem : ∀ θ : ℝ,Complex.exp ((θ : ℂ) * Complex.I)∈Metric.closedBall (0 : ℂ) 1:=fun θ=>by
    rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_exp_ofReal_mul_I]
  have hexp_neg_mem : ∀ θ : ℝ,Complex.exp ((-(θ : ℂ)) * Complex.I)∈Metric.closedBall (0 : ℂ) 1:=fun θ=>by
    rw [show (-(θ : ℂ)) * Complex.I=(((-θ : ℝ) : ℂ) * Complex.I) by push_cast;ring]
    exact hexp_mem (-θ)
  have hε_cont : Continuous ε:=by
    have h1 : Continuous (fun θ : ℝ=>Complex.exp ((θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have h2 : Continuous (fun θ : ℝ=>Complex.exp ((-(θ : ℂ)) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)
    have hLp_c:=(hLp_cont.comp_continuous h1 hexp_mem).matrix_conjTranspose
    have hLm_c:=hLm_cont.comp_continuous h2 hexp_neg_mem
    exact (hLp_c.mul hLm_c).mul continuous_U_loop
  have hε_pm : ∀ θ : ℝ,ε θ=1∨ε θ=-1:=by
    intro θ
    obtain ⟨hLp_s,hLp_p⟩:=hLp_spec _ (hexp_mem θ)
    obtain ⟨hLm_s,hLm_p⟩:=hLm_spec _ (hexp_neg_mem θ)
    have hε_spin : IsSpin6 (ε θ) :=
      isSpin6_mul (isSpin6_mul (isSpin6_conjTranspose hLp_s) hLm_s) (isSpin6_U_loop θ)
    have hLpH_pi : piMat (Lp (Complex.exp ((θ : ℂ) * Complex.I)))ᴴ =
        (Ap (Complex.exp ((θ : ℂ) * Complex.I)))ᵀ:=by
      have hmul:=piMat_conjTranspose hLp_s
      rw [hLp_p] at hmul
      calc piMat (Lp (Complex.exp ((θ : ℂ) * Complex.I)))ᴴ
          = piMat (Lp (Complex.exp ((θ : ℂ) * Complex.I)))ᴴ *
              (Ap (Complex.exp ((θ : ℂ) * Complex.I)) * (Ap (Complex.exp ((θ : ℂ) * Complex.I)))ᵀ):=by
                rw [mul_eq_one_comm.mp (hAp_orth _),Matrix.mul_one]
        _=(piMat (Lp (Complex.exp ((θ : ℂ) * Complex.I)))ᴴ * Ap (Complex.exp ((θ : ℂ) * Complex.I))) *
              (Ap (Complex.exp ((θ : ℂ) * Complex.I)))ᵀ:=(Matrix.mul_assoc _ _ _).symm
        _=(Ap (Complex.exp ((θ : ℂ) * Complex.I)))ᵀ:=by rw [hmul,Matrix.one_mul]
    have hε_pi : piMat (ε θ)=1:=by
      rw [piMat_mul (isSpin6_U_loop θ),piMat_mul hLm_s,hLpH_pi,hLm_p,piMat_U_loop θ,
        Matrix.mul_assoc,← hA_glue θ,hAp_orth]
    exact piMat_ker hε_spin hε_pi
  let f : ℝ → ℝ:=fun θ=>(ε θ 0 0).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp hε_cont))
  have hf_pm : ∀ θ : ℝ,f θ=1∨f θ=-1:=fun θ=>by
    rcases hε_pm θ with h | h
    · left;simp [f,h]
    · right;simp [f,h]
  have hf_eq : f (2 * Real.pi)=f 0:=by
    by_contra hne
    have hconn : IsConnected (f '' Icc (0 : ℝ) (2 * Real.pi)) :=
      (isConnected_Icc (by positivity)).image f hf_cont.continuousOn
    have h0_mem : f 0∈f '' Icc (0 : ℝ) (2 * Real.pi):=⟨0,⟨le_rfl,by positivity⟩,rfl⟩
    have h2_mem : f (2 * Real.pi)∈f '' Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨2 * Real.pi,⟨by positivity,le_rfl⟩,rfl⟩
    have hsub : f '' Icc (0 : ℝ) (2 * Real.pi)⊆Iio (0 : ℝ) ∪ Ioi (0 : ℝ):=by
      rintro y ⟨θ,_,rfl⟩
      rcases hf_pm θ with h | h
      · right;rw [h];norm_num
      · left;rw [h];norm_num
    have hlt_or_gt : (f 0 < 0∧0 < f (2 * Real.pi))∨(f (2 * Real.pi) < 0∧0 < f 0):=by
      rcases hf_pm 0 with h0 | h0<;>rcases hf_pm (2 * Real.pi) with h2 | h2
      · exact absurd (by rw [h2,h0]) hne
      · right;rw [h0,h2];norm_num
      · left;rw [h0,h2];norm_num
      · exact absurd (by rw [h2,h0]) hne
    have hne1 : ((f '' Icc (0 : ℝ) (2 * Real.pi)) ∩ Iio (0 : ℝ)).Nonempty:=by
      rcases hlt_or_gt with ⟨h1,_⟩ | ⟨h1,_⟩
      · exact ⟨f 0,h0_mem,h1⟩
      · exact ⟨f (2 * Real.pi),h2_mem,h1⟩
    have hne2 : ((f '' Icc (0 : ℝ) (2 * Real.pi)) ∩ Ioi (0 : ℝ)).Nonempty:=by
      rcases hlt_or_gt with ⟨_,h2⟩ | ⟨_,h2⟩
      · exact ⟨f (2 * Real.pi),h2_mem,h2⟩
      · exact ⟨f 0,h0_mem,h2⟩
    obtain ⟨y,_,hy1,hy2⟩:=hconn.isPreconnected (Iio 0) (Ioi 0) isOpen_Iio isOpen_Ioi
      hsub hne1 hne2
    linarith [show y < 0 from hy1,show 0 < y from hy2]
  have hε_eq : ε (2 * Real.pi)=ε 0:=by
    rcases hε_pm (2 * Real.pi) with h2 | h2<;>rcases hε_pm 0 with h0 | h0
    · rw [h2,h0]
    · simp only [f,h2,h0,Matrix.one_apply_eq,Matrix.neg_apply,Complex.one_re,
        Complex.neg_re] at hf_eq;norm_num at hf_eq
    · simp only [f,h2,h0,Matrix.one_apply_eq,Matrix.neg_apply,Complex.one_re,
        Complex.neg_re] at hf_eq;norm_num at hf_eq
    · rw [h2,h0]
  have hexp2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I)=1:=by
    push_cast;exact Complex.exp_two_pi_mul_I
  have hexp_neg2pi : Complex.exp ((-((2 * Real.pi : ℝ) : ℂ)) * Complex.I)=1:=by
    rw [neg_mul,Complex.exp_neg,hexp2pi,inv_one]
  have hU_eq : U_loop (2 * Real.pi)=U_loop 0:=by
    have hε2 : ε (2 * Real.pi)=(Lp 1)ᴴ * Lm 1 * U_loop (2 * Real.pi):=by
      dsimp only [ε];rw [hexp2pi,hexp_neg2pi]
    have hε0 : ε 0=(Lp 1)ᴴ * Lm 1 * U_loop 0:=by
      simp [ε]
    have h1 : (Lp 1)ᴴ * Lm 1 * U_loop (2 * Real.pi)=(Lp 1)ᴴ * Lm 1 * U_loop 0:=by
      rw [← hε2,← hε0,hε_eq]
    have hLp1_unit : Lp 1 * (Lp 1)ᴴ=1:=mul_eq_one_comm.mp (hLp_spec 1 h1D).1.1
    have hLm1_unit : (Lm 1)ᴴ * Lm 1=1:=hLm1_spin.1
    calc U_loop (2 * Real.pi)
        = (Lm 1)ᴴ * (Lp 1 * ((Lp 1)ᴴ * Lm 1 * U_loop (2 * Real.pi))):=by
            simp only [← Matrix.mul_assoc,hLp1_unit,Matrix.one_mul,hLm1_unit]
      _=(Lm 1)ᴴ * (Lp 1 * ((Lp 1)ᴴ * Lm 1 * U_loop 0)):=by rw [h1]
      _=U_loop 0:=by
            simp only [← Matrix.mul_assoc,hLp1_unit,Matrix.one_mul,hLm1_unit]
  exact U_loop_two_pi_ne (congrFun (congrFun hU_eq 0) 0)
end MO20971.SpinCover
end
section
namespace MO20971.SpinObstr
open scoped Manifold ContDiff Matrix ComplexConjugate Topology
open Set OMA.S_mo_20971 MO20971.Hopf MO20971.Hirzebruch MO20971.SpinCover
def cProdToR4 : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (cToR2.prodCongr cToR2).trans r2ProdToR4
@[simp] lemma cProdToR4_apply_0 (z ζ : ℂ) : (cProdToR4 (z,ζ)) 0=z.re:=rfl
@[simp] lemma cProdToR4_apply_1 (z ζ : ℂ) : (cProdToR4 (z,ζ)) 1=z.im:=rfl
@[simp] lemma cProdToR4_apply_2 (z ζ : ℂ) : (cProdToR4 (z,ζ)) 2=ζ.re:=rfl
@[simp] lemma cProdToR4_apply_3 (z ζ : ℂ) : (cProdToR4 (z,ζ)) 3=ζ.im:=rfl
def r3ProdToR6 :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  { toFun:=fun p=>WithLp.toLp 2 ![p.1 0,p.1 1,p.1 2,p.2 0,p.2 1,p.2 2]
    invFun:=fun v=>(WithLp.toLp 2 ![v 0,v 1,v 2],WithLp.toLp 2 ![v 3,v 4,v 5])
    left_inv:=fun p=>by refine Prod.ext ?_ ?_<;>(ext i;fin_cases i<;>rfl)
    right_inv:=fun v=>by ext i;fin_cases i<;>rfl
    map_add':=fun p q=>by ext i;fin_cases i<;>simp
    map_smul':=fun r p=>by ext i;fin_cases i<;>simp
    continuous_toFun:=by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 6=>ℝ)).comp ?_
      rw [continuous_pi_iff]
      intro i;fin_cases i
      · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
      · exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst
      · exact (PiLp.continuous_apply 2 _ 2).comp continuous_fst
      · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
      · exact (PiLp.continuous_apply 2 _ 1).comp continuous_snd
      · exact (PiLp.continuous_apply 2 _ 2).comp continuous_snd
    continuous_invFun:=by
      refine Continuous.prodMk ?_ ?_
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp ?_
        rw [continuous_pi_iff]
        intro i;fin_cases i
        · exact PiLp.continuous_apply 2 _ 0
        · exact PiLp.continuous_apply 2 _ 1
        · exact PiLp.continuous_apply 2 _ 2
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp ?_
        rw [continuous_pi_iff]
        intro i;fin_cases i
        · exact PiLp.continuous_apply 2 _ 3
        · exact PiLp.continuous_apply 2 _ 4
        · exact PiLp.continuous_apply 2 _ 5 }
def embS2Prod (pq : S2Type × S2Type) : EuclideanSpace ℝ (Fin 6) :=
  r3ProdToR6 (pq.1.val,pq.2.val)
lemma contMDiff_embS2Prod :
    ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ,EuclideanSpace ℝ (Fin 6)) ∞ embS2Prod:=by
  have h1 : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun pq : S2Type × S2Type=>pq.1.val) :=
    (contMDiff_coe_sphere (E:=EuclideanSpace ℝ (Fin 3)) (n:=2)).comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun pq : S2Type × S2Type=>pq.2.val) :=
    (contMDiff_coe_sphere (E:=EuclideanSpace ℝ (Fin 3)) (n:=2)).comp contMDiff_snd
  have hr : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)))
      𝓘(ℝ,EuclideanSpace ℝ (Fin 6)) ∞ r3ProdToR6 :=
    MO20971.Ehresmann.contDiff_to_contMDiff_of_refl
      (MO20971.Ehresmann.extChartAt_prod_refl (extChartAt_model_space_eq_id ℝ) (extChartAt_model_space_eq_id ℝ))
      (extChartAt_model_space_eq_id ℝ) r3ProdToR6.contDiff
  exact hr.comp (h1.prodMk h2)
def projS2 (v : EuclideanSpace ℝ (Fin 3)) : S2Type :=
  if h : v=0 then stPlusInvC 0
  else ⟨(‖v‖)⁻¹•v,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
lemma projS2_coe {v : EuclideanSpace ℝ (Fin 3)} (hv : v≠0) :
    (projS2 v : EuclideanSpace ℝ (Fin 3))=(‖v‖)⁻¹•v:=by
  simp [projS2,hv]
lemma projS2_sphere (p : S2Type) : projS2 p.val=p:=by
  have hnorm : ‖p.val‖=1:=by simp
  have hne : p.val≠0:=by intro h0;rw [h0,norm_zero] at hnorm;norm_num at hnorm
  apply Subtype.ext
  rw [projS2_coe hne,hnorm,inv_one,one_smul]
lemma contMDiffOn_projS2 :
    ContMDiffOn 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (𝓡 2) ∞ projS2 { v | v≠0 }:=by
  have hopen : IsOpen ({ v : EuclideanSpace ℝ (Fin 3) | v≠0 }):=isOpen_ne
  refine contMDiffOn_codRestrict_sphere (E:=EuclideanSpace ℝ (Fin 3)) (n:=2) hopen
    (f:=fun v : EuclideanSpace ℝ (Fin 3)=>(‖v‖)⁻¹•v) ?_ (fun v hv=>projS2_coe hv)
  rw [contMDiffOn_iff_contDiffOn]
  intro v hv
  have hsq_cd : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3)=>w 0 ^ 2+w 1 ^ 2+w 2 ^ 2):=by
    let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ:=PiLp.proj 2 (fun _=>ℝ) 0
    let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ:=PiLp.proj 2 (fun _=>ℝ) 1
    let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ:=PiLp.proj 2 (fun _=>ℝ) 2
    exact ((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).add (p2.contDiff.pow 2)
  have hnorm_eq : (fun w : EuclideanSpace ℝ (Fin 3)=>‖w‖) =
      fun w=>Real.sqrt (w 0 ^ 2+w 1 ^ 2+w 2 ^ 2):=by
    funext w
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
    simp [Real.norm_eq_abs,sq_abs,add_assoc]
  have hsum_ne : v 0 ^ 2+v 1 ^ 2+v 2 ^ 2≠0:=by
    have hpos : 0 < ‖v‖:=norm_pos_iff.mpr hv
    have hsq : 0 < ‖v‖ ^ 2:=sq_pos_of_pos hpos
    rw [congrFun hnorm_eq v,Real.sq_sqrt (by positivity)] at hsq
    exact hsq.ne'
  have hnorm_at : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3)=>‖w‖) v:=by
    rw [hnorm_eq];exact hsq_cd.contDiffAt.sqrt hsum_ne
  have hinv_at : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3)=>(‖w‖)⁻¹) v :=
    (contDiffAt_inv ℝ (norm_ne_zero_iff.mpr hv)).comp v hnorm_at
  exact (hinv_at.smul contDiffAt_id).contDiffWithinAt
def projS2Prod (y : EuclideanSpace ℝ (Fin 6)) : S2Type × S2Type :=
  (projS2 (r3ProdToR6.symm y).1,projS2 (r3ProdToR6.symm y).2)
lemma projS2Prod_embS2Prod (pq : S2Type × S2Type) : projS2Prod (embS2Prod pq)=pq:=by
  simp only [projS2Prod,embS2Prod,r3ProdToR6.symm_apply_apply,projS2_sphere,Prod.mk.eta]
lemma contMDiffAt_projS2Prod (pq : S2Type × S2Type) :
    ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin 6)) ((𝓡 2).prod (𝓡 2)) ∞
      projS2Prod (embS2Prod pq):=by
  have hne1 : pq.1.val≠0:=by
    intro h0;have h1 : ‖pq.1.val‖=1:=by simp
    rw [h0,norm_zero] at h1;norm_num at h1
  have hne2 : pq.2.val≠0:=by
    intro h0;have h1 : ‖pq.2.val‖=1:=by simp
    rw [h0,norm_zero] at h1;norm_num at h1
  let L1 : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ _ _).comp r3ProdToR6.symm.toContinuousLinearMap
  let L2 : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.snd ℝ _ _).comp r3ProdToR6.symm.toContinuousLinearMap
  have hL1 : L1 (embS2Prod pq)=pq.1.val:=by simp [L1,embS2Prod]
  have hL2 : L2 (embS2Prod pq)=pq.2.val:=by simp [L2,embS2Prod]
  have hp1 : ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin 6)) (𝓡 2) ∞ (fun y=>projS2 (L1 y)) (embS2Prod pq) :=
    (contMDiffOn_projS2.contMDiffAt (isOpen_ne.mem_nhds (by rwa [hL1]))).comp (embS2Prod pq)
      L1.contDiff.contMDiff.contMDiffAt
  have hp2 : ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin 6)) (𝓡 2) ∞ (fun y=>projS2 (L2 y)) (embS2Prod pq) :=
    (contMDiffOn_projS2.contMDiffAt (isOpen_ne.mem_nhds (by rwa [hL2]))).comp (embS2Prod pq)
      L2.contDiff.contMDiff.contMDiffAt
  exact hp1.prodMk hp2
def transC (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1⁻¹,(star p.1 / (‖p.1‖ : ℂ)) * p.2)
lemma hopfCocycle_stPlusInvC {z : ℂ} (hz : z≠0) :
    hopfCocycle (stPlusInvC z)=unitComplex z:=by
  have hd : 0 < 1+Complex.normSq z:=by linarith [Complex.normSq_nonneg z]
  have hpos : 0 < 2 / (1+Complex.normSq z):=by positivity
  simp only [hopfCocycle,stPlusInvC,s2W_mkS2]
  have heq : (2 : ℂ) * z / ((1+Complex.normSq z : ℝ) : ℂ) =
      (((2 / (1+Complex.normSq z) : ℝ) : ℂ)) * z:=by
    rw [Complex.ofReal_div,Complex.ofReal_ofNat];ring
  rw [heq,unitComplex_mul (Complex.ofReal_ne_zero.mpr hpos.ne') hz,
    unitComplex_ofReal_pos hpos,one_mul]
lemma xChart_trans_eq_transC {z ζ : ℂ} (hz : z≠0) :
    xChart 1 false true ((xChart 1 true true).symm (cProdToR4 (z,ζ))) =
      cProdToR4 (transC (z,ζ)):=by
  have h1 : stPlusInvC z∈s2Open true:=stPlusInvC_mem_UPlus z
  have h2 : stPlusInvC z∈s2Open false:=by
    show (1 - Complex.normSq z) / (1+Complex.normSq z) < 1
    have hd : 0 < 1+Complex.normSq z:=by linarith [Complex.normSq_nonneg z]
    have hzpos : 0 < Complex.normSq z:=Complex.normSq_pos.mpr hz
    rw [div_lt_iff₀ hd];linarith
  have hsymm : (xChart 1 true true).symm (cProdToR4 (z,ζ)) =
      xTrivInv 1 true (stPlusInvC z,stPlusInvC ζ):=by
    change xTrivInv 1 true ((chartPlus).symm (cToR2 z),(chartPlus).symm (cToR2 ζ))=_
    simp [chartPlus]
  have htr : xTrivTo 1 false ((xChart 1 true true).symm (cProdToR4 (z,ζ))) =
      (stPlusInvC z,rotS2 ((unitComplex z)⁻¹) (stPlusInvC ζ)):=by
    rw [hsymm,xTrivTo_xTrivInv_trans 1 true false (stPlusInvC ζ) h1 h2]
    simp only [cocycleBool,hopfCocycle_stPlusInvC hz,zpow_one]
  change r2ProdToR4
    (chartMinus (xTrivTo 1 false ((xChart 1 true true).symm (cProdToR4 (z,ζ)))).1,
     chartPlus (xTrivTo 1 false ((xChart 1 true true).symm (cProdToR4 (z,ζ)))).2)=_
  rw [htr]
  simp only [chartMinus,chartPlus,OpenPartialHomeomorph.coe_mk,
    stMinusC_stPlusInvC hz,stPlusC_rotS2,stPlusC_stPlusInvC]
  have hcoe : (((unitComplex z)⁻¹ : Circle) : ℂ)=star z / (‖z‖ : ℂ):=by
    rw [Circle.coe_inv_eq_conj,unitComplex_coe hz,map_div₀,Complex.conj_ofReal,Complex.star_def]
  rw [hcoe]
  rfl
lemma hasFDerivAt_transC (θ : ℝ) :
    HasFDerivAt transC
      (ContinuousLinearMap.prod
        ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I))).comp
          (ContinuousLinearMap.fst ℝ ℂ ℂ))
        ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))).comp
          (ContinuousLinearMap.snd ℝ ℂ ℂ)))
      (Complex.exp ((θ : ℂ) * Complex.I),0):=by
  let z₀ : ℂ:=Complex.exp ((θ : ℂ) * Complex.I)
  have hz₀ : z₀≠0:=Complex.exp_ne_zero _
  have hfst : HasFDerivAt (fun p : ℂ × ℂ=>p.1⁻¹)
      ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I))).comp
        (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z₀,0):=by
    have hinvC : HasDerivAt (fun z : ℂ=>z⁻¹) (-(z₀ ^ 2)⁻¹) z₀:=hasDerivAt_inv hz₀
    have hcoef : -(z₀ ^ 2)⁻¹=Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I):=by
      have h1 : z₀ ^ 2=Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I):=by
        rw [sq,← Complex.exp_add];push_cast;ring_nf
      rw [h1,← Complex.exp_neg]
      calc -Complex.exp (-(((2 * θ : ℝ) : ℂ) * Complex.I))
          = Complex.exp (Real.pi * Complex.I) * Complex.exp (-(((2 * θ : ℝ) : ℂ) * Complex.I)):=by
              rw [Complex.exp_pi_mul_I,neg_one_mul]
        _=Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I):=by
              rw [← Complex.exp_add];push_cast;ring_nf
    rw [hcoef] at hinvC
    have hinvR : HasFDerivAt (fun z : ℂ=>z⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I))) z₀:=by
      have h1:=hinvC.hasFDerivAt.restrictScalars ℝ
      have heq : (ContinuousLinearMap.toSpanSingleton ℂ
            (Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I))).restrictScalars ℝ =
          ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I)):=by
        ext w
        simp [mul_comm]
      rwa [heq] at h1
    exact hinvR.comp (z₀,0) (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
  have hsnd : HasFDerivAt (fun p : ℂ × ℂ=>(star p.1 / (‖p.1‖ : ℂ)) * p.2)
      ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))).comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z₀,0):=by
    let α : ℂ × ℂ → ℂ:=fun p=>star p.1 / (‖p.1‖ : ℂ)
    have hα_diff : DifferentiableAt ℝ α (z₀,0):=by
      have hnorm_at : ContDiffAt ℝ ∞ (fun z : ℂ=>(‖z‖ : ℂ)) z₀ :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp z₀
          (contDiffOn_complex_norm.contDiffAt (isOpen_ne.mem_nhds hz₀))
      have hinv_at : ContDiffAt ℝ ∞ (fun z : ℂ=>((‖z‖ : ℂ))⁻¹) z₀ :=
        (contDiffAt_inv ℝ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₀))).comp z₀ hnorm_at
      have hstar_at : ContDiffAt ℝ ∞ (fun z : ℂ=>star z) z₀ :=
        Complex.conjCLE.contDiff.contDiffAt
      have h1 : ContDiffAt ℝ ∞ (fun z : ℂ=>star z / (‖z‖ : ℂ)) z₀:=by
        have heq : (fun z : ℂ=>star z / (‖z‖ : ℂ))=fun z=>star z * ((‖z‖ : ℂ))⁻¹ :=
          funext fun _=>div_eq_mul_inv _ _
        rw [heq];exact hstar_at.mul hinv_at
      exact (h1.differentiableAt (by simp)).comp (z₀,0) (ContinuousLinearMap.fst ℝ ℂ ℂ).differentiableAt
    have hmul:=hα_diff.hasFDerivAt.mul (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
    have hα0 : α (z₀,0)=Complex.exp (((-θ : ℝ) : ℂ) * Complex.I):=by
      simp only [α,z₀,Complex.norm_exp_ofReal_mul_I,Complex.ofReal_one,div_one,
        Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
        Complex.ofReal_neg]
      congr 1;ring
    have hlin : α (z₀,0)•ContinuousLinearMap.snd ℝ ℂ ℂ +
        (ContinuousLinearMap.snd ℝ ℂ ℂ) (z₀,0)•fderiv ℝ α (z₀,0) =
        (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))).comp
          (ContinuousLinearMap.snd ℝ ℂ ℂ):=by
      ext p<;>simp [hα0]
    rw [hlin] at hmul
    exact hmul
  exact hfst.prodMk hsnd
theorem hirzebruch_one_not_diffeo_prod :
    ¬ Nonempty (Diffeomorph (𝓡 4) ((𝓡 2).prod (𝓡 2)) (XSpace 1) (S2Type × S2Type) ∞):=by
  rintro ⟨Φ⟩
  have hchart_symm_sm : ∀ b : Bool,ContMDiff (𝓡 4) (𝓡 4) ∞ (xChart 1 b true).symm:=fun b=>by
    rw [← contMDiffOn_univ]
    have hmem : xChart 1 b true∈IsManifold.maximalAtlas (𝓡 4) ∞ (XSpace 1) :=
      IsManifold.subset_maximalAtlas (Set.mem_range_self (b,true))
    exact contMDiffOn_symm_of_mem_maximalAtlas hmem
  let F : Bool → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 6) :=
    fun b v=>embS2Prod (Φ ((xChart 1 b true).symm v))
  have hF_cd : ∀ b : Bool,ContDiff ℝ ∞ (F b):=fun b=>by
    have hmd : ContMDiff (𝓡 4) 𝓘(ℝ,EuclideanSpace ℝ (Fin 6)) ∞ (F b) :=
      contMDiff_embS2Prod.comp (Φ.contMDiff.comp (hchart_symm_sm b))
    exact contMDiff_iff_contDiff.mp hmd
  have hF_diff : ∀ b v,DifferentiableAt ℝ (F b) v:=fun b v =>
    (hF_cd b).differentiable (by simp) v
  let pt : ℂ → EuclideanSpace ℝ (Fin 4):=fun z=>cProdToR4 (z,0)
  have hpt_cont : Continuous pt :=
    cProdToR4.continuous.comp (continuous_id.prodMk continuous_const)
  let M : Bool → ℂ → Matrix (Fin 6) (Fin 6) ℝ:=fun b z =>
    fun i j =>
      match j with
      | 0=>(fderiv ℝ (F b) (pt z) (EuclideanSpace.single 0 1)) i
      | 1=>(fderiv ℝ (F b) (pt z) (EuclideanSpace.single 1 1)) i
      | 2=>(fderiv ℝ (F b) (pt z) (EuclideanSpace.single 2 1)) i
      | 3=>(fderiv ℝ (F b) (pt z) (EuclideanSpace.single 3 1)) i
      | 4=>if i.1 < 3 then (F b (pt z)) i else 0
      | 5=>if 3 ≤ i.1 then (F b (pt z)) i else 0
  have hM_cont : ∀ b : Bool,Continuous (M b):=fun b=>by
    have hfd_cont : Continuous (fun z : ℂ=>fderiv ℝ (F b) (pt z)) :=
      ((hF_cd b).continuous_fderiv (by simp)).comp hpt_cont
    have hF_cont : Continuous (fun z : ℂ=>F b (pt z)):=(hF_cd b).continuous.comp hpt_cont
    refine continuous_pi fun i=>continuous_pi fun j=>?_
    fin_cases j<;>dsimp only [M]
    · exact (PiLp.continuous_apply 2 _ i).comp ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single 0 1)).continuous.comp hfd_cont)
    · exact (PiLp.continuous_apply 2 _ i).comp ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single 1 1)).continuous.comp hfd_cont)
    · exact (PiLp.continuous_apply 2 _ i).comp ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single 2 1)).continuous.comp hfd_cont)
    · exact (PiLp.continuous_apply 2 _ i).comp ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single 3 1)).continuous.comp hfd_cont)
    · split_ifs
      · exact (PiLp.continuous_apply 2 _ i).comp hF_cont
      · exact continuous_const
    · split_ifs
      · exact (PiLp.continuous_apply 2 _ i).comp hF_cont
      · exact continuous_const
  have hF_inj : ∀ b v,Function.Injective (fderiv ℝ (F b) v):=by
    intro b v
    let H : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 4) :=
      fun y=>xChart 1 b true (Φ.symm (projS2Prod y))
    have hH_left : ∀ x : EuclideanSpace ℝ (Fin 4),H (F b x)=x:=fun x=>by
      simp only [H,F,projS2Prod_embS2Prod,Φ.symm_apply_apply]
      exact (xChart 1 b true).right_inv (Set.mem_univ x)
    have hH_diff : DifferentiableAt ℝ H (F b v):=by
      have hsrc : (xChart 1 b true).symm v∈(xChart 1 b true).source :=
        (xChart 1 b true).map_target (Set.mem_univ v)
      have hch_mem : xChart 1 b true∈IsManifold.maximalAtlas (𝓡 4) ∞ (XSpace 1) :=
        IsManifold.subset_maximalAtlas (Set.mem_range_self (b,true))
      have hch_at : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (xChart 1 b true) ((xChart 1 b true).symm v) :=
        (contMDiffOn_of_mem_maximalAtlas hch_mem).contMDiffAt ((xChart 1 b true).open_source.mem_nhds hsrc)
      have hΦsymm_at : ContMDiffAt ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ.symm (Φ ((xChart 1 b true).symm v)) :=
        Φ.symm.contMDiff.contMDiffAt
      have hproj_at : ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin 6)) ((𝓡 2).prod (𝓡 2)) ∞
          projS2Prod (F b v) :=
        contMDiffAt_projS2Prod (Φ ((xChart 1 b true).symm v))
      have hcomp1 : ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin 6)) (𝓡 4) ∞
          (fun y=>Φ.symm (projS2Prod y)) (F b v):=by
        rw [show Φ ((xChart 1 b true).symm v)=projS2Prod (F b v) from (projS2Prod_embS2Prod _).symm] at hΦsymm_at
        exact hΦsymm_at.comp (F b v) hproj_at
      have hH_md : ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin 6)) (𝓡 4) ∞ H (F b v):=by
        rw [show (xChart 1 b true).symm v=Φ.symm (projS2Prod (F b v)) by
          rw [show projS2Prod (F b v)=Φ ((xChart 1 b true).symm v) from projS2Prod_embS2Prod _,
            Φ.symm_apply_apply]] at hch_at
        exact hch_at.comp (F b v) hcomp1
      exact (contMDiffAt_iff_contDiffAt.mp hH_md).differentiableAt (by simp)
    have hcomp_fd : (fderiv ℝ H (F b v)).comp (fderiv ℝ (F b) v) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)):=by
      have h1 : HasFDerivAt (H∘F b) ((fderiv ℝ H (F b v)).comp (fderiv ℝ (F b) v)) v :=
        hH_diff.hasFDerivAt.comp v (hF_diff b v).hasFDerivAt
      have h2 : H∘F b=id:=funext hH_left
      rw [h2] at h1
      exact h1.unique (hasFDerivAt_id v)
    intro w₁ w₂ heq
    have h1:=congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)=>L w₁) hcomp_fd
    have h2:=congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)=>L w₂) hcomp_fd
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1,← h2,heq]
  have hF_orth1 : ∀ b v (w : EuclideanSpace ℝ (Fin 4)),
      F b v 0 * (fderiv ℝ (F b) v w) 0+F b v 1 * (fderiv ℝ (F b) v w) 1 +
        F b v 2 * (fderiv ℝ (F b) v w) 2=0:=by
    intro b v w
    let p : Fin 6 → EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ:=fun i=>PiLp.proj 2 (fun _=>ℝ) i
    let g : EuclideanSpace ℝ (Fin 4) → ℝ:=fun x=>(p 0 (F b x)) ^ 2+(p 1 (F b x)) ^ 2+(p 2 (F b x)) ^ 2
    have hg_const : g=fun _=>1:=by
      funext x
      have hnorm : ‖(Φ ((xChart 1 b true).symm x)).1.val‖ ^ 2=1:=by simp
      rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _),
        Fin.sum_univ_three] at hnorm
      simpa [g,p,F,embS2Prod,r3ProdToR6,Real.norm_eq_abs,sq_abs,add_assoc] using hnorm
    have hcomp_d : ∀ i : Fin 6,HasFDerivAt (fun x=>p i (F b x)) ((p i).comp (fderiv ℝ (F b) v)) v :=
      fun i=>(p i).hasFDerivAt.comp v (hF_diff b v).hasFDerivAt
    have hsq_d : ∀ i : Fin 6,HasFDerivAt (fun x=>(p i (F b x)) ^ 2)
        ((2 * p i (F b v))•((p i).comp (fderiv ℝ (F b) v))) v:=fun i=>by
      have h:=(hcomp_d i).mul (hcomp_d i)
      have heqL : p i (F b v)•((p i).comp (fderiv ℝ (F b) v)) +
          p i (F b v)•((p i).comp (fderiv ℝ (F b) v)) =
          (2 * p i (F b v))•((p i).comp (fderiv ℝ (F b) v)):=by
        ext u;simp;ring
      have heq : (fun x=>(p i (F b x)) ^ 2)=fun x=>p i (F b x) * p i (F b x) :=
        funext fun _=>sq _
      rw [heq]
      rwa [heqL] at h
    have hg_d:=((hsq_d 0).add (hsq_d 1)).add (hsq_d 2)
    have hzero : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) v:=by
      rw [hg_const];exact hasFDerivAt_const 1 v
    have heq0:=congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ=>L w) (hg_d.unique hzero)
    simp [p] at heq0
    linarith
  have hF_orth2 : ∀ b v (w : EuclideanSpace ℝ (Fin 4)),
      F b v 3 * (fderiv ℝ (F b) v w) 3+F b v 4 * (fderiv ℝ (F b) v w) 4 +
        F b v 5 * (fderiv ℝ (F b) v w) 5=0:=by
    intro b v w
    let p : Fin 6 → EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ:=fun i=>PiLp.proj 2 (fun _=>ℝ) i
    let g : EuclideanSpace ℝ (Fin 4) → ℝ:=fun x=>(p 3 (F b x)) ^ 2+(p 4 (F b x)) ^ 2+(p 5 (F b x)) ^ 2
    have hg_const : g=fun _=>1:=by
      funext x
      have hnorm : ‖(Φ ((xChart 1 b true).symm x)).2.val‖ ^ 2=1:=by simp
      rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _),
        Fin.sum_univ_three] at hnorm
      simpa [g,p,F,embS2Prod,r3ProdToR6,Real.norm_eq_abs,sq_abs,add_assoc] using hnorm
    have hcomp_d : ∀ i : Fin 6,HasFDerivAt (fun x=>p i (F b x)) ((p i).comp (fderiv ℝ (F b) v)) v :=
      fun i=>(p i).hasFDerivAt.comp v (hF_diff b v).hasFDerivAt
    have hsq_d : ∀ i : Fin 6,HasFDerivAt (fun x=>(p i (F b x)) ^ 2)
        ((2 * p i (F b v))•((p i).comp (fderiv ℝ (F b) v))) v:=fun i=>by
      have h:=(hcomp_d i).mul (hcomp_d i)
      have heqL : p i (F b v)•((p i).comp (fderiv ℝ (F b) v)) +
          p i (F b v)•((p i).comp (fderiv ℝ (F b) v)) =
          (2 * p i (F b v))•((p i).comp (fderiv ℝ (F b) v)):=by
        ext u;simp;ring
      have heq : (fun x=>(p i (F b x)) ^ 2)=fun x=>p i (F b x) * p i (F b x) :=
        funext fun _=>sq _
      rw [heq]
      rwa [heqL] at h
    have hg_d:=((hsq_d 3).add (hsq_d 4)).add (hsq_d 5)
    have hzero : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) v:=by
      rw [hg_const];exact hasFDerivAt_const 1 v
    have heq0:=congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ=>L w) (hg_d.unique hzero)
    simp [p] at heq0
    linarith
  have hM_inv : ∀ b z,(M b z).det≠0:=by
    intro b z hdet
    obtain ⟨w,hne,hmul⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let v : EuclideanSpace ℝ (Fin 4):=WithLp.toLp 2 ![w 0,w 1,w 2,w 3]
    have hv_decomp : v=w 0•EuclideanSpace.single 0 1+w 1•EuclideanSpace.single 1 1 +
        w 2•EuclideanSpace.single 2 1+w 3•EuclideanSpace.single 3 1:=by
      ext i;fin_cases i<;>simp [v]
    have hfd_v : ∀ i : Fin 6,(fderiv ℝ (F b) (pt z) v) i =
        w 0 * (fderiv ℝ (F b) (pt z) (EuclideanSpace.single 0 1)) i +
        w 1 * (fderiv ℝ (F b) (pt z) (EuclideanSpace.single 1 1)) i +
        w 2 * (fderiv ℝ (F b) (pt z) (EuclideanSpace.single 2 1)) i +
        w 3 * (fderiv ℝ (F b) (pt z) (EuclideanSpace.single 3 1)) i:=fun i=>by
      rw [hv_decomp,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
      simp [PiLp.add_apply,PiLp.smul_apply]
    have hrow : ∀ i : Fin 6,(M b z).mulVec w i=0:=fun i=>congrFun hmul i
    have h0 : (fderiv ℝ (F b) (pt z) v) 0+F b (pt z) 0 * w 4=0:=by
      have hr:=hrow 0;rw [Matrix.mulVec,dotProduct,Fin.sum_univ_six] at hr
      have hfd:=hfd_v 0;simp [M] at hr;linarith
    have h1 : (fderiv ℝ (F b) (pt z) v) 1+F b (pt z) 1 * w 4=0:=by
      have hr:=hrow 1;rw [Matrix.mulVec,dotProduct,Fin.sum_univ_six] at hr
      have hfd:=hfd_v 1;simp [M] at hr;linarith
    have h2 : (fderiv ℝ (F b) (pt z) v) 2+F b (pt z) 2 * w 4=0:=by
      have hr:=hrow 2;rw [Matrix.mulVec,dotProduct,Fin.sum_univ_six] at hr
      have hfd:=hfd_v 2;simp [M] at hr;linarith
    have h3 : (fderiv ℝ (F b) (pt z) v) 3+F b (pt z) 3 * w 5=0:=by
      have hr:=hrow 3;rw [Matrix.mulVec,dotProduct,Fin.sum_univ_six] at hr
      have hfd:=hfd_v 3;simp [M] at hr;linarith
    have h4 : (fderiv ℝ (F b) (pt z) v) 4+F b (pt z) 4 * w 5=0:=by
      have hr:=hrow 4;rw [Matrix.mulVec,dotProduct,Fin.sum_univ_six] at hr
      have hfd:=hfd_v 4;simp [M] at hr;linarith
    have h5 : (fderiv ℝ (F b) (pt z) v) 5+F b (pt z) 5 * w 5=0:=by
      have hr:=hrow 5;rw [Matrix.mulVec,dotProduct,Fin.sum_univ_six] at hr
      have hfd:=hfd_v 5;simp [M] at hr;linarith
    have hn1 : F b (pt z) 0 ^ 2+F b (pt z) 1 ^ 2+F b (pt z) 2 ^ 2=1:=by
      have hn : ‖(Φ ((xChart 1 b true).symm (pt z))).1.val‖ ^ 2=1:=by simp
      rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _),
        Fin.sum_univ_three] at hn
      simpa [F,embS2Prod,r3ProdToR6,Real.norm_eq_abs,sq_abs,add_assoc] using hn
    have hn2 : F b (pt z) 3 ^ 2+F b (pt z) 4 ^ 2+F b (pt z) 5 ^ 2=1:=by
      have hn : ‖(Φ ((xChart 1 b true).symm (pt z))).2.val‖ ^ 2=1:=by simp
      rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _),
        Fin.sum_univ_three] at hn
      simpa [F,embS2Prod,r3ProdToR6,Real.norm_eq_abs,sq_abs,add_assoc] using hn
    have ho1:=hF_orth1 b (pt z) v
    have ho2:=hF_orth2 b (pt z) v
    have hw4 : w 4=0:=by
      linear_combination F b (pt z) 0 * h0+F b (pt z) 1 * h1+F b (pt z) 2 * h2 - ho1 - w 4 * hn1
    have hw5 : w 5=0:=by
      linear_combination F b (pt z) 3 * h3+F b (pt z) 4 * h4+F b (pt z) 5 * h5 - ho2 - w 5 * hn2
    rw [hw4,mul_zero,add_zero] at h0 h1 h2
    rw [hw5,mul_zero,add_zero] at h3 h4 h5
    have hfd_zero : fderiv ℝ (F b) (pt z) v=0:=by
      ext i;fin_cases i<;>simp only [PiLp.zero_apply]
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    have hv0 : v=0:=hF_inj b (pt z) (by rw [hfd_zero,map_zero])
    apply hne
    funext j;fin_cases j
    · exact congrArg (fun x : EuclideanSpace ℝ (Fin 4)=>x 0) hv0
    · exact congrArg (fun x : EuclideanSpace ℝ (Fin 4)=>x 1) hv0
    · exact congrArg (fun x : EuclideanSpace ℝ (Fin 4)=>x 2) hv0
    · exact congrArg (fun x : EuclideanSpace ℝ (Fin 4)=>x 3) hv0
    · exact hw4
    · exact hw5
  have hgluing : ∀ θ : ℝ,M true (Complex.exp ((θ : ℂ) * Complex.I)) =
      M false (Complex.exp ((-(θ : ℂ)) * Complex.I)) * Q_loop θ:=by
    intro θ
    let z₀ : ℂ:=Complex.exp ((θ : ℂ) * Complex.I)
    have hz₀ : z₀≠0:=Complex.exp_ne_zero _
    have hz₀_inv : z₀⁻¹=Complex.exp ((-(θ : ℂ)) * Complex.I):=by
      simp only [z₀,← Complex.exp_neg,neg_mul]
    have hpt_eq : xChart 1 false true ((xChart 1 true true).symm (pt z₀))=pt (z₀⁻¹):=by
      have h:=xChart_trans_eq_transC (z:=z₀) (ζ:=0) hz₀
      simpa [pt,transC] using h
    have hsymm_eq : (xChart 1 true true).symm (pt z₀)=(xChart 1 false true).symm (pt (z₀⁻¹)):=by
      have hsrc : (xChart 1 true true).symm (pt z₀)∈(xChart 1 false true).source:=by
        have h1 : stPlusInvC z₀∈s2Open true:=stPlusInvC_mem_UPlus z₀
        have h2 : stPlusInvC z₀∈s2Open false:=by
          show (1 - Complex.normSq z₀) / (1+Complex.normSq z₀) < 1
          have hd : 0 < 1+Complex.normSq z₀:=by linarith [Complex.normSq_nonneg z₀]
          have hzpos : 0 < Complex.normSq z₀:=Complex.normSq_pos.mpr hz₀
          rw [div_lt_iff₀ hd];linarith
        have hsymm : (xChart 1 true true).symm (pt z₀)=xTrivInv 1 true (stPlusInvC z₀,stPlusInvC 0):=by
          change xTrivInv 1 true ((chartPlus).symm (cToR2 z₀),(chartPlus).symm (cToR2 0))=_
          simp [chartPlus]
        rw [hsymm]
        have htr:=xTrivTo_xTrivInv_trans 1 true false (stPlusInvC 0) h1 h2
        refine ⟨?_,?_⟩
        · show projX 1 _∈s2Open false
          rw [← xTrivTo_fst 1 false,htr];exact h2
        · show xTrivTo 1 false _∈s2Open false ×ˢ s2Open true
          rw [htr]
          exact ⟨h2,(rotS2_mem_s2Open_iff true _ _).mpr (stPlusInvC_mem_UPlus 0)⟩
      rw [← hpt_eq,(xChart 1 false true).left_inv hsrc]
    have hF_eq : F true (pt z₀)=F false (pt (z₀⁻¹)):=by
      simp only [F,hsymm_eq]
    let T4 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
      fun v=>cProdToR4 (transC (cProdToR4.symm v))
    have hev : F true =ᶠ[nhds (pt z₀)] F false∘T4:=by
      have hopen : IsOpen { v : EuclideanSpace ℝ (Fin 4) | (cProdToR4.symm v).1≠0 } :=
        isOpen_ne.preimage (continuous_fst.comp cProdToR4.symm.continuous)
      filter_upwards [hopen.mem_nhds (by simpa [pt] using hz₀)] with v hv
      have hv_eq:=xChart_trans_eq_transC (z:=(cProdToR4.symm v).1) (ζ:=(cProdToR4.symm v).2) hv
      rw [Prod.mk.eta,cProdToR4.apply_symm_apply] at hv_eq
      have hsrc : (xChart 1 true true).symm v∈(xChart 1 false true).source:=by
        set z:=(cProdToR4.symm v).1
        set ζ:=(cProdToR4.symm v).2
        have hv' : v=cProdToR4 (z,ζ):=(cProdToR4.apply_symm_apply v).symm
        rw [hv']
        have h1 : stPlusInvC z∈s2Open true:=stPlusInvC_mem_UPlus z
        have h2 : stPlusInvC z∈s2Open false:=by
          show (1 - Complex.normSq z) / (1+Complex.normSq z) < 1
          have hd : 0 < 1+Complex.normSq z:=by linarith [Complex.normSq_nonneg z]
          have hzpos : 0 < Complex.normSq z:=Complex.normSq_pos.mpr hv
          rw [div_lt_iff₀ hd];linarith
        have hsymm : (xChart 1 true true).symm (cProdToR4 (z,ζ))=xTrivInv 1 true (stPlusInvC z,stPlusInvC ζ):=by
          change xTrivInv 1 true ((chartPlus).symm (cToR2 z),(chartPlus).symm (cToR2 ζ))=_
          simp [chartPlus]
        rw [hsymm]
        have htr:=xTrivTo_xTrivInv_trans 1 true false (stPlusInvC ζ) h1 h2
        refine ⟨?_,?_⟩
        · show projX 1 _∈s2Open false
          rw [← xTrivTo_fst 1 false,htr];exact h2
        · show xTrivTo 1 false _∈s2Open false ×ˢ s2Open true
          rw [htr]
          exact ⟨h2,(rotS2_mem_s2Open_iff true _ _).mpr (stPlusInvC_mem_UPlus ζ)⟩
      show embS2Prod (Φ ((xChart 1 true true).symm v)) =
        embS2Prod (Φ ((xChart 1 false true).symm (T4 v)))
      congr 2
      change (xChart 1 true true).symm v=(xChart 1 false true).symm (cProdToR4 (transC (cProdToR4.symm v)))
      rw [← hv_eq,(xChart 1 false true).left_inv hsrc]
    let LT : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (cProdToR4 : (ℂ × ℂ) →L[ℝ] _).comp
        ((ContinuousLinearMap.prod
          ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I))).comp
            (ContinuousLinearMap.fst ℝ ℂ ℂ))
          ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))).comp
            (ContinuousLinearMap.snd ℝ ℂ ℂ))).comp
          (cProdToR4.symm : _ →L[ℝ] (ℂ × ℂ)))
    have hT4_fd : HasFDerivAt T4 LT (pt z₀):=by
      have htr_at : HasFDerivAt transC
          (ContinuousLinearMap.prod
            ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I))).comp
              (ContinuousLinearMap.fst ℝ ℂ ℂ))
            ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))).comp
              (ContinuousLinearMap.snd ℝ ℂ ℂ)))
          (cProdToR4.symm (pt z₀)):=by
        rw [show cProdToR4.symm (pt z₀)=(z₀,0) from cProdToR4.symm_apply_apply _]
        exact hasFDerivAt_transC θ
      exact cProdToR4.hasFDerivAt.comp (pt z₀) (htr_at.comp (pt z₀) cProdToR4.symm.hasFDerivAt)
    have hT4_val : T4 (pt z₀)=pt (z₀⁻¹):=by simp [T4,pt,transC]
    have hchain : fderiv ℝ (F true) (pt z₀)=(fderiv ℝ (F false) (pt (z₀⁻¹))).comp LT:=by
      have h1 : HasFDerivAt (F false∘T4) ((fderiv ℝ (F false) (T4 (pt z₀))).comp LT) (pt z₀) :=
        (hF_diff false (T4 (pt z₀))).hasFDerivAt.comp (pt z₀) hT4_fd
      rw [hT4_val] at h1
      exact (h1.congr_of_eventuallyEq hev).fderiv
    have hexp01 : Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I) =
        Complex.mk (Real.cos (Real.pi - 2 * θ)) (Real.sin (Real.pi - 2 * θ)) :=
      Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
    have hexp02 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
        Complex.mk (Real.cos (-θ)) (Real.sin (-θ)) :=
      Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
    have hsym0 : cProdToR4.symm (EuclideanSpace.single 0 1)=(1,0):=by
      apply cProdToR4.injective;rw [cProdToR4.apply_symm_apply]
      ext i;fin_cases i<;>simp
    have hsym1 : cProdToR4.symm (EuclideanSpace.single 1 1)=(Complex.I,0):=by
      apply cProdToR4.injective;rw [cProdToR4.apply_symm_apply]
      ext i;fin_cases i<;>simp
    have hsym2 : cProdToR4.symm (EuclideanSpace.single 2 1)=(0,1):=by
      apply cProdToR4.injective;rw [cProdToR4.apply_symm_apply]
      ext i;fin_cases i<;>simp
    have hsym3 : cProdToR4.symm (EuclideanSpace.single 3 1)=(0,Complex.I):=by
      apply cProdToR4.injective;rw [cProdToR4.apply_symm_apply]
      ext i;fin_cases i<;>simp
    have hLT0 : LT (EuclideanSpace.single 0 1) =
        Real.cos (Real.pi - 2 * θ)•EuclideanSpace.single 0 1 +
        Real.sin (Real.pi - 2 * θ)•EuclideanSpace.single 1 1:=by
      have hval : LT (EuclideanSpace.single 0 1) =
          cProdToR4 (Complex.mk (Real.cos (Real.pi - 2 * θ)) (Real.sin (Real.pi - 2 * θ)),0):=by
        change cProdToR4 (Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I) * (cProdToR4.symm (EuclideanSpace.single 0 1)).1,
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (cProdToR4.symm (EuclideanSpace.single 0 1)).2)=_
        rw [hsym0,hexp01,mul_one,mul_zero]
      rw [hval];ext i;fin_cases i<;>simp
    have hLT1 : LT (EuclideanSpace.single 1 1) =
        (-Real.sin (Real.pi - 2 * θ))•EuclideanSpace.single 0 1 +
        Real.cos (Real.pi - 2 * θ)•EuclideanSpace.single 1 1:=by
      have hval : LT (EuclideanSpace.single 1 1) =
          cProdToR4 (Complex.mk (Real.cos (Real.pi - 2 * θ)) (Real.sin (Real.pi - 2 * θ)) * Complex.I,0):=by
        change cProdToR4 (Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I) * (cProdToR4.symm (EuclideanSpace.single 1 1)).1,
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (cProdToR4.symm (EuclideanSpace.single 1 1)).2)=_
        rw [hsym1,hexp01,mul_zero]
      rw [hval];ext i;fin_cases i<;>simp
    have hLT2 : LT (EuclideanSpace.single 2 1) =
        Real.cos (-θ)•EuclideanSpace.single 2 1 +
        Real.sin (-θ)•EuclideanSpace.single 3 1:=by
      have hval : LT (EuclideanSpace.single 2 1) =
          cProdToR4 (0,Complex.mk (Real.cos (-θ)) (Real.sin (-θ))):=by
        change cProdToR4 (Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I) * (cProdToR4.symm (EuclideanSpace.single 2 1)).1,
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (cProdToR4.symm (EuclideanSpace.single 2 1)).2)=_
        rw [hsym2,hexp02,mul_one,mul_zero]
      rw [hval];ext i;fin_cases i<;>simp
    have hLT3 : LT (EuclideanSpace.single 3 1) =
        (-Real.sin (-θ))•EuclideanSpace.single 2 1 +
        Real.cos (-θ)•EuclideanSpace.single 3 1:=by
      have hval : LT (EuclideanSpace.single 3 1) =
          cProdToR4 (0,Complex.mk (Real.cos (-θ)) (Real.sin (-θ)) * Complex.I):=by
        change cProdToR4 (Complex.exp (((Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I) * (cProdToR4.symm (EuclideanSpace.single 3 1)).1,
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (cProdToR4.symm (EuclideanSpace.single 3 1)).2)=_
        rw [hsym3,hexp02,mul_zero]
      rw [hval];ext i;fin_cases i<;>simp
    ext i j
    change M true z₀ i j=(M false (Complex.exp (-(θ : ℂ) * Complex.I)) * Q_loop θ) i j
    rw [Matrix.mul_apply,Fin.sum_univ_six,← hz₀_inv]
    fin_cases j
    · have h:=congrArg (fun v : EuclideanSpace ℝ (Fin 6)=>v i)
        (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 6) =>
          L (EuclideanSpace.single 0 1)) hchain)
      simp only [ContinuousLinearMap.comp_apply,hLT0,map_add,map_smul,
        PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at h
      change ((fderiv ℝ (F true) (pt z₀)) (EuclideanSpace.single 0 1)) i =
        ((fderiv ℝ (F false) (pt z₀⁻¹)) (EuclideanSpace.single 0 1)) i * Real.cos (Real.pi - 2 * θ) +
        ((fderiv ℝ (F false) (pt z₀⁻¹)) (EuclideanSpace.single 1 1)) i * Real.sin (Real.pi - 2 * θ) +
        M false z₀⁻¹ i 2 * 0+M false z₀⁻¹ i 3 * 0+M false z₀⁻¹ i 4 * 0+M false z₀⁻¹ i 5 * 0
      linarith
    · have h:=congrArg (fun v : EuclideanSpace ℝ (Fin 6)=>v i)
        (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 6) =>
          L (EuclideanSpace.single 1 1)) hchain)
      simp only [ContinuousLinearMap.comp_apply,hLT1,map_add,map_smul,
        PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at h
      change ((fderiv ℝ (F true) (pt z₀)) (EuclideanSpace.single 1 1)) i =
        ((fderiv ℝ (F false) (pt z₀⁻¹)) (EuclideanSpace.single 0 1)) i * (-Real.sin (Real.pi - 2 * θ)) +
        ((fderiv ℝ (F false) (pt z₀⁻¹)) (EuclideanSpace.single 1 1)) i * Real.cos (Real.pi - 2 * θ) +
        M false z₀⁻¹ i 2 * 0+M false z₀⁻¹ i 3 * 0+M false z₀⁻¹ i 4 * 0+M false z₀⁻¹ i 5 * 0
      linarith
    · have h:=congrArg (fun v : EuclideanSpace ℝ (Fin 6)=>v i)
        (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 6) =>
          L (EuclideanSpace.single 2 1)) hchain)
      simp only [ContinuousLinearMap.comp_apply,hLT2,map_add,map_smul,
        PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at h
      change ((fderiv ℝ (F true) (pt z₀)) (EuclideanSpace.single 2 1)) i =
        M false z₀⁻¹ i 0 * 0+M false z₀⁻¹ i 1 * 0 +
        ((fderiv ℝ (F false) (pt z₀⁻¹)) (EuclideanSpace.single 2 1)) i * Real.cos (-θ) +
        ((fderiv ℝ (F false) (pt z₀⁻¹)) (EuclideanSpace.single 3 1)) i * Real.sin (-θ) +
        M false z₀⁻¹ i 4 * 0+M false z₀⁻¹ i 5 * 0
      linarith
    · have h:=congrArg (fun v : EuclideanSpace ℝ (Fin 6)=>v i)
        (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 6) =>
          L (EuclideanSpace.single 3 1)) hchain)
      simp only [ContinuousLinearMap.comp_apply,hLT3,map_add,map_smul,
        PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at h
      change ((fderiv ℝ (F true) (pt z₀)) (EuclideanSpace.single 3 1)) i =
        M false z₀⁻¹ i 0 * 0+M false z₀⁻¹ i 1 * 0 +
        ((fderiv ℝ (F false) (pt z₀⁻¹)) (EuclideanSpace.single 2 1)) i * (-Real.sin (-θ)) +
        ((fderiv ℝ (F false) (pt z₀⁻¹)) (EuclideanSpace.single 3 1)) i * Real.cos (-θ) +
        M false z₀⁻¹ i 4 * 0+M false z₀⁻¹ i 5 * 0
      linarith
    · change (if i.1 < 3 then (F true (pt z₀)) i else 0) =
        M false z₀⁻¹ i 0 * 0+M false z₀⁻¹ i 1 * 0+M false z₀⁻¹ i 2 * 0+M false z₀⁻¹ i 3 * 0 +
        (if i.1 < 3 then (F false (pt z₀⁻¹)) i else 0) * 1+M false z₀⁻¹ i 5 * 0
      rw [hF_eq];ring
    · change (if 3 ≤ i.1 then (F true (pt z₀)) i else 0) =
        M false z₀⁻¹ i 0 * 0+M false z₀⁻¹ i 1 * 0+M false z₀⁻¹ i 2 * 0+M false z₀⁻¹ i 3 * 0 +
        M false z₀⁻¹ i 4 * 0+(if 3 ≤ i.1 then (F false (pt z₀⁻¹)) i else 0) * 1
      rw [hF_eq];ring
  exact no_framed_loop_fill (M true) (M false) (hM_cont true) (hM_cont false)
    (hM_inv true) (hM_inv false) hgluing
end MO20971.SpinObstr
end
section
namespace MO20971.Biquotient
open scoped Manifold ContDiff Topology Classical
open Set OMA.S_mo_20971 MO20971.Hopf MO20971.Hirzebruch MO20971.SpinObstr
def r2ProdR4ToR6 :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  { toFun:=fun p=>WithLp.toLp 2 ![p.1 0,p.1 1,p.2 0,p.2 1,p.2 2,p.2 3]
    invFun:=fun v=>(WithLp.toLp 2 ![v 0,v 1],WithLp.toLp 2 ![v 2,v 3,v 4,v 5])
    left_inv:=fun p=>by refine Prod.ext ?_ ?_<;>(ext i;fin_cases i<;>rfl)
    right_inv:=fun v=>by ext i;fin_cases i<;>rfl
    map_add':=fun p q=>by ext i;fin_cases i<;>simp
    map_smul':=fun r p=>by ext i;fin_cases i<;>simp
    continuous_toFun:=by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 6=>ℝ)).comp ?_
      rw [continuous_pi_iff]
      intro i;fin_cases i
      · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
      · exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst
      · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
      · exact (PiLp.continuous_apply 2 _ 1).comp continuous_snd
      · exact (PiLp.continuous_apply 2 _ 2).comp continuous_snd
      · exact (PiLp.continuous_apply 2 _ 3).comp continuous_snd
    continuous_invFun:=by
      refine Continuous.prodMk ?_ ?_
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 2=>ℝ)).comp ?_
        rw [continuous_pi_iff]
        intro i;fin_cases i
        · exact PiLp.continuous_apply 2 _ 0
        · exact PiLp.continuous_apply 2 _ 1
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 4=>ℝ)).comp ?_
        rw [continuous_pi_iff]
        intro i;fin_cases i
        · exact PiLp.continuous_apply 2 _ 2
        · exact PiLp.continuous_apply 2 _ 3
        · exact PiLp.continuous_apply 2 _ 4
        · exact PiLp.continuous_apply 2 _ 5 }
lemma contMDiff_circle_inv : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle=>z⁻¹):=by
  have h : (fun z : Circle=>z⁻¹)=fun z : Circle=>z ^ (-1 : ℤ) :=
    funext fun z=>(zpow_neg_one z).symm
  rw [h]
  exact contMDiff_circle_zpow (-1)
lemma contMDiff_qX (k : ℤ) : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 4) ∞ (qX k):=by
  intro x
  obtain ⟨b,hb⟩:=exists_s2Open_mem (hopf x.1)
  have hopen : IsOpen ((hopf ⁻¹' s2Open b) ×ˢ (Set.univ : Set S3)) :=
    ((isOpen_s2Open b).preimage contMDiff_hopf.continuous).prod isOpen_univ
  let f : S3 × S3 → S2Type × S2Type :=
    fun y=>(hopf y.1,rotS2 ((gaugeBool b y.1)⁻¹ ^ k) (hopf y.2))
  have hf_sm : ContMDiffOn ((𝓡 3).prod (𝓡 3)) ((𝓡 2).prod (𝓡 2)) ∞ f
      ((hopf ⁻¹' s2Open b) ×ˢ Set.univ):=by
    have h1 : ContMDiffOn ((𝓡 3).prod (𝓡 3)) (𝓡 2) ∞ (fun y : S3 × S3=>hopf y.1)
        ((hopf ⁻¹' s2Open b) ×ˢ Set.univ) :=
      (contMDiff_hopf.comp contMDiff_fst).contMDiffOn
    have hg : ContMDiffOn ((𝓡 3).prod (𝓡 3)) (𝓡 1) ∞
        (fun y : S3 × S3=>(gaugeBool b y.1)⁻¹ ^ k) ((hopf ⁻¹' s2Open b) ×ˢ Set.univ) :=
      (contMDiff_circle_zpow k).comp_contMDiffOn
        (contMDiff_circle_inv.comp_contMDiffOn
          ((contMDiffOn_gaugeBool b).comp contMDiffOn_fst (fun _ hy=>hy.1)))
    have h2 : ContMDiffOn ((𝓡 3).prod (𝓡 3)) (𝓡 2) ∞
        (fun y : S3 × S3=>rotS2 ((gaugeBool b y.1)⁻¹ ^ k) (hopf y.2))
        ((hopf ⁻¹' s2Open b) ×ˢ Set.univ) :=
      contMDiff_rotS2.comp_contMDiffOn (hg.prodMk (contMDiff_hopf.comp contMDiff_snd).contMDiffOn)
    exact h1.prodMk h2
  have hcomp : ContMDiffOn ((𝓡 3).prod (𝓡 3)) (𝓡 4) ∞ (fun y=>xTrivInv k b (f y))
      ((hopf ⁻¹' s2Open b) ×ˢ Set.univ) :=
    (contMDiffOn_xTrivInv k b).comp hf_sm (fun _ hy=>⟨hy.1,Set.mem_univ _⟩)
  have hcongr : ∀ y∈(hopf ⁻¹' s2Open b) ×ˢ (Set.univ : Set S3),xTrivInv k b (f y)=qX k y:=by
    intro y hy
    have h1 : f y=xTrivTo k b (qX k y):=(xTrivTo_qX_of_mem k b hy.1).symm
    rw [h1]
    exact xTrivInv_xTrivTo k b hy.1
  exact (hcomp.congr (fun y hy=>(hcongr y hy).symm)).contMDiffAt (hopen.mem_nhds ⟨hb,Set.mem_univ _⟩)
def actX (a b c : ℤ) (z : Circle) : XSpace c → XSpace c :=
  Quotient.lift (fun y : S3 × S3=>qX c (rotS3 1 (z ^ a) y.1,rotS3 1 (z ^ b) y.2)) (by
    rintro y y' ⟨v,w,h1,h2⟩
    rw [rotated_iff_eq_rotS3] at h1 h2
    rw [qX_eq_iff]
    refine ⟨v,w,?_,?_⟩
    · rw [rotated_iff_eq_rotS3,h1,← rotS3_mul,← rotS3_mul,one_mul,mul_one,mul_comm (z ^ a)]
    · rw [rotated_iff_eq_rotS3,h2,← rotS3_mul,← rotS3_mul,one_mul,mul_one,mul_comm (z ^ b)])
@[simp] lemma actX_qX (a b c : ℤ) (z : Circle) (y₁ y₂ : S3) :
    actX a b c z (qX c (y₁,y₂))=qX c (rotS3 1 (z ^ a) y₁,rotS3 1 (z ^ b) y₂):=rfl
lemma actX_one (a b c : ℤ) (η : XSpace c) : actX a b c 1 η=η:=by
  obtain ⟨⟨y₁,y₂⟩,rfl⟩:=qX_surjective c η
  simp [actX_qX,one_zpow,rotS3_one]
lemma actX_mul (a b c : ℤ) (z w : Circle) (η : XSpace c) :
    actX a b c (z * w) η=actX a b c z (actX a b c w η):=by
  obtain ⟨⟨y₁,y₂⟩,rfl⟩:=qX_surjective c η
  simp only [actX_qX,← rotS3_mul,one_mul,mul_zpow]
lemma contMDiff_actX (a b c : ℤ) :
    ContMDiff ((𝓡 1).prod (𝓡 4)) (𝓡 4) ∞ (Function.uncurry (actX a b c)):=by
  rintro ⟨z₀,η₀⟩
  obtain ⟨⟨b₂,b₃⟩,hη₀⟩:=exists_xChart_mem c η₀
  have hopen : IsOpen ((Set.univ : Set Circle) ×ˢ (xChart c b₂ b₃).source) :=
    isOpen_univ.prod (xChart c b₂ b₃).open_source
  let F : Circle × XSpace c → S3 × S3:=fun p =>
    (rotS3 1 (p.1 ^ a) (secBool b₂ (xTrivTo c b₂ p.2).1),
     rotS3 1 (p.1 ^ b) (secBool b₃ (xTrivTo c b₂ p.2).2))
  have htr_sm : ContMDiffOn ((𝓡 1).prod (𝓡 4)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun p : Circle × XSpace c=>xTrivTo c b₂ p.2) (Set.univ ×ˢ (xChart c b₂ b₃).source) :=
    (contMDiffOn_xTrivTo c b₂).comp contMDiffOn_snd (fun _ hp=>hp.2.1)
  have hs2 : ContMDiffOn ((𝓡 1).prod (𝓡 4)) (𝓡 3) ∞
      (fun p : Circle × XSpace c=>secBool b₂ (xTrivTo c b₂ p.2).1)
      (Set.univ ×ˢ (xChart c b₂ b₃).source) :=
    (contMDiffOn_secBool b₂).comp (contMDiff_fst.comp_contMDiffOn htr_sm) (fun _ hp=>hp.2.2.1)
  have hs3 : ContMDiffOn ((𝓡 1).prod (𝓡 4)) (𝓡 3) ∞
      (fun p : Circle × XSpace c=>secBool b₃ (xTrivTo c b₂ p.2).2)
      (Set.univ ×ˢ (xChart c b₂ b₃).source) :=
    (contMDiffOn_secBool b₃).comp (contMDiff_snd.comp_contMDiffOn htr_sm) (fun _ hp=>hp.2.2.2)
  have hza : ContMDiffOn ((𝓡 1).prod (𝓡 4)) (𝓡 1) ∞ (fun p : Circle × XSpace c=>p.1 ^ a)
      (Set.univ ×ˢ (xChart c b₂ b₃).source) :=
    ((contMDiff_circle_zpow a).comp contMDiff_fst).contMDiffOn
  have hzb : ContMDiffOn ((𝓡 1).prod (𝓡 4)) (𝓡 1) ∞ (fun p : Circle × XSpace c=>p.1 ^ b)
      (Set.univ ×ˢ (xChart c b₂ b₃).source) :=
    ((contMDiff_circle_zpow b).comp contMDiff_fst).contMDiffOn
  have hF1 : ContMDiffOn ((𝓡 1).prod (𝓡 4)) (𝓡 3) ∞ (fun p=>(F p).1)
      (Set.univ ×ˢ (xChart c b₂ b₃).source) :=
    contMDiff_rotS3.comp_contMDiffOn ((contMDiffOn_const.prodMk hza).prodMk hs2)
  have hF2 : ContMDiffOn ((𝓡 1).prod (𝓡 4)) (𝓡 3) ∞ (fun p=>(F p).2)
      (Set.univ ×ˢ (xChart c b₂ b₃).source) :=
    contMDiff_rotS3.comp_contMDiffOn ((contMDiffOn_const.prodMk hzb).prodMk hs3)
  have hcomp : ContMDiffOn ((𝓡 1).prod (𝓡 4)) (𝓡 4) ∞ (fun p=>qX c (F p))
      (Set.univ ×ˢ (xChart c b₂ b₃).source) :=
    (contMDiff_qX c).comp_contMDiffOn (hF1.prodMk hF2)
  have hcongr : ∀ p∈(Set.univ : Set Circle) ×ˢ (xChart c b₂ b₃).source,
      qX c (F p)=Function.uncurry (actX a b c) p:=by
    intro p hp
    have hη : p.2=qX c (secBool b₂ (xTrivTo c b₂ p.2).1,secBool b₃ (xTrivTo c b₂ p.2).2):=by
      rw [← xTrivInv_eq_secBool c b₂ b₃ hp.2.2.2,Prod.mk.eta,xTrivInv_xTrivTo c b₂ hp.2.1]
    conv_rhs=>rw [Function.uncurry,hη,actX_qX]
  exact (hcomp.congr (fun p hp=>(hcongr p hp).symm)).contMDiffAt (hopen.mem_nhds ⟨Set.mem_univ _,hη₀⟩)
lemma contMDiffOn_actX (a b c : ℤ) {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {s : Set M} {f : M → Circle} {g : M → XSpace c}
    (hf : ContMDiffOn I (𝓡 1) ∞ f s) (hg : ContMDiffOn I (𝓡 4) ∞ g s) :
    ContMDiffOn I (𝓡 4) ∞ (fun v=>actX a b c (f v) (g v)) s:=by
  have h1 : ContMDiffOn I (𝓡 4) ∞ (Function.uncurry (actX a b c)∘fun v=>(f v,g v)) s :=
    (contMDiff_actX a b c).comp_contMDiffOn (hf.prodMk hg)
  exact h1
lemma sameOrbit_equiv (a b c : ℤ) : Equivalence (SameOrbit a b c):=by
  refine ⟨?_,?_,?_⟩
  · intro x
    refine ⟨1,1,1,?_,?_,?_⟩
    · rw [rotated_iff_eq_rotS3,rotS3_one]
    · rw [rotated_iff_eq_rotS3,one_zpow,one_mul,rotS3_one]
    · rw [rotated_iff_eq_rotS3,one_zpow,one_zpow,one_mul,one_mul,rotS3_one]
  · rintro x y ⟨u,v,w,h1,h2,h3⟩
    rw [rotated_iff_eq_rotS3] at h1 h2 h3
    refine ⟨u⁻¹,v⁻¹,w⁻¹,?_,?_,?_⟩
    · rw [rotated_iff_eq_rotS3,h1,← rotS3_mul,inv_mul_cancel,rotS3_one]
    · rw [rotated_iff_eq_rotS3,h2,← rotS3_mul,inv_mul_cancel]
      have hm : (u⁻¹) ^ a * v⁻¹ * (u ^ a * v)=1:=by
        rw [inv_zpow,mul_assoc (u ^ a)⁻¹,mul_left_comm v⁻¹,← mul_assoc,inv_mul_cancel,
          inv_mul_cancel,one_mul]
      rw [hm,rotS3_one]
    · rw [rotated_iff_eq_rotS3,h3,← rotS3_mul,inv_mul_cancel]
      have hm : (u⁻¹) ^ b * (v⁻¹) ^ c * w⁻¹ * (u ^ b * v ^ c * w)=1:=by
        rw [inv_zpow,inv_zpow]
        calc (u ^ b)⁻¹ * (v ^ c)⁻¹ * w⁻¹ * (u ^ b * v ^ c * w)
            = ((u ^ b)⁻¹ * u ^ b) * ((v ^ c)⁻¹ * v ^ c) * (w⁻¹ * w):=by
                simp only [mul_assoc];ac_rfl
          _=1:=by rw [inv_mul_cancel,inv_mul_cancel,inv_mul_cancel,one_mul,one_mul]
      rw [hm,rotS3_one]
  · rintro x y z ⟨u₁,v₁,w₁,h1,h2,h3⟩ ⟨u₂,v₂,w₂,h4,h5,h6⟩
    rw [rotated_iff_eq_rotS3] at h1 h2 h3 h4 h5 h6
    refine ⟨u₂ * u₁,v₂ * v₁,w₂ * w₁,?_,?_,?_⟩
    · rw [rotated_iff_eq_rotS3,h4,h1,← rotS3_mul]
    · rw [rotated_iff_eq_rotS3,h5,h2,← rotS3_mul]
      have hm : (u₂ * u₁) ^ a * (v₂ * v₁)=u₂ ^ a * v₂ * (u₁ ^ a * v₁):=by
        rw [mul_zpow];simp only [mul_assoc];ac_rfl
      rw [hm]
    · rw [rotated_iff_eq_rotS3,h6,h3,← rotS3_mul]
      have hm : (u₂ * u₁) ^ b * (v₂ * v₁) ^ c * (w₂ * w₁) =
          u₂ ^ b * v₂ ^ c * w₂ * (u₁ ^ b * v₁ ^ c * w₁):=by
        rw [mul_zpow,mul_zpow];simp only [mul_assoc];ac_rfl
      rw [hm]
def SameOrbitSetoid (a b c : ℤ) : Setoid (S3 × S3 × S3) :=
  ⟨SameOrbit a b c,sameOrbit_equiv a b c⟩
def ESpace (a b c : ℤ) : Type:=Quotient (SameOrbitSetoid a b c)
instance (a b c : ℤ) : TopologicalSpace (ESpace a b c) :=
  instTopologicalSpaceQuotient
def qE (a b c : ℤ) : S3 × S3 × S3 → ESpace a b c:=Quotient.mk (SameOrbitSetoid a b c)
lemma qE_surjective (a b c : ℤ) : Function.Surjective (qE a b c):=Quotient.mk_surjective
lemma continuous_qE (a b c : ℤ) : Continuous (qE a b c):=continuous_quot_mk
lemma qE_eq_iff (a b c : ℤ) (x y : S3 × S3 × S3) : qE a b c x=qE a b c y↔SameOrbit a b c x y :=
  Quotient.eq (r:=SameOrbitSetoid a b c)
instance (a b c : ℤ) : CompactSpace (ESpace a b c):=by
  rw [← isCompact_univ_iff,← (qE_surjective a b c).range_eq]
  exact isCompact_range (continuous_qE a b c)
def projEX (a b c : ℤ) : ESpace a b c → XSpace a :=
  Quotient.lift (fun x : S3 × S3 × S3=>qX a (x.1,x.2.1)) (by
    rintro x y ⟨u,v,_,h1,h2,_⟩
    rw [qX_eq_iff]
    exact ⟨u,v,h1,h2⟩)
@[simp] lemma projEX_qE (a b c : ℤ) (x : S3 × S3 × S3) :
    projEX a b c (qE a b c x)=qX a (x.1,x.2.1):=rfl
lemma continuous_projEX (a b c : ℤ) : Continuous (projEX a b c) :=
  continuous_quot_lift _ ((continuous_qX a).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
lemma surjective_projEX (a b c : ℤ) : Function.Surjective (projEX a b c):=fun ξ=>by
  obtain ⟨⟨x₁,x₂⟩,rfl⟩:=qX_surjective a ξ
  exact ⟨qE a b c (x₁,x₂,x₁),rfl⟩
def projES2 (a b c : ℤ) : ESpace a b c → S2Type:=projX a∘projEX a b c
@[simp] lemma projES2_qE (a b c : ℤ) (x : S3 × S3 × S3) :
    projES2 a b c (qE a b c x)=hopf x.1:=rfl
lemma continuous_projES2 (a b c : ℤ) : Continuous (projES2 a b c) :=
  (continuous_projX a).comp (continuous_projEX a b c)
lemma surjective_projES2 (a b c : ℤ) : Function.Surjective (projES2 a b c) :=
  (surjective_projX a).comp (surjective_projEX a b c)
def eOpenS2 (a b c : ℤ) (b₁ : Bool) : Set (ESpace a b c):=projES2 a b c ⁻¹' s2Open b₁
lemma isOpen_eOpenS2 (a b c : ℤ) (b₁ : Bool) : IsOpen (eOpenS2 a b c b₁) :=
  (isOpen_s2Open b₁).preimage (continuous_projES2 a b c)
def eTrivS2To (a b c : ℤ) (b₁ : Bool) : ESpace a b c → S2Type × XSpace c :=
  Quotient.lift
    (fun x : S3 × S3 × S3 =>
      if hopf x.1∈s2Open b₁ then
        (hopf x.1,qX c (rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ a) x.2.1,
          rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ b) x.2.2))
      else (hopf x.1,qX c (stPlusToS3 0,stPlusToS3 0)))
    (by
      rintro x y ⟨u,v,w,h1,h2,h3⟩
      rw [rotated_iff_eq_rotS3] at h1 h2 h3
      have hh1 : hopf y.1=hopf x.1:=by rw [h1,hopf_rotS3_diag]
      simp only [hh1]
      split_ifs with hmem
      · refine Prod.ext rfl ?_
        rw [qX_eq_iff]
        have hg : gaugeBool b₁ y.1=u * gaugeBool b₁ x.1:=by
          rw [h1];exact gaugeBool_rotS3_diag b₁ hmem u
        refine ⟨v,w,?_,?_⟩
        · dsimp only
          rw [rotated_iff_eq_rotS3,hg,h2,← rotS3_mul,← rotS3_mul,one_mul,mul_one]
          congr 1
          simp only [mul_inv,mul_zpow,inv_zpow]
          calc (u ^ a)⁻¹ * (gaugeBool b₁ x.1 ^ a)⁻¹ * (u ^ a * v)
              = ((u ^ a)⁻¹ * u ^ a) * (v * (gaugeBool b₁ x.1 ^ a)⁻¹):=by
                  simp only [mul_assoc];ac_rfl
            _=v * (gaugeBool b₁ x.1 ^ a)⁻¹:=by rw [inv_mul_cancel,one_mul]
        · dsimp only
          rw [rotated_iff_eq_rotS3,hg,h3,← rotS3_mul,← rotS3_mul,one_mul,mul_one]
          congr 1
          simp only [mul_inv,mul_zpow,inv_zpow]
          calc (u ^ b)⁻¹ * (gaugeBool b₁ x.1 ^ b)⁻¹ * (u ^ b * v ^ c * w)
              = ((u ^ b)⁻¹ * u ^ b) * (v ^ c * w * (gaugeBool b₁ x.1 ^ b)⁻¹):=by
                  simp only [mul_assoc];ac_rfl
            _=v ^ c * w * (gaugeBool b₁ x.1 ^ b)⁻¹:=by rw [inv_mul_cancel,one_mul]
      · rfl)
lemma eTrivS2To_qE_of_mem (a b c : ℤ) (b₁ : Bool) {x : S3 × S3 × S3} (hx : hopf x.1∈s2Open b₁) :
    eTrivS2To a b c b₁ (qE a b c x) =
      (hopf x.1,qX c (rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ a) x.2.1,
        rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ b) x.2.2)):=by
  show (if hopf x.1∈s2Open b₁ then _ else _)=_
  simp [hx]
lemma eTrivS2To_fst (a b c : ℤ) (b₁ : Bool) (e : ESpace a b c) :
    (eTrivS2To a b c b₁ e).1=projES2 a b c e:=by
  obtain ⟨x,rfl⟩:=qE_surjective a b c e
  by_cases hx : hopf x.1∈s2Open b₁
  · rw [eTrivS2To_qE_of_mem a b c b₁ hx];rfl
  · show (if hopf x.1∈s2Open b₁ then _ else (hopf x.1,qX c (stPlusToS3 0,stPlusToS3 0))).1=hopf x.1
    simp [hx]
def eTrivS2Inv (a b c : ℤ) (b₁ : Bool) (pη : S2Type × XSpace c) : ESpace a b c :=
  Quotient.lift (fun y : S3 × S3=>qE a b c (secBool b₁ pη.1,y.1,y.2)) (by
    rintro y y' ⟨v,w,h1,h2⟩
    rw [qE_eq_iff]
    refine ⟨1,v,w,?_,?_,?_⟩
    · rw [rotated_iff_eq_rotS3,rotS3_one]
    · simpa [one_zpow] using h1
    · simpa [one_zpow] using h2) pη.2
@[simp] lemma eTrivS2Inv_qX (a b c : ℤ) (b₁ : Bool) (p : S2Type) (y₁ y₂ : S3) :
    eTrivS2Inv a b c b₁ (p,qX c (y₁,y₂))=qE a b c (secBool b₁ p,y₁,y₂):=rfl
lemma eTrivS2To_eTrivS2Inv (a b c : ℤ) (b₁ : Bool) {p : S2Type} (η : XSpace c) (hp : p∈s2Open b₁) :
    eTrivS2To a b c b₁ (eTrivS2Inv a b c b₁ (p,η))=(p,η):=by
  obtain ⟨⟨y₁,y₂⟩,rfl⟩:=qX_surjective c η
  rw [eTrivS2Inv_qX]
  have hh : hopf (secBool b₁ p)=p:=hopf_secBool b₁ hp
  rw [eTrivS2To_qE_of_mem a b c b₁ (by rw [hh];exact hp),hh,gaugeBool_secBool,inv_one,
    one_zpow,one_zpow,rotS3_one,rotS3_one]
lemma eTrivS2Inv_eTrivS2To (a b c : ℤ) (b₁ : Bool) {e : ESpace a b c} (he : e∈eOpenS2 a b c b₁) :
    eTrivS2Inv a b c b₁ (eTrivS2To a b c b₁ e)=e:=by
  obtain ⟨⟨x₁,x₂,x₃⟩,rfl⟩:=qE_surjective a b c e
  have hx : hopf x₁∈s2Open b₁:=he
  rw [eTrivS2To_qE_of_mem a b c b₁ hx,eTrivS2Inv_qX,qE_eq_iff]
  set u:=gaugeBool b₁ x₁
  refine ⟨u,1,1,?_,?_,?_⟩
  · rw [rotated_iff_eq_rotS3];exact (rotS3_gaugeBool_secBool b₁ hx).symm
  · rw [rotated_iff_eq_rotS3,← rotS3_mul,mul_one,mul_one,inv_zpow,mul_inv_cancel,rotS3_one]
  · rw [rotated_iff_eq_rotS3,← rotS3_mul,one_zpow,mul_one,mul_one,mul_one,
      inv_zpow,mul_inv_cancel,rotS3_one]
lemma eTrivS2To_eTrivS2Inv_trans (a b c : ℤ) (b₁ c₁ : Bool) {p : S2Type} (η : XSpace c)
    (h1 : p∈s2Open b₁) (h2 : p∈s2Open c₁) :
    eTrivS2To a b c c₁ (eTrivS2Inv a b c b₁ (p,η)) =
      (p,actX a b c (cocycleBool b₁ c₁ p)⁻¹ η):=by
  obtain ⟨⟨y₁,y₂⟩,rfl⟩:=qX_surjective c η
  rw [eTrivS2Inv_qX]
  have hp : hopf (secBool b₁ p)=p:=hopf_secBool b₁ h1
  rw [eTrivS2To_qE_of_mem a b c c₁ (by rw [hp];exact h2),hp]
  have hg : gaugeBool c₁ (secBool b₁ p)=cocycleBool b₁ c₁ p:=by
    rw [gaugeBool_trans b₁ c₁ (by rw [hp];exact h1) (by rw [hp];exact h2),
      hp,gaugeBool_secBool,mul_one]
  rw [hg,actX_qX]
lemma continuousOn_eTrivS2To (a b c : ℤ) (b₁ : Bool) :
    ContinuousOn (eTrivS2To a b c b₁) (eOpenS2 a b c b₁):=by
  rw [continuousOn_open_iff (isOpen_eOpenS2 a b c b₁)]
  intro U hU
  have hpre_open : IsOpen (qE a b c ⁻¹' (eOpenS2 a b c b₁ ∩ eTrivS2To a b c b₁ ⁻¹' U)):=by
    have hdom_open : IsOpen ((hopf ⁻¹' s2Open b₁) ×ˢ (Set.univ : Set (S3 × S3))) :=
      ((isOpen_s2Open b₁).preimage contMDiff_hopf.continuous).prod isOpen_univ
    let f : S3 × S3 × S3 → S2Type × XSpace c :=
      fun x=>(hopf x.1,qX c (rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ a) x.2.1,
        rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ b) x.2.2))
    have hf_cont : ContinuousOn f ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ):=by
      have h1 : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 2) ∞ (fun x : S3 × S3 × S3=>hopf x.1)
          ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
        (contMDiff_hopf.comp contMDiff_fst).contMDiffOn
      have hg : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 1) ∞
          (fun x : S3 × S3 × S3=>(gaugeBool b₁ x.1)⁻¹) ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
        contMDiff_circle_inv.comp_contMDiffOn
          ((contMDiffOn_gaugeBool b₁).comp contMDiffOn_fst (fun _ hx=>hx.1))
      have hga : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 1) ∞
          (fun x : S3 × S3 × S3=>(gaugeBool b₁ x.1)⁻¹ ^ a) ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
        (contMDiff_circle_zpow a).comp_contMDiffOn hg
      have hgb : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 1) ∞
          (fun x : S3 × S3 × S3=>(gaugeBool b₁ x.1)⁻¹ ^ b) ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
        (contMDiff_circle_zpow b).comp_contMDiffOn hg
      have hx2 : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞
          (fun x : S3 × S3 × S3=>rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ a) x.2.1)
          ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
        contMDiff_rotS3.comp_contMDiffOn
          ((contMDiffOn_const.prodMk hga).prodMk (contMDiff_fst.comp contMDiff_snd).contMDiffOn)
      have hx3 : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞
          (fun x : S3 × S3 × S3=>rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ b) x.2.2)
          ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
        contMDiff_rotS3.comp_contMDiffOn
          ((contMDiffOn_const.prodMk hgb).prodMk (contMDiff_snd.comp contMDiff_snd).contMDiffOn)
      have h2 : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 4) ∞
          (fun x : S3 × S3 × S3=>qX c (rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ a) x.2.1,
            rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ b) x.2.2))
          ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
        (contMDiff_qX c).comp_contMDiffOn (hx2.prodMk hx3)
      exact (h1.prodMk h2).continuousOn
    have heq : qE a b c ⁻¹' (eOpenS2 a b c b₁ ∩ eTrivS2To a b c b₁ ⁻¹' U) =
        ((hopf ⁻¹' s2Open b₁) ×ˢ (Set.univ : Set (S3 × S3))) ∩ f ⁻¹' U:=by
      ext x
      simp only [mem_preimage,mem_inter_iff,eOpenS2,projES2_qE,mem_prod,mem_univ,and_true]
      constructor
      · rintro ⟨hx,hU'⟩;refine ⟨hx,?_⟩;rwa [eTrivS2To_qE_of_mem a b c b₁ hx] at hU'
      · rintro ⟨hx,hU'⟩;refine ⟨hx,?_⟩;rwa [eTrivS2To_qE_of_mem a b c b₁ hx]
    rw [heq]
    exact hf_cont.isOpen_inter_preimage hdom_open hU
  exact isOpen_coinduced.mpr hpre_open
lemma continuousOn_eTrivS2Inv (a b c : ℤ) (b₁ : Bool) :
    ContinuousOn (eTrivS2Inv a b c b₁) (s2Open b₁ ×ˢ Set.univ):=by
  intro pη hpη
  obtain ⟨⟨b₂,b₃⟩,hη⟩:=exists_xChart_mem c pη.2
  have hopen : IsOpen (s2Open b₁ ×ˢ (xChart c b₂ b₃).source) :=
    (isOpen_s2Open b₁).prod (xChart c b₂ b₃).open_source
  let F : S2Type × XSpace c → ESpace a b c:=fun r =>
    qE a b c (secBool b₁ r.1,secBool b₂ (xTrivTo c b₂ r.2).1,secBool b₃ (xTrivTo c b₂ r.2).2)
  have htr_c : ContinuousOn (fun r : S2Type × XSpace c=>xTrivTo c b₂ r.2)
      (s2Open b₁ ×ˢ (xChart c b₂ b₃).source) :=
    (continuousOn_xTrivTo c b₂).comp continuousOn_snd (fun _ hr=>hr.2.1)
  have h1 : ContinuousOn (fun r : S2Type × XSpace c=>secBool b₁ r.1)
      (s2Open b₁ ×ˢ (xChart c b₂ b₃).source) :=
    (contMDiffOn_secBool b₁).continuousOn.comp continuousOn_fst (fun _ hr=>hr.1)
  have h2 : ContinuousOn (fun r : S2Type × XSpace c=>secBool b₂ (xTrivTo c b₂ r.2).1)
      (s2Open b₁ ×ˢ (xChart c b₂ b₃).source) :=
    (contMDiffOn_secBool b₂).continuousOn.comp (continuous_fst.comp_continuousOn htr_c) (fun _ hr=>hr.2.2.1)
  have h3 : ContinuousOn (fun r : S2Type × XSpace c=>secBool b₃ (xTrivTo c b₂ r.2).2)
      (s2Open b₁ ×ˢ (xChart c b₂ b₃).source) :=
    (contMDiffOn_secBool b₃).continuousOn.comp (continuous_snd.comp_continuousOn htr_c) (fun _ hr=>hr.2.2.2)
  have hF_cont : ContinuousOn F (s2Open b₁ ×ˢ (xChart c b₂ b₃).source) :=
    (continuous_qE a b c).comp_continuousOn (h1.prodMk (h2.prodMk h3))
  have hcongr : ∀ r∈s2Open b₁ ×ˢ (xChart c b₂ b₃).source,F r=eTrivS2Inv a b c b₁ r:=by
    intro r hr
    have hη_eq : r.2=qX c (secBool b₂ (xTrivTo c b₂ r.2).1,secBool b₃ (xTrivTo c b₂ r.2).2):=by
      rw [← xTrivInv_eq_secBool c b₂ b₃ hr.2.2.2,Prod.mk.eta,xTrivInv_xTrivTo c b₂ hr.2.1]
    conv_rhs=>rw [← Prod.mk.eta (p:=r),hη_eq,eTrivS2Inv_qX]
  exact ((hF_cont.congr (fun r hr=>(hcongr r hr).symm)).continuousAt (hopen.mem_nhds ⟨hpη.1,hη⟩)).continuousWithinAt
def eChart (a b c : ℤ) (b₁ b₂ b₃ : Bool) :
    OpenPartialHomeomorph (ESpace a b c) (EuclideanSpace ℝ (Fin 6)) :=
  { toFun:=fun e=>r2ProdR4ToR6 (s2Chart b₁ (eTrivS2To a b c b₁ e).1,
      xChart c b₂ b₃ (eTrivS2To a b c b₁ e).2)
    invFun:=fun v=>eTrivS2Inv a b c b₁
      ((s2Chart b₁).symm (r2ProdR4ToR6.symm v).1,(xChart c b₂ b₃).symm (r2ProdR4ToR6.symm v).2)
    source:=eOpenS2 a b c b₁ ∩ eTrivS2To a b c b₁ ⁻¹' (s2Open b₁ ×ˢ (xChart c b₂ b₃).source)
    target:=Set.univ
    map_source':=fun _ _=>Set.mem_univ _
    map_target':=fun v _=>by
      have h1 : (s2Chart b₁).symm (r2ProdR4ToR6.symm v).1∈s2Open b₁:=by
        rw [← s2Chart_source b₁]
        exact (s2Chart b₁).map_target (by rw [s2Chart_target b₁];exact Set.mem_univ _)
      have h2 : (xChart c b₂ b₃).symm (r2ProdR4ToR6.symm v).2∈(xChart c b₂ b₃).source :=
        (xChart c b₂ b₃).map_target (Set.mem_univ _)
      have ht:=eTrivS2To_eTrivS2Inv a b c b₁ ((xChart c b₂ b₃).symm (r2ProdR4ToR6.symm v).2) h1
      refine ⟨?_,?_⟩
      · show projES2 a b c _∈s2Open b₁
        rw [← eTrivS2To_fst a b c b₁,ht];exact h1
      · show eTrivS2To a b c b₁ _∈s2Open b₁ ×ˢ (xChart c b₂ b₃).source
        rw [ht];exact ⟨h1,h2⟩
    left_inv':=fun e he=>by
      have h1 : (eTrivS2To a b c b₁ e).1∈(s2Chart b₁).source:=by
        rw [s2Chart_source];exact he.2.1
      have h2 : (eTrivS2To a b c b₁ e).2∈(xChart c b₂ b₃).source:=he.2.2
      simp only [r2ProdR4ToR6.symm_apply_apply,(s2Chart b₁).left_inv h1,(xChart c b₂ b₃).left_inv h2]
      exact eTrivS2Inv_eTrivS2To a b c b₁ he.1
    right_inv':=fun v _=>by
      have h1 : (s2Chart b₁).symm (r2ProdR4ToR6.symm v).1∈s2Open b₁:=by
        rw [← s2Chart_source b₁]
        exact (s2Chart b₁).map_target (by rw [s2Chart_target b₁];exact Set.mem_univ _)
      rw [eTrivS2To_eTrivS2Inv a b c b₁ _ h1]
      have hr1 : s2Chart b₁ ((s2Chart b₁).symm (r2ProdR4ToR6.symm v).1)=(r2ProdR4ToR6.symm v).1 :=
        (s2Chart b₁).right_inv (by rw [s2Chart_target b₁];exact Set.mem_univ _)
      have hr2 : xChart c b₂ b₃ ((xChart c b₂ b₃).symm (r2ProdR4ToR6.symm v).2)=(r2ProdR4ToR6.symm v).2 :=
        (xChart c b₂ b₃).right_inv (Set.mem_univ _)
      rw [hr1,hr2,Prod.mk.eta,r2ProdR4ToR6.apply_symm_apply]
    open_source :=
      (continuousOn_eTrivS2To a b c b₁).isOpen_inter_preimage (isOpen_eOpenS2 a b c b₁)
        ((isOpen_s2Open b₁).prod (xChart c b₂ b₃).open_source)
    open_target:=isOpen_univ
    continuousOn_toFun:=by
      have hp1 : ContinuousOn (fun p : S2Type × XSpace c=>s2Chart b₁ p.1)
          (s2Open b₁ ×ˢ (xChart c b₂ b₃).source) :=
        (s2Chart b₁).continuousOn_toFun.comp continuousOn_fst (fun _ hp=>by rw [s2Chart_source];exact hp.1)
      have hp2 : ContinuousOn (fun p : S2Type × XSpace c=>xChart c b₂ b₃ p.2)
          (s2Open b₁ ×ˢ (xChart c b₂ b₃).source) :=
        (xChart c b₂ b₃).continuousOn_toFun.comp continuousOn_snd (fun _ hp=>hp.2)
      have h1 : ContinuousOn (fun p : S2Type × XSpace c=>r2ProdR4ToR6 (s2Chart b₁ p.1,xChart c b₂ b₃ p.2))
          (s2Open b₁ ×ˢ (xChart c b₂ b₃).source) :=
        r2ProdR4ToR6.continuous.comp_continuousOn (hp1.prodMk hp2)
      exact h1.comp ((continuousOn_eTrivS2To a b c b₁).mono inter_subset_left) (fun _ he=>he.2)
    continuousOn_invFun:=by
      have hc1 : Continuous (s2Chart b₁).symm:=by
        rw [← continuousOn_univ,← s2Chart_target b₁];exact (s2Chart b₁).continuousOn_symm
      have hc2 : Continuous (xChart c b₂ b₃).symm:=by
        rw [← continuousOn_univ];exact (xChart c b₂ b₃).continuousOn_symm
      have h1 : Continuous (fun v : EuclideanSpace ℝ (Fin 6) =>
          ((s2Chart b₁).symm (r2ProdR4ToR6.symm v).1,(xChart c b₂ b₃).symm (r2ProdR4ToR6.symm v).2)) :=
        (hc1.comp (continuous_fst.comp r2ProdR4ToR6.symm.continuous)).prodMk
          (hc2.comp (continuous_snd.comp r2ProdR4ToR6.symm.continuous))
      refine (continuousOn_eTrivS2Inv a b c b₁).comp h1.continuousOn (fun v _=>?_)
      refine ⟨?_,Set.mem_univ _⟩
      rw [← s2Chart_source b₁]
      exact (s2Chart b₁).map_target (by rw [s2Chart_target b₁];exact Set.mem_univ _) }
lemma eChart_apply (a b c : ℤ) (b₁ b₂ b₃ : Bool) (e : ESpace a b c) :
    eChart a b c b₁ b₂ b₃ e=r2ProdR4ToR6 (s2Chart b₁ (eTrivS2To a b c b₁ e).1,
      xChart c b₂ b₃ (eTrivS2To a b c b₁ e).2):=rfl
lemma eChart_target (a b c : ℤ) (b₁ b₂ b₃ : Bool) :
    (eChart a b c b₁ b₂ b₃).target=Set.univ:=rfl
lemma exists_eChart_mem (a b c : ℤ) (e : ESpace a b c) :
    ∃ idx : Bool × Bool × Bool,e∈(eChart a b c idx.1 idx.2.1 idx.2.2).source:=by
  obtain ⟨b₁,hb₁⟩:=exists_s2Open_mem (projES2 a b c e)
  obtain ⟨⟨b₂,b₃⟩,hb₂₃⟩:=exists_xChart_mem c (eTrivS2To a b c b₁ e).2
  refine ⟨(b₁,b₂,b₃),hb₁,?_,hb₂₃⟩
  rw [eTrivS2To_fst];exact hb₁
instance (a b c : ℤ) : T2Space (ESpace a b c):=by
  constructor
  intro e₁ e₂ hne
  by_cases hp : projES2 a b c e₁=projES2 a b c e₂
  · obtain ⟨b₁,hb₁⟩:=exists_s2Open_mem (projES2 a b c e₁)
    have h1 : e₁∈eOpenS2 a b c b₁:=hb₁
    have h2 : e₂∈eOpenS2 a b c b₁:=by show projES2 a b c e₂∈s2Open b₁;rw [← hp];exact hb₁
    have hne' : eTrivS2To a b c b₁ e₁≠eTrivS2To a b c b₁ e₂:=fun heq=>hne (by
      rw [← eTrivS2Inv_eTrivS2To a b c b₁ h1,← eTrivS2Inv_eTrivS2To a b c b₁ h2,heq])
    obtain ⟨U,V,hU,hV,h1U,h2V,hdisj⟩:=t2_separation hne'
    refine ⟨eOpenS2 a b c b₁ ∩ eTrivS2To a b c b₁ ⁻¹' U,
      eOpenS2 a b c b₁ ∩ eTrivS2To a b c b₁ ⁻¹' V,
      (continuousOn_eTrivS2To a b c b₁).isOpen_inter_preimage (isOpen_eOpenS2 a b c b₁) hU,
      (continuousOn_eTrivS2To a b c b₁).isOpen_inter_preimage (isOpen_eOpenS2 a b c b₁) hV,
      ⟨h1,h1U⟩,⟨h2,h2V⟩,?_⟩
    rw [Set.disjoint_left]
    intro e he1 he2
    exact Set.disjoint_left.mp hdisj he1.2 he2.2
  · obtain ⟨U,V,hU,hV,h1U,h2V,hdisj⟩:=t2_separation hp
    exact ⟨projES2 a b c ⁻¹' U,projES2 a b c ⁻¹' V,
      hU.preimage (continuous_projES2 a b c),hV.preimage (continuous_projES2 a b c),
      h1U,h2V,hdisj.preimage (projES2 a b c)⟩
instance (a b c : ℤ) : SecondCountableTopology (ESpace a b c) :=
  secondCountable_of_finite_charts (fun idx : Bool × Bool × Bool=>eChart a b c idx.1 idx.2.1 idx.2.2)
    (exists_eChart_mem a b c)
def eChartIdx (a b c : ℤ) (e : ESpace a b c) : Bool × Bool × Bool :=
  let b₁ : Bool:=if projES2 a b c e∈UPlus then true else false
  let b₂₃:=xChartIdx c (eTrivS2To a b c b₁ e).2
  (b₁,b₂₃.1,b₂₃.2)
lemma mem_eChart_eChartIdx (a b c : ℤ) (e : ESpace a b c) :
    e∈(eChart a b c (eChartIdx a b c e).1 (eChartIdx a b c e).2.1 (eChartIdx a b c e).2.2).source:=by
  let b₁:=(eChartIdx a b c e).1
  have hb₁ : projES2 a b c e∈s2Open b₁:=by
    change projES2 a b c e∈s2Open (if projES2 a b c e∈UPlus then true else false)
    split_ifs with h
    · exact h
    · have hu : projES2 a b c e∈UPlus ∪ UMinus:=by rw [UPlus_union_UMinus];exact Set.mem_univ _
      exact hu.resolve_left h
  have hb₂₃ : (eTrivS2To a b c b₁ e).2∈(xChart c (eChartIdx a b c e).2.1 (eChartIdx a b c e).2.2).source :=
    mem_xChart_xChartIdx c (eTrivS2To a b c b₁ e).2
  exact ⟨hb₁,by rw [eTrivS2To_fst];exact hb₁,hb₂₃⟩
instance (a b c : ℤ) : ChartedSpace (EuclideanSpace ℝ (Fin 6)) (ESpace a b c) where
  atlas:=Set.range (fun idx : Bool × Bool × Bool=>eChart a b c idx.1 idx.2.1 idx.2.2)
  chartAt e:=eChart a b c (eChartIdx a b c e).1 (eChartIdx a b c e).2.1 (eChartIdx a b c e).2.2
  mem_chart_source e:=mem_eChart_eChartIdx a b c e
  chart_mem_atlas e:=Set.mem_range_self (eChartIdx a b c e)
private def pOfE (b₁ : Bool) (v : EuclideanSpace ℝ (Fin 6)) : S2Type :=
  (s2Chart b₁).symm (r2ProdR4ToR6.symm v).1
private def ηOfE (c : ℤ) (b₂ b₃ : Bool) (v : EuclideanSpace ℝ (Fin 6)) : XSpace c :=
  (xChart c b₂ b₃).symm (r2ProdR4ToR6.symm v).2
private lemma contMDiff_pOfE (b₁ : Bool) : ContMDiff (𝓡 6) (𝓡 2) ∞ (pOfE b₁):=by
  have h1 : ContMDiff (𝓡 2) (𝓡 2) ∞ (s2Chart b₁).symm:=by
    rw [← contMDiffOn_univ,← s2Chart_target b₁]
    exact contMDiffOn_symm_of_mem_maximalAtlas (s2Chart_mem_maximalAtlas b₁)
  let L1 : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ _ _).comp r2ProdR4ToR6.symm.toContinuousLinearMap
  exact h1.comp L1.contDiff.contMDiff
private lemma contMDiff_ηOfE (c : ℤ) (b₂ b₃ : Bool) : ContMDiff (𝓡 6) (𝓡 4) ∞ (ηOfE c b₂ b₃):=by
  have hch : xChart c b₂ b₃∈IsManifold.maximalAtlas (𝓡 4) ∞ (XSpace c) :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self (b₂,b₃))
  have h1 : ContMDiff (𝓡 4) (𝓡 4) ∞ (xChart c b₂ b₃).symm:=by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_symm_of_mem_maximalAtlas hch
  let L2 : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.snd ℝ _ _).comp r2ProdR4ToR6.symm.toContinuousLinearMap
  exact h1.comp L2.contDiff.contMDiff
private lemma pOfE_mem (b₁ : Bool) (v : EuclideanSpace ℝ (Fin 6)) : pOfE b₁ v∈s2Open b₁:=by
  rw [← s2Chart_source b₁]
  exact (s2Chart b₁).map_target (by rw [s2Chart_target b₁];exact Set.mem_univ _)
private lemma eChart_symm_eq (a b c : ℤ) (b₁ b₂ b₃ : Bool) (v : EuclideanSpace ℝ (Fin 6)) :
    (eChart a b c b₁ b₂ b₃).symm v=eTrivS2Inv a b c b₁ (pOfE b₁ v,ηOfE c b₂ b₃ v):=rfl
private lemma projES2_eChart_symm (a b c : ℤ) (b₁ b₂ b₃ : Bool) (v : EuclideanSpace ℝ (Fin 6)) :
    projES2 a b c ((eChart a b c b₁ b₂ b₃).symm v)=pOfE b₁ v:=by
  rw [eChart_symm_eq,← eTrivS2To_fst a b c b₁,eTrivS2To_eTrivS2Inv a b c b₁ _ (pOfE_mem b₁ v)]
private lemma contMDiff_r2ProdR4ToR6 : ContMDiff ((𝓡 2).prod (𝓡 4)) (𝓡 6) ∞ r2ProdR4ToR6 :=
  MO20971.Ehresmann.contDiff_to_contMDiff_of_refl
    (MO20971.Ehresmann.extChartAt_prod_refl (extChartAt_model_space_eq_id ℝ) (extChartAt_model_space_eq_id ℝ))
    (extChartAt_model_space_eq_id ℝ) r2ProdR4ToR6.contDiff
lemma contDiffOn_eChart_trans (a b c : ℤ) (b₁ b₂ b₃ c₁ c₂ c₃ : Bool) :
    ContDiffOn ℝ ∞ (eChart a b c c₁ c₂ c₃∘(eChart a b c b₁ b₂ b₃).symm)
      ((eChart a b c b₁ b₂ b₃).symm ⁻¹' (eChart a b c c₁ c₂ c₃).source):=by
  let S : Set (EuclideanSpace ℝ (Fin 6)) :=
    (eChart a b c b₁ b₂ b₃).symm ⁻¹' (eChart a b c c₁ c₂ c₃).source
  have hS_p : ∀ v∈S,pOfE b₁ v∈s2Open c₁:=fun v hv=>by
    have hmem : projES2 a b c ((eChart a b c b₁ b₂ b₃).symm v)∈s2Open c₁:=hv.1
    rwa [projES2_eChart_symm] at hmem
  have hS_η : ∀ v∈S,actX a b c (cocycleBool b₁ c₁ (pOfE b₁ v))⁻¹ (ηOfE c b₂ b₃ v) ∈
      (xChart c c₂ c₃).source:=fun v hv=>by
    have hmem : eTrivS2To a b c c₁ ((eChart a b c b₁ b₂ b₃).symm v) ∈
        s2Open c₁ ×ˢ (xChart c c₂ c₃).source:=hv.2
    rw [eChart_symm_eq,eTrivS2To_eTrivS2Inv_trans a b c b₁ c₁ _ (pOfE_mem b₁ v) (hS_p v hv)] at hmem
    exact hmem.2
  have hcoc_sm : ContMDiffOn (𝓡 6) (𝓡 1) ∞ (fun v=>(cocycleBool b₁ c₁ (pOfE b₁ v))⁻¹) S :=
    contMDiff_circle_inv.comp_contMDiffOn
      ((contMDiffOn_cocycleBool b₁ c₁).comp (contMDiff_pOfE b₁).contMDiffOn
        (fun v hv=>⟨pOfE_mem b₁ v,hS_p v hv⟩))
  have hηTrans_sm : ContMDiffOn (𝓡 6) (𝓡 4) ∞
      (fun v=>actX a b c (cocycleBool b₁ c₁ (pOfE b₁ v))⁻¹ (ηOfE c b₂ b₃ v)) S :=
    contMDiffOn_actX a b c hcoc_sm (contMDiff_ηOfE c b₂ b₃).contMDiffOn
  have hc1_sm : ContMDiffOn (𝓡 6) (𝓡 2) ∞ (fun v=>s2Chart c₁ (pOfE b₁ v)) S :=
    (contMDiffOn_of_mem_maximalAtlas (s2Chart_mem_maximalAtlas c₁)).comp (contMDiff_pOfE b₁).contMDiffOn
      (fun v hv=>by rw [s2Chart_source];exact hS_p v hv)
  have hch_c : xChart c c₂ c₃∈IsManifold.maximalAtlas (𝓡 4) ∞ (XSpace c) :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self (c₂,c₃))
  have hc2_sm : ContMDiffOn (𝓡 6) (𝓡 4) ∞
      (fun v=>xChart c c₂ c₃ (actX a b c (cocycleBool b₁ c₁ (pOfE b₁ v))⁻¹ (ηOfE c b₂ b₃ v))) S :=
    (contMDiffOn_of_mem_maximalAtlas hch_c).comp hηTrans_sm hS_η
  have hmd : ContMDiffOn (𝓡 6) (𝓡 6) ∞
      (fun v=>r2ProdR4ToR6 (s2Chart c₁ (pOfE b₁ v),
        xChart c c₂ c₃ (actX a b c (cocycleBool b₁ c₁ (pOfE b₁ v))⁻¹ (ηOfE c b₂ b₃ v)))) S :=
    contMDiff_r2ProdR4ToR6.comp_contMDiffOn (hc1_sm.prodMk hc2_sm)
  have hcongr : ContMDiffOn (𝓡 6) (𝓡 6) ∞ (eChart a b c c₁ c₂ c₃∘(eChart a b c b₁ b₂ b₃).symm) S:=by
    refine hmd.congr fun v hv=>?_
    rw [Function.comp_apply,eChart_apply,eChart_symm_eq,
      eTrivS2To_eTrivS2Inv_trans a b c b₁ c₁ _ (pOfE_mem b₁ v) (hS_p v hv)]
  exact contMDiffOn_iff_contDiffOn.mp hcongr
instance (a b c : ℤ) : IsManifold (𝓡 6) ∞ (ESpace a b c) where
  compatible:=by
    rintro e₁ e₂ ⟨⟨b₁,b₂,b₃⟩,rfl⟩ ⟨⟨c₁,c₂,c₃⟩,rfl⟩
    have h1:=contDiffOn_eChart_trans a b c b₁ b₂ b₃ c₁ c₂ c₃
    have h2:=contDiffOn_eChart_trans a b c c₁ c₂ c₃ b₁ b₂ b₃
    exact ⟨by simpa [contDiffPregroupoid,OpenPartialHomeomorph.trans_source,
              OpenPartialHomeomorph.symm_source,eChart_target] using h1,
           by simpa [contDiffPregroupoid,OpenPartialHomeomorph.trans_target,
              OpenPartialHomeomorph.symm_target,eChart_target] using h2⟩
def EManifold (a b c : ℤ) : ClosedManifold :=
  { dim:=6
    space:=ESpace a b c
    smooth:=inferInstance
    hausdorff:=inferInstance
    countableBase:=inferInstance
    compact:=inferInstance }
lemma contMDiffOn_eTrivS2To (a b c : ℤ) (b₁ : Bool) :
    ContMDiffOn (𝓡 6) ((𝓡 2).prod (𝓡 4)) ∞ (eTrivS2To a b c b₁) (eOpenS2 a b c b₁):=by
  intro e he
  obtain ⟨⟨c₁,c₂,c₃⟩,hec⟩:=exists_eChart_mem a b c e
  have hopen : IsOpen ((eChart a b c c₁ c₂ c₃).source ∩ eOpenS2 a b c b₁) :=
    (eChart a b c c₁ c₂ c₃).open_source.inter (isOpen_eOpenS2 a b c b₁)
  let V : Set (EuclideanSpace ℝ (Fin 6)):=(eChart a b c c₁ c₂ c₃).symm ⁻¹' eOpenS2 a b c b₁
  have hV_open : IsOpen V:=(isOpen_eOpenS2 a b c b₁).preimage (by
    rw [← continuousOn_univ];exact (eChart a b c c₁ c₂ c₃).continuousOn_symm)
  have hVp : ∀ v∈V,pOfE c₁ v∈s2Open b₁:=fun v hv=>by
    have hmem : projES2 a b c ((eChart a b c c₁ c₂ c₃).symm v)∈s2Open b₁:=hv
    rwa [projES2_eChart_symm] at hmem
  have hcoc_sm : ContMDiffOn (𝓡 6) (𝓡 1) ∞ (fun v=>(cocycleBool c₁ b₁ (pOfE c₁ v))⁻¹) V :=
    contMDiff_circle_inv.comp_contMDiffOn
      ((contMDiffOn_cocycleBool c₁ b₁).comp (contMDiff_pOfE c₁).contMDiffOn
        (fun v hv=>⟨pOfE_mem c₁ v,hVp v hv⟩))
  have hloc_sm : ContMDiffOn (𝓡 6) ((𝓡 2).prod (𝓡 4)) ∞
      (fun v=>(pOfE c₁ v,actX a b c (cocycleBool c₁ b₁ (pOfE c₁ v))⁻¹ (ηOfE c c₂ c₃ v))) V :=
    (contMDiff_pOfE c₁).contMDiffOn.prodMk
      (contMDiffOn_actX a b c hcoc_sm (contMDiff_ηOfE c c₂ c₃).contMDiffOn)
  have hch_mem : eChart a b c c₁ c₂ c₃∈IsManifold.maximalAtlas (𝓡 6) ∞ (ESpace a b c) :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self (c₁,c₂,c₃))
  have hcomp_at : ContMDiffAt (𝓡 6) ((𝓡 2).prod (𝓡 4)) ∞
      (fun w=>(pOfE c₁ (eChart a b c c₁ c₂ c₃ w),
        actX a b c (cocycleBool c₁ b₁ (pOfE c₁ (eChart a b c c₁ c₂ c₃ w)))⁻¹
          (ηOfE c c₂ c₃ (eChart a b c c₁ c₂ c₃ w)))) e :=
    (hloc_sm.contMDiffAt (hV_open.mem_nhds (by
      show (eChart a b c c₁ c₂ c₃).symm (eChart a b c c₁ c₂ c₃ e)∈eOpenS2 a b c b₁
      rw [(eChart a b c c₁ c₂ c₃).left_inv hec];exact he))).comp e
      ((contMDiffOn_of_mem_maximalAtlas hch_mem).contMDiffAt ((eChart a b c c₁ c₂ c₃).open_source.mem_nhds hec))
  have hev : ∀ᶠ w in nhds e,eTrivS2To a b c b₁ w =
      (pOfE c₁ (eChart a b c c₁ c₂ c₃ w),
        actX a b c (cocycleBool c₁ b₁ (pOfE c₁ (eChart a b c c₁ c₂ c₃ w)))⁻¹
          (ηOfE c c₂ c₃ (eChart a b c c₁ c₂ c₃ w))):=by
    filter_upwards [hopen.mem_nhds ⟨hec,he⟩] with w hw
    have hinv : eTrivS2Inv a b c c₁ (pOfE c₁ (eChart a b c c₁ c₂ c₃ w),ηOfE c c₂ c₃ (eChart a b c c₁ c₂ c₃ w))=w:=by
      rw [← eChart_symm_eq];exact (eChart a b c c₁ c₂ c₃).left_inv hw.1
    have hp_b : pOfE c₁ (eChart a b c c₁ c₂ c₃ w)∈s2Open b₁:=by
      have hpr : projES2 a b c w=pOfE c₁ (eChart a b c c₁ c₂ c₃ w):=by
        conv_lhs=>rw [← (eChart a b c c₁ c₂ c₃).left_inv hw.1]
        exact projES2_eChart_symm a b c c₁ c₂ c₃ _
      rw [← hpr];exact hw.2
    conv_lhs=>rw [← hinv]
    exact eTrivS2To_eTrivS2Inv_trans a b c c₁ b₁ _ (pOfE_mem c₁ _) hp_b
  exact (hcomp_at.congr_of_eventuallyEq hev).contMDiffWithinAt
lemma contMDiffOn_eTrivS2Inv (a b c : ℤ) (b₁ : Bool) :
    ContMDiffOn ((𝓡 2).prod (𝓡 4)) (𝓡 6) ∞ (eTrivS2Inv a b c b₁) (s2Open b₁ ×ˢ Set.univ):=by
  intro pη hpη
  obtain ⟨⟨b₂,b₃⟩,hη⟩:=exists_xChart_mem c pη.2
  have hopen : IsOpen (s2Open b₁ ×ˢ (xChart c b₂ b₃).source) :=
    (isOpen_s2Open b₁).prod (xChart c b₂ b₃).open_source
  have hch_mem : eChart a b c b₁ b₂ b₃∈IsManifold.maximalAtlas (𝓡 6) ∞ (ESpace a b c) :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self (b₁,b₂,b₃))
  have hsymm : ContMDiff (𝓡 6) (𝓡 6) ∞ (eChart a b c b₁ b₂ b₃).symm:=by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_symm_of_mem_maximalAtlas hch_mem
  have hr246 : ContMDiff ((𝓡 2).prod (𝓡 4)) (𝓡 6) ∞ r2ProdR4ToR6 :=
    MO20971.Ehresmann.contDiff_to_contMDiff_of_refl
      (MO20971.Ehresmann.extChartAt_prod_refl (extChartAt_model_space_eq_id ℝ) (extChartAt_model_space_eq_id ℝ))
      (extChartAt_model_space_eq_id ℝ) r2ProdR4ToR6.contDiff
  have hxch_mem : xChart c b₂ b₃∈IsManifold.maximalAtlas (𝓡 4) ∞ (XSpace c) :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self (b₂,b₃))
  have hc_prod : ContMDiffOn ((𝓡 2).prod (𝓡 4)) ((𝓡 2).prod (𝓡 4)) ∞
      (fun r : S2Type × XSpace c=>(s2Chart b₁ r.1,xChart c b₂ b₃ r.2))
      (s2Open b₁ ×ˢ (xChart c b₂ b₃).source) :=
    ((contMDiffOn_of_mem_maximalAtlas (s2Chart_mem_maximalAtlas b₁)).mono (by rw [s2Chart_source])).prodMap
      (contMDiffOn_of_mem_maximalAtlas hxch_mem)
  have hcomp : ContMDiffOn ((𝓡 2).prod (𝓡 4)) (𝓡 6) ∞
      (fun r : S2Type × XSpace c=>(eChart a b c b₁ b₂ b₃).symm (r2ProdR4ToR6 (s2Chart b₁ r.1,xChart c b₂ b₃ r.2)))
      (s2Open b₁ ×ˢ (xChart c b₂ b₃).source) :=
    hsymm.comp_contMDiffOn (hr246.comp_contMDiffOn hc_prod)
  have hcongr : ∀ r∈s2Open b₁ ×ˢ (xChart c b₂ b₃).source,
      eTrivS2Inv a b c b₁ r=(eChart a b c b₁ b₂ b₃).symm (r2ProdR4ToR6 (s2Chart b₁ r.1,xChart c b₂ b₃ r.2)):=by
    intro r hr
    show eTrivS2Inv a b c b₁ r=eTrivS2Inv a b c b₁
      ((s2Chart b₁).symm (r2ProdR4ToR6.symm (r2ProdR4ToR6 (s2Chart b₁ r.1,xChart c b₂ b₃ r.2))).1,
       (xChart c b₂ b₃).symm (r2ProdR4ToR6.symm (r2ProdR4ToR6 (s2Chart b₁ r.1,xChart c b₂ b₃ r.2))).2)
    rw [r2ProdR4ToR6.symm_apply_apply,(s2Chart b₁).left_inv (by rw [s2Chart_source];exact hr.1),
      (xChart c b₂ b₃).left_inv hr.2]
  exact ((hcomp.congr hcongr).contMDiffAt (hopen.mem_nhds ⟨hpη.1,hη⟩)).contMDiffWithinAt
def eBundleS2Chart (a b c : ℤ) (b₁ : Bool) :
    PartialDiffeomorph (𝓡 6) ((𝓡 2).prod (𝓡 4)) (ESpace a b c) (S2Type × XSpace c) ∞ :=
  { toFun:=eTrivS2To a b c b₁
    invFun:=eTrivS2Inv a b c b₁
    source:=eOpenS2 a b c b₁
    target:=s2Open b₁ ×ˢ Set.univ
    map_source':=fun e he=>⟨by rw [eTrivS2To_fst];exact he,Set.mem_univ _⟩
    map_target':=fun pη hpη=>by
      show projES2 a b c (eTrivS2Inv a b c b₁ (pη.1,pη.2))∈s2Open b₁
      rw [← eTrivS2To_fst a b c b₁,eTrivS2To_eTrivS2Inv a b c b₁ pη.2 hpη.1];exact hpη.1
    left_inv':=fun _ he=>eTrivS2Inv_eTrivS2To a b c b₁ he
    right_inv':=fun pη hpη=>eTrivS2To_eTrivS2Inv a b c b₁ pη.2 hpη.1
    open_source:=isOpen_eOpenS2 a b c b₁
    open_target:=(isOpen_s2Open b₁).prod isOpen_univ
    contMDiffOn_toFun:=contMDiffOn_eTrivS2To a b c b₁
    contMDiffOn_invFun:=contMDiffOn_eTrivS2Inv a b c b₁ }
lemma circleStructure_projES2 (a b c : ℤ) :
    CircleStructure (XManifold c) (EManifold a b c) S2 (projX a∘projEX a b c):=by
  let idx : S2.space → Bool:=fun p=>if (p : S2Type)∈UPlus then true else false
  have hcov : ∀ p : S2.space,(p : S2Type)∈s2Open (idx p):=fun p=>by
    change (p : S2Type)∈s2Open (if (p : S2Type)∈UPlus then true else false)
    split_ifs with h
    · exact h
    · have hu : (p : S2Type)∈UPlus ∪ UMinus:=by rw [UPlus_union_UMinus];exact Set.mem_univ _
      exact hu.resolve_left h
  let A : BundleAtlas (XManifold c) (EManifold a b c) S2 (projX a∘projEX a b c) :=
    { onto:=surjective_projES2 a b c
      U:=fun p=>s2Open (idx p)
      isOpen:=fun p=>isOpen_s2Open (idx p)
      covers:=hcov
      chart:=fun p=>eBundleS2Chart a b c (idx p)
      source:=fun _=>rfl
      target:=fun _=>rfl
      overBase:=fun p e _=>eTrivS2To_fst a b c (idx p) e }
  refine ⟨A,actX a b c,fun p₁ p₂ t=>(cocycleBool (idx p₁) (idx p₂) t)⁻¹,
    contMDiff_actX a b c,actX_one a b c,actX_mul a b c,?_,?_,?_⟩
  · intro p₁ p₂
    exact contMDiff_circle_inv.comp_contMDiffOn (contMDiffOn_cocycleBool (idx p₁) (idx p₂))
  · intro p₁ p₂ p₃ t _ _ _
    dsimp only
    rw [cocycleBool_trans (idx p₁) (idx p₂) (idx p₃) t,mul_inv,mul_comm]
  · intro p₁ p₂ e h1 h2
    let e' : ESpace a b c:=e
    have hinv:=eTrivS2Inv_eTrivS2To a b c (idx p₁) (e:=e') h1
    have htr:=eTrivS2To_eTrivS2Inv_trans a b c (idx p₁) (idx p₂)
      (p:=(eTrivS2To a b c (idx p₁) e').1) (eTrivS2To a b c (idx p₁) e').2
      (by rw [eTrivS2To_fst];exact h1) (by rw [eTrivS2To_fst];exact h2)
    rw [Prod.mk.eta,hinv,eTrivS2To_fst] at htr
    exact congrArg Prod.snd htr
lemma contMDiff_qE (a b c : ℤ) :
    ContMDiff ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 6) ∞ (qE a b c):=by
  intro x
  obtain ⟨b₁,hb₁⟩:=exists_s2Open_mem (hopf x.1)
  have hopen : IsOpen ((hopf ⁻¹' s2Open b₁) ×ˢ (Set.univ : Set (S3 × S3))) :=
    ((isOpen_s2Open b₁).preimage contMDiff_hopf.continuous).prod isOpen_univ
  let f : S3 × S3 × S3 → S2Type × XSpace c :=
    fun y=>(hopf y.1,qX c (rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ a) y.2.1,
      rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ b) y.2.2))
  have hf_sm : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) ((𝓡 2).prod (𝓡 4)) ∞ f
      ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ):=by
    have h1 : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 2) ∞ (fun y : S3 × S3 × S3=>hopf y.1)
        ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
      (contMDiff_hopf.comp contMDiff_fst).contMDiffOn
    have hg : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 1) ∞
        (fun y : S3 × S3 × S3=>(gaugeBool b₁ y.1)⁻¹) ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
      contMDiff_circle_inv.comp_contMDiffOn
        ((contMDiffOn_gaugeBool b₁).comp contMDiffOn_fst (fun _ hy=>hy.1))
    have hga : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 1) ∞
        (fun y : S3 × S3 × S3=>(gaugeBool b₁ y.1)⁻¹ ^ a) ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
      (contMDiff_circle_zpow a).comp_contMDiffOn hg
    have hgb : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 1) ∞
        (fun y : S3 × S3 × S3=>(gaugeBool b₁ y.1)⁻¹ ^ b) ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
      (contMDiff_circle_zpow b).comp_contMDiffOn hg
    have hx2 : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞
        (fun y : S3 × S3 × S3=>rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ a) y.2.1)
        ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
      contMDiff_rotS3.comp_contMDiffOn
        ((contMDiffOn_const.prodMk hga).prodMk (contMDiff_fst.comp contMDiff_snd).contMDiffOn)
    have hx3 : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞
        (fun y : S3 × S3 × S3=>rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ b) y.2.2)
        ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
      contMDiff_rotS3.comp_contMDiffOn
        ((contMDiffOn_const.prodMk hgb).prodMk (contMDiff_snd.comp contMDiff_snd).contMDiffOn)
    have h2 : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 4) ∞
        (fun y : S3 × S3 × S3=>qX c (rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ a) y.2.1,
          rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ b) y.2.2))
        ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
      (contMDiff_qX c).comp_contMDiffOn (hx2.prodMk hx3)
    exact h1.prodMk h2
  have hcomp : ContMDiffOn ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 6) ∞ (fun y=>eTrivS2Inv a b c b₁ (f y))
      ((hopf ⁻¹' s2Open b₁) ×ˢ Set.univ) :=
    (contMDiffOn_eTrivS2Inv a b c b₁).comp hf_sm (fun _ hy=>⟨hy.1,Set.mem_univ _⟩)
  have hcongr : ∀ y∈(hopf ⁻¹' s2Open b₁) ×ˢ (Set.univ : Set (S3 × S3)),
      eTrivS2Inv a b c b₁ (f y)=qE a b c y:=by
    intro y hy
    have h1 : f y=eTrivS2To a b c b₁ (qE a b c y):=(eTrivS2To_qE_of_mem a b c b₁ hy.1).symm
    rw [h1]
    exact eTrivS2Inv_eTrivS2To a b c b₁ hy.1
  exact (hcomp.congr (fun y hy=>(hcongr y hy).symm)).contMDiffAt (hopen.mem_nhds ⟨hb₁,Set.mem_univ _⟩)
abbrev E9:=EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
abbrev H9:=ModelProd (EuclideanSpace ℝ (Fin 3))
  (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
abbrev F3:=EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
abbrev HF3:=ModelProd (EuclideanSpace ℝ (Fin 1))
  (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
abbrev I9 : ModelWithCorners ℝ E9 H9:=(𝓡 3).prod ((𝓡 3).prod (𝓡 3))
abbrev IT3 : ModelWithCorners ℝ F3 HF3:=(𝓡 1).prod ((𝓡 1).prod (𝓡 1))
def equiv9 : E9 ≃L[ℝ] (EuclideanSpace ℝ (Fin 6) × F3) :=
  { toFun:=fun p =>
      (WithLp.toLp 2 ![p.1 0,p.1 1,p.1 2,p.2.1 0,p.2.1 1,p.2.1 2],
       (WithLp.toLp 2 ![p.2.2 0],WithLp.toLp 2 ![p.2.2 1],WithLp.toLp 2 ![p.2.2 2]))
    invFun:=fun q =>
      (WithLp.toLp 2 ![q.1 0,q.1 1,q.1 2],
       WithLp.toLp 2 ![q.1 3,q.1 4,q.1 5],
       WithLp.toLp 2 ![q.2.1 0,q.2.2.1 0,q.2.2.2 0])
    left_inv:=fun p=>by
      refine Prod.ext (by ext i;fin_cases i<;>rfl) (Prod.ext (by ext i;fin_cases i<;>rfl) (by ext i;fin_cases i<;>rfl))
    right_inv:=fun q=>by
      refine Prod.ext (by ext i;fin_cases i<;>rfl)
        (Prod.ext (by ext i;fin_cases i;rfl) (Prod.ext (by ext i;fin_cases i;rfl) (by ext i;fin_cases i;rfl)))
    map_add':=fun p q=>by
      refine Prod.ext (by ext i;fin_cases i<;>simp)
        (Prod.ext (by ext i;fin_cases i;simp) (Prod.ext (by ext i;fin_cases i;simp) (by ext i;fin_cases i;simp)))
    map_smul':=fun r p=>by
      refine Prod.ext (by ext i;fin_cases i<;>simp)
        (Prod.ext (by ext i;fin_cases i;simp) (Prod.ext (by ext i;fin_cases i;simp) (by ext i;fin_cases i;simp)))
    continuous_toFun:=by
      refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 6=>ℝ)).comp ?_
        rw [continuous_pi_iff];intro i;fin_cases i
        · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
        · exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst
        · exact (PiLp.continuous_apply 2 _ 2).comp continuous_fst
        · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp continuous_snd)
        · exact (PiLp.continuous_apply 2 _ 1).comp (continuous_fst.comp continuous_snd)
        · exact (PiLp.continuous_apply 2 _ 2).comp (continuous_fst.comp continuous_snd)
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 1=>ℝ)).comp ?_
        rw [continuous_pi_iff];intro i;fin_cases i
        exact (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp continuous_snd)
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 1=>ℝ)).comp ?_
        rw [continuous_pi_iff];intro i;fin_cases i
        exact (PiLp.continuous_apply 2 _ 1).comp (continuous_snd.comp continuous_snd)
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 1=>ℝ)).comp ?_
        rw [continuous_pi_iff];intro i;fin_cases i
        exact (PiLp.continuous_apply 2 _ 2).comp (continuous_snd.comp continuous_snd)
    continuous_invFun:=by
      refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp ?_
        rw [continuous_pi_iff];intro i;fin_cases i
        · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
        · exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst
        · exact (PiLp.continuous_apply 2 _ 2).comp continuous_fst
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp ?_
        rw [continuous_pi_iff];intro i;fin_cases i
        · exact (PiLp.continuous_apply 2 _ 3).comp continuous_fst
        · exact (PiLp.continuous_apply 2 _ 4).comp continuous_fst
        · exact (PiLp.continuous_apply 2 _ 5).comp continuous_fst
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp ?_
        rw [continuous_pi_iff];intro i;fin_cases i
        · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp continuous_snd)
        · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
        · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)) }
lemma extChartAt_I9_self (v : H9) : extChartAt I9 v=PartialEquiv.refl E9:=by
  change (OpenPartialHomeomorph.refl H9).extend I9=PartialEquiv.refl E9
  exact PartialEquiv.ext (fun _=>rfl) (fun _=>rfl) (by simp)
lemma mem_maximalAtlas_I9 (ch : OpenPartialHomeomorph (S3 × S3 × S3) H9)
    (h1 : ContMDiffOn I9 I9 ∞ ch ch.source)
    (h2 : ContMDiffOn I9 I9 ∞ ch.symm ch.target) :
    ch∈IsManifold.maximalAtlas I9 ∞ (S3 × S3 × S3):=by
  have hmd_to_cd : ∀ {f : H9 → H9} {s : Set H9},ContMDiffOn I9 I9 ∞ f s →
      ContDiffOn ℝ ∞ (I9∘f∘I9.symm) (I9.symm ⁻¹' s ∩ Set.range I9):=by
    intro f s hf x hx
    have h:=(contMDiffWithinAt_iff.mp (hf (I9.symm x) hx.1)).2
    rw [extChartAt_I9_self,extChartAt_I9_self] at h
    exact h
  rw [IsManifold.mem_maximalAtlas_iff]
  intro c hc
  have hc_md : ContMDiffOn I9 I9 ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hc_symm_md : ContMDiffOn I9 I9 ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hcomp1:=hmd_to_cd (hc_md.comp (h2.mono inter_subset_left) fun _ hv=>hv.2)
  have hcomp2:=hmd_to_cd (h1.comp (hc_symm_md.mono inter_subset_left) fun _ hv=>hv.2)
  have hmem1 : ch.symm.trans c∈contDiffGroupoid ∞ I9 :=
    ⟨by simpa [contDiffPregroupoid,OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.symm_source] using hcomp1,
     by simpa [contDiffPregroupoid,OpenPartialHomeomorph.trans_target,
          OpenPartialHomeomorph.symm_target] using hcomp2⟩
  have hmem2 : c.symm.trans ch∈contDiffGroupoid ∞ I9 :=
    ⟨by simpa [contDiffPregroupoid,OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.symm_source] using hcomp2,
     by simpa [contDiffPregroupoid,OpenPartialHomeomorph.trans_target,
          OpenPartialHomeomorph.symm_target] using hcomp1⟩
  exact ⟨hmem1,hmem2⟩
private def toT3 (a b c : ℤ) (b₁ b₂ b₃ : Bool) (y : S3 × S3 × S3) :
    ESpace a b c × (Circle × Circle × Circle) :=
  let u₁:=gaugeBool b₁ y.1
  let y₂':=rotS3 1 (u₁⁻¹ ^ a) y.2.1
  let u₂:=gaugeBool b₂ y₂'
  let y₃'':=rotS3 1 (u₂⁻¹ ^ c) (rotS3 1 (u₁⁻¹ ^ b) y.2.2)
  let u₃:=gaugeBool b₃ y₃''
  (qE a b c y,(u₁,u₂,u₃))
private def invT3 (a b c : ℤ) (b₁ b₂ b₃ : Bool) (p : ESpace a b c × (Circle × Circle × Circle)) :
    S3 × S3 × S3 :=
  let e:=p.1
  let u₁:=p.2.1
  let u₂:=p.2.2.1
  let u₃:=p.2.2.2
  let p₁:=(eTrivS2To a b c b₁ e).1
  let η:=(eTrivS2To a b c b₁ e).2
  let p₂:=(xTrivTo c b₂ η).1
  let p₃:=(xTrivTo c b₂ η).2
  (rotS3 u₁ u₁ (secBool b₁ p₁),
   rotS3 u₂ (u₁ ^ a * u₂) (secBool b₂ p₂),
   rotS3 u₃ (u₁ ^ b * u₂ ^ c * u₃) (secBool b₃ p₃))
private lemma mem_preimage_eChart_hopf (a b c : ℤ) (b₁ b₂ b₃ : Bool) {y : S3 × S3 × S3}
    (hy : qE a b c y∈(eChart a b c b₁ b₂ b₃).source) :
    hopf y.1∈s2Open b₁ ∧
    hopf (rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ a) y.2.1)∈s2Open b₂ ∧
    hopf (rotS3 1 ((gaugeBool b₂ (rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ a) y.2.1))⁻¹ ^ c)
      (rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ b) y.2.2))∈s2Open b₃:=by
  have h1 : hopf y.1∈s2Open b₁:=hy.1
  set u₁:=gaugeBool b₁ y.1
  set y₂':=rotS3 1 (u₁⁻¹ ^ a) y.2.1
  set y₃':=rotS3 1 (u₁⁻¹ ^ b) y.2.2
  have hetr : eTrivS2To a b c b₁ (qE a b c y)=(hopf y.1,qX c (y₂',y₃')) :=
    eTrivS2To_qE_of_mem a b c b₁ h1
  have hmem : qX c (y₂',y₃')∈(xChart c b₂ b₃).source:=by
    have h22 : (eTrivS2To a b c b₁ (qE a b c y)).2∈(xChart c b₂ b₃).source:=hy.2.2
    rw [hetr] at h22;exact h22
  have h2 : hopf y₂'∈s2Open b₂:=hmem.1
  set u₂:=gaugeBool b₂ y₂'
  set y₃'':=rotS3 1 (u₂⁻¹ ^ c) y₃'
  have h3 : hopf y₃''∈s2Open b₃:=by
    have htr2:=xTrivTo_qX_of_mem c b₂ (x:=(y₂',y₃')) h2
    have hm2 : (xTrivTo c b₂ (qX c (y₂',y₃'))).2∈s2Open b₃:=hmem.2.2
    rw [htr2] at hm2
    have hh3 : hopf y₃''=rotS2 (u₂⁻¹ ^ c) (hopf y₃'):=by
      have:=hopf_rotS3 (1 : Circle) (u₂⁻¹ ^ c) y₃';rwa [mul_one] at this
    rwa [hh3]
  exact ⟨h1,h2,h3⟩
private lemma qE_invT3 (a b c : ℤ) (b₁ b₂ b₃ : Bool)
    {p : ESpace a b c × (Circle × Circle × Circle)}
    (he : p.1∈(eChart a b c b₁ b₂ b₃).source) :
    qE a b c (invT3 a b c b₁ b₂ b₃ p)=p.1:=by
  let u₁:=p.2.1;let u₂:=p.2.2.1;let u₃:=p.2.2.2
  let p₁:=(eTrivS2To a b c b₁ p.1).1
  let η:=(eTrivS2To a b c b₁ p.1).2
  let p₂:=(xTrivTo c b₂ η).1
  let p₃:=(xTrivTo c b₂ η).2
  have hq_eq : qE a b c (invT3 a b c b₁ b₂ b₃ p)=qE a b c (secBool b₁ p₁,secBool b₂ p₂,secBool b₃ p₃):=by
    rw [qE_eq_iff]
    refine ⟨u₁⁻¹,u₂⁻¹,u₃⁻¹,?_,?_,?_⟩
    · dsimp only [invT3]
      rw [rotated_iff_eq_rotS3,← rotS3_mul,inv_mul_cancel,rotS3_one]
    · dsimp only [invT3]
      rw [rotated_iff_eq_rotS3,← rotS3_mul,inv_mul_cancel]
      have hm : (u₁⁻¹) ^ a * u₂⁻¹ * (u₁ ^ a * u₂)=1:=by
        rw [inv_zpow,mul_assoc (u₁ ^ a)⁻¹,mul_left_comm u₂⁻¹,← mul_assoc,inv_mul_cancel,
          inv_mul_cancel,one_mul]
      rw [hm,rotS3_one]
    · dsimp only [invT3]
      rw [rotated_iff_eq_rotS3,← rotS3_mul,inv_mul_cancel]
      have hm : (u₁⁻¹) ^ b * (u₂⁻¹) ^ c * u₃⁻¹ * (u₁ ^ b * u₂ ^ c * u₃)=1:=by
        rw [inv_zpow,inv_zpow]
        calc (u₁ ^ b)⁻¹ * (u₂ ^ c)⁻¹ * u₃⁻¹ * (u₁ ^ b * u₂ ^ c * u₃)
            = ((u₁ ^ b)⁻¹ * u₁ ^ b) * ((u₂ ^ c)⁻¹ * u₂ ^ c) * (u₃⁻¹ * u₃):=by
                simp only [mul_assoc];ac_rfl
          _=1:=by rw [inv_mul_cancel,inv_mul_cancel,inv_mul_cancel,one_mul,one_mul]
      rw [hm,rotS3_one]
  have hη_eq : qX c (secBool b₂ p₂,secBool b₃ p₃)=η:=by
    rw [← xTrivInv_eq_secBool c b₂ b₃ he.2.2.2.2,Prod.mk.eta,xTrivInv_xTrivTo c b₂ he.2.2.1]
  rw [hq_eq,← eTrivS2Inv_qX a b c b₁ p₁,hη_eq]
  exact eTrivS2Inv_eTrivS2To a b c b₁ he.1
private lemma invT3_toT3 (a b c : ℤ) (b₁ b₂ b₃ : Bool) {y : S3 × S3 × S3}
    (hy : qE a b c y∈(eChart a b c b₁ b₂ b₃).source) :
    invT3 a b c b₁ b₂ b₃ (toT3 a b c b₁ b₂ b₃ y)=y:=by
  obtain ⟨h1,h2,h3⟩:=mem_preimage_eChart_hopf a b c b₁ b₂ b₃ hy
  let u₁:=gaugeBool b₁ y.1
  let y₂':=rotS3 1 (u₁⁻¹ ^ a) y.2.1
  let y₃':=rotS3 1 (u₁⁻¹ ^ b) y.2.2
  let u₂:=gaugeBool b₂ y₂'
  let y₃'':=rotS3 1 (u₂⁻¹ ^ c) y₃'
  let u₃:=gaugeBool b₃ y₃''
  have hetr : eTrivS2To a b c b₁ (qE a b c y)=(hopf y.1,qX c (y₂',y₃')) :=
    eTrivS2To_qE_of_mem a b c b₁ h1
  have htr2 : xTrivTo c b₂ (qX c (y₂',y₃'))=(hopf y₂',hopf y₃''):=by
    rw [xTrivTo_qX_of_mem c b₂ (x:=(y₂',y₃')) h2]
    have hh3 : hopf y₃''=rotS2 (u₂⁻¹ ^ c) (hopf y₃'):=by
      have:=hopf_rotS3 (1 : Circle) (u₂⁻¹ ^ c) y₃';rwa [mul_one] at this
    rw [hh3]
  dsimp only [invT3,toT3]
  rw [hetr,htr2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact rotS3_gaugeBool_secBool b₁ h1
  · calc rotS3 u₂ (u₁ ^ a * u₂) (secBool b₂ (hopf y₂'))
        = rotS3 1 (u₁ ^ a) (rotS3 u₂ u₂ (secBool b₂ (hopf y₂'))):=by rw [← rotS3_mul,one_mul]
      _=rotS3 1 (u₁ ^ a) y₂':=by rw [rotS3_gaugeBool_secBool b₂ h2]
      _=y.2.1:=by rw [← rotS3_mul,one_mul,inv_zpow,mul_inv_cancel,rotS3_one]
  · calc rotS3 u₃ (u₁ ^ b * u₂ ^ c * u₃) (secBool b₃ (hopf y₃''))
        = rotS3 1 (u₁ ^ b) (rotS3 1 (u₂ ^ c) (rotS3 u₃ u₃ (secBool b₃ (hopf y₃'')))):=by
            rw [← rotS3_mul,← rotS3_mul,one_mul,one_mul,mul_assoc]
      _=rotS3 1 (u₁ ^ b) (rotS3 1 (u₂ ^ c) y₃''):=by rw [rotS3_gaugeBool_secBool b₃ h3]
      _=rotS3 1 (u₁ ^ b) y₃':=by
            dsimp only [y₃'']
            rw [← rotS3_mul,one_mul,inv_zpow,← rotS3_mul,one_mul,mul_assoc,mul_inv_cancel,mul_one]
      _=y.2.2:=by
            dsimp only [y₃']
            rw [← rotS3_mul,one_mul,inv_zpow,mul_inv_cancel,rotS3_one]
private lemma toT3_invT3 (a b c : ℤ) (b₁ b₂ b₃ : Bool)
    {p : ESpace a b c × (Circle × Circle × Circle)}
    (he : p.1∈(eChart a b c b₁ b₂ b₃).source) :
    toT3 a b c b₁ b₂ b₃ (invT3 a b c b₁ b₂ b₃ p)=p:=by
  set u₁:=p.2.1;set u₂:=p.2.2.1;set u₃:=p.2.2.2
  set p₁:=(eTrivS2To a b c b₁ p.1).1
  set η:=(eTrivS2To a b c b₁ p.1).2
  set p₂:=(xTrivTo c b₂ η).1
  set p₃:=(xTrivTo c b₂ η).2
  have hp₁ : p₁∈s2Open b₁:=he.2.1
  have hp₂ : p₂∈s2Open b₂:=he.2.2.2.1
  have hp₃ : p₃∈s2Open b₃:=he.2.2.2.2
  have hg1 : gaugeBool b₁ (rotS3 u₁ u₁ (secBool b₁ p₁))=u₁:=by
    rw [gaugeBool_rotS3_diag b₁ (by rw [hopf_secBool b₁ hp₁];exact hp₁) u₁,
      gaugeBool_secBool,mul_one]
  have hy2' : rotS3 1 (u₁⁻¹ ^ a) (rotS3 u₂ (u₁ ^ a * u₂) (secBool b₂ p₂)) =
      rotS3 u₂ u₂ (secBool b₂ p₂):=by
    rw [← rotS3_mul,one_mul,inv_zpow,← mul_assoc,inv_mul_cancel,one_mul]
  have hg2 : gaugeBool b₂ (rotS3 u₂ u₂ (secBool b₂ p₂))=u₂:=by
    rw [gaugeBool_rotS3_diag b₂ (by rw [hopf_secBool b₂ hp₂];exact hp₂) u₂,
      gaugeBool_secBool,mul_one]
  have hy3'' : rotS3 1 (u₂⁻¹ ^ c) (rotS3 1 (u₁⁻¹ ^ b)
      (rotS3 u₃ (u₁ ^ b * u₂ ^ c * u₃) (secBool b₃ p₃)))=rotS3 u₃ u₃ (secBool b₃ p₃):=by
    rw [← rotS3_mul,← rotS3_mul,one_mul,one_mul,inv_zpow,inv_zpow]
    congr 1
    calc (u₂ ^ c)⁻¹ * (u₁ ^ b)⁻¹ * (u₁ ^ b * u₂ ^ c * u₃)
        = ((u₂ ^ c)⁻¹ * u₂ ^ c) * ((u₁ ^ b)⁻¹ * u₁ ^ b) * u₃:=by simp only [mul_assoc];ac_rfl
      _=u₃:=by rw [inv_mul_cancel,inv_mul_cancel,one_mul,one_mul]
  have hg3 : gaugeBool b₃ (rotS3 u₃ u₃ (secBool b₃ p₃))=u₃:=by
    rw [gaugeBool_rotS3_diag b₃ (by rw [hopf_secBool b₃ hp₃];exact hp₃) u₃,
      gaugeBool_secBool,mul_one]
  refine Prod.ext (qE_invT3 a b c b₁ b₂ b₃ he) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact hg1
  · change gaugeBool b₂ (rotS3 1 ((gaugeBool b₁ (rotS3 u₁ u₁ (secBool b₁ p₁)))⁻¹ ^ a)
      (rotS3 u₂ (u₁ ^ a * u₂) (secBool b₂ p₂)))=u₂
    rw [hg1,hy2',hg2]
  · change gaugeBool b₃ (rotS3 1 ((gaugeBool b₂ (rotS3 1 ((gaugeBool b₁ (rotS3 u₁ u₁ (secBool b₁ p₁)))⁻¹ ^ a)
      (rotS3 u₂ (u₁ ^ a * u₂) (secBool b₂ p₂))))⁻¹ ^ c)
      (rotS3 1 ((gaugeBool b₁ (rotS3 u₁ u₁ (secBool b₁ p₁)))⁻¹ ^ b)
        (rotS3 u₃ (u₁ ^ b * u₂ ^ c * u₃) (secBool b₃ p₃))))=u₃
    rw [hg1,hy2',hg2,hy3'',hg3]
private lemma contMDiffOn_toT3 (a b c : ℤ) (b₁ b₂ b₃ : Bool) :
    ContMDiffOn I9 ((𝓡 6).prod IT3) ∞ (toT3 a b c b₁ b₂ b₃)
      (qE a b c ⁻¹' (eChart a b c b₁ b₂ b₃).source):=by
  let W:=qE a b c ⁻¹' (eChart a b c b₁ b₂ b₃).source
  have hu1 : ContMDiffOn I9 (𝓡 1) ∞ (fun y : S3 × S3 × S3=>gaugeBool b₁ y.1) W :=
    (contMDiffOn_gaugeBool b₁).comp contMDiffOn_fst
      (fun _ hy=>(mem_preimage_eChart_hopf a b c b₁ b₂ b₃ hy).1)
  have hy2' : ContMDiffOn I9 (𝓡 3) ∞
      (fun y : S3 × S3 × S3=>rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ a) y.2.1) W :=
    contMDiff_rotS3.comp_contMDiffOn
      ((contMDiffOn_const.prodMk ((contMDiff_circle_zpow a).comp_contMDiffOn
        (contMDiff_circle_inv.comp_contMDiffOn hu1))).prodMk
        (contMDiff_fst.comp contMDiff_snd).contMDiffOn)
  have hu2 : ContMDiffOn I9 (𝓡 1) ∞
      (fun y : S3 × S3 × S3=>gaugeBool b₂ (rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ a) y.2.1)) W :=
    (contMDiffOn_gaugeBool b₂).comp hy2'
      (fun _ hy=>(mem_preimage_eChart_hopf a b c b₁ b₂ b₃ hy).2.1)
  have hy3' : ContMDiffOn I9 (𝓡 3) ∞
      (fun y : S3 × S3 × S3=>rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ b) y.2.2) W :=
    contMDiff_rotS3.comp_contMDiffOn
      ((contMDiffOn_const.prodMk ((contMDiff_circle_zpow b).comp_contMDiffOn
        (contMDiff_circle_inv.comp_contMDiffOn hu1))).prodMk
        (contMDiff_snd.comp contMDiff_snd).contMDiffOn)
  have hy3'' : ContMDiffOn I9 (𝓡 3) ∞
      (fun y : S3 × S3 × S3 =>
        rotS3 1 ((gaugeBool b₂ (rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ a) y.2.1))⁻¹ ^ c)
          (rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ b) y.2.2)) W :=
    contMDiff_rotS3.comp_contMDiffOn
      ((contMDiffOn_const.prodMk ((contMDiff_circle_zpow c).comp_contMDiffOn
        (contMDiff_circle_inv.comp_contMDiffOn hu2))).prodMk hy3')
  have hu3 : ContMDiffOn I9 (𝓡 1) ∞
      (fun y : S3 × S3 × S3 =>
        gaugeBool b₃ (rotS3 1 ((gaugeBool b₂ (rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ a) y.2.1))⁻¹ ^ c)
          (rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ b) y.2.2))) W :=
    (contMDiffOn_gaugeBool b₃).comp hy3''
      (fun _ hy=>(mem_preimage_eChart_hopf a b c b₁ b₂ b₃ hy).2.2)
  exact (contMDiff_qE a b c).contMDiffOn.prodMk (hu1.prodMk (hu2.prodMk hu3))
private lemma contMDiffOn_invT3 (a b c : ℤ) (b₁ b₂ b₃ : Bool) :
    ContMDiffOn ((𝓡 6).prod IT3) I9 ∞ (invT3 a b c b₁ b₂ b₃)
      ((eChart a b c b₁ b₂ b₃).source ×ˢ Set.univ):=by
  let S:=(eChart a b c b₁ b₂ b₃).source ×ˢ (Set.univ : Set (Circle × Circle × Circle))
  have htr1 : ContMDiffOn ((𝓡 6).prod IT3) ((𝓡 2).prod (𝓡 4)) ∞
      (fun p : ESpace a b c × (Circle × Circle × Circle)=>eTrivS2To a b c b₁ p.1) S :=
    ((contMDiffOn_eTrivS2To a b c b₁).mono inter_subset_left).comp contMDiffOn_fst (fun _ hp=>hp.1)
  have htr2 : ContMDiffOn ((𝓡 6).prod IT3) ((𝓡 2).prod (𝓡 2)) ∞
      (fun p : ESpace a b c × (Circle × Circle × Circle)=>xTrivTo c b₂ (eTrivS2To a b c b₁ p.1).2) S :=
    (contMDiffOn_xTrivTo c b₂).comp (contMDiff_snd.comp_contMDiffOn htr1) (fun _ hp=>hp.1.2.2.1)
  have hs1 : ContMDiffOn ((𝓡 6).prod IT3) (𝓡 3) ∞
      (fun p : ESpace a b c × (Circle × Circle × Circle)=>secBool b₁ (eTrivS2To a b c b₁ p.1).1) S :=
    (contMDiffOn_secBool b₁).comp (contMDiff_fst.comp_contMDiffOn htr1) (fun _ hp=>hp.1.2.1)
  have hs2 : ContMDiffOn ((𝓡 6).prod IT3) (𝓡 3) ∞
      (fun p : ESpace a b c × (Circle × Circle × Circle)=>secBool b₂ (xTrivTo c b₂ (eTrivS2To a b c b₁ p.1).2).1) S :=
    (contMDiffOn_secBool b₂).comp (contMDiff_fst.comp_contMDiffOn htr2) (fun _ hp=>hp.1.2.2.2.1)
  have hs3 : ContMDiffOn ((𝓡 6).prod IT3) (𝓡 3) ∞
      (fun p : ESpace a b c × (Circle × Circle × Circle)=>secBool b₃ (xTrivTo c b₂ (eTrivS2To a b c b₁ p.1).2).2) S :=
    (contMDiffOn_secBool b₃).comp (contMDiff_snd.comp_contMDiffOn htr2) (fun _ hp=>hp.1.2.2.2.2)
  have hu1 : ContMDiffOn ((𝓡 6).prod IT3) (𝓡 1) ∞
      (fun p : ESpace a b c × (Circle × Circle × Circle)=>p.2.1) S :=
    (contMDiff_fst.comp contMDiff_snd).contMDiffOn
  have hu2 : ContMDiffOn ((𝓡 6).prod IT3) (𝓡 1) ∞
      (fun p : ESpace a b c × (Circle × Circle × Circle)=>p.2.2.1) S :=
    (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).contMDiffOn
  have hu3 : ContMDiffOn ((𝓡 6).prod IT3) (𝓡 1) ∞
      (fun p : ESpace a b c × (Circle × Circle × Circle)=>p.2.2.2) S :=
    (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)).contMDiffOn
  have hr1 : ContMDiffOn ((𝓡 6).prod IT3) (𝓡 3) ∞ (fun p=>(invT3 a b c b₁ b₂ b₃ p).1) S :=
    contMDiff_rotS3.comp_contMDiffOn ((hu1.prodMk hu1).prodMk hs1)
  have hr2 : ContMDiffOn ((𝓡 6).prod IT3) (𝓡 3) ∞ (fun p=>(invT3 a b c b₁ b₂ b₃ p).2.1) S :=
    contMDiff_rotS3.comp_contMDiffOn
      ((hu2.prodMk (((contMDiff_circle_zpow a).comp_contMDiffOn hu1).mul hu2)).prodMk hs2)
  have hr3 : ContMDiffOn ((𝓡 6).prod IT3) (𝓡 3) ∞ (fun p=>(invT3 a b c b₁ b₂ b₃ p).2.2) S :=
    contMDiff_rotS3.comp_contMDiffOn
      ((hu3.prodMk ((((contMDiff_circle_zpow b).comp_contMDiffOn hu1).mul
        ((contMDiff_circle_zpow c).comp_contMDiffOn hu2)).mul hu3)).prodMk hs3)
  exact hr1.prodMk (hr2.prodMk hr3)
lemma torusQuotient_E (a b c : ℤ) : TorusQuotient a b c (EManifold a b c) (qE a b c):=by
  refine ⟨qE_surjective a b c,?_,qE_eq_iff a b c⟩
  refine Manifold.IsSubmersionOfComplement.isSubmersion (F:=F3) ?_
  intro x
  obtain ⟨⟨b₁,b₂,b₃⟩,hx⟩:=exists_eChart_mem a b c (qE a b c x)
  let cE:=eChart a b c b₁ b₂ b₃
  let Φ : OpenPartialHomeomorph (S3 × S3 × S3) (ESpace a b c × (Circle × Circle × Circle)) :=
    { toFun:=toT3 a b c b₁ b₂ b₃
      invFun:=invT3 a b c b₁ b₂ b₃
      source:=qE a b c ⁻¹' cE.source
      target:=cE.source ×ˢ Set.univ
      map_source':=fun _ hy=>⟨hy,Set.mem_univ _⟩
      map_target':=fun p hp=>by show qE a b c (invT3 a b c b₁ b₂ b₃ p)∈cE.source;rw [qE_invT3 a b c b₁ b₂ b₃ hp.1];exact hp.1
      left_inv':=fun _ hy=>invT3_toT3 a b c b₁ b₂ b₃ hy
      right_inv':=fun _ hp=>toT3_invT3 a b c b₁ b₂ b₃ hp.1
      open_source:=cE.open_source.preimage (continuous_qE a b c)
      open_target:=cE.open_source.prod isOpen_univ
      continuousOn_toFun:=(contMDiffOn_toT3 a b c b₁ b₂ b₃).continuousOn
      continuousOn_invFun:=(contMDiffOn_invT3 a b c b₁ b₂ b₃).continuousOn }
  let c1:=chartAt (EuclideanSpace ℝ (Fin 1)) (toT3 a b c b₁ b₂ b₃ x).2.1
  let c2:=chartAt (EuclideanSpace ℝ (Fin 1)) (toT3 a b c b₁ b₂ b₃ x).2.2.1
  let c3:=chartAt (EuclideanSpace ℝ (Fin 1)) (toT3 a b c b₁ b₂ b₃ x).2.2.2
  let prodChart : OpenPartialHomeomorph (ESpace a b c × (Circle × Circle × Circle))
      (EuclideanSpace ℝ (Fin 6) × F3) :=
    cE.prod (c1.prod (c2.prod c3))
  let hT : OpenPartialHomeomorph (S3 × S3 × S3) (EuclideanSpace ℝ (Fin 6) × F3) :=
    Φ.trans prodChart
  have hx_hT : x∈hT.source :=
    ⟨hx,hx,mem_chart_source _ _,mem_chart_source _ _,mem_chart_source _ _⟩
  have hcE_mem : cE∈IsManifold.maximalAtlas (𝓡 6) ∞ (ESpace a b c) :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self (b₁,b₂,b₃))
  have hT_md : ContMDiffOn I9 ((𝓡 6).prod IT3) ∞ hT hT.source:=by
    have hprod_md : ContMDiffOn ((𝓡 6).prod IT3) ((𝓡 6).prod IT3) ∞ prodChart prodChart.source :=
      (contMDiffOn_of_mem_maximalAtlas hcE_mem).prodMap
        ((contMDiffOn_chart (I:=𝓡 1) (x:=(toT3 a b c b₁ b₂ b₃ x).2.1)).prodMap
          ((contMDiffOn_chart (I:=𝓡 1) (x:=(toT3 a b c b₁ b₂ b₃ x).2.2.1)).prodMap
            (contMDiffOn_chart (I:=𝓡 1) (x:=(toT3 a b c b₁ b₂ b₃ x).2.2.2))))
    exact hprod_md.comp ((contMDiffOn_toT3 a b c b₁ b₂ b₃).mono (fun _ hy=>hy.1)) (fun _ hy=>hy.2)
  have hT_symm_md : ContMDiffOn ((𝓡 6).prod IT3) I9 ∞ hT.symm hT.target:=by
    have hprod_symm_md : ContMDiffOn ((𝓡 6).prod IT3) ((𝓡 6).prod IT3) ∞ prodChart.symm hT.target :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hcE_mem).prodMap
        ((contMDiffOn_chart_symm (I:=𝓡 1) (x:=(toT3 a b c b₁ b₂ b₃ x).2.1)).prodMap
          ((contMDiffOn_chart_symm (I:=𝓡 1) (x:=(toT3 a b c b₁ b₂ b₃ x).2.2.1)).prodMap
            (contMDiffOn_chart_symm (I:=𝓡 1) (x:=(toT3 a b c b₁ b₂ b₃ x).2.2.2))))).mono
        (fun _ hv=>hv.1)
    exact (contMDiffOn_invT3 a b c b₁ b₂ b₃).comp hprod_symm_md (fun _ hv=>hv.2)
  have hext6T3 : ∀ v : EuclideanSpace ℝ (Fin 6) × F3,
      extChartAt ((𝓡 6).prod IT3) v=PartialEquiv.refl (EuclideanSpace ℝ (Fin 6) × F3) :=
    MO20971.Ehresmann.extChartAt_prod_refl (extChartAt_model_space_eq_id ℝ)
      (MO20971.Ehresmann.extChartAt_prod_refl (extChartAt_model_space_eq_id ℝ)
        (MO20971.Ehresmann.extChartAt_prod_refl (extChartAt_model_space_eq_id ℝ)
          (extChartAt_model_space_eq_id ℝ)))
  let equiv9SymmP : (EuclideanSpace ℝ (Fin 6) × F3) ≃ₜ H9 :=
    { toFun:=equiv9.symm
      invFun:=equiv9
      left_inv:=equiv9.apply_symm_apply
      right_inv:=equiv9.symm_apply_apply
      continuous_toFun:=equiv9.symm.continuous
      continuous_invFun:=equiv9.continuous }
  let domChart : OpenPartialHomeomorph (S3 × S3 × S3) H9 :=
    hT.trans equiv9SymmP.toOpenPartialHomeomorph
  have hdom_mem : domChart∈IsManifold.maximalAtlas I9 ∞ (S3 × S3 × S3):=by
    refine mem_maximalAtlas_I9 domChart ?_ ?_
    · have heq_sm : ContMDiff ((𝓡 6).prod IT3) I9 ∞ equiv9SymmP:=by
        intro v
        rw [contMDiffAt_iff]
        refine ⟨equiv9SymmP.continuous.continuousAt,?_⟩
        rw [hext6T3,extChartAt_I9_self,ModelWithCorners.range_eq_univ]
        exact equiv9.symm.contDiff.contDiffAt.contDiffWithinAt
      exact heq_sm.comp_contMDiffOn (hT_md.mono (fun _ hy=>hy.1))
    · have heq_sm : ContMDiff I9 ((𝓡 6).prod IT3) ∞ equiv9SymmP.symm:=by
        intro v
        rw [contMDiffAt_iff]
        refine ⟨equiv9SymmP.symm.continuous.continuousAt,?_⟩
        rw [extChartAt_I9_self,hext6T3,ModelWithCorners.range_eq_univ]
        exact equiv9.contDiff.contDiffAt.contDiffWithinAt
      exact hT_symm_md.comp heq_sm.contMDiffOn (fun _ hv=>hv.2)
  refine Manifold.IsSubmersionAtOfComplement.mk_of_charts equiv9 domChart cE
    ⟨hx_hT,Set.mem_univ _⟩ hx hdom_mem hcE_mem ?_ ?_
  · intro y hy
    exact hy.1.1
  · intro v hv
    have hv_tgt : v∈domChart.target:=hv.2
    have hev : equiv9 v∈hT.target:=hv_tgt.2
    have hsymm : domChart.symm v=invT3 a b c b₁ b₂ b₃ (prodChart.symm (equiv9 v)):=rfl
    have hq : qE a b c (domChart.symm v)=cE.symm (equiv9 v).1:=by
      rw [hsymm]
      exact qE_invT3 a b c b₁ b₂ b₃ hev.2.1
    show cE (qE a b c (domChart.symm v))=(equiv9 v).1
    rw [hq,cE.right_inv (Set.mem_univ _)]
def eOpenX (a b c : ℤ) (b₁ b₂ : Bool) : Set (ESpace a b c) :=
  projEX a b c ⁻¹' (xChart a b₁ b₂).source
lemma isOpen_eOpenX (a b c : ℤ) (b₁ b₂ : Bool) : IsOpen (eOpenX a b c b₁ b₂) :=
  (xChart a b₁ b₂).open_source.preimage (continuous_projEX a b c)
def eTrivXTo (a b c : ℤ) (b₁ b₂ : Bool) : ESpace a b c → XSpace a × S2Type :=
  Quotient.lift
    (fun x : S3 × S3 × S3 =>
      if qX a (x.1,x.2.1)∈(xChart a b₁ b₂).source then
        let u₁:=gaugeBool b₁ x.1
        let x₂':=rotS3 1 (u₁⁻¹ ^ a) x.2.1
        let u₂:=gaugeBool b₂ x₂'
        (qX a (x.1,x.2.1),rotS2 (u₁⁻¹ ^ b * u₂⁻¹ ^ c) (hopf x.2.2))
      else (qX a (x.1,x.2.1),stPlusInvC 0))
    (by
      rintro x y ⟨u,v,w,h1,h2,h3⟩
      rw [rotated_iff_eq_rotS3] at h1 h2 h3
      have hq : qX a (x.1,x.2.1)=qX a (y.1,y.2.1):=by
        rw [qX_eq_iff];exact ⟨u,v,(rotated_iff_eq_rotS3 _ _ _ _).mpr h1,(rotated_iff_eq_rotS3 _ _ _ _).mpr h2⟩
      simp only [← hq]
      split_ifs with hmem
      · refine Prod.ext rfl ?_
        have hx1 : hopf x.1∈s2Open b₁:=hmem.1
        have hx2' : hopf (rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ a) x.2.1)∈s2Open b₂:=by
          have htr:=xTrivTo_qX_of_mem a b₁ (x:=(x.1,x.2.1)) hx1
          have hm2 : (xTrivTo a b₁ (qX a (x.1,x.2.1))).2∈s2Open b₂:=hmem.2.2
          rw [htr] at hm2
          have hh : hopf (rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ a) x.2.1) =
              rotS2 ((gaugeBool b₁ x.1)⁻¹ ^ a) (hopf x.2.1):=by
            have:=hopf_rotS3 (1 : Circle) ((gaugeBool b₁ x.1)⁻¹ ^ a) x.2.1;rwa [mul_one] at this
          rwa [hh]
        have hg1 : gaugeBool b₁ y.1=u * gaugeBool b₁ x.1:=by
          rw [h1];exact gaugeBool_rotS3_diag b₁ hx1 u
        have hy2' : rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ a) y.2.1 =
            rotS3 v v (rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ a) x.2.1):=by
          rw [hg1,h2,← rotS3_mul,← rotS3_mul,one_mul,mul_one]
          congr 1
          simp only [mul_inv,mul_zpow,inv_zpow]
          calc (u ^ a)⁻¹ * (gaugeBool b₁ x.1 ^ a)⁻¹ * (u ^ a * v)
              = ((u ^ a)⁻¹ * u ^ a) * (v * (gaugeBool b₁ x.1 ^ a)⁻¹):=by
                  simp only [mul_assoc];ac_rfl
            _=v * (gaugeBool b₁ x.1 ^ a)⁻¹:=by rw [inv_mul_cancel,one_mul]
        have hg2 : gaugeBool b₂ (rotS3 1 ((gaugeBool b₁ y.1)⁻¹ ^ a) y.2.1) =
            v * gaugeBool b₂ (rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ a) x.2.1):=by
          rw [hy2'];exact gaugeBool_rotS3_diag b₂ hx2' v
        have hh3 : hopf y.2.2=rotS2 (u ^ b * v ^ c) (hopf x.2.2):=by
          rw [h3];exact hopf_rotS3 w (u ^ b * v ^ c) x.2.2
        dsimp only
        rw [hg2,hg1,hh3,← rotS2_mul]
        congr 1
        symm
        simp only [mul_inv,mul_zpow,inv_zpow]
        calc (u ^ b)⁻¹ * (gaugeBool b₁ x.1 ^ b)⁻¹ * ((v ^ c)⁻¹ * (gaugeBool b₂ _ ^ c)⁻¹) * (u ^ b * v ^ c)
            = ((u ^ b)⁻¹ * u ^ b) * ((v ^ c)⁻¹ * v ^ c) *
                ((gaugeBool b₁ x.1 ^ b)⁻¹ * (gaugeBool b₂ _ ^ c)⁻¹):=by
                simp only [mul_assoc];ac_rfl
          _=(gaugeBool b₁ x.1 ^ b)⁻¹ * (gaugeBool b₂ _ ^ c)⁻¹:=by
                rw [inv_mul_cancel,inv_mul_cancel,one_mul,one_mul]
      · rfl)
lemma eTrivXTo_qE_of_mem (a b c : ℤ) (b₁ b₂ : Bool) {x : S3 × S3 × S3}
    (hx : qX a (x.1,x.2.1)∈(xChart a b₁ b₂).source) :
    eTrivXTo a b c b₁ b₂ (qE a b c x) =
      (qX a (x.1,x.2.1),
       rotS2 ((gaugeBool b₁ x.1)⁻¹ ^ b *
         (gaugeBool b₂ (rotS3 1 ((gaugeBool b₁ x.1)⁻¹ ^ a) x.2.1))⁻¹ ^ c) (hopf x.2.2)):=by
  show (if qX a (x.1,x.2.1)∈(xChart a b₁ b₂).source then _ else _)=_
  simp [hx]
lemma eTrivXTo_fst (a b c : ℤ) (b₁ b₂ : Bool) (e : ESpace a b c) :
    (eTrivXTo a b c b₁ b₂ e).1=projEX a b c e:=by
  obtain ⟨x,rfl⟩:=qE_surjective a b c e
  by_cases hx : qX a (x.1,x.2.1)∈(xChart a b₁ b₂).source
  · rw [eTrivXTo_qE_of_mem a b c b₁ b₂ hx];rfl
  · show (if qX a (x.1,x.2.1)∈(xChart a b₁ b₂).source then _ else (qX a (x.1,x.2.1),stPlusInvC 0)).1=_
    simp [hx]
def eTrivXInv (a b c : ℤ) (b₁ b₂ : Bool) (ξq : XSpace a × S2Type) : ESpace a b c :=
  let p₁:=(xTrivTo a b₁ ξq.1).1
  let p₂:=(xTrivTo a b₁ ξq.1).2
  let x₃:=if ξq.2∈UPlus then secPlus ξq.2 else secMinus ξq.2
  qE a b c (secBool b₁ p₁,secBool b₂ p₂,x₃)
lemma eTrivXInv_eq_secBool (a b c : ℤ) (b₁ b₂ b₃ : Bool) {ξ : XSpace a} {q : S2Type}
    (hq : q∈s2Open b₃) :
    eTrivXInv a b c b₁ b₂ (ξ,q) =
      qE a b c (secBool b₁ (xTrivTo a b₁ ξ).1,secBool b₂ (xTrivTo a b₁ ξ).2,secBool b₃ q):=by
  simp only [eTrivXInv]
  split_ifs with hqP
  · cases b₃
    · rw [qE_eq_iff]
      refine ⟨1,1,(hopfCocycle q)⁻¹,?_,?_,?_⟩
      · rw [rotated_iff_eq_rotS3,rotS3_one]
      · rw [rotated_iff_eq_rotS3,one_zpow,one_mul,rotS3_one]
      · rw [rotated_iff_eq_rotS3,one_zpow,one_zpow,one_mul,one_mul]
        have hsec : hopf (secPlus q)=q:=hopf_secPlus hqP
        have hmem : hopf (secPlus q)∈UPlus ∩ UMinus:=by rw [hsec];exact ⟨hqP,hq⟩
        have hg : gaugeMinus (secPlus q)=hopfCocycle q:=by
          rw [gaugeMinus_eq_cocycle_mul_gaugePlus hmem,hsec,gaugePlus_secPlus,mul_one]
        have h1 : rotS3 (hopfCocycle q) (hopfCocycle q) (secMinus q)=secPlus q:=by
          have:=rotS3_gaugeMinus_secMinus hmem.2
          rwa [hg,hsec] at this
        calc secMinus q=rotS3 (hopfCocycle q)⁻¹ (hopfCocycle q)⁻¹
              (rotS3 (hopfCocycle q) (hopfCocycle q) (secMinus q)):=by
                rw [← rotS3_mul,inv_mul_cancel,rotS3_one]
          _=rotS3 (hopfCocycle q)⁻¹ (hopfCocycle q)⁻¹ (secPlus q):=by rw [h1]
    · rfl
  · cases b₃
    · rfl
    · exact absurd hq hqP
lemma eTrivXTo_eTrivXInv (a b c : ℤ) (b₁ b₂ : Bool) {ξ : XSpace a} (q : S2Type)
    (hξ : ξ∈(xChart a b₁ b₂).source) :
    eTrivXTo a b c b₁ b₂ (eTrivXInv a b c b₁ b₂ (ξ,q))=(ξ,q):=by
  obtain ⟨b₃,hb₃⟩:=exists_s2Open_mem q
  rw [eTrivXInv_eq_secBool a b c b₁ b₂ b₃ hb₃]
  have hξ_eq : qX a (secBool b₁ (xTrivTo a b₁ ξ).1,secBool b₂ (xTrivTo a b₁ ξ).2)=ξ:=by
    rw [← xTrivInv_eq_secBool a b₁ b₂ hξ.2.2,Prod.mk.eta,xTrivInv_xTrivTo a b₁ hξ.1]
  rw [eTrivXTo_qE_of_mem a b c b₁ b₂ (by rw [hξ_eq];exact hξ),hξ_eq,gaugeBool_secBool,
    inv_one,one_zpow,one_zpow,rotS3_one,gaugeBool_secBool,inv_one,one_zpow,one_mul,
    rotS2_one,hopf_secBool b₃ hb₃]
lemma eTrivXInv_eTrivXTo (a b c : ℤ) (b₁ b₂ : Bool) {e : ESpace a b c}
    (he : e∈eOpenX a b c b₁ b₂) :
    eTrivXInv a b c b₁ b₂ (eTrivXTo a b c b₁ b₂ e)=e:=by
  obtain ⟨⟨x₁,x₂,x₃⟩,rfl⟩:=qE_surjective a b c e
  have hx : qX a (x₁,x₂)∈(xChart a b₁ b₂).source:=he
  rw [eTrivXTo_qE_of_mem a b c b₁ b₂ hx]
  set u₁:=gaugeBool b₁ x₁
  set x₂':=rotS3 1 (u₁⁻¹ ^ a) x₂
  set u₂:=gaugeBool b₂ x₂'
  set q:=rotS2 (u₁⁻¹ ^ b * u₂⁻¹ ^ c) (hopf x₃)
  obtain ⟨b₃,hb₃⟩:=exists_s2Open_mem q
  rw [eTrivXInv_eq_secBool a b c b₁ b₂ b₃ hb₃,qE_eq_iff]
  have h1 : hopf x₁∈s2Open b₁:=hx.1
  have htr : xTrivTo a b₁ (qX a (x₁,x₂))=(hopf x₁,hopf x₂'):=by
    rw [xTrivTo_qX_of_mem a b₁ h1]
    have hh : hopf x₂'=rotS2 (u₁⁻¹ ^ a) (hopf x₂):=by
      have:=hopf_rotS3 (1 : Circle) (u₁⁻¹ ^ a) x₂;rwa [mul_one] at this
    rw [hh]
  have h2 : hopf x₂'∈s2Open b₂:=by
    have hm : (xTrivTo a b₁ (qX a (x₁,x₂))).2∈s2Open b₂:=hx.2.2
    rwa [htr] at hm
  have hhopf3 : hopf (secBool b₃ q)=hopf (rotS3 1 (u₁⁻¹ ^ b * u₂⁻¹ ^ c) x₃):=by
    rw [hopf_secBool b₃ hb₃]
    have:=hopf_rotS3 (1 : Circle) (u₁⁻¹ ^ b * u₂⁻¹ ^ c) x₃
    rw [mul_one] at this
    exact this.symm
  obtain ⟨w,hw⟩:=(hopf_eq_iff (secBool b₃ q) (rotS3 1 (u₁⁻¹ ^ b * u₂⁻¹ ^ c) x₃)).mp hhopf3
  rw [rotated_iff_eq_rotS3] at hw
  rw [htr]
  refine ⟨u₁,u₂,w,?_,?_,?_⟩
  · rw [rotated_iff_eq_rotS3];exact (rotS3_gaugeBool_secBool b₁ h1).symm
  · rw [rotated_iff_eq_rotS3]
    calc x₂=rotS3 1 (u₁ ^ a) x₂':=by rw [← rotS3_mul,one_mul,inv_zpow,mul_inv_cancel,rotS3_one]
      _=rotS3 1 (u₁ ^ a) (rotS3 u₂ u₂ (secBool b₂ (hopf x₂'))):=by rw [rotS3_gaugeBool_secBool b₂ h2]
      _=rotS3 u₂ (u₁ ^ a * u₂) (secBool b₂ (hopf x₂')):=by rw [← rotS3_mul,one_mul]
  · rw [rotated_iff_eq_rotS3]
    calc x₃=rotS3 1 (u₁ ^ b * u₂ ^ c) (rotS3 1 (u₁⁻¹ ^ b * u₂⁻¹ ^ c) x₃):=by
            rw [← rotS3_mul,one_mul,inv_zpow,inv_zpow]
            have hm : (u₁ ^ b * u₂ ^ c) * ((u₁ ^ b)⁻¹ * (u₂ ^ c)⁻¹)=1:=by
              calc (u₁ ^ b * u₂ ^ c) * ((u₁ ^ b)⁻¹ * (u₂ ^ c)⁻¹)
                  = (u₁ ^ b * (u₁ ^ b)⁻¹) * (u₂ ^ c * (u₂ ^ c)⁻¹):=by simp only [mul_assoc];ac_rfl
                _=1:=by rw [mul_inv_cancel,mul_inv_cancel,one_mul]
            rw [hm,rotS3_one]
      _=rotS3 1 (u₁ ^ b * u₂ ^ c) (rotS3 w w (secBool b₃ q)):=by rw [hw]
      _=rotS3 w (u₁ ^ b * u₂ ^ c * w) (secBool b₃ q):=by rw [← rotS3_mul,one_mul]
def gX (a b c : ℤ) (b₁ b₂ c₁ c₂ : Bool) (ξ : XSpace a) : Circle :=
  let u₁:=gaugeBool c₁ (secBool b₁ (xTrivTo a b₁ ξ).1)
  let u₂:=gaugeBool c₂ (rotS3 1 (u₁⁻¹ ^ a) (secBool b₂ (xTrivTo a b₁ ξ).2))
  u₁⁻¹ ^ b * u₂⁻¹ ^ c
lemma eTrivXTo_eTrivXInv_trans (a b c : ℤ) (b₁ b₂ c₁ c₂ : Bool) {ξ : XSpace a} (q : S2Type)
    (h1 : ξ∈(xChart a b₁ b₂).source) (h2 : ξ∈(xChart a c₁ c₂).source) :
    eTrivXTo a b c c₁ c₂ (eTrivXInv a b c b₁ b₂ (ξ,q)) =
      (ξ,rotS2 (gX a b c b₁ b₂ c₁ c₂ ξ) q):=by
  obtain ⟨b₃,hb₃⟩:=exists_s2Open_mem q
  rw [eTrivXInv_eq_secBool a b c b₁ b₂ b₃ hb₃]
  have hξ_eq : qX a (secBool b₁ (xTrivTo a b₁ ξ).1,secBool b₂ (xTrivTo a b₁ ξ).2)=ξ:=by
    rw [← xTrivInv_eq_secBool a b₁ b₂ h1.2.2,Prod.mk.eta,xTrivInv_xTrivTo a b₁ h1.1]
  rw [eTrivXTo_qE_of_mem a b c c₁ c₂ (by rw [hξ_eq];exact h2),hξ_eq,hopf_secBool b₃ hb₃]
  rfl
lemma contMDiffOn_gX (a b c : ℤ) (b₁ b₂ c₁ c₂ : Bool) :
    ContMDiffOn (𝓡 4) (𝓡 1) ∞ (gX a b c b₁ b₂ c₁ c₂)
      ((xChart a b₁ b₂).source ∩ (xChart a c₁ c₂).source):=by
  let S:=(xChart a b₁ b₂).source ∩ (xChart a c₁ c₂).source
  have htr : ContMDiffOn (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ (xTrivTo a b₁) S :=
    (contMDiffOn_xTrivTo a b₁).mono (fun _ h=>h.1.1)
  have hs1 : ContMDiffOn (𝓡 4) (𝓡 3) ∞ (fun ξ=>secBool b₁ (xTrivTo a b₁ ξ).1) S :=
    (contMDiffOn_secBool b₁).comp (contMDiff_fst.comp_contMDiffOn htr) (fun _ h=>h.1.2.1)
  have hs2 : ContMDiffOn (𝓡 4) (𝓡 3) ∞ (fun ξ=>secBool b₂ (xTrivTo a b₁ ξ).2) S :=
    (contMDiffOn_secBool b₂).comp (contMDiff_snd.comp_contMDiffOn htr) (fun _ h=>h.1.2.2)
  have hu1_mem : ∀ ξ∈S,hopf (secBool b₁ (xTrivTo a b₁ ξ).1)∈s2Open c₁:=fun ξ hξ=>by
    rw [hopf_secBool b₁ hξ.1.2.1,xTrivTo_fst];exact hξ.2.1
  have hu1 : ContMDiffOn (𝓡 4) (𝓡 1) ∞ (fun ξ=>gaugeBool c₁ (secBool b₁ (xTrivTo a b₁ ξ).1)) S :=
    (contMDiffOn_gaugeBool c₁).comp hs1 hu1_mem
  have hrot2 : ContMDiffOn (𝓡 4) (𝓡 3) ∞
      (fun ξ=>rotS3 1 ((gaugeBool c₁ (secBool b₁ (xTrivTo a b₁ ξ).1))⁻¹ ^ a)
        (secBool b₂ (xTrivTo a b₁ ξ).2)) S :=
    contMDiff_rotS3.comp_contMDiffOn
      ((contMDiffOn_const.prodMk ((contMDiff_circle_zpow a).comp_contMDiffOn
        (contMDiff_circle_inv.comp_contMDiffOn hu1))).prodMk hs2)
  have hu2_mem : ∀ ξ∈S,
      hopf (rotS3 1 ((gaugeBool c₁ (secBool b₁ (xTrivTo a b₁ ξ).1))⁻¹ ^ a)
        (secBool b₂ (xTrivTo a b₁ ξ).2))∈s2Open c₂:=fun ξ hξ=>by
    have hξ_eq : qX a (secBool b₁ (xTrivTo a b₁ ξ).1,secBool b₂ (xTrivTo a b₁ ξ).2)=ξ:=by
      rw [← xTrivInv_eq_secBool a b₁ b₂ hξ.1.2.2,Prod.mk.eta,xTrivInv_xTrivTo a b₁ hξ.1.1]
    have htrc:=xTrivTo_qX_of_mem a c₁
      (x:=(secBool b₁ (xTrivTo a b₁ ξ).1,secBool b₂ (xTrivTo a b₁ ξ).2)) (hu1_mem ξ hξ)
    rw [hξ_eq] at htrc
    have hh : hopf (rotS3 1 ((gaugeBool c₁ (secBool b₁ (xTrivTo a b₁ ξ).1))⁻¹ ^ a)
        (secBool b₂ (xTrivTo a b₁ ξ).2))=(xTrivTo a c₁ ξ).2:=by
      rw [htrc]
      have:=hopf_rotS3 (1 : Circle) ((gaugeBool c₁ (secBool b₁ (xTrivTo a b₁ ξ).1))⁻¹ ^ a)
        (secBool b₂ (xTrivTo a b₁ ξ).2)
      rwa [mul_one] at this
    rw [hh]
    exact hξ.2.2.2
  have hu2 : ContMDiffOn (𝓡 4) (𝓡 1) ∞
      (fun ξ=>gaugeBool c₂ (rotS3 1 ((gaugeBool c₁ (secBool b₁ (xTrivTo a b₁ ξ).1))⁻¹ ^ a)
        (secBool b₂ (xTrivTo a b₁ ξ).2))) S :=
    (contMDiffOn_gaugeBool c₂).comp hrot2 hu2_mem
  exact ((contMDiff_circle_zpow b).comp_contMDiffOn (contMDiff_circle_inv.comp_contMDiffOn hu1)).mul
    ((contMDiff_circle_zpow c).comp_contMDiffOn (contMDiff_circle_inv.comp_contMDiffOn hu2))
lemma contMDiffOn_eTrivXTo (a b c : ℤ) (b₁ b₂ : Bool) :
    ContMDiffOn (𝓡 6) ((𝓡 4).prod (𝓡 2)) ∞ (eTrivXTo a b c b₁ b₂) (eOpenX a b c b₁ b₂):=by
  intro e he
  obtain ⟨⟨d₁,d₂,d₃⟩,hed⟩:=exists_eChart_mem a b c e
  have hopen : IsOpen ((eChart a b c d₁ d₂ d₃).source ∩ eOpenX a b c b₁ b₂) :=
    (eChart a b c d₁ d₂ d₃).open_source.inter (isOpen_eOpenX a b c b₁ b₂)
  let V : Set (EuclideanSpace ℝ (Fin 6)):=(eChart a b c d₁ d₂ d₃).symm ⁻¹' eOpenX a b c b₁ b₂
  have hV_open : IsOpen V:=(isOpen_eOpenX a b c b₁ b₂).preimage (by
    rw [← continuousOn_univ];exact (eChart a b c d₁ d₂ d₃).continuousOn_symm)
  let p₁Of : EuclideanSpace ℝ (Fin 6) → S2Type:=fun v=>(s2Chart d₁).symm (r2ProdR4ToR6.symm v).1
  let ηOf : EuclideanSpace ℝ (Fin 6) → XSpace c:=fun v=>(xChart c d₂ d₃).symm (r2ProdR4ToR6.symm v).2
  let p₂Of : EuclideanSpace ℝ (Fin 6) → S2Type:=fun v=>(xTrivTo c d₂ (ηOf v)).1
  let p₃Of : EuclideanSpace ℝ (Fin 6) → S2Type:=fun v=>(xTrivTo c d₂ (ηOf v)).2
  let lift : EuclideanSpace ℝ (Fin 6) → S3 × S3 × S3 :=
    fun v=>(secBool d₁ (p₁Of v),secBool d₂ (p₂Of v),secBool d₃ (p₃Of v))
  have hp₁_sm : ContMDiff (𝓡 6) (𝓡 2) ∞ p₁Of:=by
    have h1 : ContMDiff (𝓡 2) (𝓡 2) ∞ (s2Chart d₁).symm:=by
      rw [← contMDiffOn_univ,← s2Chart_target d₁]
      exact contMDiffOn_symm_of_mem_maximalAtlas (s2Chart_mem_maximalAtlas d₁)
    let L1 : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.fst ℝ _ _).comp r2ProdR4ToR6.symm.toContinuousLinearMap
    exact h1.comp L1.contDiff.contMDiff
  have hη_sm : ContMDiff (𝓡 6) (𝓡 4) ∞ ηOf:=by
    have hch : xChart c d₂ d₃∈IsManifold.maximalAtlas (𝓡 4) ∞ (XSpace c) :=
      IsManifold.subset_maximalAtlas (Set.mem_range_self (d₂,d₃))
    have h1 : ContMDiff (𝓡 4) (𝓡 4) ∞ (xChart c d₂ d₃).symm:=by
      rw [← contMDiffOn_univ];exact contMDiffOn_symm_of_mem_maximalAtlas hch
    let L2 : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (ContinuousLinearMap.snd ℝ _ _).comp r2ProdR4ToR6.symm.toContinuousLinearMap
    exact h1.comp L2.contDiff.contMDiff
  have hη_src : ∀ v,ηOf v∈(xChart c d₂ d₃).source:=fun v =>
    (xChart c d₂ d₃).map_target (Set.mem_univ _)
  have hp₁_mem : ∀ v,p₁Of v∈s2Open d₁:=fun v=>by
    rw [← s2Chart_source d₁]
    exact (s2Chart d₁).map_target (by rw [s2Chart_target d₁];exact Set.mem_univ _)
  have htr_sm : ContMDiff (𝓡 6) ((𝓡 2).prod (𝓡 2)) ∞ (fun v=>xTrivTo c d₂ (ηOf v)):=by
    rw [← contMDiffOn_univ]
    exact (contMDiffOn_xTrivTo c d₂).comp hη_sm.contMDiffOn (fun v _=>(hη_src v).1)
  have hlift_sm : ContMDiff (𝓡 6) ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) ∞ lift:=by
    rw [← contMDiffOn_univ]
    have h1 : ContMDiffOn (𝓡 6) (𝓡 3) ∞ (fun v=>secBool d₁ (p₁Of v)) Set.univ :=
      (contMDiffOn_secBool d₁).comp hp₁_sm.contMDiffOn (fun v _=>hp₁_mem v)
    have h2 : ContMDiffOn (𝓡 6) (𝓡 3) ∞ (fun v=>secBool d₂ (p₂Of v)) Set.univ :=
      (contMDiffOn_secBool d₂).comp (contMDiff_fst.comp htr_sm).contMDiffOn (fun v _=>(hη_src v).2.1)
    have h3 : ContMDiffOn (𝓡 6) (𝓡 3) ∞ (fun v=>secBool d₃ (p₃Of v)) Set.univ :=
      (contMDiffOn_secBool d₃).comp (contMDiff_snd.comp htr_sm).contMDiffOn (fun v _=>(hη_src v).2.2)
    exact h1.prodMk (h2.prodMk h3)
  have hlift_eq : ∀ v,qE a b c (lift v)=(eChart a b c d₁ d₂ d₃).symm v:=fun v=>by
    have hη_eq : qX c (secBool d₂ (p₂Of v),secBool d₃ (p₃Of v))=ηOf v:=by
      rw [← xTrivInv_eq_secBool c d₂ d₃ (hη_src v).2.2,Prod.mk.eta,xTrivInv_xTrivTo c d₂ (hη_src v).1]
    show qE a b c (secBool d₁ (p₁Of v),secBool d₂ (p₂Of v),secBool d₃ (p₃Of v)) =
      eTrivS2Inv a b c d₁ (p₁Of v,ηOf v)
    rw [← hη_eq,eTrivS2Inv_qX]
  let locF : EuclideanSpace ℝ (Fin 6) → XSpace a × S2Type:=fun v =>
    let x:=lift v
    let u₁:=gaugeBool b₁ x.1
    let x₂':=rotS3 1 (u₁⁻¹ ^ a) x.2.1
    let u₂:=gaugeBool b₂ x₂'
    (qX a (x.1,x.2.1),rotS2 (u₁⁻¹ ^ b * u₂⁻¹ ^ c) (hopf x.2.2))
  have hV_mem : ∀ v∈V,qX a ((lift v).1,(lift v).2.1)∈(xChart a b₁ b₂).source:=fun v hv=>by
    have hq : projEX a b c ((eChart a b c d₁ d₂ d₃).symm v)∈(xChart a b₁ b₂).source:=hv
    rwa [← hlift_eq v,projEX_qE] at hq
  have hloc_sm : ContMDiffOn (𝓡 6) ((𝓡 4).prod (𝓡 2)) ∞ locF V:=by
    have h1 : ContMDiffOn (𝓡 6) (𝓡 4) ∞ (fun v=>qX a ((lift v).1,(lift v).2.1)) V :=
      ((contMDiff_qX a).comp ((contMDiff_fst.comp hlift_sm).prodMk
        (contMDiff_fst.comp (contMDiff_snd.comp hlift_sm)))).contMDiffOn
    have hu1 : ContMDiffOn (𝓡 6) (𝓡 1) ∞ (fun v=>gaugeBool b₁ (lift v).1) V :=
      (contMDiffOn_gaugeBool b₁).comp (contMDiff_fst.comp hlift_sm).contMDiffOn
        (fun v hv=>(hV_mem v hv).1)
    have hx2' : ContMDiffOn (𝓡 6) (𝓡 3) ∞
        (fun v=>rotS3 1 ((gaugeBool b₁ (lift v).1)⁻¹ ^ a) (lift v).2.1) V :=
      contMDiff_rotS3.comp_contMDiffOn
        ((contMDiffOn_const.prodMk ((contMDiff_circle_zpow a).comp_contMDiffOn
          (contMDiff_circle_inv.comp_contMDiffOn hu1))).prodMk
          (contMDiff_fst.comp (contMDiff_snd.comp hlift_sm)).contMDiffOn)
    have hu2_mem : ∀ v∈V,hopf (rotS3 1 ((gaugeBool b₁ (lift v).1)⁻¹ ^ a) (lift v).2.1)∈s2Open b₂ :=
      fun v hv=>by
        have htr2:=xTrivTo_qX_of_mem a b₁ (x:=((lift v).1,(lift v).2.1)) (hV_mem v hv).1
        have hm2 : (xTrivTo a b₁ (qX a ((lift v).1,(lift v).2.1))).2∈s2Open b₂:=(hV_mem v hv).2.2
        rw [htr2] at hm2
        have hh : hopf (rotS3 1 ((gaugeBool b₁ (lift v).1)⁻¹ ^ a) (lift v).2.1) =
            rotS2 ((gaugeBool b₁ (lift v).1)⁻¹ ^ a) (hopf (lift v).2.1):=by
          have:=hopf_rotS3 (1 : Circle) ((gaugeBool b₁ (lift v).1)⁻¹ ^ a) (lift v).2.1;rwa [mul_one] at this
        rwa [hh]
    have hu2 : ContMDiffOn (𝓡 6) (𝓡 1) ∞
        (fun v=>gaugeBool b₂ (rotS3 1 ((gaugeBool b₁ (lift v).1)⁻¹ ^ a) (lift v).2.1)) V :=
      (contMDiffOn_gaugeBool b₂).comp hx2' hu2_mem
    have hcoeff : ContMDiffOn (𝓡 6) (𝓡 1) ∞
        (fun v=>(gaugeBool b₁ (lift v).1)⁻¹ ^ b *
          (gaugeBool b₂ (rotS3 1 ((gaugeBool b₁ (lift v).1)⁻¹ ^ a) (lift v).2.1))⁻¹ ^ c) V :=
      ((contMDiff_circle_zpow b).comp_contMDiffOn (contMDiff_circle_inv.comp_contMDiffOn hu1)).mul
        ((contMDiff_circle_zpow c).comp_contMDiffOn (contMDiff_circle_inv.comp_contMDiffOn hu2))
    have h2 : ContMDiffOn (𝓡 6) (𝓡 2) ∞
        (fun v=>rotS2 ((gaugeBool b₁ (lift v).1)⁻¹ ^ b *
          (gaugeBool b₂ (rotS3 1 ((gaugeBool b₁ (lift v).1)⁻¹ ^ a) (lift v).2.1))⁻¹ ^ c)
          (hopf (lift v).2.2)) V :=
      contMDiff_rotS2.comp_contMDiffOn
        (hcoeff.prodMk (contMDiff_hopf.comp (contMDiff_snd.comp (contMDiff_snd.comp hlift_sm))).contMDiffOn)
    exact h1.prodMk h2
  have hch_mem : eChart a b c d₁ d₂ d₃∈IsManifold.maximalAtlas (𝓡 6) ∞ (ESpace a b c) :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self (d₁,d₂,d₃))
  have hcomp_at : ContMDiffAt (𝓡 6) ((𝓡 4).prod (𝓡 2)) ∞ (fun w=>locF (eChart a b c d₁ d₂ d₃ w)) e :=
    (hloc_sm.contMDiffAt (hV_open.mem_nhds (by
      show (eChart a b c d₁ d₂ d₃).symm (eChart a b c d₁ d₂ d₃ e)∈eOpenX a b c b₁ b₂
      rw [(eChart a b c d₁ d₂ d₃).left_inv hed];exact he))).comp e
      ((contMDiffOn_of_mem_maximalAtlas hch_mem).contMDiffAt ((eChart a b c d₁ d₂ d₃).open_source.mem_nhds hed))
  have hev : ∀ᶠ w in nhds e,eTrivXTo a b c b₁ b₂ w=locF (eChart a b c d₁ d₂ d₃ w):=by
    filter_upwards [hopen.mem_nhds ⟨hed,he⟩] with w hw
    have hw_eq : qE a b c (lift (eChart a b c d₁ d₂ d₃ w))=w:=by
      rw [hlift_eq,(eChart a b c d₁ d₂ d₃).left_inv hw.1]
    have hv_mem : eChart a b c d₁ d₂ d₃ w∈V:=by
      show (eChart a b c d₁ d₂ d₃).symm (eChart a b c d₁ d₂ d₃ w)∈eOpenX a b c b₁ b₂
      rw [(eChart a b c d₁ d₂ d₃).left_inv hw.1];exact hw.2
    conv_lhs=>rw [← hw_eq]
    exact eTrivXTo_qE_of_mem a b c b₁ b₂ (hV_mem _ hv_mem)
  exact (hcomp_at.congr_of_eventuallyEq hev).contMDiffWithinAt
lemma contMDiffOn_eTrivXInv (a b c : ℤ) (b₁ b₂ : Bool) :
    ContMDiffOn ((𝓡 4).prod (𝓡 2)) (𝓡 6) ∞ (eTrivXInv a b c b₁ b₂)
      ((xChart a b₁ b₂).source ×ˢ Set.univ):=by
  intro ξq hξq
  obtain ⟨b₃,hb₃⟩:=exists_s2Open_mem ξq.2
  have hopen : IsOpen ((xChart a b₁ b₂).source ×ˢ s2Open b₃) :=
    (xChart a b₁ b₂).open_source.prod (isOpen_s2Open b₃)
  let F : XSpace a × S2Type → ESpace a b c:=fun r =>
    qE a b c (secBool b₁ (xTrivTo a b₁ r.1).1,secBool b₂ (xTrivTo a b₁ r.1).2,secBool b₃ r.2)
  have htr : ContMDiffOn ((𝓡 4).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun r : XSpace a × S2Type=>xTrivTo a b₁ r.1) ((xChart a b₁ b₂).source ×ˢ s2Open b₃) :=
    (contMDiffOn_xTrivTo a b₁).comp contMDiffOn_fst (fun _ hr=>hr.1.1)
  have h1 : ContMDiffOn ((𝓡 4).prod (𝓡 2)) (𝓡 3) ∞
      (fun r : XSpace a × S2Type=>secBool b₁ (xTrivTo a b₁ r.1).1)
      ((xChart a b₁ b₂).source ×ˢ s2Open b₃) :=
    (contMDiffOn_secBool b₁).comp (contMDiff_fst.comp_contMDiffOn htr) (fun _ hr=>hr.1.2.1)
  have h2 : ContMDiffOn ((𝓡 4).prod (𝓡 2)) (𝓡 3) ∞
      (fun r : XSpace a × S2Type=>secBool b₂ (xTrivTo a b₁ r.1).2)
      ((xChart a b₁ b₂).source ×ˢ s2Open b₃) :=
    (contMDiffOn_secBool b₂).comp (contMDiff_snd.comp_contMDiffOn htr) (fun _ hr=>hr.1.2.2)
  have h3 : ContMDiffOn ((𝓡 4).prod (𝓡 2)) (𝓡 3) ∞
      (fun r : XSpace a × S2Type=>secBool b₃ r.2)
      ((xChart a b₁ b₂).source ×ˢ s2Open b₃) :=
    (contMDiffOn_secBool b₃).comp contMDiffOn_snd (fun _ hr=>hr.2)
  have hF_sm : ContMDiffOn ((𝓡 4).prod (𝓡 2)) (𝓡 6) ∞ F ((xChart a b₁ b₂).source ×ˢ s2Open b₃) :=
    (contMDiff_qE a b c).comp_contMDiffOn (h1.prodMk (h2.prodMk h3))
  have hcongr : ∀ r∈(xChart a b₁ b₂).source ×ˢ s2Open b₃,F r=eTrivXInv a b c b₁ b₂ r:=by
    intro r hr
    exact (eTrivXInv_eq_secBool a b c b₁ b₂ b₃ hr.2).symm
  exact ((hF_sm.congr (fun r hr=>(hcongr r hr).symm)).contMDiffAt (hopen.mem_nhds ⟨hξq.1,hb₃⟩)).contMDiffWithinAt
def eBundleXChart (a b c : ℤ) (b₁ b₂ : Bool) :
    PartialDiffeomorph (𝓡 6) ((𝓡 4).prod (𝓡 2)) (ESpace a b c) (XSpace a × S2Type) ∞ :=
  { toFun:=eTrivXTo a b c b₁ b₂
    invFun:=eTrivXInv a b c b₁ b₂
    source:=eOpenX a b c b₁ b₂
    target:=(xChart a b₁ b₂).source ×ˢ Set.univ
    map_source':=fun e he=>⟨by rw [eTrivXTo_fst];exact he,Set.mem_univ _⟩
    map_target':=fun ξq hξq=>by
      show projEX a b c (eTrivXInv a b c b₁ b₂ (ξq.1,ξq.2))∈(xChart a b₁ b₂).source
      rw [← eTrivXTo_fst a b c b₁ b₂,eTrivXTo_eTrivXInv a b c b₁ b₂ ξq.2 hξq.1];exact hξq.1
    left_inv':=fun _ he=>eTrivXInv_eTrivXTo a b c b₁ b₂ he
    right_inv':=fun ξq hξq=>eTrivXTo_eTrivXInv a b c b₁ b₂ ξq.2 hξq.1
    open_source:=isOpen_eOpenX a b c b₁ b₂
    open_target:=(xChart a b₁ b₂).open_source.prod isOpen_univ
    contMDiffOn_toFun:=contMDiffOn_eTrivXTo a b c b₁ b₂
    contMDiffOn_invFun:=contMDiffOn_eTrivXInv a b c b₁ b₂ }
lemma rotS2_eq_of_stPlusInvC_one {u v : Circle} (h : rotS2 u (stPlusInvC 1)=rotS2 v (stPlusInvC 1)) :
    u=v:=by
  have hw:=congrArg s2W h
  simp only [s2W_rotS2,stPlusInvC,s2W_mkS2] at hw
  have h1 : (2 : ℂ) * 1 / ((1+Complex.normSq (1 : ℂ) : ℝ) : ℂ)=1:=by
    simp [Complex.normSq_one];norm_num
  rw [h1,mul_one,mul_one] at hw
  exact Subtype.ext hw
lemma circleStructure_projEX (a b c : ℤ) :
    CircleStructure S2 (EManifold a b c) (XManifold a) (projEX a b c):=by
  let A : BundleAtlas S2 (EManifold a b c) (XManifold a) (projEX a b c) :=
    { onto:=surjective_projEX a b c
      U:=fun ξ=>(xChart a (xChartIdx a ξ).1 (xChartIdx a ξ).2).source
      isOpen:=fun ξ=>(xChart a (xChartIdx a ξ).1 (xChartIdx a ξ).2).open_source
      covers:=fun ξ=>mem_xChart_xChartIdx a ξ
      chart:=fun ξ=>eBundleXChart a b c (xChartIdx a ξ).1 (xChartIdx a ξ).2
      source:=fun _=>rfl
      target:=fun _=>rfl
      overBase:=fun ξ e _=>eTrivXTo_fst a b c (xChartIdx a ξ).1 (xChartIdx a ξ).2 e }
  have htrans : ∀ ξ₁ ξ₂ e,projEX a b c e∈A.U ξ₁ → projEX a b c e∈A.U ξ₂ →
      (A.chart ξ₂ e).2 =
        rotS2 (gX a b c (xChartIdx a ξ₁).1 (xChartIdx a ξ₁).2
          (xChartIdx a ξ₂).1 (xChartIdx a ξ₂).2 (projEX a b c e)) (A.chart ξ₁ e).2:=by
    intro ξ₁ ξ₂ e h1 h2
    have hinv:=eTrivXInv_eTrivXTo a b c (xChartIdx a ξ₁).1 (xChartIdx a ξ₁).2 (e:=e) h1
    have htr:=eTrivXTo_eTrivXInv_trans a b c (xChartIdx a ξ₁).1 (xChartIdx a ξ₁).2
      (xChartIdx a ξ₂).1 (xChartIdx a ξ₂).2 (ξ:=(eTrivXTo a b c (xChartIdx a ξ₁).1 (xChartIdx a ξ₁).2 e).1)
      (eTrivXTo a b c (xChartIdx a ξ₁).1 (xChartIdx a ξ₁).2 e).2
      (by rw [eTrivXTo_fst];exact h1) (by rw [eTrivXTo_fst];exact h2)
    rw [Prod.mk.eta,hinv,eTrivXTo_fst] at htr
    exact congrArg Prod.snd htr
  refine ⟨A,rotS2,fun ξ₁ ξ₂ t =>
      gX a b c (xChartIdx a ξ₁).1 (xChartIdx a ξ₁).2 (xChartIdx a ξ₂).1 (xChartIdx a ξ₂).2 t,
    contMDiff_rotS2,rotS2_one,rotS2_mul,?_,?_,htrans⟩
  · intro ξ₁ ξ₂
    exact contMDiffOn_gX a b c (xChartIdx a ξ₁).1 (xChartIdx a ξ₁).2
      (xChartIdx a ξ₂).1 (xChartIdx a ξ₂).2
  · intro ξ₁ ξ₂ ξ₃ t h1 h2 h3
    let e:=eTrivXInv a b c (xChartIdx a ξ₁).1 (xChartIdx a ξ₁).2 (t,stPlusInvC 1)
    have htr1 : eTrivXTo a b c (xChartIdx a ξ₁).1 (xChartIdx a ξ₁).2 e=(t,stPlusInvC 1) :=
      eTrivXTo_eTrivXInv a b c (xChartIdx a ξ₁).1 (xChartIdx a ξ₁).2 (stPlusInvC 1) h1
    have hp : projEX a b c e=t:=by
      rw [← eTrivXTo_fst a b c (xChartIdx a ξ₁).1 (xChartIdx a ξ₁).2,htr1]
    have h13:=htrans ξ₁ ξ₃ e (by rwa [hp]) (by rwa [hp])
    have h12:=htrans ξ₁ ξ₂ e (by rwa [hp]) (by rwa [hp])
    have h23:=htrans ξ₂ ξ₃ e (by rwa [hp]) (by rwa [hp])
    have he1 : (A.chart ξ₁ e).2=stPlusInvC 1:=congrArg Prod.snd htr1
    rw [hp,he1] at h13 h12
    rw [hp,h12,← rotS2_mul] at h23
    exact rotS2_eq_of_stPlusInvC_one (h13.symm.trans h23)
lemma ruledSurface_XManifold (k : ℤ) : RuledSurface S2 (XManifold k) k (projX k):=by
  refine ⟨hirzebruch_smoothBundle k,?_⟩
  constructor
  · rintro ⟨Φ⟩
    by_contra hodd
    obtain ⟨Ψ⟩:=hirzebruch_diffeo_one_of_odd hodd
    exact hirzebruch_one_not_diffeo_prod ⟨Ψ.symm.trans Φ⟩
  · intro hev
    exact hirzebruch_diffeo_of_even hev
lemma hirzebruch_diffeo_iff_even_iff (a c : ℤ) :
    Nonempty (Diffeomorph (𝓡 (XManifold a).dim) (𝓡 (XManifold c).dim)
      (XManifold a).space (XManifold c).space ∞)↔(Even a↔Even c):=by
  constructor
  · rintro ⟨Φ⟩
    constructor
    · intro ha
      obtain ⟨Ψ⟩:=hirzebruch_diffeo_of_even ha
      exact (ruledSurface_XManifold c).2.mp ⟨Φ.symm.trans Ψ⟩
    · intro hc
      obtain ⟨Ψ⟩:=hirzebruch_diffeo_of_even hc
      exact (ruledSurface_XManifold a).2.mp ⟨Φ.trans Ψ⟩
  · intro hiff
    by_cases ha : Even a
    · have hc : Even c:=hiff.mp ha
      obtain ⟨Φa⟩:=hirzebruch_diffeo_of_even ha
      obtain ⟨Φc⟩:=hirzebruch_diffeo_of_even hc
      exact ⟨Φa.trans Φc.symm⟩
    · have hc : ¬ Even c:=fun h=>ha (hiff.mpr h)
      obtain ⟨Φa⟩:=hirzebruch_diffeo_one_of_odd ha
      obtain ⟨Φc⟩:=hirzebruch_diffeo_one_of_odd hc
      exact ⟨Φa.trans Φc.symm⟩
lemma twoPresentations_E (a b c : ℤ) : TwoPresentations a c (EManifold a b c) (qE a b c):=by
  refine ⟨S2,XManifold a,XManifold c,projEX a b c,projX a,projX c,
    ⟨Diffeomorph.refl (𝓡 2) S2Type ∞⟩,
    ruledSurface_XManifold a,ruledSurface_XManifold c,
    hirzebruch_diffeo_iff_even_iff a c,
    circleStructure_projEX a b c,circleStructure_projES2 a b c,?_,?_⟩
  · intro x y
    change qX a (x.1,x.2.1)=qX a (y.1,y.2.1)↔_
    exact qX_eq_iff a (x.1,x.2.1) (y.1,y.2.1)
  · intro x y
    change hopf x.1=hopf y.1↔∃ u : Circle,Rotated x.1 y.1 u u
    exact hopf_eq_iff x.1 y.1
theorem conjunct3 :
    ∀ a b c : ℤ,∃ (E : ClosedManifold) (Q : S3 × S3 × S3 → E.space),
      TorusQuotient a b c E Q∧TwoPresentations a c E Q :=
  fun a b c=>⟨EManifold a b c,qE a b c,torusQuotient_E a b c,twoPresentations_E a b c⟩
end MO20971.Biquotient
end
theorem OMA.solution : type_of% @OMA.S_mo_20971.main :=
  ⟨MO20971.Ehresmann.conjunct1,
   MO20971.Ehresmann.conjunct2,
   MO20971.Biquotient.conjunct3⟩
end
