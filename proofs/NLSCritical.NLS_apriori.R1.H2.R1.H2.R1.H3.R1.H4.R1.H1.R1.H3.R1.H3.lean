import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H3.R1.H3`
(Killip-Visan 2012, Theorem 4.2: Low-frequency L^2 mass decay for finite-mass rapid frequency cascades).
Credit: @ssydyc2
-/

namespace OMA.CA
noncomputable section
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace Metric
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace
abbrev RR:=ℝ
abbrev CC:=ℂ
abbrev EE:=ℝ≥0∞
abbrev a0:=NLSCritical.LocalSchwartzSolution
abbrev eR:=ENNReal.ofReal
abbrev FT:=Lp.fourierTransformₗᵢ (EuclideanSpace RR (Fin 3)) CC
abbrev vl {α:Type*} [MeasureSpace α]:Measure α:=volume
abbrev a3 {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] (f:α->E) (s:Set α) (μ:Measure α:=by volume_tac):=IntegrableOn f s μ
abbrev a4 {α β:Type*} [MeasurableSpace α] [TopologicalSpace β] (f:α->β) (μ:Measure α:=by volume_tac):=AEStronglyMeasurable f μ
abbrev SMs {α β:Type*} [MeasurableSpace α] [TopologicalSpace β] (f:α->β):=StronglyMeasurable f
abbrev a5 {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] (f:α->β):=Measurable f
abbrev a6 {α:Type*} [MeasurableSpace α] (s:Set α):=MeasurableSet s
abbrev SW:=SchwartzMap
abbrev fC:=Real.fourierChar
abbrev sR:=starRingEnd CC
abbrev cI:=Complex.I
abbrev a7 {α β:Type*} [TopologicalSpace α] [Zero β] (f:α->β):=HasCompactSupport f
abbrev MS:=MeasurableSpace
abbrev a8 {α:Type*} [Preorder α] [LocallyFiniteOrder α] (a b:α):=Finset.Icc a b
alias a9:=Complex.norm_real
alias aa:=Complex.continuous_ofReal
lemma ab:Continuous eR:=ENNReal.continuous_ofReal
alias ad:=Complex.continuous_exp
alias af:=Complex.continuous_conj
alias ag:=Real.continuous_fourierChar
alias cNZ:=Complex.ofReal_ne_zero
alias ah:=Complex.norm_conj
alias ai:=Real.fourierChar_apply
alias rN:=Real.norm_of_nonneg
lemma aj {p q:RR} (hp:0<=p:=by positivity):eR (p*q)=eR p*eR q:=ENNReal.ofReal_mul hp
lemma al {p q:RR} (hp:0<=p:=by positivity) (hq:0<=q:=by positivity):eR (p+q)=eR p+eR q:=ENNReal.ofReal_add hp hq
lemma am {p x:RR} (hp:0<=p:=by positivity) (hx:0<=x:=by norm_num):eR p^x=eR (p^x):=ENNReal.ofReal_rpow_of_nonneg hp hx
lemma ao {p q:RR} (h:p<=q):eR p<=eR q:=ENNReal.ofReal_le_ofReal h
lemma eRt {a:EE} (h:a≠⊤):eR a.toReal=a:=ENNReal.ofReal_toReal h
lemma ap {p:RR} (hp:0<=p):(eR p).toReal=p:=ENNReal.toReal_ofReal hp
lemma eRz:eR 0=0:=ENNReal.ofReal_zero
lemma eR1:eR 1=1:=ENNReal.ofReal_one
lemma aq {p:RR} (hp:0<=p) (n:ℕ):eR (p^n)=eR p^n:=ENNReal.ofReal_pow hp n
lemma ar {p:RR}:0<eR p↔0<p:=ENNReal.ofReal_pos
lemma au {p:RR}:eR p≠⊤:=ENNReal.ofReal_ne_top
lemma cJ {E:Type*} [SeminormedAddCommGroup E] (x:E):eR ‖x‖=‖x‖ₑ:=ofReal_norm x
alias aw:=Real.rpow_nonneg
alias ax:=Real.rpow_le_rpow
alias ay:=Real.rpow_two
alias az:=measurableSet_Icc
alias mIoo:=measurableSet_Ioo
alias aB:=measurableSet_Ioc
alias mCB:=measurableSet_closedBall
alias aC:=measurableSet_le
alias aF:=measurableSet_lt
alias aG:=smul_eq_mul
lemma aH (z:Circle) (w:CC):z•w=(z:CC)*w:=by rw[Circle.smul_def,smul_eq_mul]
alias aI:=measurable_fst
alias aJ:=measurable_snd
alias aK:=measurable_id
alias aL:=continuous_fst
alias aP:=continuous_snd
alias aQ:=continuous_id
alias cN:=continuous_norm
alias iM:=Set.indicator_of_mem
alias aR:=Set.indicator_of_notMem
alias oF:=Eventually.of_forall
alias nN:=norm_nonneg
alias nM:=norm_mul
alias nA:=norm_add_le
alias nS:=norm_sub_le
alias sN:=sq_nonneg
alias mR:=mul_le_mul_of_nonneg_right
alias mL:=mul_le_mul_of_nonneg_left
alias aS:=pow_le_pow_left₀
alias aT:=dist_zero_right
alias iN:=integral_nonneg
alias aU:=integral_congr_ae
alias aV:=integral_indicator
alias aW:=integrable_indicator_iff
alias iMN:=integral_mono_of_nonneg
lemma aX {α:Type*} [MeasurableSpace α] {μ:Measure α} {f:α->RR} (h1:Integrable f μ) (h2:0≤ᵐ[μ] f):eR (∫ x,f x ∂μ)=∫⁻ x,eR (f x) ∂μ:=ofReal_integral_eq_lintegral_ofReal h1 h2
alias aY:=norm_integral_le_integral_norm
alias lC:=lintegral_congr
alias lM:=lintegral_mono
alias lCA:=lintegral_congr_ae
alias lInd:=lintegral_indicator
alias aZ:=lintegral_lintegral_swap
alias cC:=continuous_const
alias mC:=measurable_const
alias b1:=integral_const_mul
alias cB:=lintegral_const_mul'
alias sLM:=setLIntegral_mono'
alias sIN:=setIntegral_nonneg
alias sIM:=setIntegral_mono_on
alias b3:=ae_restrict_mem
alias b4:=integrableOn_const
alias b5:=eLpNorm_eq_lintegral_rpow_enorm_toReal
alias mN:=mul_nonneg
alias nZ:=norm_zero
alias b6:=Real.sqrt_nonneg
alias b7:=Real.sqrt_sq
alias b8:=Real.sqrt_le_sqrt
alias b9:=Real.sqrt_mul
alias ba:=Real.zero_rpow
alias bb:=Real.norm_eq_abs
alias bd:=le_max_left
alias be:=le_max_right
alias bf:=Finset.sum_congr
alias ck:=Finset.sum_le_sum
alias cP:=Finset.mul_sum
alias bi:=Finset.sum_nonneg
alias bj:=Finset.sum_eq_zero
alias fSA:=Finset.sum_add_distrib
alias bk:=integrable_finsetSum
alias bl:=integral_finsetSum
lemma bm {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace RR E] {s:Set α} (hs:MeasurableSet s) {f g:α->E} (h:EqOn f g s):∫ x in s,f x ∂μ=∫ x in s,g x ∂μ:=setIntegral_congr_fun hs h
alias bn:=integral_mono
alias aRoM:=ae_restrict_of_forall_mem
alias bo:=norm_inner_le_norm
alias bp:=Complex.conj_ofReal
alias bq:=Complex.ofReal_zero
alias mL1:=mul_le_of_le_one_right
alias br:=mul_le_of_le_one_left
alias bs:=pow_nonneg
alias bt:=setIntegral_const
alias bu:=ENNReal.rpow_natCast
alias eR1':=ENNReal.rpow_one
alias eRM':=ENNReal.rpow_mul
alias bv:=Real.rpow_natCast
alias bw:=Real.rpow_mul
alias bx:=Lp.aestronglyMeasurable
alias bz:=Lp.memLp
alias bA:=Lp.norm_def
alias bB:=div_le_div_of_nonneg_right
alias bC:=Int.add_one_le_of_lt
alias cD:=Int.toNat_of_nonneg
alias bE:=SchwartzMap.fourier_coe
alias fIv:=Real.fourierInv_eq
alias bF:=abs_of_pos
alias bG:=eLpNorm_congr_ae
lemma bH {ι:Type*} [Fintype ι] (p:EE) (β:ι->Type*) [∀ i,TopologicalSpace (β i)] (i:ι):Continuous (λ f:PiLp p β=>f i):=PiLp.continuous_apply p β i
alias bI:=PiLp.norm_apply_le
alias cz:=hasDerivAt_id
alias bK:=norm_iteratedFDeriv_zero
alias iIOL:=intervalIntegral.integral_of_le
alias bL:=Finset.sum_le_sum_of_subset_of_nonneg
alias bM:=tendsto_integral_of_dominated_convergence
lemma P0 {p:Prop} (h:p:=by positivity):p:=h
lemma n0 {p:Prop} (h:p:=by norm_num):p:=h
lemma l0 {p:Prop} (h:p:=by linarith):p:=h
lemma r0 {p:Prop} (h:p:=by ring):p:=h
abbrev F3:=Fin 3
abbrev C3:=EuclideanSpace RR (Fin 3)->CC
abbrev eSg (j:Fin 3) (a:RR):EuclideanSpace RR (Fin 3):=EuclideanSpace.single j a
abbrev fU {α:Type*} [Fintype α]:Finset α:=Finset.univ
alias aA:=ae_of_all
lemma eL {x y:EE} {z:RR} (h:x<=y) (hz:0<=z:=by norm_num):x^z<=y^z:=ENNReal.rpow_le_rpow h hz
lemma eM (x y:EE) {z:RR} (hz:0<=z:=by norm_num):(x*y)^z=x^z*y^z:=ENNReal.mul_rpow_of_nonneg x y hz
lemma rM {x y:RR} (hx:0<=x:=by positivity) (hy:0<=y:=by positivity) (z:RR):(x*y)^z=x^z*y^z:=Real.mul_rpow hx hy
alias r1:=Real.rpow_one
alias mM':=mul_le_mul'
alias aO:=abs_of_nonneg
alias dN:=div_nonneg
alias aD:=add_nonneg
alias aN:=abs_nonneg
alias pP:=pow_pos
alias iA:=integral_add
alias iS:=integral_sub
alias fK:=Finset.single_le_sum
alias f1:=Finset.mem_univ
lemma iV {a:RR} (h:0<=a):0<=a⁻¹:=inv_nonneg.mpr h
alias lT:=lt_of_lt_of_le
alias dC:=contDiff_const
alias dI:=contDiff_id
abbrev _root_.Continuous.aM:=@Continuous.aestronglyMeasurable
abbrev _root_.Measurable.aM:=@Measurable.aestronglyMeasurable
abbrev _root_.ContinuousOn.aM:=@ContinuousOn.aestronglyMeasurable
abbrev _root_.AEMeasurable.aM:=@AEMeasurable.aestronglyMeasurable
abbrev _root_.MeasureTheory.Integrable.aM:=@MeasureTheory.Integrable.aestronglyMeasurable
abbrev _root_.MeasureTheory.MemLp.aM:=@MeasureTheory.MemLp.aestronglyMeasurable
abbrev _root_.MeasureTheory.StronglyMeasurable.aM:=@MeasureTheory.StronglyMeasurable.aestronglyMeasurable
abbrev _root_.ContDiff.cn:=@ContDiff.continuous
abbrev _root_.SchwartzMap.cn:=@SchwartzMap.continuous
abbrev _root_.ContinuousLinearMap.cn:=@ContinuousLinearMap.continuous
abbrev _root_.LinearIsometry.cn:=@LinearIsometry.continuous
abbrev _root_.ContinuousMap.cn:=@ContinuousMap.continuous
abbrev _root_.ContinuousLinearEquiv.cn:=@ContinuousLinearEquiv.continuous
abbrev _root_.Differentiable.cn:=@Differentiable.continuous
abbrev _root_.ContDiff.df:=@ContDiff.differentiable
abbrev _root_.Continuous.iC:=@Continuous.integrable_of_hasCompactSupport
abbrev _root_.Continuous.cO:=@Continuous.continuousOn
abbrev _root_.ContDiffOn.cO:=@ContDiffOn.continuousOn
abbrev _root_.Continuous.cC:=@Continuous.comp_continuousOn
abbrev _root_.MeasureTheory.Integrable.iO:=@MeasureTheory.Integrable.integrableOn
abbrev _root_.Measurable.pC:=@Measurable.pow_const
abbrev _root_.AEMeasurable.pC:=@AEMeasurable.pow_const
abbrev _root_.Measurable.aE:=@Measurable.aemeasurable
abbrev _root_.Continuous.aE:=@Continuous.aemeasurable
abbrev _root_.ContinuousOn.aE:=@ContinuousOn.aemeasurable
abbrev _root_.MeasureTheory.Integrable.aE:=@MeasureTheory.Integrable.aemeasurable
abbrev _root_.MeasureTheory.AEStronglyMeasurable.aE:=@MeasureTheory.AEStronglyMeasurable.aemeasurable
alias bN:=Finset.mem_Icc
alias bO:=Finset.mem_filter
alias bP:=Finset.mem_Ioc
alias bQ:=Finset.sum_comm
alias bR:=Finset.sum_mul
alias bS:=Real.sqrt_eq_rpow
alias bT:=Real.sq_sqrt
alias bU:=Real.rpow_add
alias bV:=Real.fourier_eq
alias bW:=Real.fourierInv_eq
alias bX:=Real.sqrt_zero
alias bY:=Real.sqrt_pos
alias rCS:=Real.continuous_sqrt
alias rMS:=Real.mul_self_sqrt
alias bZ:=Complex.real_smul
alias c0:=Complex.norm_I
alias c1:=ENNReal.toReal_ofNat
alias c2:=ENNReal.lintegral_mul_le_Lp_mul_Lq
lemma c3 {p q:RR} (hq:0<=q):eR p<=eR q ↔ p<=q:=ENNReal.ofReal_le_ofReal_iff hq
lemma eRSum {ι:Type*} {s:Finset ι} {f:ι->RR} (h:∀ i∈s,0<=f i):eR (∑ i∈s,f i)=∑ i∈s,eR (f i):=ENNReal.ofReal_sum_of_nonneg h
lemma eFN {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] {f:α->E} (h:Integrable f μ):eR (∫ x,‖f x‖ ∂μ)=∫⁻ x,‖f x‖ₑ ∂μ:=ofReal_integral_norm_eq_lintegral_enorm h
lemma eRe {x:RR} (h:0<=x):‖x‖ₑ=eR x:=Real.enorm_eq_ofReal h
alias c4:=ENNReal.rpow_add_of_nonneg
alias c5:=Set.mem_Ioc
alias c6:=Set.uIcc_subset_Icc
alias c7:=tendsto_const_nhds
alias c8:=SchwartzMap.fourierInv_coe
alias c9:=add_le_add
alias ca:=mul_assoc
alias cb:=Set.mem_setOf_eq
alias cc:=Circle.smul_def
alias cd:=norm_smul
alias ce:=mul_comm
alias cf:=lt_of_le_of_ne
alias cg:=Pi.add_apply
alias cA:=inv_mul_eq_div
alias tNS:=tendsto_iff_norm_sub_tendsto_zero
alias ci:=mul_zero
alias eLR:=eLpNorm_eq_lintegral_rpow_enorm
alias cj:=congrFun
alias rNg:=Real.rpow_neg
alias rRZ:=Real.rpow_zero
alias iII:=MeasureTheory.integral_Icc_eq_integral_Ioc
alias iIL:=intervalIntegral.integral_of_le
alias iIS:=intervalIntegral.integral_symm
alias fLS:=Finset.le_sup'
alias fSL':=Finset.sup'_le
alias fLO:=Finset.le_sup'_of_le
alias fSS:=Finset.sum_le_sum_of_subset
alias fCF:=Finset.card_fin
alias iMA:=integral_mono_ae
alias sMS:=setIntegral_mono_set
alias iFg:=integral_finset_sum
alias iFb:=integrable_finset_sum
alias iIF:=integrable_indicator_iff
alias iIn:=integral_indicator
alias iZr:=integral_zero
alias lAL:=lintegral_add_left'
alias lIS:=lintegral_iSup'
alias lMA:=lintegral_mono_ae
alias cON:=ContinuousLinearMap.le_opNorm
alias cl:=mul_le_mul
alias cm:=mul_pow
alias dPw:=div_pow
alias co:=one_div
alias mDC:=mul_div_cancel₀
alias cp:=div_le_iff₀
alias cq:=le_div_iff₀
alias dLt:=div_lt_iff₀
alias mPs:=mul_pos
alias dPs:=div_pos
alias iPs:=inv_pos
alias sNN:=sub_nonneg
alias sPs:=sub_pos
alias cr:=le_trans
alias lLL:=lt_of_le_of_lt
alias lOL:=le_of_lt
alias cs:=sq_abs
alias ct:=abs_mul
alias pSc:=pow_succ
alias zPw:=zero_pow
alias oPw:=one_pow
alias cu:=add_zero
alias zAd:=zero_add
alias cv:=mul_one
alias cw:=one_mul
alias cx:=sub_self
alias nMl:=neg_mul
alias mNg:=mul_neg
alias zAd0:=zpow_add₀
alias cOM:=Complex.ofReal_mul
alias cOS:=Complex.ofReal_sub
alias cOP:=Complex.ofReal_pow
alias lCS:=Lp.coeFn_sub
alias lCA':=Lp.coeFn_add
alias cy:=Lp.coeFn_smul
alias pSA:=Pi.sub_apply
alias pZA:=Pi.zero_apply
alias pSm:=Pi.smul_apply
alias sCL:=SchwartzMap.coeFn_toLp
alias hSC:=HasCompactSupport.of_support_subset_isCompact
alias vFC:=VectorFourier.fourierIntegral_continuous
alias rLO:=Real.rpow_lt_one_of_one_lt_of_neg
alias eIL:=enorm_integral_le_lintegral_enorm
alias hDI':=hasDerivAt_integral_of_dominated_loc_of_deriv_le
alias cFS:=continuousOn_finsetSum
alias iMD':=MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
alias eVP:=EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
alias mPA:=MeasurableEquiv.piFinSuccAbove_symm_apply
alias lCM':=lintegral_const_mul
alias iTN':=Int.toNat_of_nonneg
alias cE:=le_add_right
alias eNW:=eventually_nhdsWithin_of_forall
alias iCB:=isCompact_closedBall
alias tIF:=tendsto_integral_filter_of_dominated_convergence
alias mPN:=Measure.measurePreserving_neg
alias eRN':=ENNReal.toReal_nonneg
alias sSA:=SchwartzMap.sub_apply
alias rHC:=Real.holderConjugate_iff
alias sSL:=SchwartzMap.smulLeftCLM_apply_apply
alias cK:=zero_mul
alias cL:=le_of_eq
alias cM:=one_pos
alias fCA:=Function.comp_apply
alias rRI:=Real.rpow_intCast
alias rN1:=Real.rpow_neg_one
alias lAN:=le_add_of_nonneg_right
alias lAL':=le_add_of_nonneg_left
alias eTM:=ENNReal.toReal_mul
alias eTR:=ENNReal.toReal_rpow
alias eTP:=ENNReal.toReal_pow
alias eTA:=ENNReal.toReal_add
alias eTm:=ENNReal.toReal_mono
alias fMS':=Finset.mem_singleton_self
alias fSS':=Finset.sum_singleton
alias fOF:=Filter.Eventually.of_forall

end
end OMA.CA


namespace OMA.EndpointStrichartz
noncomputable section
open Metric OMA.CA
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace Laplacian Topology
section SchrodingerPropagator
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
abbrev R3:=EuclideanSpace RR (F3)
abbrev L2R3:=Lp (α:=R3) CC 2 (vl:Measure R3)
def q2 (t:RR) (a:R3):CC:=
 Complex.exp ((-(4*π^2*t*‖a‖^2):RR)*cI)
lemma qe (t:RR) (a:R3):‖q2 t a‖=1:=by unfold q2;exact Complex.norm_exp_ofReal_mul_I _
lemma qx (t:RR):a5 (q2 t):=by unfold q2;exact ad.measurable.comp ((aa.measurable.comp ((mC.mul (cN.measurable.pow_const 2)).neg)).mul mC)
lemma qd (t:RR):Continuous (q2 t):=by unfold q2;exact ad.comp ((aa.comp ((cC.mul (cN.pow 2)).neg)).mul cC)
lemma vq (a:R3):q2 0 a=1:=by simp[q2]
lemma vx (t s:RR) (a:R3):q2 (t+s) a=q2 t a*q2 s a:=by simp only[q2,<- Complex.exp_add];congr 1;push_cast;ring
lemma vs (t:RR) (a:R3):sR (q2 t a)=q2 (-t) a:=by simp only[q2,<- Complex.exp_conj];congr 1;simp only[map_mul,bp,Complex.conj_I];push_cast;ring
lemma qs (t:RR) (g:L2R3):MemLp (λ ξ=>q2 t ξ*(g:R3->CC) ξ) 2 vl:=by
 refine (bz g).mono ?_ ?_
 ·exact (qx t).aM.mul (bx g)
 ·exact oF λ ξ=>by rw[nM,qe,cw]
def qa (t:RR):L2R3 →ₗᵢ[CC] L2R3 where
 toFun g:=(qs t g).toLp (λ a=>q2 t a*(g:R3->CC) a)
 map_add' g₁ g₂:=by apply Lp.ext;filter_upwards [(qs t (g₁+g₂)).coeFn_toLp,(qs t g₁).coeFn_toLp,(qs t g₂).coeFn_toLp,lCA' g₁ g₂,lCA' ((qs t g₁).toLp _) ((qs t g₂).toLp _)] with a h e d b j;rw[h,j,cg,e,d,b,cg,mul_add]
 map_smul' c g:=by apply Lp.ext;filter_upwards [(qs t (c • g)).coeFn_toLp,(qs t g).coeFn_toLp,cy c g,cy c ((qs t g).toLp _)] with a h e d b;rw[h,RingHom.id_apply,b,pSm,e,d,pSm,aG,aG];ring
 norm_map' g:=by simp only[bA,LinearMap.coe_mk,AddHom.coe_mk];congr 1;refine (bG (qs t g).coeFn_toLp).trans ?_;refine eLpNorm_congr_norm_ae (oF λ a=>?_);rw[nM,qe,cw]
lemma qn (t:RR) (g:L2R3):(qa t g:R3->CC) =ᵐ[vl] λ ξ=>q2 t ξ*(g:R3->CC) ξ:=
 (qs t g).coeFn_toLp
lemma vb (g:L2R3):qa 0 g=g:=by apply Lp.ext;filter_upwards [qn 0 g] with ξ a;rw[a,vq,cw]
lemma vc (t s:RR) (g:L2R3):qa t (qa s g)=qa (t+s) g:=by apply Lp.ext;filter_upwards [qn t (qa s g),qn s g,qn (t+s) g] with ξ c b a;rw[c,b,a,vx,ca]
lemma v1 (t:RR) (d c:L2R3):inner CC (qa t d) c=inner CC d (qa (-t) c):=by rw[L2.inner_def,L2.inner_def];refine aU ?_;filter_upwards [qn t d,qn (-t) c] with ξ b a;rw[b,a,RCLike.inner_apply,RCLike.inner_apply,map_mul,vs];ring
def q0 (t:RR):L2R3 →ₗᵢ[CC] L2R3:=
 ((FT).symm.toLinearIsometry.comp (qa t)).comp (FT).toLinearIsometry
lemma vC (f:L2R3):q0 0 f=f:=by simp[q0,vb]
lemma z1 (t s:RR) (f:L2R3):q0 t (q0 s f)=q0 (t+s) f:=by simp[q0,vc]
lemma wf (t:RR) (f g:L2R3):inner CC (q0 t f) g=inner CC f (q0 (-t) g):=by
 have b:q0 t f=(FT).symm (qa t (FT f)):=rfl;have a:q0 (-t) g=(FT).symm (qa (-t) (FT g)):=rfl;rw[b,a,<- (FT).inner_map_map,LinearIsometryEquiv.apply_symm_apply,v1,<- (FT).symm.inner_map_map,LinearIsometryEquiv.symm_apply_apply]
open Classical in
def zz (t:RR) (f:R3->CC):R3->CC:=
 if h:MemLp f 2 vl then (q0 t (h.toLp f):R3->CC) else 0
lemma wq (t:RR) {f:R3->CC} (a:MemLp f 2 vl):zz t f=(q0 t (a.toLp f):R3->CC):=by simp[zz,a]
lemma zG (t:RR) {f:R3->CC} (j:MemLp f 2 vl):∫⁻ x,eR (‖zz t f x‖^2)=∫⁻ x,eR (‖f x‖^2):=by
 rw[wq t j];have h:‖q0 t (j.toLp f)‖=‖j.toLp f‖:=(q0 t).norm_map _;have a:∀ g:L2R3,∫⁻ x,eR (‖(g:R3->CC) x‖^2)=eR (‖g‖^2):=λ g=>by
  have c:=bA g;have d:eLpNorm (g:R3->CC) 2 vl=(∫⁻ x,eR (‖(g:R3->CC) x‖^2))^(1/2:RR):=by rw[b5 (by norm_num) (by norm_num)];simp only[c1];congr 1;refine lC λ x=>?_;rw[<- cJ,am (nN _) (by norm_num),rpow_two]
  have e:eLpNorm (g:R3->ℂ) 2 vl≠⊤:=Lp.eLpNorm_ne_top g;rw[c,aq eRN',eRt e,d,<- bu,<- eRM'];norm_num
 rw[a,h,<- a];refine lCA ?_;filter_upwards [j.coeFn_toLp] with x b;rw[b]
lemma qb (r:RR):‖(fC r:CC)‖=1:=
 mem_sphere_zero_iff_norm.mp (fC r).2
lemma qD {f:R3->CC} (G:Integrable f vl) (F:MemLp f 2 vl):((FT (F.toLp f):L2R3):R3->CC) =ᵐ[vl] 𝓕 f:=by
 have k:Continuous (𝓕 f):=vFC ag (innerSL RR).continuous₂ G;have v:∀ a,‖𝓕 f a‖<=∫ x,‖f x‖:=λ a=>by
  rw[bV]
  calc
   ‖∫ x,fC (-⟪x,a⟫_RR) • f x‖
    <= ∫ x,‖fC (-⟪x,a⟫_RR) • f x‖:=aY _
   _=∫ x,‖f x‖:=by
     refine aU (oF λ x=>?_)
     simp[cc,qb]
 have z:LocallyIntegrable (λ a=>((FT (F.toLp f):L2R3):R3->CC) a - 𝓕 f a) vl:=((bz _).locallyIntegrable n0).sub k.locallyIntegrable
 suffices hzero:(λ a=>((FT (F.toLp f):L2R3):R3->CC) a - 𝓕 f a) =ᵐ[vl] 0 by filter_upwards [hzero] with a e;exact sub_eq_zero.mp e
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero z λ g hg_smth hg_supp=>?_;let d:SW R3 CC:=(hg_supp.comp_left bq).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smth);have b:∀ a,(d:R3->CC) a=(g a:CC):=λ _=>rfl;have c:∀ a,sR ((d:R3->CC) a)=(g a:CC):=λ a=>by rw[b,bp]
 have A:inner CC (d.toLp 2 vl) (FT (F.toLp f)) = ∫ a,g a • 𝓕 f a:=by
  have n:inner CC (d.toLp 2 vl) (FT (F.toLp f)) = inner CC ((𝓕⁻ d).toLp 2 vl) (F.toLp f):=by
   have h:=(FT).symm.inner_map_map (d.toLp 2 vl) (FT (F.toLp f));rw[LinearIsometryEquiv.symm_apply_apply] at h;rw[<- h];congr 1;exact SchwartzMap.toLp_fourierInv_eq d
  rw[n,L2.inner_def];have w:∫ x,inner CC (((𝓕⁻ d).toLp 2 vl:R3->CC) x) ((F.toLp f:R3->CC) x) = ∫ x,sR (((𝓕⁻ d:SW R3 CC):R3->CC) x)*f x:=by refine aU ?_;filter_upwards [sCL (𝓕⁻ d) 2 vl,F.coeFn_toLp] with x h E;rw[h,E,RCLike.inner_apply,ce]
  rw[w];have C:∀ x,sR (((𝓕⁻ d:SW R3 CC):R3->CC) x) = ∫ a,fC (-⟪x,a⟫_RR) • (g a:CC):=λ x=>by rw[c8,fIv];rw[<- integral_conj];refine aU (oF λ a=>?_);simp only[aH,map_mul,c];congr 1;rw[ai,ai,<- Complex.exp_conj];congr 1;simp[real_inner_comm x a,ce,map_ofNat]
  simp_rw [C];have B:Integrable (uncurry λ x a:R3=>(fC (-⟪x,a⟫_RR) • (g a:CC))*f x) (vl.prod vl):=by
   have m:a4 (uncurry λ x a:R3=>(fC (-⟪x,a⟫_RR) • (g a:CC))*f x) (vl.prod vl):=by
    have j:Continuous (λ p:R3 × R3=>fC (-⟪p.1,p.2⟫_RR) • (g p.2:CC)):=(ag.comp (continuous_inner.neg)).smul (aa.comp (hg_smth.cn.comp aP));exact j.aM.mul (G.aM.comp_fst)
   have q:Integrable (uncurry λ x a:R3=>‖f x‖*‖(g a:CC)‖) (vl.prod vl):=G.norm.mul_prod (d.integrable.norm);refine q.mono' m (oF λ ⟨x,a⟩=>?_);simp[uncurry,cc,qb,ce]
  have r:∫ x,(∫ a,fC (-⟪x,a⟫_RR) • (g a:CC))*f x = ∫ a,(g a:CC)*𝓕 f a:=by
   have u:∀ x,(∫ a,fC (-⟪x,a⟫_RR) • (g a:CC))*f x = ∫ a,(fC (-⟪x,a⟫_RR) • (g a:CC))*f x:=λ x=>(integral_mul_const _ _).symm;simp_rw [u];rw[integral_integral_swap B];refine aU (oF λ a=>?_);dsimp only;rw[bV,<- b1];refine aU (oF λ x=>?_);simp only[aH];ring
  rw[r];refine aU (oF λ a=>?_);dsimp only;rw[bZ]
 have D:inner CC (d.toLp 2 vl) (FT (F.toLp f)) = ∫ a,g a • ((FT (F.toLp f):L2R3):R3->CC) a:=by rw[L2.inner_def];refine aU ?_;filter_upwards [sCL d 2 vl] with a e;rw[e,RCLike.inner_apply,c,bZ,ce]
 have s:Integrable (λ a=>g a • ((FT (F.toLp f):L2R3):R3->CC) a) vl:=by
  have h:Integrable (λ a=>(d:R3->CC) a*((FT (F.toLp f):L2R3):R3->CC) a) vl:=(d.memLp 2 vl).integrable_mul (bz _);refine h.congr (oF λ a=>?_);dsimp only;rw[b,bZ]
 have t:Integrable (λ a=>g a • 𝓕 f a) vl:=by
  refine (d.integrable.norm.const_mul (∫ x,‖f x‖)).mono' ?_ ?_
  ·exact (hg_smth.cn.smul k).aM
  ·exact oF λ a=>by rw[cd,bb,b,a9,bb,ce];exact mR (v a) (aN _)
 have y:∫ a,g a • (((FT (F.toLp f):L2R3):R3->CC) a - 𝓕 f a)=(∫ a,g a • ((FT (F.toLp f):L2R3):R3->CC) a) - ∫ a,g a • 𝓕 f a:=by simp_rw [smul_sub];exact iS s t
 rw[y,<- D,A,cx]
lemma qt {g:R3->CC} (H:Integrable g vl) (G:MemLp g 2 vl):(((FT).symm (G.toLp g):L2R3):R3->CC) =ᵐ[vl] 𝓕⁻ g:=by
 have m:Continuous (𝓕⁻ g):=vFC ag (innerSL RR).continuous₂.neg H;have w:∀ x,‖𝓕⁻ g x‖<=∫ a,‖g a‖:=λ x=>by rw[fIv];refine (aY _).trans_eq ?_;refine aU (oF λ a=>?_);simp[cc,qb]
 have B:LocallyIntegrable (λ x=>(((FT).symm (G.toLp g):L2R3):R3->CC) x - 𝓕⁻ g x) vl:=((bz _).locallyIntegrable n0).sub m.locallyIntegrable
 suffices hzero:(λ x=>(((FT).symm (G.toLp g):L2R3):R3->CC) x - 𝓕⁻ g x) =ᵐ[vl] 0 by filter_upwards [hzero] with x j;exact sub_eq_zero.mp j
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero B λ h hh_smth hh_supp=>?_;let d:SW R3 CC:=(hh_supp.comp_left bq).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hh_smth);have b:∀ x,(d:R3->CC) x=(h x:CC):=λ _=>rfl;have c:∀ x,sR ((d:R3->CC) x)=(h x:CC):=λ x=>bp _;have C:inner CC (d.toLp 2 vl) ((FT).symm (G.toLp g)) = ∫ x,h x • 𝓕⁻ g x:=by
  have q:inner CC (d.toLp 2 vl) ((FT).symm (G.toLp g)) = inner CC ((𝓕 d).toLp 2 vl) (G.toLp g):=by
   have e:=(FT).inner_map_map (d.toLp 2 vl) ((FT).symm (G.toLp g));rw[LinearIsometryEquiv.apply_symm_apply] at e;rw[<- e];congr 1;exact SchwartzMap.toLp_fourier_eq d
  rw[q,L2.inner_def];have y:∫ a,inner CC (((𝓕 d).toLp 2 vl:R3->CC) a) ((G.toLp g:R3->CC) a) = ∫ a,sR (((𝓕 d:SW R3 CC):R3->CC) a)*g a:=by refine aU ?_;filter_upwards [sCL (𝓕 d) 2 vl,G.coeFn_toLp] with a e F;rw[e,F,RCLike.inner_apply,ce]
  rw[y];have z:∀ a,sR (((𝓕 d:SW R3 CC):R3->CC) a) = ∫ x,fC ⟪x,a⟫_RR • (h x:CC):=λ a=>by rw[bE,bV,<- integral_conj];refine aU (oF λ x=>?_);simp only[aH,map_mul,c];congr 1;rw[ai,ai,<- Complex.exp_conj];congr 1;simp[ce,map_ofNat]
  simp_rw [z];have D:Integrable (uncurry λ a x:R3=>(fC ⟪x,a⟫_RR • (h x:CC))*g a) (vl.prod vl):=by
   have n:a4 (uncurry λ a x:R3=>(fC ⟪x,a⟫_RR • (h x:CC))*g a) (vl.prod vl):=by
    have k:Continuous (λ p:R3 × R3=>fC ⟪p.2,p.1⟫_RR • (h p.2:CC)):=(ag.comp (continuous_inner.comp (aP.prodMk aL))).smul (aa.comp (hh_smth.cn.comp aP));exact k.aM.mul (H.aM.comp_fst)
   have r:Integrable (uncurry λ a x:R3=>‖g a‖*‖(h x:CC)‖) (vl.prod vl):=H.norm.mul_prod (d.integrable.norm);refine r.mono' n (oF λ ⟨a,x⟩=>?_);simp[uncurry,cc,qb,ce]
  have s:∫ a,(∫ x,fC ⟪x,a⟫_RR • (h x:CC))*g a = ∫ x,(h x:CC)*𝓕⁻ g x:=by
   have v:∀ a,(∫ x,fC ⟪x,a⟫_RR • (h x:CC))*g a = ∫ x,(fC ⟪x,a⟫_RR • (h x:CC))*g a:=λ a=>(integral_mul_const _ _).symm;simp_rw [v];rw[integral_integral_swap D];refine aU (oF λ x=>?_);dsimp only;rw[fIv,<- b1];refine aU (oF λ a=>?_);simp only[aH,real_inner_comm a x];ring
  rw[s];refine aU (oF λ x=>?_);dsimp only;rw[bZ]
 have E:inner CC (d.toLp 2 vl) ((FT).symm (G.toLp g)) = ∫ x,h x • (((FT).symm (G.toLp g):L2R3):R3->CC) x:=by rw[L2.inner_def];refine aU ?_;filter_upwards [sCL d 2 vl] with x j;rw[j,RCLike.inner_apply,c,bZ,ce]
 have t:Integrable (λ x=>h x • (((FT).symm (G.toLp g):L2R3):R3->CC) x) vl:=by
  have e:Integrable (λ x=>(d:R3->CC) x*(((FT).symm (G.toLp g):L2R3):R3->CC) x) vl:=(d.memLp 2 vl).integrable_mul (bz _);refine e.congr (oF λ x=>?_);dsimp only;rw[b,bZ]
 have u:Integrable (λ x=>h x • 𝓕⁻ g x) vl:=by
  refine (d.integrable.norm.const_mul (∫ a,‖g a‖)).mono' ?_ ?_
  ·exact (hh_smth.cn.smul m).aM
  ·exact oF λ x=>by rw[cd,bb,b,a9,bb,ce];exact mR (w x) (aN _)
 have A:∫ x,h x • ((((FT).symm (G.toLp g):L2R3):R3->CC) x - 𝓕⁻ g x)=(∫ x,h x • (((FT).symm (G.toLp g):L2R3):R3->CC) x) - ∫ x,h x • 𝓕⁻ g x:=by simp_rw [smul_sub];exact iS t u
 rw[A,<- E,C,cx]
lemma zU {t:RR} (ht:t≠0) {f:R3->CC} (hf1:Integrable f vl) (hf2:MemLp f 2 vl):(q0 t (hf2.toLp f):R3->CC) =ᵐ[vl] λ x=>((π:CC)/(((4*π^2:RR):CC)*((t:CC)*cI)))^((3:CC)/2) *∫ y,Complex.exp (cI*((‖x-y‖^2:RR):CC)/((4*t:RR):CC))*f y:=by
 have N:((FT (hf2.toLp f):L2R3):R3->CC) =ᵐ[vl] 𝓕 f:=qD hf1 hf2;have M:MemLp (𝓕 f) 2 vl:=(bz _).ae_eq N;have J:Continuous (𝓕 f):=vFC ag (innerSL RR).continuous₂ hf1;let b:ℕ->CC:=λ n=>((4*π^2:RR):CC)*(((1/((n:RR)+1):RR):CC)+(t:CC)*cI);have v:∀ n,0<(b n).re:=λ n=>by dsimp only [b];rw[Complex.re_ofReal_mul];simp only[Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,ci,Complex.ofReal_im,Complex.I_im,cv,cx,cu];positivity
 have S:∀ n,4*π^2*|t|<=‖b n‖:=λ n=>by
  dsimp only [b];rw[nM,a9,rN (by positivity:(0:ℝ)<=4*π^2)];refine mL ?_ (by positivity)
  calc
   |t|=|(((1/((n:ℝ)+1):ℝ):ℂ)+(t:ℂ)*cI).im|:=by simp
   _<=‖(((1/((n:RR)+1):RR):CC)+(t:CC)*cI)‖:=Complex.abs_im_le_norm _
 let m:ℕ->R3->CC:=λ n a=>Complex.exp (-(b n)*((‖a‖:CC)^2));have B:∀ n,Continuous (m n):=λ n=>ad.comp (cC.mul ((aa.comp cN).pow 2));have T:∀ n a,‖m n a‖<=1:=λ n a=>by
  dsimp only [m];rw[Complex.norm_exp];apply Real.exp_le_one_iff.mpr;have r:(-(b n)*((‖a‖:ℂ)^2)).re=-((b n).re*‖a‖^2):=by rw[<- cOP,nMl,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,ci,sub_zero]
  rw[r];nlinarith only [v n,sN ‖a‖]
 have P:∀ n,Integrable (m n) vl:=λ n=>by
  have X:=GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=R3) (v n) (0:ℂ) (0:R3);exact X.congr (oF λ a=>by simp[m])
 let g:ℕ->R3->CC:=λ n a=>m n a*𝓕 f a;have p8:∀ a,‖𝓕 f a‖<=∫ y,‖f y‖:=λ a=>by
  rw[bV]
  calc
   ‖∫ y,fC (-⟪y,a⟫_RR) • f y‖
    <= ∫ y,‖fC (-⟪y,a⟫_RR) • f y‖:=aY _
   _=∫ y,‖f y‖:=aU (oF λ y=>by dsimp only;rw[aH,nM,qb,cw])
 have E:∀ n,Integrable (g n) vl:=λ n=>((P n).norm.mul_const (∫ y,‖f y‖)).mono' ((B n).mul J).aM (oF λ a=>by dsimp only [g];rw[nM];exact mL (p8 a) (nN _))
 have c:∀ n,MemLp (g n) 2 vl:=λ n=>M.mono ((B n).mul J).aM (oF λ a=>by dsimp only [g];rw[nM];exact br (nN _) (T n a))
 have I:∀ n (w:R3),𝓕 (m n) w=((π:CC)/b n)^((3:CC)/2)*Complex.exp (-(π:CC)^2*((‖w‖:CC)^2)/b n):=λ n w=>by
  have A:=fourier_gaussian_innerProductSpace (V:=R3) (v n) w;have U:Module.finrank RR R3=3:=finrank_euclideanSpace_fin
  rw[U] at A;exact A
 have hs:∀ n (x:R3),𝓕⁻ (g n) x=∫ y,𝓕 (m n) (y-x)*f y:=λ n x=>by
  have hi:Integrable (uncurry λ a y:R3=>fC ⟪x,a⟫_RR • (m n a*(fC (-⟪y,a⟫_RR) • f y))) (vl.prod vl):=by
   have H:Continuous (λ p:R3 × R3=>fC ⟪x,p.1⟫_RR • (m n p.1*(fC (-⟪p.2,p.1⟫_RR):CC))):=(ag.comp (cC.inner aL)).smul (((B n).comp aL).mul (continuous_subtype_val.comp (ag.comp ((aP.inner aL).neg))));have s:(uncurry λ a y:R3=>fC ⟪x,a⟫_RR • (m n a*(fC (-⟪y,a⟫_RR) • f y))) = λ p:R3 × R3=>(fC ⟪x,p.1⟫_RR • (m n p.1*(fC (-⟪p.2,p.1⟫_RR):CC)))*f p.2:=by ext ⟨a,y⟩;simp[uncurry,cc,ca]
   rw[s];refine ((P n).norm.mul_prod hf1.norm).mono' (H.aestronglyMeasurable.mul hf1.aestronglyMeasurable.comp_snd) (oF λ ⟨a,y⟩=>by simp[cc,qb])
  rw[fIv];have Y:∀ a,fC ⟪a,x⟫_RR • g n a = ∫ y,fC ⟪x,a⟫_RR • (m n a*(fC (-⟪y,a⟫_RR) • f y)):=λ a=>by dsimp only [g];rw[real_inner_comm a x,bV,aH,<- b1,<- b1];refine aU (oF λ y=>by simp only[aH])
  simp_rw [Y];rw[integral_integral_swap hi];refine aU (oF λ y=>?_);dsimp only;rw[bV,<- integral_mul_const];refine aU (oF λ a=>?_);dsimp only;simp only[aH];have W:(fC ⟪x,a⟫_RR:CC)*(fC (-⟪y,a⟫_RR):CC)=(fC (-⟪a,y-x⟫_RR):CC):=by rw[ai,ai,ai,<- Complex.exp_add];congr 1;rw[inner_sub_right,real_inner_comm a y,real_inner_comm a x];push_cast;ring
  calc
   (fC ⟪x,a⟫_RR:CC)*(m n a*((fC (-⟪y,a⟫_RR):CC)*f y))
    = ((fC ⟪x,a⟫_RR:CC)*(fC (-⟪y,a⟫_RR):CC))*m n a*f y:=r0
   _=(fC (-⟪a,y-x⟫_ℝ):ℂ)*m n a*f y:=by rw[W]
 set d:CC:=((4*π^2:RR):CC)*((t:CC)*cI);have F:d≠0:=mul_ne_zero (cNZ.mpr P0) (mul_ne_zero (cNZ.mpr ht) Complex.I_ne_zero);have G:Tendsto b atTop (𝓝 d):=by
  have K:Tendsto (λ n:ℕ=>((1/((n:RR)+1):RR):CC)) atTop (𝓝 0):=(aa.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat;have h:=(c7 (x:=((4*π^2:ℝ):ℂ))).mul (K.add (c7 (x:=(t:ℂ)*cI)));simpa [b,d] using h
 have hk:(π:CC)/d∈Complex.slitPlane:=by
  rw[Complex.mem_slitPlane_iff];right;have s:(π:CC)/d=((1/(4*π*t):RR):CC)*(-cI):=by dsimp only [d];push_cast;field_simp [cNZ.mpr pi_ne_zero,cNZ.mpr ht,Complex.I_ne_zero];rw[Complex.I_sq];ring
  rw[s];simp[pi_ne_zero,ht]
 have hr:∀ n (w:R3),‖𝓕 (m n) w‖<=(4*π*|t|)^(-(3/2:RR)):=λ n w=>by
  rw[I n w,nM];have p5:‖Complex.exp (-(π:CC)^2*((‖w‖:CC)^2)/b n)‖<=1:=by
   rw[Complex.norm_exp];apply Real.exp_le_one_iff.mpr;have r:(-(π:CC)^2*((‖w‖:CC)^2)/b n).re = -(π^2*‖w‖^2*(b n).re/Complex.normSq (b n)):=by
    have p4:-(π:CC)^2*((‖w‖:CC)^2)=((-(π^2*‖w‖^2):RR):CC):=by push_cast;ring
    rw[div_eq_mul_inv,p4,Complex.re_ofReal_mul,Complex.inv_re];ring
   rw[r];linarith [dN (mN (by positivity:(0:ℝ)<=π^2*‖w‖^2) (v n).le) (Complex.normSq_nonneg (b n))]
  have p3:‖((π:CC)/b n)^((3:CC)/2)‖<=(4*π*|t|)^(-(3/2:RR)):=by
   have Q:(π:ℂ)/b n≠0:=div_ne_zero (cNZ.mpr pi_ne_zero) (λ h0=>by have:=v n;rw[h0,Complex.zero_re] at this;exact lt_irrefl 0 this);rw[Complex.cpow_def_of_ne_zero Q,Complex.norm_exp,
    show ((3:CC)/2)=((3/2:RR):CC) by push_cast;rfl,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,ci,sub_zero,Complex.log_re,
    <- Real.rpow_def_of_pos (norm_pos_iff.mpr Q),norm_div,a9,rN pi_pos.le,
    rpow_neg P0,<- inv_rpow P0]
   refine ax (by positivity) ?_ (by norm_num);have p7:0<‖b n‖:=lT (by positivity) (S n);rw[cp p7,cA,cq (by positivity:(0:ℝ)<4*π*|t|)];nlinarith only [S n,pi_pos,abs_pos.mpr ht]
  exact (mL1 (nN _) p5).trans p3
 have hd:∀ x:R3,Tendsto (λ n:ℕ=>𝓕⁻ (g n) x) atTop (𝓝 (((π:CC)/d)^((3:CC)/2) *∫ y,Complex.exp (cI*((‖x-y‖^2:RR):CC)/((4*t:RR):CC))*f y)):=λ x=>by
  simp_rw [hs];rw[<- b1];refine bM (λ y=>(4*π*|t|)^(-(3/2:RR))*‖f y‖) (λ n=>by
    have hc:Continuous (λ y:R3=>𝓕 (m n) (y-x)):=by simp_rw [I];exact cC.mul (ad.comp ((cC.mul ((aa.comp (aQ.sub cC).norm).pow 2)).div_const _))
    exact hc.aM.mul hf1.aM)
   (hf1.norm.const_mul _)
   (λ n=>oF λ y=>by rw[nM];exact mR (hr n (y-x)) (nN _))
   (oF λ y=>?_)
  have hl:Tendsto (λ n:ℕ=>((π:CC)/b n)^((3:CC)/2)) atTop (𝓝 (((π:CC)/d)^((3:CC)/2))):=by
   have hx:Tendsto (λ n:ℕ=>(π:CC)/b n) atTop (𝓝 ((π:CC)/d)):=c7.div G F;have hq:Tendsto (λ n:ℕ=>Complex.log ((π:CC)/b n)) atTop (𝓝 (Complex.log ((π:CC)/d))):=(continuousAt_clog hk).tendsto.comp hx;have hexp_lim':=(ad.tendsto _).comp (hq.mul_const ((3:ℂ)/2));have hy:(π:ℂ)/d≠0:=div_ne_zero (cNZ.mpr pi_ne_zero) F;rw[<- Complex.cpow_def_of_ne_zero hy] at hexp_lim';refine hexp_lim'.congr λ n=>?_;have hw:(π:ℂ)/b n≠0:=div_ne_zero (cNZ.mpr pi_ne_zero) (λ h0=>by have:=v n;rw[h0,Complex.zero_re] at this;exact lt_irrefl 0 this);exact (Complex.cpow_def_of_ne_zero hw _).symm
  have hv:-(π:CC)^2*((‖y-x‖:CC)^2)/d = cI*((‖x-y‖^2:RR):CC)/((4*t:RR):CC):=by rw[norm_sub_rev y x];dsimp only [d];push_cast;field_simp [cNZ.mpr pi_ne_zero,cNZ.mpr ht,Complex.I_ne_zero];rw[Complex.I_sq];ring
  have hu:Tendsto (λ n:ℕ=>Complex.exp (-(π:CC)^2*((‖y-x‖:CC)^2)/b n)) atTop (𝓝 (Complex.exp (cI*((‖x-y‖^2:RR):CC)/((4*t:RR):CC)))):=by rw[<- hv];exact (ad.tendsto _).comp (c7.div G F)
  have hn:=hl.mul (hu.mul_const (f y));refine hn.congr λ n=>?_;rw[I n (y-x)];ring
 have hb:Tendsto (λ n:ℕ=>(FT).symm ((c n).toLp (g n))) atTop (𝓝 (q0 t (hf2.toLp f))):=by
  change Tendsto (λ n:ℕ=>(FT).symm ((c n).toLp (g n))) atTop (𝓝 ((FT).symm (qa t (FT (hf2.toLp f)))));refine ((FT).symm.continuous.tendsto _).comp ?_;rw[tNS];have hm:∀ n:ℕ,‖(c n).toLp (g n)-qa t (FT (hf2.toLp f))‖^2 = ∫ a,‖(m n a-q2 t a)*𝓕 f a‖^2:=λ n=>by
   have R:(((c n).toLp (g n)-qa t (FT (hf2.toLp f)):L2R3):R3->CC) =ᵐ[vl] λ a=>(m n a-q2 t a)*𝓕 f a:=by filter_upwards [lCS ((c n).toLp (g n)) _,(c n).coeFn_toLp,qn t _,N] with a h1 z h3 h4;rw[h1,pSA,z,h3,h4];dsimp only [g];ring
   have ho:=(bz ((c n).toLp (g n)-qa t (FT (hf2.toLp f)))).ae_eq R;have z:eLpNorm (((c n).toLp (g n)-qa t (FT (hf2.toLp f)):L2R3):R3->CC) 2 vl=(∫⁻ a,eR (‖(m n a-q2 t a)*𝓕 f a‖^2))^(1/2:RR):=by rw[bG R,b5 (by norm_num) (by norm_num)];simp only[c1];congr 1;refine lC λ a=>by rw[<- cJ,am (nN _) (by norm_num),rpow_two]
   rw[bA,<- eTP,z,<- bu,<- eRM',
    show (1/2:RR)*(2:ℕ)=1 by norm_num,eR1',
    <- aX ho.norm.integrable_sq (oF λ _=>sN _),
    ap (iN λ _=>sN _)]
  have p2:Tendsto (λ n:ℕ=>∫ a,‖(m n a-q2 t a)*𝓕 f a‖^2) atTop (𝓝 0):=by
   rw[show (0:ℝ)=∫ pf:R3,(0:ℝ) by simp]
   refine bM (λ a=>4*‖𝓕 f a‖^2) (λ n=>(((B n).sub (qd t)).mul J).norm.pow 2 |>.aM) (M.norm.integrable_sq.const_mul 4) (λ n=>oF λ a=>by
     rw[rN (sN _),nM,cm];have D:‖m n a-q2 t a‖<=2:=(nS _ _).trans (by linarith [T n a,qe t a]);exact mR (by nlinarith only [D,nN (m n a-q2 t a)]) (sN _))
    (oF λ a=>by
     have Z:Tendsto (λ n:ℕ=>m n a) atTop (𝓝 (q2 t a)):=by
      have h:=(ad.tendsto _).comp ((G.neg).mul_const ((‖a‖:ℂ)^2));have p6:Complex.exp (-d*((‖a‖:ℂ)^2))=q2 t a:=by unfold q2;dsimp only [d];congr 1;push_cast;ring
      rw[p6] at h;exact h
     simpa using ((Z.sub (c7 (x:=q2 t a))).mul_const (𝓕 f a)).norm.pow 2)
  have L:=(rCS.tendsto 0).comp p2;rw[bX] at L;exact L.congr λ n=>by dsimp only [Function.comp_apply];rw[<- hm n,b7 (nN _)]
 have p1:TendstoInMeasure vl (λ n:ℕ=>(((FT).symm ((c n).toLp (g n)):L2R3):R3->CC)) atTop ((q0 t (hf2.toLp f):L2R3):R3->CC):=by refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) (by norm_num) (by norm_num) (λ n=>bx _) (bx _) ?_;have z:=(ab.tendsto 0).comp (tNS.mp hb);rw[eRz] at z;exact z.congr λ n=>by dsimp only [Function.comp_apply];rw[bA,eRt (Lp.eLpNorm_ne_top _)];exact bG (lCS _ _)
 obtain ⟨u,e,j⟩:=p1.exists_seq_tendsto_ae;have hj:∀ᵐ x,∀ n:ℕ,(((FT).symm ((c (u n)).toLp (g (u n))):L2R3):R3->CC) x=𝓕⁻ (g (u n)) x:=ae_all_iff.mpr λ n=>qt (E (u n)) (c (u n));filter_upwards [j,hj] with x k q;have C:Tendsto (λ n=>𝓕⁻ (g (u n)) x) atTop (𝓝 (((q0 t (hf2.toLp f):L2R3):R3->CC) x)):=k.congr λ n=>q n;exact tendsto_nhds_unique C ((hd x).comp e.tendsto_atTop)
lemma z7 {t:RR} (m:t≠0) {f:R3->CC} (k:Integrable f vl) (j:MemLp f 2 vl):∀ᵐ x,‖zz t f x‖<=(4*π*|t|)^(-(3/2:RR))*∫ y,‖f y‖:=by
 rw[wq t j];have g:=zU m k j;set a:ℂ:=(π:ℂ)/((4*π^2:ℝ)*((t:ℂ)*cI));have d:‖a‖=(4*π*|t|)⁻¹:=by dsimp only [a];rw[norm_div,nM,nM,c0,cv,a9,a9,a9,rN pi_pos.le,rN (by positivity),bb];have c:π≠0:=pi_pos.ne';have ht':|t|≠0:=abs_pos.mpr m |>.ne';field_simp [c,ht']
 have h:a≠0:=by rw[<- norm_ne_zero_iff,d];positivity
 have e:‖a^((3:CC)/2)‖=(4*π*|t|)^(-(3/2:RR)):=by
  rw[Complex.cpow_def_of_ne_zero h,Complex.norm_exp];have b:(Complex.log a*((3:CC)/2)).re=Real.log ‖a‖*(3/2:RR):=by
   rw[Complex.mul_re,Complex.log_re,show ((3:ℂ)/2).re=3/2 by norm_num,
    show ((3:CC)/2).im=0 by norm_num,ci,sub_zero]
  rw[b,d,Real.log_inv,nMl,<- mNg,<- Real.rpow_def_of_pos (by positivity:(0:ℝ)<4*π*|t|)]
 refine g.mono λ x hx=>?_;dsimp only at hx ⊢;rw[hx,nM,e];refine mL ?_ (by positivity)
 calc
  ‖∫ y,Complex.exp (cI*((‖x-y‖^2:RR):CC)/((4*t:RR):CC))*f y‖
   <= ∫ y,‖Complex.exp (cI*((‖x-y‖^2:RR):CC)/((4*t:RR):CC))*f y‖:=
    aY _
  _=∫ y,‖f y‖:=by
    refine aU (oF λ y=>?_)
    dsimp only
    rw[nM,show cI*((‖x-y‖^2:ℝ):ℂ)/((4*t:ℝ):ℂ) =
      ((‖x-y‖^2/(4*t):RR):CC)*cI by push_cast;ring,
     Complex.norm_exp_ofReal_mul_I,cw]
private lemma qS (f:L2R3):MemLp (λ x=>sR ((f:R3->CC) x)) 2 vl:=
 (bz f).norm.mono' (af.comp_aestronglyMeasurable (bz f).aM) (oF λ x=>by simp)
def wF:L2R3 →L[RR] L2R3:=
 LinearMap.mkContinuous
  {toFun:=λ f=>(qS f).toLp (λ x=>sR ((f:R3->CC) x))
   map_add':=λ f g=>by apply Lp.ext;filter_upwards [(qS (f+g)).coeFn_toLp,(qS f).coeFn_toLp,(qS g).coeFn_toLp,lCA' f g,lCA' ((qS f).toLp _) ((qS g).toLp _)] with x d c b a e;rw[d,e,cg,c,b,a,cg,map_add]
   map_smul':=λ r f=>by apply Lp.ext;filter_upwards [(qS (r • f)).coeFn_toLp,(qS f).coeFn_toLp,cy r f,cy r ((qS f).toLp _)] with x d c b a;simp only[RingHom.id_apply] at a ⊢;rw[d,a,pSm,c,b,pSm,bZ,bZ,map_mul,bp] }
  1
  (λ f=>by dsimp only [LinearMap.coe_mk,AddHom.coe_mk];rw[cw,bA,bA];refine cL (congr_arg ENNReal.toReal ?_);rw[bG (qS f).coeFn_toLp];exact eLpNorm_congr_norm_ae (oF λ x=>ah _))
lemma wp (f:L2R3):((wF f:L2R3):R3->CC) =ᵐ[vl] λ x=>sR ((f:R3->CC) x):=
 (qS f).coeFn_toLp
lemma zo (f:L2R3):‖wF f‖=‖f‖:=by rw[bA,bA];congr 1;rw[bG (wp f)];exact eLpNorm_congr_norm_ae (oF λ x=>ah _)
lemma vG (f g:L2R3):⟪wF f,wF g⟫_CC=⟪g,f⟫_CC:=by rw[L2.inner_def,L2.inner_def];refine aU ?_;filter_upwards [wp f,wp g] with x b a;rw[b,a,RCLike.inner_apply',RCLike.inner_apply',starRingEnd_self_apply,ce]
lemma zF (t:RR) (f:L2R3):wF (q0 t f)=q0 (-t) (wF f):=by
 have F:DenseRange (SchwartzMap.toLpCLM RR CC 2 (vl:Measure R3)):=SchwartzMap.denseRange_toLpCLM n0;have y:Continuous (λ w:L2R3=>wF (q0 t w)):=wF.cn.comp (q0 t).cn;have v:Continuous (λ w:L2R3=>q0 (-t) (wF w)):=(q0 (-t)).cn.comp wF.cn;refine cj (F.equalizer y v (funext λ a=>?_)) f;dsimp only [Function.comp_apply,SchwartzMap.toLpCLM_apply];let c:R3->ℂ:=λ x=>sR ((a:R3->ℂ) x);have g:Integrable c vl:=a.integrable.norm.mono' (af.comp a.cn).aM (oF λ x=>by simp[c]);have d:MemLp c 2 vl:=(a.memLp 2 vl).norm.mono' (af.comp a.cn).aM (oF λ x=>by simp[c]);have G:wF (a.toLp 2 vl)=d.toLp c:=by apply Lp.ext;filter_upwards [wp (a.toLp 2 vl),a.coeFn_toLp 2 vl,d.coeFn_toLp] with x p s r;rw[p,s,r]
 have j:∀ b:R3,𝓕 c b=sR (𝓕 (a:R3->CC) (-b)):=λ b=>by rw[bV,bV,<- integral_conj];refine aU (oF λ x=>?_);dsimp only [c];rw[cc,aH,aG,map_mul,ai,ai,<- Complex.exp_conj];congr 2;rw[inner_neg_right,neg_neg,map_mul,bp,Complex.conj_I];push_cast;ring
 have C:Integrable (λ b:R3=>q2 t b*𝓕 (a:R3->CC) b) vl:=by
  have k:Integrable (𝓕 (a:R3->ℂ)) vl:=by rw[<- bE a];exact (𝓕 a).integrable
  refine k.norm.mono' ((qx t).aestronglyMeasurable.mul k.aestronglyMeasurable) (oF λ b=>by rw[nM,qe,cw])
 have D:MemLp (λ b:R3=>q2 t b*𝓕 (a:R3->CC) b) 2 vl:=by
  have e:MemLp (𝓕 (a:R3->ℂ)) 2 vl:=by rw[<- bE a];exact (𝓕 a).memLp 2 vl
  exact e.norm.mono' ((qx t).aestronglyMeasurable.mul e.aestronglyMeasurable) (oF λ b=>by rw[nM,qe,cw])
 have B:Integrable (λ b:R3=>q2 (-t) b*𝓕 c b) vl:=by
  have p:Integrable (λ b:R3=>‖𝓕 (a:R3->CC) (-b)‖) vl:=by
   have k:Integrable (𝓕 (a:R3->ℂ)) vl:=by rw[<- bE a];exact (𝓕 a).integrable
   exact k.norm.comp_neg
  refine p.mono' ((qx (-t)).aestronglyMeasurable.mul (vFC ag (innerSL ℝ).continuous₂ g).aestronglyMeasurable) (oF λ b=>by rw[nM,qe,cw,j,ah])
 have E:MemLp (λ b:R3=>q2 (-t) b*𝓕 c b) 2 vl:=by
  have e:MemLp (λ b:R3=>‖𝓕 (a:R3->CC) (-b)‖) 2 vl:=by
   have h:MemLp (𝓕 (a:R3->ℂ)) 2 vl:=by rw[<- bE a];exact (𝓕 a).memLp 2 vl
   exact h.norm.comp_measurePreserving (mPN vl)
  exact e.mono' ((qx (-t)).aestronglyMeasurable.mul (vFC ag (innerSL ℝ).continuous₂ g).aestronglyMeasurable) (oF λ b=>by rw[nM,qe,cw,j,ah])
 have A:((q0 t (a.toLp 2 vl):L2R3):R3->CC) =ᵐ[vl] 𝓕⁻ (λ b=>q2 t b*𝓕 (a:R3->CC) b):=by
  have q:q0 t (a.toLp 2 vl)=(FT).symm (D.toLp _):=by change (FT).symm (qa t _)=_;congr 1;apply Lp.ext;have n:(((FT).toLinearIsometry.toLinearMap (a.toLp 2 vl):L2R3):R3->CC) =ᵐ[vl] 𝓕 (a:R3->CC):=qD a.integrable (a.memLp 2 vl);filter_upwards [qn t _,n,D.coeFn_toLp] with b p s r;rw[p,s,r]
  rw[q];exact qt C D
 have z:((q0 (-t) (wF (a.toLp 2 vl)):L2R3):R3->CC) =ᵐ[vl] 𝓕⁻ (λ b=>q2 (-t) b*𝓕 c b):=by
  rw[G];have q:q0 (-t) (d.toLp c)=(FT).symm (E.toLp _):=by change (FT).symm (qa (-t) _)=_;congr 1;apply Lp.ext;have m:(((FT).toLinearIsometry.toLinearMap (d.toLp c):L2R3):R3->CC) =ᵐ[vl] 𝓕 c:=qD g d;filter_upwards [qn (-t) _,m,E.coeFn_toLp] with b p s r;rw[p,s,r]
  rw[q];exact qt B E
 apply Lp.ext;filter_upwards [wp (q0 t (a.toLp 2 vl)),A,z] with x p s r;rw[p,s,r,fIv,fIv,<- integral_conj,<- integral_neg_eq_self _ vl];refine aU (oF λ b=>?_);dsimp only;rw[j,cc,aH,aG,map_mul,map_mul,ai,ai,<- Complex.exp_conj];have u:sR (q2 t (-b))=q2 (-t) b:=by dsimp only [q2];rw[<- Complex.exp_conj,norm_neg,map_mul,bp,Complex.conj_I];congr 1;push_cast;ring
 rw[u];congr 2;rw[inner_neg_left,map_mul,bp,Complex.conj_I];push_cast;ring
end SchrodingerPropagator
section StrichartzEstimates
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
lemma qZ (f:L2R3):Continuous (λ t:RR=>q0 t f):=by
 rw[continuous_iff_continuousAt];intro a;rw[ContinuousAt,tNS];set g:L2R3:=FT f;have s:∀ t:RR,‖q0 t f-q0 a f‖^2 = ∫ b,‖(q2 t b-q2 a b)*(g:R3->CC) b‖^2:=λ t=>by
  have d:‖q0 t f-q0 a f‖=‖qa t g-qa a g‖:=by
   have q:q0 t f-q0 a f=(FT).symm (qa t g-qa a g):=by rw[map_sub];rfl
   rw[q,(FT).symm.norm_map]
  rw[d];have j:((qa t g-qa a g:L2R3):R3->CC) =ᵐ[vl] λ b=>(q2 t b-q2 a b)*(g:R3->CC) b:=by filter_upwards [lCS (qa t g) (qa a g),qn t g,qn a g] with b d e u;rw[d,pSA,e,u];ring
  have p:=(bz (qa t g-qa a g)).ae_eq j;have e:eLpNorm ((qa t g-qa a g:L2R3):R3->CC) 2 vl=(∫⁻ b,eR (‖(q2 t b-q2 a b)*(g:R3->CC) b‖^2))^(1/2:RR):=by rw[bG j,b5 (by norm_num) (by norm_num)];simp only[c1];congr 1;refine lC λ b=>?_;rw[<- cJ,am (nN _) (by norm_num),rpow_two]
  have c:‖qa t g-qa a g‖^2=(∫⁻ b,eR (‖(q2 t b-q2 a b)*(g:R3->CC) b‖^2)).toReal:=by rw[bA,<- eTP,e,<- bu,<- eRM'];norm_num
  rw[c,<- aX p.norm.integrable_sq (oF λ _=>sN _),ap (iN λ _=>sN _)]
 have r:Tendsto (λ t:RR=>∫ b,‖(q2 t b-q2 a b)*(g:R3->CC) b‖^2) (𝓝 a) (𝓝 0):=by
  have n:Integrable (λ b=>4*‖(g:R3->CC) b‖^2) vl:=(bz g).norm.integrable_sq.const_mul 4;have v:(0:ℝ)=∫ w:R3,(0:ℝ):=(by simp);rw[v];refine tIF (λ b=>4*‖(g:R3->CC) b‖^2) ?_ ?_ n ?_
  ·exact oF λ t=>(((qd t).sub (qd a)).aM.mul (bx g)).norm.pow 2
  ·exact oF λ t=>oF λ b=>by
    rw[rN (sN _),nM,cm];have k:‖q2 t b-q2 a b‖<=2:=by
     calc
      ‖q2 t b-q2 a b‖<=‖q2 t b‖+‖q2 a b‖:=nS _ _
      _=2:=by rw[qe,qe];norm_num
    have c:‖q2 t b-q2 a b‖^2<=4:=by nlinarith [nN (q2 t b-q2 a b)]
    exact mR c (sN _)
  ·refine oF λ b=>?_
   have m:Continuous (λ t:RR=>q2 t b):=by unfold q2;exact ad.comp ((aa.comp (((cC.mul aQ).mul cC).neg)).mul cC)
   have d:=(((m.tendsto a).sub (c7 (x:=q2 a b))).mul_const ((g:R3->ℂ) b)).norm.pow 2;simpa using d
 have h:=(rCS.tendsto 0).comp r;rw[bX] at h;refine h.congr λ t=>?_;dsimp only [Function.comp_apply];rw[<- s t,b7 (nN _)]
lemma wL {X:Type*} [MS X] {s:Measure X} {t:X->RR} {F:X -> L2R3} (u:a4 t s) (v:a4 F s):a4 (λ x=>q0 (t x) (F x)) s:=by
 let d:=u.mk t;let c:=v.mk F;have a:=u.stronglyMeasurable_mk;have b:=v.stronglyMeasurable_mk;refine ⟨λ x=>q0 (d x) (c x),?_,?_⟩
 ·refine stronglyMeasurable_of_tendsto atTop (f:=λ n x=>q0 (a.approx n x) (b.approx n x)) (λ n=>((a.approx n).pair (b.approx n) |>.map (λ p:RR × L2R3=>q0 p.1 p.2)).stronglyMeasurable) ?_
  rw[tendsto_pi_nhds];intro x;rw[Metric.tendsto_atTop];intro k r;have q:=Metric.tendsto_atTop.mp (b.tendsto_approx x) (k/2) (by linarith);have m:=Metric.tendsto_atTop.mp (((qZ (c x)).tendsto (d x)).comp (a.tendsto_approx x)) (k/2) (by linarith);obtain ⟨j,g⟩:=q;obtain ⟨h,e⟩:=m;refine ⟨max j h,λ n hn=>?_⟩;have ha:dist (q0 (a.approx n x) (b.approx n x)) (q0 (a.approx n x) (c x))<k/2:=by rw[dist_eq_norm,<- map_sub,(q0 _).norm_map,<- dist_eq_norm];exact g n (cr (bd _ _) hn)
  have hb:dist (q0 (a.approx n x) (c x)) (q0 (d x) (c x))<k/2:=e n (cr (be _ _) hn);exact (dist_triangle _ _ _).trans_lt l0
 ·filter_upwards [u.ae_eq_mk,v.ae_eq_mk] with x q m
  rw[q,m]
lemma q1 {F:RR -> L2R3} {a:Measure RR} (b:a4 F a):a4 (λ s=>q0 (-s) (F s)) a:=
 wL continuous_neg.aM b
lemma qh {F:RR -> L2R3} {E:Set RR} (a:a3 F E vl):a3 (λ s=>q0 (-s) (F s)) E vl:=
 a.norm.mono' (q1 a.aM) (oF λ s=>by rw[(q0 (-s)).norm_map])
def wh (r:RR) (v:L2R3):EE:=
 ∫⁻ x,eR (‖(v:R3->CC) x‖^r)
def z2 (r:RR) (v:L2R3):EE:=
 (wh r v)^(1/r)
lemma vj {r:RR} (C:0<r) {v:ℕ -> L2R3} {w:L2R3} (B:Tendsto v atTop (𝓝 w)):wh r w<=atTop.liminf (λ n=>wh r (v n)):=by
 by_cases htop:atTop.liminf (λ n=>wh r (v n))=⊤
 ·rw[htop];exact le_top
 obtain ⟨e,c,a⟩:=exists_seq_tendsto_liminf (f:=atTop) (u:=λ n=>wh r (v n));have g:Tendsto (v ∘ e) atTop (𝓝 w):=B.comp a;have t:TendstoInMeasure vl (λ n=>((v (e n):L2R3):R3->CC)) atTop ((w:R3->CC)):=by refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) (by norm_num) (by norm_num) (λ n=>bx _) (bx _) ?_;have y:=tNS.mp g;have m:=(ab.tendsto 0).comp y;rw[eRz] at m;refine m.congr λ n=>?_;dsimp only [Function.comp_apply];rw[bA,eRt (Lp.eLpNorm_ne_top _)];exact bG (lCS _ _)
 obtain ⟨h,b,d⟩:=t.exists_seq_tendsto_ae;have k:wh r w<=atTop.liminf (λ n=>wh r (v (e (h n)))):=by
  unfold wh;have j:(λ x=>eR (‖(w:R3->CC) x‖^r)) =ᵐ[vl] λ x=>atTop.liminf (λ n=>eR (‖(v (e (h n)):R3->CC) x‖^r)):=by filter_upwards [d] with x q;have s:Continuous (λ z:CC=>eR (‖z‖^r)):=ab.comp (cN.rpow_const λ _=>Or.inr C.le);exact ((s.tendsto _).comp q).liminf_eq.symm
  rw[lCA j];exact lintegral_liminf_le' λ n=>(((bx _).norm.aE).pC r).ennreal_ofReal
 have A:atTop.liminf (λ n=>wh r (v (e (h n)))) = atTop.liminf (λ n=>wh r (v n)):=(c.comp b.tendsto_atTop).liminf_eq;rw[A] at k;exact k
lemma zV {r:RR} (d:0<r) (c:EE):IsClosed {v:L2R3 | wh r v<=c}:=by rw[<- isSeqClosed_iff_isClosed];intro v w b a;exact (vj d a).trans (Filter.liminf_le_of_frequently_le' (oF b).frequently)
lemma wj {r:RR} (e:0<r) {X:Type*} [MS X] {f:X -> L2R3} (g:SMs f):a5 (λ x=>z2 r (f x)):=by
 let _:MS L2R3:=borel L2R3;have _:BorelSpace L2R3:=⟨rfl⟩;have d:a5 (wh r):=by
  refine measurable_of_Ioi λ c=>?_;have b:IsOpen (wh r ⁻¹' Ioi c):=by
   have a:wh r ⁻¹' Ioi c={v:L2R3 | wh r v<=c}ᶜ:=by ext v;simp[mem_Ioi,not_le]
   rw[a];exact (zV e c).isOpen_compl
  exact b.measurableSet
 exact (d.pC (1/r)).comp g.measurable
end StrichartzEstimates
section EndpointStrichartz
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace RealInnerProductSpace Topology
open Classical in
def q6 (f:R3->CC):L2R3:=
 if h:MemLp f 2 vl then h.toLp f else 0
lemma qm {f:R3->ℂ} (a:MemLp f 2 vl):(q6 f:R3->ℂ) =ᵐ[vl] f:=by simp only[q6,dif_pos a];exact a.coeFn_toLp
lemma vP {f g:R3->CC} (h:MemLp f 2 vl) (e:MemLp g 2 vl):q6 (f+g)=q6 f+q6 g:=by apply Lp.ext;filter_upwards [qm (h.add e),lCA' (q6 f) (q6 g),qm h,qm e] with x d c b a;rw[d,c,cg,cg,b,a]
lemma wt:q6 (0:R3->CC)=0:=by apply Lp.ext;filter_upwards [qm (MemLp.zero (p:=2) (μ:=vl)),Lp.coeFn_zero ℂ 2 (vl:Measure R3)] with x b a;rw[b,a]
lemma zD {g:Type*} (S:Finset g) (f:g->R3->CC) (e:∀ i∈S,MemLp (f i) 2 vl):q6 (λ x=>∑ i∈S,f i x)=∑ i∈S,q6 (f i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simpa using (show q6 (λ _:R3=>(0:ℂ))=0 from wt)
 | insert a s ha ih=>
  have c:MemLp (f a) 2 vl:=e a (Finset.mem_insert_self a s);have b:MemLp (λ x=>∑ i∈s,f i x) 2 vl:=memLp_finset_sum s λ i hi=>e i (Finset.mem_insert_of_mem hi);have d:(λ x=>∑ i∈insert a s,f i x)=f a+(λ x=>∑ i∈s,f i x):=by ext x;simp[Finset.sum_insert ha]
  rw[d,vP c b,Finset.sum_insert ha,ih (λ i hi=>e i (Finset.mem_insert_of_mem hi))]
lemma w6 {f:R3->CC} (c:MemLp f 2 vl):‖q6 f‖^2=∫ x,‖f x‖^2:=by
 have a:=qm c;have b:eLpNorm ((q6 f:L2R3):R3->CC) 2 vl=(∫⁻ x:R3,eR (‖f x‖^2))^(1/2:RR):=by rw[bG a,b5 (by norm_num) (by norm_num)];simp only[c1];congr 1;refine lC λ x=>?_;rw[<- cJ,am (nN _) (by norm_num),rpow_two]
 rw[bA,<- eTP,b,<- bu,<- eRM',
  show (1/2:RR)*(2:ℕ)=1 by norm_num,eR1',
  <- aX c.norm.integrable_sq (oF λ _=>sN _),
  ap (iN λ _=>sN _)]
lemma q7 {h:RR->R3->CC} (Q:a5 (uncurry h)) (R:∀ s,MemLp (h s) 2 vl):SMs (λ s=>q6 (h s)):=by
 classical
 haveI:Fact ((1:EE)<=2):=⟨n0⟩
 haveI:Fact ((2:EE)≠⊤):=⟨n0⟩
 haveI:SecondCountableTopology L2R3:=MeasureTheory.Lp.SecondCountableTopology (E:=CC) (p:=2) (μ:=(vl:Measure R3))
 let _:MS L2R3:=borel L2R3;have _:BorelSpace L2R3:=⟨rfl⟩;have G:∀ v:L2R3,a5 (λ s=>dist (q6 (h s)) v):=by
  intro v;set a:R3->CC:=(bx v).mk (v:R3->CC);have K:(v:R3->CC) =ᵐ[vl] a:=(bx v).ae_eq_mk;have b:a5 a:=(bx v).stronglyMeasurable_mk.measurable;have N:a5 (λ s=>‖q6 (h s)‖^2):=by
   have c:(λ s=>‖q6 (h s)‖^2)=λ s=>(∫⁻ x:R3,eR (‖h s x‖^2)).toReal:=by ext s;rw[w6 (R s),<- aX (R s).norm.integrable_sq (oF λ _=>sN _),ap (iN λ _=>sN _)]
   rw[c];refine Measurable.ennreal_toReal ?_;exact Measurable.lintegral_prod_right' (ab.measurable.comp ((cN.measurable.comp Q).pow_const 2))
  have L:a5 (λ s=>(⟪v,q6 (h s)⟫_CC).re):=by
   have c:(λ s=>(⟪v,q6 (h s)⟫_CC).re)=λ s=>∫ x,(sR (a x)*h s x).re:=by ext s;rw[L2.inner_def];have B:Integrable (λ x:R3=>⟪(v:R3->CC) x,(q6 (h s):R3->CC) x⟫_CC) vl:=L2.integrable_inner v (q6 (h s));change Complex.reCLM (∫ x,⟪(v:R3->ℂ) x,(q6 (h s):R3->ℂ) x⟫_ℂ)=_;rw[<- Complex.reCLM.integral_comp_comm B];refine aU ?_;filter_upwards [K,qm (R s)] with x k j;rw[k,j];simp[RCLike.inner_apply',ce]
   rw[c];have P:SMs (λ p:RR × R3=>(sR (a p.2)*h p.1 p.2).re):=(Complex.continuous_re.measurable.comp (((af.measurable.comp (b.comp aJ)).mul Q))).stronglyMeasurable;exact P.integral_prod_right.measurable
  have M:(λ s=>dist (q6 (h s)) v)=λ s=>√(‖q6 (h s)‖^2-2*(⟪v,q6 (h s)⟫_CC).re+‖v‖^2):=by
   ext s;rw[dist_eq_norm];have q:‖q6 (h s)-v‖^2=‖q6 (h s)‖^2-2*(⟪v,q6 (h s)⟫_CC).re+‖v‖^2:=by
    rw[norm_sub_sq (𝕜:=ℂ),RCLike.re_eq_complex_re];have D:(⟪q6 (h s),v⟫_ℂ).re=(⟪v,q6 (h s)⟫_ℂ).re:=by rw[<- inner_conj_symm,Complex.conj_re]
    rw[D]
   rw[<- q,b7 (nN _)]
  rw[M];exact rCS.measurable.comp ((N.sub (mC.mul L)).add mC)
 have H:a5 (λ s=>q6 (h s)):=by
  refine measurable_of_isOpen λ U hU=>?_;let d:ℕ -> L2R3:=TopologicalSpace.denseSeq L2R3;have A:DenseRange d:=TopologicalSpace.denseRange_denseSeq L2R3;let I:Set (ℕ × ℕ):={p | Metric.ball (d p.1) ((p.2:RR)+1)⁻¹ ⊆ U};have F:U=⋃ p:ℕ × ℕ,if p∈I then Metric.ball (d p.1) ((p.2:RR)+1)⁻¹ else ∅:=by
   ext x;simp only[Set.mem_iUnion];constructor
   ·intro w
    obtain ⟨r,z,e⟩:=Metric.isOpen_iff.mp hU x w;obtain ⟨m,Q⟩:=exists_nat_gt (2/r);have t:(2:RR)/((m:RR)+1)<r:=by rw[dLt (by positivity)];have:2<(m:RR)*r:=(dLt z).mp Q;nlinarith
    have C:(0:RR)<((m:RR)+1)⁻¹:=P0;obtain ⟨_,⟨n,rfl⟩,hn⟩:=Metric.mem_closure_iff.mp (A x) ((m:RR)+1)⁻¹ C;refine ⟨(n,m),?_⟩;have J:(n,m)∈I:=by
     intro y u;apply e;rw[mem_ball] at u ⊢
     calc
      dist y x<=dist y (d n)+dist (d n) x:=dist_triangle _ _ _
      _=dist y (d n)+dist x (d n):=by rw[dist_comm (d n) x]
      _<((m:RR)+1)⁻¹+((m:RR)+1)⁻¹:=add_lt_add u hn
      _=2/((m:RR)+1):=r0
      _<r:=t
    rw[if_pos J,mem_ball];exact hn
   ·rintro ⟨p,g⟩
    by_cases hmem:p∈I
    ·rw[if_pos hmem] at g;exact hmem g
    ·rw[if_neg hmem] at g;exact False.elim g
  rw[F,Set.preimage_iUnion];refine MeasurableSet.iUnion λ p=>?_
  by_cases hmem:p∈I
  ·rw[if_pos hmem]
   exact aF (G (d p.1)) mC
  ·rw[if_neg hmem];simp
 exact H.stronglyMeasurable
lemma wr {t s:RR} (n:t≠s) {u v:L2R3} (m:Integrable (u:R3->CC) vl) (k:Integrable (v:R3->CC) vl):‖⟪q0 (-s) u,q0 (-t) v⟫_CC‖ <= (4*π*|t-s|)^(-(3/2:RR))*(∫ x,‖(u:R3->CC) x‖)*(∫ x,‖(v:R3->CC) x‖):=by
 have d:t-s≠0:=sub_ne_zero.mpr n;have c:⟪q0 (-s) u,q0 (-t) v⟫_ℂ=⟪q0 (t-s) u,v⟫_ℂ:=by rw[wf,z1,show -(-s)+-t=-(t-s) by ring,<- wf]
 rw[c,L2.inner_def];have j:=z7 d m (bz u);have a:zz (t-s) (u:R3->CC) =ᵐ[vl] (q0 (t-s) u:R3->CC):=by
  have h:=wq (t-s) (bz u);rw[Lp.toLp_coeFn u (bz u)] at h;exact Filter.EventuallyEq.of_eq h
 have b:∀ᵐ x:R3 ∂vl,‖⟪(q0 (t-s) u:R3->CC) x,(v:R3->CC) x⟫_CC‖<=((4*π*|t-s|)^(-(3/2:RR))*∫ y,‖(u:R3->CC) y‖)*‖(v:R3->CC) x‖:=by filter_upwards [j,a] with x g e;rw[<- e,RCLike.inner_apply',nM,RCLike.norm_conj];exact mR g (nN _)
 calc
  ‖∫ x,⟪(q0 (t-s) u:R3->CC) x,(v:R3->CC) x⟫_CC‖
   <= ∫ x,‖⟪(q0 (t-s) u:R3->CC) x,(v:R3->CC) x⟫_CC‖:=
    aY _
  _<=∫ x,((4*π*|t-s|)^(-(3/2:RR))*∫ y,‖(u:R3->CC) y‖)*‖(v:R3->CC) x‖:=
    iMA (L2.integrable_inner _ _).norm (k.norm.const_mul _) b
  _=(4*π*|t-s|)^(-(3/2:ℝ))*(∫ x,‖(u:R3->ℂ) x‖)*(∫ x,‖(v:R3->ℂ) x‖):=by rw[b1,ca]
lemma vA (j:ℤ) {p q:RR->RR} (X:a5 p) (W:a5 q) (Z:∀ s,0<=p s) (Y:∀ t,0<=q t) (hm:Integrable (λ s=>p s^2) vl) (hl:Integrable (λ t=>q t^2) vl):∫ t:RR,(∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),p s*q t) <= (2:RR)^j*√(∫ s,p s^2)*√(∫ t,q t^2):=by
 set D:Set (RR × RR):={z | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)};have x:a6 D:=(aC mC (aI.sub aJ)).inter (aF (aI.sub aJ) mC);have V:(0:RR)<(2:RR)^j:=P0;have E:(2:ℝ)^(j+1)-(2:ℝ)^j=(2:ℝ)^j:=by rw[zpow_add_one₀ (by norm_num:(2:ℝ)≠0)];ring
 have F:∀ t:RR,(vl (Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j))).toReal=(2:RR)^j:=λ t=>by rw[Real.volume_Ioc,ap (by linarith)];linarith [E]
 have hlen':∀ s:RR,(vl (Ico (s+(2:RR)^j) (s+(2:RR)^(j+1)))).toReal=(2:RR)^j:=λ s=>by rw[Real.volume_Ico,ap (by linarith)];linarith [E]
 have u:Integrable (λ z:RR × RR=>D.indicator (λ z=>p z.2^2) z) (vl.prod vl):=by
  rw[integrable_prod_iff' (by
   exact ((X.comp aJ).pC 2).indicator x |>.aM)]
  refine ⟨oF λ s=>?_,?_⟩
  ·have b:(λ t:RR=>D.indicator (λ z=>p z.2^2) (t,s)) = (Ico (s+(2:RR)^j) (s+(2:RR)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,D,cb,Set.mem_Ico];have c:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j<=t/\t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨g,n⟩ <;> constructor <;> linarith
    by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
    ·rw[if_pos h,if_pos (c.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (c.mpr h'))]
   rw[b];exact (aW measurableSet_Ico).mpr (b4 (hs:=measure_Ico_lt_top.ne))
  ·have b:(λ s:RR=>∫ t:RR,‖D.indicator (λ z=>p z.2^2) (t,s)‖) = λ s=>(2:RR)^j*p s^2:=by
    ext s;have d:(λ t:RR=>‖D.indicator (λ z=>p z.2^2) (t,s)‖)=(Ico (s+(2:RR)^j) (s+(2:RR)^(j+1))).indicator (λ _=>p s^2):=by
     ext t;simp only[indicator,D,cb,Set.mem_Ico];have c:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j<=t/\t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨g,n⟩ <;> constructor <;> linarith
     by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
     ·rw[if_pos h,if_pos (c.mp h),rN (sN _)]
     ·rw[if_neg h,if_neg (λ h'=>h (c.mpr h')),nZ]
    rw[d,aV measurableSet_Ico,bt,aG,Measure.real,hlen' s]
   rw[b];exact hm.const_mul _
 have v:Integrable (λ z:RR × RR=>D.indicator (λ z=>q z.1^2) z) (vl.prod vl):=by
  rw[integrable_prod_iff (by
   exact ((W.comp aI).pC 2).indicator x |>.aM)]
  refine ⟨oF λ t=>?_,?_⟩
  ·have b:(λ s:RR=>D.indicator (λ z=>q z.1^2) (t,s)) = (Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j)).indicator (λ _=>q t^2):=by
    ext s;simp only[indicator,D,cb,c5];have c:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s/\s<=t-(2:ℝ)^j):=by constructor <;> intro ⟨g,n⟩ <;> constructor <;> linarith
    by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
    ·rw[if_pos h,if_pos (c.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (c.mpr h'))]
   rw[b];exact (aW aB).mpr (b4 (hs:=measure_Ioc_lt_top.ne))
  ·have b:(λ t:RR=>∫ s:RR,‖D.indicator (λ z=>q z.1^2) (t,s)‖) = λ t=>(2:RR)^j*q t^2:=by
    ext t;have d:(λ s:RR=>‖D.indicator (λ z=>q z.1^2) (t,s)‖)=(Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j)).indicator (λ _=>q t^2):=by
     ext s;simp only[indicator,D,cb,c5];have c:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s/\s<=t-(2:ℝ)^j):=by constructor <;> intro ⟨g,n⟩ <;> constructor <;> linarith
     by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
     ·rw[if_pos h,if_pos (c.mp h),rN (sN _)]
     ·rw[if_neg h,if_neg (λ h'=>h (c.mpr h')),nZ]
    rw[d,aV aB,bt,aG,Measure.real,F t]
   rw[b];exact hl.const_mul _
 have M:Integrable (λ z:RR × RR=>D.indicator (λ z=>p z.2*q z.1) z) (vl.prod vl):=by
  refine ((u.add v).const_mul (1/2:ℝ)).mono' (((X.comp aJ).mul (W.comp aI)).indicator x).aestronglyMeasurable (oF λ z=>?_);dsimp only [Pi.add_apply]
  by_cases hz:z∈D
  ·rw[iM hz,iM hz,iM hz,rN (mN (Z _) (Y _))]
   nlinarith [sN (p z.2-q z.1)]
  ·simp[aR hz]
 have T:∫ z:RR × RR,D.indicator (λ z=>p z.2^2) z ∂(vl.prod vl)=(2:RR)^j*∫ s,p s^2:=by
  rw[integral_prod_symm _ u];have b:(λ s:RR=>∫ t:RR,D.indicator (λ z=>p z.2^2) (t,s))=λ s=>(2:RR)^j*p s^2:=by
   ext s;have d:(λ t:RR=>D.indicator (λ z=>p z.2^2) (t,s))=(Ico (s+(2:RR)^j) (s+(2:RR)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,D,cb,Set.mem_Ico];have c:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j<=t/\t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨g,n⟩ <;> constructor <;> linarith
    by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
    ·rw[if_pos h,if_pos (c.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (c.mpr h'))]
   rw[d,aV measurableSet_Ico,bt,aG,Measure.real,hlen' s]
  rw[b,b1]
 have U:∫ z:RR × RR,D.indicator (λ z=>q z.1^2) z ∂(vl.prod vl)=(2:RR)^j*∫ t,q t^2:=by
  rw[integral_prod _ v];have b:(λ t:RR=>∫ s:RR,D.indicator (λ z=>q z.1^2) (t,s))=λ t=>(2:RR)^j*q t^2:=by
   ext t;have d:(λ s:RR=>D.indicator (λ z=>q z.1^2) (t,s))=(Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j)).indicator (λ _=>q t^2):=by
    ext s;simp only[indicator,D,cb,c5];have c:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s/\s<=t-(2:ℝ)^j):=by constructor <;> intro ⟨g,n⟩ <;> constructor <;> linarith
    by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
    ·rw[if_pos h,if_pos (c.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (c.mpr h'))]
   rw[d,aV aB,bt,aG,Measure.real,F t]
  rw[b,b1]
 have S:∫ t:RR,(∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),p s*q t) = ∫ z:RR × RR,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl):=by
  rw[integral_prod _ M];congr 1;ext t;rw[<- aV aB];congr 1;ext s;simp only[indicator,D,cb,c5];have c:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s/\s<=t-(2:ℝ)^j):=by constructor <;> intro ⟨g,n⟩ <;> constructor <;> linarith
  by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
  ·rw[if_pos (c.mp h),if_pos h]
  ·rw[if_neg (λ h'=>h (c.mpr h')),if_neg h]
 rw[S];have y:∀ a > (0:RR),∫ z:RR × RR,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)<=(a/2)*((2:RR)^j*∫ s,p s^2)+(1/(2*a))*((2:RR)^j*∫ t,q t^2):=by
  intro a m
  calc
   ∫ z:RR × RR,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)
    <= ∫ z:RR × RR,((a/2)*D.indicator (λ z=>p z.2^2) z +
      (1/(2*a))*D.indicator (λ z=>q z.1^2) z) ∂(vl.prod vl):=by
     refine bn M ((u.const_mul _).add (v.const_mul _)) λ z=>?_
     by_cases hz:z∈D
     ·rw[iM hz,iM hz,iM hz]
      have w:0<=(a*p z.2-q z.1)^2:=sN _
      have H:0<=(a*p z.2-q z.1)^2/(2*a):=dN w P0
      have G:(a/2)*p z.2^2+(1/(2*a))*q z.1^2-p z.2*q z.1 =
        (a*p z.2-q z.1)^2/(2*a):=by field_simp [m.ne'];ring
      linarith
     ·simp[aR hz]
   _=(a/2)*((2:RR)^j*∫ s,p s^2)+(1/(2*a))*((2:RR)^j*∫ t,q t^2):=by
     rw[iA (u.const_mul _) (v.const_mul _),
      b1,b1,T,U]
 set A:=∫ s,p s^2;set B:=∫ t,q t^2;have J:0<=A:=iN λ _=>sN _;have I:0<=B:=iN λ _=>sN _
 by_cases hA0:A=0
 ·have k:∀ e > (0:RR),∫ z:RR × RR,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)<=e:=by
   intro e r;set a:=(2:RR)^j*B/e+1;have m:0<a:=P0;have g:=y a m;rw[hA0,ci,ci,zAd] at g;refine g.trans ?_;rw[one_div_mul_eq_div,cp (by positivity:0<2*a)];have:(2:RR)^j*B<e*a:=by
    dsimp only [a];have:e*((2:RR)^j*B/e+1)=(2:RR)^j*B+e:=by field_simp [r.ne']
    linarith
   nlinarith
  have C:∫ z:RR × RR,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)<=0:=by
   by_contra hgt;push_neg at hgt
   linarith [k _ (half_pos hgt)]
  rw[hA0,bX,ci,cK];exact C
 ·by_cases hB0:B=0
  ·have k:∀ e > (0:RR),∫ z:RR × RR,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)<=e:=by
    intro e r;set a:=e/((2:RR)^j*A+1);have m:0<a:=P0;have g:=y a m;rw[hB0,ci,ci,cu] at g;refine g.trans ?_;have:a*((2:RR)^j*A)<=e:=by dsimp only [a];rw[div_mul_eq_mul_div,cp (by positivity)];nlinarith
    linarith
   have C:∫ z:RR × RR,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)<=0:=by
    by_contra hgt;push_neg at hgt
    linarith [k _ (half_pos hgt)]
   rw[hB0,bX,ci];exact C
  ·have K:0<A:=cf J (Ne.symm hA0)
   have L:0<B:=cf I (Ne.symm hB0);set a:=√B/√A;have m:0<a:=dPs (bY.mpr L) (bY.mpr K);refine (y a m).trans_eq ?_;have N:√A*√A=A:=rMS J;have P:√B*√B=B:=rMS I;have Q:√A≠0:=(bY.mpr K).ne';have R:√B≠0:=(bY.mpr L).ne';dsimp only [a];field_simp [Q,R];nlinarith [N,P]
def Tj (j:ℤ) (P Q:RR -> L2R3):CC:=
 ∫ t:RR,∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC
lemma vD (j:ℤ) {P Q:RR -> L2R3} (hv:Integrable P vl) (hw:Integrable Q vl) (hP1:∀ s,Integrable ((P s:L2R3):R3->CC) vl) (hQ1:∀ t,Integrable ((Q t:L2R3):R3->CC) vl) (hy:Integrable (λ s=>(∫ x,‖(P s:R3->CC) x‖)^2) vl) (hx:Integrable (λ t=>(∫ x,‖(Q t:R3->CC) x‖)^2) vl):‖Tj j P Q‖<=(4*π)^(-(3/2:RR))*(2:RR)^(-(j:RR)/2) *√(∫ s,(∫ x,‖(P s:R3->CC) x‖)^2) *√(∫ t,(∫ x,‖(Q t:R3->CC) x‖)^2):=by
 let n:=hv.aM.mk P;let m:=hw.aM.mk Q;have g:SMs n:=hv.aM.stronglyMeasurable_mk;have d:SMs m:=hw.aM.stronglyMeasurable_mk;have k:P =ᵐ[vl] n:=hv.aM.ae_eq_mk;have e:Q =ᵐ[vl] m:=hw.aM.ae_eq_mk;let p:RR->RR:=λ s=>(z2 1 (n s)).toReal;let q:RR->RR:=λ t=>(z2 1 (m t)).toReal;have E:a5 p:=(wj cM g).ennreal_toReal;have H:a5 q:=(wj cM d).ennreal_toReal;have F:∀ᵐ s,p s=∫ x,‖(P s:R3->CC) x‖:=by filter_upwards [k] with s hs;dsimp only [p];rw[<- hs];unfold z2 wh;simp only[div_one,eR1',r1];rw[<- aX (hP1 s).norm (oF λ _=>nN _),ap (iN λ _=>nN _)]
 have G:∀ᵐ t,q t=∫ x,‖(Q t:R3->CC) x‖:=by filter_upwards [e] with t A;dsimp only [q];rw[<- A];unfold z2 wh;simp only[div_one,eR1',r1];rw[<- aX (hQ1 t).norm (oF λ _=>nN _),ap (iN λ _=>nN _)]
 have y:Integrable (λ s=>p s^2) vl:=hy.congr (F.mono λ s hs=>by dsimp only;rw[hs]);have B:Integrable (λ t=>q t^2) vl:=hx.congr (G.mono λ t A=>by dsimp only;rw[A]);have L:(0:RR)<(2:RR)^j:=P0;have M:∀ t s:RR,s∈Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j)->‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖<=(4*π)^(-(3/2:RR))*(2:RR)^(-(3:RR)*(j:RR)/2) *((∫ x,‖(P s:R3->CC) x‖)*(∫ x,‖(Q t:R3->CC) x‖)):=by
  intro t s hs;have K:(2:RR)^j<=t-s:=by linarith [hs.2]
  have J:0<t-s:=lT L K;have Y:t≠s:=sub_ne_zero.mp J.ne';have r:=wr Y (hP1 s) (hQ1 t);have T:|t-s|=t-s:=bF J;rw[T] at r;have Z:(4*π*(t-s))^(-(3/2:RR))<=(4*π)^(-(3/2:RR))*(2:RR)^(-(3:RR)*(j:RR)/2):=by
   rw[mul_rpow (by positivity) J.le];refine mL ?_ (by positivity)
   calc
    (t-s)^(-(3/2:RR))<=((2:RR)^j)^(-(3/2:RR)):=
      rpow_le_rpow_of_nonpos L K n0
    _=(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2):=by rw[<- rpow_intCast,<- rpow_mul (by norm_num:(0:ℝ)<=2)];congr 1;ring
  refine r.trans ?_;rw[ca];exact mR Z (mN (iN λ _=>nN _) (iN λ _=>nN _))
 have N:∀ t:RR,a3 (λ s=>⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC) (Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j)) vl:=λ t=>by
  have b:a4 (λ s=>⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC) (vl.restrict (Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j))):=(q1 hv.aM.restrict).inner aestronglyMeasurable_const;refine ((hv.norm.const_mul ‖Q t‖).iO).mono' b (oF λ s=>?_)
  calc
   ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖
    <= ‖q0 (-s) (P s)‖*‖q0 (-t) (Q t)‖:=bo _ _
   _=‖Q t‖*‖P s‖:=by rw[(q0 (-s)).norm_map,(q0 (-t)).norm_map,ce]
 have S:∀ t:RR,a3 (λ s=>p s*q t) (Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j)) vl:=λ t=>by
  have W:a3 p (Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j)) vl:=by
   have r:a3 (λ s=>(1:RR)+p s^2) (Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j)) vl:=(b4 (hs:=measure_Ioc_lt_top.ne)).add y.iO;exact r.mono' E.aM (oF λ s=>by rw[rN eRN'];nlinarith [sN (p s-1)])
  exact W.mul_const (q t)
 have R:Integrable (λ t=>∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),p s*q t) vl:=by
  have C:a6 {z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}:=(aC mC (aI.sub aJ)).inter (aF (aI.sub aJ) mC);have V:∀ t:RR,(vl (Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j))).toReal=(2:RR)^j:=λ t=>by rw[Real.volume_Ioc,ap (by rw[zpow_add_one₀ (by norm_num)];linarith)];rw[zpow_add_one₀ (by norm_num)];ring
  have hlen':∀ s:RR,(vl (Ico (s+(2:RR)^j) (s+(2:RR)^(j+1)))).toReal=(2:RR)^j:=λ s=>by rw[Real.volume_Ico,ap (by rw[zpow_add_one₀ (by norm_num)];linarith)];rw[zpow_add_one₀ (by norm_num)];ring
  have hj:Integrable (λ z:RR × RR=>({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2^2) z) (vl.prod vl):=by
   rw[integrable_prod_iff' (by
   have b:a5 (λ z:RR × RR=>({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2^2) z):=((E.comp aJ).pC 2).indicator C;exact b.aM)];refine ⟨oF λ s=>?_,?_⟩
   ·have c:(λ t:RR=>({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)) = (Ico (s+(2:RR)^j) (s+(2:RR)^(j+1))).indicator (λ _=>p s^2):=by
     ext t;simp only[indicator,cb,Set.mem_Ico];have a:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j<=t/\t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨r,D⟩ <;> constructor <;> linarith
     by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
     ·rw[if_pos h,if_pos (a.mp h)]
     ·rw[if_neg h,if_neg (λ h'=>h (a.mpr h'))]
    rw[c];exact (aW measurableSet_Ico).mpr (b4 (hs:=measure_Ico_lt_top.ne))
   ·have c:(λ s:RR=>∫ t:RR,‖({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖)=λ s=>(2:RR)^j*p s^2:=by
     ext s;have v:(λ t:RR=>‖({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖)=(Ico (s+(2:RR)^j) (s+(2:RR)^(j+1))).indicator (λ _=>p s^2):=by
      ext t;simp only[indicator,cb,Set.mem_Ico];have a:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j<=t/\t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨r,D⟩ <;> constructor <;> linarith
      by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
      ·rw[if_pos h,if_pos (a.mp h),rN (sN _)]
      ·rw[if_neg h,if_neg (λ h'=>h (a.mpr h')),nZ]
     rw[v,aV measurableSet_Ico,bt,aG,Measure.real,hlen' s]
    rw[c];exact y.const_mul _
  have hi:Integrable (λ z:RR × RR=>({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>q z.1^2) z) (vl.prod vl):=by
   rw[integrable_prod_iff (by
   have b:a5 (λ z:RR × RR=>({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>q z.1^2) z):=((H.comp aI).pC 2).indicator C;exact b.aM)];refine ⟨oF λ t=>?_,?_⟩
   ·have c:(λ s:RR=>({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>q z.1^2) (t,s)) = (Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j)).indicator (λ _=>q t^2):=by
     ext s;simp only[indicator,cb,c5];have a:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s/\s<=t-(2:ℝ)^j):=by constructor <;> intro ⟨r,D⟩ <;> constructor <;> linarith
     by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
     ·rw[if_pos h,if_pos (a.mp h)]
     ·rw[if_neg h,if_neg (λ h'=>h (a.mpr h'))]
    rw[c];exact (aW aB).mpr (b4 (hs:=measure_Ioc_lt_top.ne))
   ·have c:(λ t:RR=>∫ s:RR,‖({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>q z.1^2) (t,s)‖)=λ t=>(2:RR)^j*q t^2:=by
     ext t;have v:(λ s:RR=>‖({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>q z.1^2) (t,s)‖)=(Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j)).indicator (λ _=>q t^2):=by
      ext s;simp only[indicator,cb,c5];have a:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s/\s<=t-(2:ℝ)^j):=by constructor <;> intro ⟨r,D⟩ <;> constructor <;> linarith
      by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
      ·rw[if_pos h,if_pos (a.mp h),rN (sN _)]
      ·rw[if_neg h,if_neg (λ h'=>h (a.mpr h')),nZ]
     rw[v,aV aB,bt,aG,Measure.real,V t]
    rw[c];exact B.const_mul _
  have hf:Integrable (λ z:RR × RR=>({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2*q z.1) z) (vl.prod vl):=by
   refine ((hj.add hi).const_mul (1/2:ℝ)).mono' (((E.comp aJ).mul (H.comp aI)).indicator C).aestronglyMeasurable (oF λ z=>?_);dsimp only [Pi.add_apply]
   by_cases hz:z∈({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}:Set (RR × RR))
   ·rw[iM hz,iM hz,iM hz,rN (mN eRN' eRN')]
    nlinarith [sN (p z.2-q z.1)]
   ·simp[aR hz]
  refine hf.integral_prod_left.congr (oF λ t=>?_);dsimp only;rw[<- aV aB];congr 1;ext s;simp only[indicator,cb,c5];have a:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s/\s<=t-(2:ℝ)^j):=by constructor <;> intro ⟨r,D⟩ <;> constructor <;> linarith
  by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
  ·rw[if_pos h,if_pos (a.mp h)]
  ·rw[if_neg h,if_neg (λ h'=>h (a.mpr h'))]
 have h3:Integrable (λ t=>‖∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖) vl:=by
  have he:a4 (λ z:RR × RR=>({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_CC) z) (vl.prod vl):=by
   have C:a6 {z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}:=(aC mC (aI.sub aJ)).inter (aF (aI.sub aJ) mC);refine (AEStronglyMeasurable.inner ?_ ?_).indicator C
   ·exact (q1 hv.aM).comp_snd
   ·exact (q1 hw.aM).comp_fst
  have b:a4 (λ t=>∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC) vl:=by
   refine he.integral_prod_right'.congr (oF λ t=>?_);dsimp only;rw[<- aV aB];congr 1;ext s;simp only[indicator,cb,c5];have a:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s/\s<=t-(2:ℝ)^j):=by constructor <;> intro ⟨r,D⟩ <;> constructor <;> linarith
   by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
   ·rw[if_pos h,if_pos (a.mp h)]
   ·rw[if_neg h,if_neg (λ h'=>h (a.mpr h'))]
  have I:∀ᵐ t,‖∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖<=(4*π)^(-(3/2:RR))*(2:RR)^(-(3:RR)*(j:RR)/2) *∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),p s*q t:=by
   filter_upwards [G] with t u
   calc
    ‖∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),
      ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖
     <= ∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),
      ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖:=aY _
    _<=∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),
      ((4*π)^(-(3/2:RR))*(2:RR)^(-(3:RR)*(j:RR)/2))*(p s*q t):=by
     refine iMA (N t).norm ((S t).const_mul _) ?_
     filter_upwards [b3 aB,ae_restrict_of_ae F] with s hs w
     rw[w,u];exact M t s hs
    _=(4*π)^(-(3/2:RR))*(2:RR)^(-(3:RR)*(j:RR)/2) *
      ∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),p s*q t:=b1 _ _
  exact (R.const_mul _).mono' b.norm (I.mono λ t A=>by rwa [rN (nN _)])
 have I:∀ᵐ t,‖∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖<=(4*π)^(-(3/2:RR))*(2:RR)^(-(3:RR)*(j:RR)/2) *∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),p s*q t:=by
  filter_upwards [G] with t u
  calc
   ‖∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),
     ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖
    <= ∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),
     ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖:=aY _
   _<=∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),
     ((4*π)^(-(3/2:RR))*(2:RR)^(-(3:RR)*(j:RR)/2))*(p s*q t):=by
    refine iMA (N t).norm ((S t).const_mul _) ?_
    filter_upwards [b3 aB,ae_restrict_of_ae F] with s hs w
    rw[w,u];exact M t s hs
   _=(4*π)^(-(3/2:RR))*(2:RR)^(-(3:RR)*(j:RR)/2) *
     ∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),p s*q t:=b1 _ _
 have X:=vA j E H (λ _=>eRN') (λ _=>eRN') y B;have hg:∫ s,p s^2=∫ s,(∫ x,‖(P s:R3->CC) x‖)^2:=aU (F.mono λ s hs=>by dsimp only;rw[hs]);have hd:∫ t,q t^2=∫ t,(∫ x,‖(Q t:R3->CC) x‖)^2:=aU (G.mono λ t A=>by dsimp only;rw[A])
 calc
  ‖Tj j P Q‖
   <= ∫ t,‖∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),
     ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖:=aY _
  _<=∫ t,(4*π)^(-(3/2:RR))*(2:RR)^(-(3:RR)*(j:RR)/2) *
     ∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),p s*q t:=
    iMA h3 (R.const_mul _) I
  _=(4*π)^(-(3/2:RR))*(2:RR)^(-(3:RR)*(j:RR)/2) *
     ∫ t,∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),p s*q t:=
    b1 _ _
  _<=(4*π)^(-(3/2:RR))*(2:RR)^(-(3:RR)*(j:RR)/2) *
     ((2:RR)^j*√(∫ s,p s^2)*√(∫ t,q t^2)):=
    mL X P0
  _=(4*π)^(-(3/2:RR))*(2:RR)^(-(j:RR)/2) *
     √(∫ s,(∫ x,‖(P s:R3->CC) x‖)^2) *
     √(∫ t,(∫ x,‖(Q t:R3->CC) x‖)^2):=by
    rw[hg,hd]
    have U:(2:RR)^(-(3:RR)*(j:RR)/2)*(2:RR)^j=(2:RR)^(-(j:RR)/2):=by
     rw[<- rpow_intCast (2:ℝ) j,<- rpow_add (by norm_num:(0:ℝ)<2)]
     congr 1;ring
    calc
     (4*π)^(-(3/2:RR))*(2:RR)^(-(3:RR)*(j:RR)/2) *
       ((2:RR)^j*√(∫ s,(∫ x,‖(P s:R3->CC) x‖)^2) *
        √(∫ t,(∫ x,‖(Q t:R3->CC) x‖)^2))
      = (4*π)^(-(3/2:RR))*((2:RR)^(-(3:RR)*(j:RR)/2)*(2:RR)^j) *
       √(∫ s,(∫ x,‖(P s:R3->CC) x‖)^2) *
       √(∫ t,(∫ x,‖(Q t:R3->CC) x‖)^2):=r0
     _=_:=by rw[U]
lemma z5 {a b:RR->RR} (F:a4 a vl) (E:a4 b vl) (C:∀ t,0<=a t) (y:∀ t,0<=b t) (D:Integrable (λ t=>a t^2) vl) (z:Integrable (λ t=>b t^2) vl):∫ t,a t*b t<=√(∫ t,a t^2)*√(∫ t,b t^2):=by
 have h:Integrable (λ t=>a t*b t) vl:=by refine ((D.add z).const_mul (1/2:ℝ)).mono' (F.mul E) (oF λ t=>?_);dsimp only [Pi.add_apply];rw[rN (mN (C t) (y t))];nlinarith [sN (a t-b t)]
 set A:=∫ t,a t^2;set B:=∫ t,b t^2;have p:0<=A:=iN λ _=>sN _;have n:0<=B:=iN λ _=>sN _;have j:∀ c > (0:RR),∫ t,a t*b t<=(c/2)*A+(1/(2*c))*B:=λ c hlam_pos=>by
  calc
   ∫ t,a t*b t
    <= ∫ t,((c/2)*a t^2+(1/(2*c))*b t^2):=by
     refine bn h ((D.const_mul _).add (z.const_mul _)) λ t=>?_
     have s:0<=(c*a t-b t)^2/(2*c):=dN (sN _) P0
     have m:(c/2)*a t^2+(1/(2*c))*b t^2-a t*b t =
       (c*a t-b t)^2/(2*c):=by field_simp [hlam_pos.ne'];ring
     linarith
   _=(c/2)*A+(1/(2*c))*B:=by rw[iA (D.const_mul _) (z.const_mul _),b1,b1]
 by_cases hA0:A=0
 ·have e:∀ d > (0:RR),∫ t,a t*b t<=d:=λ d hε=>by
   set c:=B/d+1;have g:=j c (by positivity);rw[hA0,ci,zAd] at g;refine g.trans ?_;rw[one_div_mul_eq_div,cp (by positivity:0<2*c)];have:B<d*c:=by
    dsimp only [c];have:d*(B/d+1)=B+d:=by field_simp [hε.ne']
    linarith
   nlinarith
  have k:∫ t,a t*b t<=0:=by by_contra hgt;push_neg at hgt;linarith [e _ (half_pos hgt)]
  rw[hA0,bX,cK];exact k
 ·by_cases hB0:B=0
  ·have e:∀ d > (0:RR),∫ t,a t*b t<=d:=λ d hε=>by
    set c:=d/(A+1);have g:=j c (by positivity);rw[hB0,ci,cu] at g;refine g.trans ?_;have:c*A<=d:=by dsimp only [c];rw[div_mul_eq_mul_div,cp (by positivity)];nlinarith
    linarith
   have k:∫ t,a t*b t<=0:=by by_contra hgt;push_neg at hgt;linarith [e _ (half_pos hgt)]
   rw[hB0,bX,ci];exact k
  ·have q:0<A:=cf p (Ne.symm hA0)
   have r:0<B:=cf n (Ne.symm hB0);set c:=√B/√A;refine (j c (dPs (bY.mpr r) (bY.mpr q))).trans_eq ?_;have u:=rMS p;have v:=rMS n;have w:√A≠0:=(bY.mpr q).ne';have x:√B≠0:=(bY.mpr r).ne';dsimp only [c];field_simp [w,x];nlinarith [u,v]
lemma z4 {E:Set RR} {L s:RR} (F:0<L) (D:∀ r∈E,|r-s|<=L):∫⁻ r in E,eR (|r-s|^(-(1/2:RR)))<=eR (4*L^(1/2:RR)):=by
 have p:E ⊆ Icc (s-L) (s+L):=λ r hr=>by
  have h:=abs_le.mp (D r hr);exact ⟨l0,l0⟩
 have q:=lintegral_mono_set (μ:=vl) (f:=λ r:RR=>eR (|r-s|^(-(1/2:RR)))) p;refine q.trans ?_;have C:IntervalIntegrable (λ u:RR=>u^(-(1/2:RR))) vl 0 L:=intervalIntegral.intervalIntegrable_rpow' (by norm_num:-(1:RR) < -(1/2:RR));have y:a3 (λ u:RR=>u^(-(1/2:RR))) (Ioc 0 L) vl:=(intervalIntegrable_iff_integrableOn_Ioc_of_le F.le).mp C;have B:∫ u in Ioc 0 L,u^(-(1/2:RR))=2*L^(1/2:RR):=by rw[<- iIOL F.le,integral_rpow (Or.inl (by norm_num:-(1:ℝ) < -(1/2:ℝ)))];norm_num [ba (by norm_num:(1/2:ℝ)≠0)];ring
 let a:ℝ->ℝ:=(Ioc 0 L).indicator (λ u:ℝ=>u^(-(1/2:ℝ)));have b:Integrable a vl:=(aW aB).mpr y;have e:Integrable (λ u:ℝ=>a (-u)) vl:=b.comp_neg;have z:Integrable (λ u:ℝ=>a u+a (-u)) vl:=b.add e;have A:∫ u:ℝ,(a u+a (-u))=4*L^(1/2:ℝ):=by rw[iA b e,integral_neg_eq_self a vl,aV aB,B];ring
 have v:Integrable (λ r:ℝ=>a (r-s)+a (-(r-s))) vl:=z.comp_sub_right s;have w:∫ r:ℝ,(a (r-s)+a (-(r-s)))=4*L^(1/2:ℝ):=by rw[integral_sub_right_eq_self (λ u=>a u+a (-u)) s,A]
 have n:(λ r:RR=>(Icc (s-L) (s+L)).indicator (λ r=>|r-s|^(-(1/2:RR))) r) =ᵐ[vl] λ r:RR=>a (r-s)+a (-(r-s)):=by
  have m:∀ᵐ r:ℝ ∂vl,r≠s:=measure_mono_null (λ r hr=>by simpa using hr) (measure_singleton s);filter_upwards [m] with r k
  by_cases hmem:r∈Icc (s-L) (s+L)
  ·rw[iM hmem]
   rcases lt_or_gt_of_ne k with c | d
   ·have j:r-s∉Ioc 0 L:=λ h=>not_lt.mpr h.1.le (sub_neg.mpr c)
    have g:-(r-s)∈Ioc 0 L:=⟨by linarith,by linarith [hmem.1]⟩;simp only[a,aR j,iM g,zAd];rw[abs_of_neg (sub_neg.mpr c)]
   ·have j:r-s∈Ioc 0 L:=⟨sPs.mpr d,by linarith [hmem.2]⟩
    have g:-(r-s)∉Ioc 0 L:=λ h=>by linarith [h.1]
    simp only[a,iM j,aR g,cu];rw[bF (sPs.mpr d)]
  ·rw[aR hmem]
   have j:r-s∉Ioc 0 L:=λ h=>hmem ⟨by linarith [h.1,F],by linarith [h.2]⟩;have g:-(r-s)∉Ioc 0 L:=λ h=>hmem ⟨by linarith [h.2],by linarith [h.1,F]⟩;simp only[a,aR j,aR g,cu]
 have t:a3 (λ r:RR=>|r-s|^(-(1/2:RR))) (Icc (s-L) (s+L)) vl:=(aW az).mp (v.congr n.symm);have x:∫ r in Icc (s-L) (s+L),|r-s|^(-(1/2:ℝ))=4*L^(1/2:ℝ):=by rw[<- aV az,aU n,w]
 rw[<- x,aX t (oF λ _=>aw (aN _) _)]
lemma zk {E:Set RR} (hEm:a6 E) {L:RR} (hL:0<L) (hEdiam:∀ s∈E,∀ r∈E,|r-s|<=L) {P:RR -> L2R3} (hz:a3 P E vl) (hP1:∀ s∈E,Integrable (P s:R3->CC) vl) {p:RR->RR} (hp_m:a5 p) (hp_nn:∀ s,0<=p s) (hp_ae:∀ᵐ s ∂(vl.restrict E),p s^2=(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR)) (hp2_int:a3 (λ s=>p s^2) E vl):‖∫ s in E,q0 (-s) (P s)‖ <= 2*(4*π)^(-(1/4:RR))*L^(1/4:RR)*√(∫ s in E,p s^2):=by
 set v:L2R3:=∫ s in E,q0 (-s) (P s);have A:a3 (λ s=>q0 (-s) (P s)) E vl:=qh hz;have Y:⟪v,v⟫_CC=∫ s in E,∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC:=by
  let Lv:L2R3 →L[RR] CC:=
   {toLinearMap:=
     {toFun:=λ w=>⟪w,v⟫_CC
      map_add':=λ w1 w2=>inner_add_left w1 w2 v
      map_smul':=λ r w=>by simp only[RingHom.id_apply];change ⟪(r:ℂ) • w,v⟫_ℂ=(r:ℂ)*⟪w,v⟫_ℂ;rw[inner_smul_left,bp] }
    cont:=aQ.inner cC }
  have e:⟪v,v⟫_ℂ=∫ s in E,⟪q0 (-s) (P s),v⟫_ℂ:=(Lv.integral_comp_comm A).symm;rw[e];refine bm hEm λ s _=>?_;exact ((innerSL ℂ (q0 (-s) (P s))).integral_comp_comm A).symm
 have h4:‖v‖^2=‖⟪v,v⟫_ℂ‖:=by rw[inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,aO (nN v)]
 have g:Integrable (λ z:RR × RR=>‖⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_CC‖) ((vl.restrict E).prod (vl.restrict E)):=by
  have b:a4 (λ z:RR × RR=>⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_CC) ((vl.restrict E).prod (vl.restrict E)):=AEStronglyMeasurable.inner (q1 hz.aM).comp_fst (q1 hz.aM).comp_snd;exact (hz.norm.mul_prod hz.norm).mono' b.norm (oF λ z=>by
   rw[rN (nN _)]
   calc
    ‖⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_CC‖
     <= ‖q0 (-z.1) (P z.1)‖*‖q0 (-z.2) (P z.2)‖:=bo _ _
    _=‖P z.1‖*‖P z.2‖:=by rw[(q0 _).norm_map,(q0 _).norm_map])
 have h6:‖v‖^2<=∫ s in E,∫ r in E,‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖:=by
  rw[h4,Y]
  calc
   ‖∫ s in E,∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖
    <= ∫ s in E,‖∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖:=aY _
   _<=∫ s in E,∫ r in E,‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖:=by
     have e:a3 (λ s=>‖∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖) E vl:=by
      have b:a4 (λ s=>∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC) (vl.restrict E):=by
       have J:a4 (λ z:RR × RR=>⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_CC)
         ((vl.restrict E).prod (vl.restrict E)):=
        AEStronglyMeasurable.inner
         (q1 hz.aM).comp_fst
         (q1 hz.aM).comp_snd
       exact J.integral_prod_right'
      exact g.integral_prod_left.mono' b.norm (oF λ s=>by rw[rN (nN _)];exact aY _)
     exact bn e g.integral_prod_left λ s=>aY _
 have h3:eR (‖v‖^2) <= ∫⁻ s in E,∫⁻ r in E,eR ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖:=by refine (ao h6).trans ?_;rw[aX g.integral_prod_left (oF λ s=>iN λ _=>nN _)];refine lMA ?_;filter_upwards [g.prod_right_ae] with s c;rw[aX c (oF λ _=>nN _)]
 have Z:∀ᵐ s ∂(vl.restrict E),∀ᵐ r ∂(vl.restrict E),eR ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖<=eR ((4*π)^(-(1/2:RR))/2) *(eR (|r-s|^(-(1/2:RR))*p s^2) +eR (|r-s|^(-(1/2:RR))*p r^2)):=by
  filter_upwards [b3 hEm,hp_ae] with s c j;have M:∀ᵐ r ∂(vl.restrict E),r≠s:=ae_restrict_of_ae (measure_mono_null (λ r h=>by simpa using h) (measure_singleton s));filter_upwards [b3 hEm,hp_ae,M] with r h k d;have n:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖<=‖P s‖*‖P r‖:=by
   calc
    ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖
     <= ‖q0 (-s) (P s)‖*‖q0 (-r) (P r)‖:=bo _ _
    _=‖P s‖*‖P r‖:=by rw[(q0 _).norm_map,(q0 _).norm_map]
  have q:=wr d (hP1 s c) (hP1 r h);have I:=ax (nN _) q (by norm_num:(0:RR)<=1/3);have K:=ax (nN _) n (by norm_num:(0:RR)<=2/3);have U:0 < |r-s|:=abs_pos.mpr (sub_ne_zero.mpr d);have u:0<=∫ x,‖(P s:R3->CC) x‖:=iN λ _=>nN _;have t:0<=∫ x,‖(P r:R3->CC) x‖:=iN λ _=>nN _;have G:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖<=(4*π)^(-(1/2:RR))*|r-s|^(-(1/2:RR))*(p s*p r):=by
   have H:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖ = ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖^(1/3:RR) *‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖^(2/3:RR):=by
    by_cases h0:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖=0
    ·rw[h0,ba (by norm_num),cK]
    ·rw[<- rpow_add (cf (nN _) (Ne.symm h0))];norm_num
   rw[H];have C:=cl I K (aw (nN _) _) (by positivity);refine C.trans_eq ?_;have Q:(∫ x,‖(P s:R3->CC) x‖)^(1/3:RR)*‖P s‖^(2/3:RR)=p s:=by
    have a:((∫ x,‖(P s:R3->CC) x‖)^(1/3:RR)*‖P s‖^(2/3:RR))^2=p s^2:=by rw[j,cm,<- rpow_natCast _ 2,<- rpow_mul u,<- rpow_natCast _ 2,<- rpow_mul (nN _)];norm_num
    nlinarith only [a,hp_nn s,mN (aw u (1/3:RR)) (aw (nN (P s)) (2/3:RR))]
   have N:(∫ x,‖(P r:R3->CC) x‖)^(1/3:RR)*‖P r‖^(2/3:RR)=p r:=by
    have a:((∫ x,‖(P r:R3->CC) x‖)^(1/3:RR)*‖P r‖^(2/3:RR))^2=p r^2:=by rw[k,cm,<- rpow_natCast _ 2,<- rpow_mul t,<- rpow_natCast _ 2,<- rpow_mul (nN _)];norm_num
    nlinarith only [a,hp_nn r,mN (aw t (1/3:RR)) (aw (nN (P r)) (2/3:RR))]
   have B:((4*π*|r-s|)^(-(3/2:RR)))^(1/3:RR)=(4*π)^(-(1/2:RR))*|r-s|^(-(1/2:RR)):=by rw[<- rpow_mul (by positivity),show -(3/2:ℝ)*(1/3:ℝ)=-(1/2:ℝ) by norm_num,mul_rpow (by positivity) U.le]
   rw[mul_rpow (by positivity) t,mul_rpow (by positivity) u,B,mul_rpow (nN _) (nN _)];rw[<- Q,<- N];ring
  have F:p s*p r<=(p s^2+p r^2)/2:=by nlinarith only [sN (p s-p r)]
  have D:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_CC‖<=((4*π)^(-(1/2:RR))/2)*(|r-s|^(-(1/2:RR))*p s^2+|r-s|^(-(1/2:RR))*p r^2):=by
   calc
    _<=(4*π)^(-(1/2:RR))*|r-s|^(-(1/2:RR))*((p s^2+p r^2)/2):=
      G.trans (mL F P0)
    _=_:=r0
  refine (ao D).trans_eq ?_;rw[aj (by positivity),al (by positivity) (by positivity)]
 have T:∀ (f:RR × RR->RR),a5 f->AEMeasurable (λ z:RR × RR=>eR (|z.2-z.1|^(-(1/2:RR))*f z^2)) ((vl.restrict E).prod (vl.restrict E)):=λ f hf=>ab.measurable.comp_aemeasurable ((((continuous_abs.measurable.comp (aJ.sub aI)).pC _).mul (hf.pC 2)).aE);have X:∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:RR))*p s^2)<=eR (4*L^(1/2:RR))*eR (∫ s in E,p s^2):=by
  have R:∀ s:RR,∫⁻ r in E,eR (|r-s|^(-(1/2:RR))*p s^2)=eR (p s^2)*∫⁻ r in E,eR (|r-s|^(-(1/2:RR))):=λ s=>by rw[<- cB _ _ au];refine lC λ r=>by rw[ce,aj (by positivity)]
  simp_rw [R]
  calc
   ∫⁻ s in E,eR (p s^2)*∫⁻ r in E,eR (|r-s|^(-(1/2:RR)))
    <= ∫⁻ s in E,eR (p s^2)*eR (4*L^(1/2:RR)):=
     sLM hEm λ s c=>mM' le_rfl (z4 hL (hEdiam s c))
   _=eR (4*L^(1/2:RR))*∫⁻ s in E,eR (p s^2):=by
     rw[<- cB _ _ au]
     refine lC λ s=>ce _ _
   _=eR (4*L^(1/2:ℝ))*eR (∫ s in E,p s^2):=by rw[aX hp2_int (oF λ _=>sN _)]
 have h5:∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:RR))*p r^2) = ∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:RR))*p s^2):=by rw[aZ (T (λ z=>p z.2) (hp_m.comp aJ))];refine lC λ s=>lC λ r=>?_;rw[abs_sub_comm]
 have S:eR (‖v‖^2)<=eR (4*(4*π)^(-(1/2:RR))*L^(1/2:RR)*∫ s in E,p s^2):=by
  calc
   eR (‖v‖^2)
    <= ∫⁻ s in E,∫⁻ r in E,eR ((4*π)^(-(1/2:RR))/2) *
      (eR (|r-s|^(-(1/2:RR))*p s^2) +
      eR (|r-s|^(-(1/2:RR))*p r^2)):=
     h3.trans (lMA (Z.mono λ s c=>lMA c))
   _=eR ((4*π)^(-(1/2:RR))/2) *
      ((∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:RR))*p s^2)) +
      (∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:RR))*p r^2))):=by
     have e:∀ s,∫⁻ r in E,eR ((4*π)^(-(1/2:RR))/2) *
       (eR (|r-s|^(-(1/2:RR))*p s^2) +
       eR (|r-s|^(-(1/2:RR))*p r^2)) =
       eR ((4*π)^(-(1/2:RR))/2) *
       ((∫⁻ r in E,eR (|r-s|^(-(1/2:RR))*p s^2)) +
       (∫⁻ r in E,eR (|r-s|^(-(1/2:RR))*p r^2))):=λ s=>by
      have m:a5 (λ r:RR=>eR (|r-s|^(-(1/2:RR))*p s^2)):=
       ab.measurable.comp
        (((continuous_abs.measurable.comp (aK.sub mC)).pC _).mul mC)
      rw[cB _ _ au,lAL m.aemeasurable]
     simp_rw [e]
     rw[cB _ _ au,
      lAL (Measurable.lintegral_prod_right' (f:=λ z:RR × RR=>
       eR (|z.2-z.1|^(-(1/2:RR))*p z.1^2))
       (ab.measurable.comp
        (((continuous_abs.measurable.comp (aJ.sub aI)).pC _).mul
         ((hp_m.comp aI).pC 2)))).aE]
   _=eR ((4*π)^(-(1/2:RR))/2) *
      (2*∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:RR))*p s^2)):=by
     rw[h5,two_mul]
   _<=eR ((4*π)^(-(1/2:RR))/2) *
      (2*(eR (4*L^(1/2:RR))*eR (∫ s in E,p s^2))):=
     mM' le_rfl (mM' le_rfl X)
   _=eR (4*(4*π)^(-(1/2:RR))*L^(1/2:RR)*∫ s in E,p s^2):=by
     have V:0<=∫ s in E,p s^2:=iN λ _=>sN _
     rw[show (2:ℝ≥0∞)=eR 2 by norm_num,
      <- aj P0,<- aj n0,
      <- aj P0]
     congr 1;ring
 have W:‖v‖^2<=4*(4*π)^(-(1/2:RR))*L^(1/2:RR)*∫ s in E,p s^2:=(c3 (mN P0 (iN λ _=>sN _))).mp S;have y:=b8 W;rw[b7 (nN v)] at y;refine y.trans_eq ?_;have V:0<=∫ s in E,p s^2:=iN λ _=>sN _;rw[b9 (by positivity),b9 (by positivity),b9 (by norm_num),
  show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,b7 (by norm_num)],
  bS ((4*π)^(-(1/2:RR))),<- rpow_mul P0,
  show -(1/2:RR)*(1/2:RR)=-(1/4:RR) by norm_num,
  bS (L^(1/2:RR)),<- rpow_mul hL.le,
  show (1/2:RR)*(1/2:RR)=1/4 by norm_num]
lemma zE:∃ C > (0:RR),∀ (j:ℤ) (P Q:RR -> L2R3),Integrable P vl->Integrable Q vl->(∀ s,Integrable (P s:R3->CC) vl)->Integrable (λ s=>(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR)) vl->Integrable (λ t=>‖Q t‖^2) vl->‖Tj j P Q‖<=C*(2:RR)^(3*(j:RR)/4) *√(∫ s,(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR)) *√(∫ t,‖Q t‖^2):=by
 set b:RR:=2*(4*π)^(-(1/4:RR));have he:0<b:=P0;refine ⟨b,he,λ j P Q hP_int hQ_int hP1 hP12_L2 hQ2_L2=>?_⟩;let g:=hP_int.aM.mk P;have c:SMs g:=hP_int.aM.stronglyMeasurable_mk;have k:P =ᵐ[vl] g:=hP_int.aM.ae_eq_mk;let p:RR->RR:=λ s=>(z2 1 (g s)).toReal^(1/3:RR)*‖g s‖^(2/3:RR);have I:a5 p:=((wj cM c).ennreal_toReal.pow_const _).mul (c.norm.measurable.pC _);have X:∀ s,0<=p s:=λ s=>mN (aw eRN' _) (aw (nN _) _);have G:∀ᵐ s,p s^2=(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR):=by
  filter_upwards [k] with s hs;dsimp only [p];rw[<- hs];have B:(z2 1 (P s)).toReal=∫ x,‖(P s:R3->CC) x‖:=by unfold z2 wh;simp only[div_one,rpow_one,eR1'];rw[<- aX (hP1 s).norm (oF λ _=>nN _),ap (iN λ _=>nN _)]
  rw[B,cm,<- rpow_natCast _ 2,<- rpow_mul (iN λ _=>nN _),<- rpow_natCast _ 2,<- rpow_mul (nN _)];norm_num
 have N:Integrable (λ s=>p s^2) vl:=hP12_L2.congr (G.mono λ s hs=>hs.symm);have K:(0:RR)<(2:RR)^j:=P0;have y:(2:ℝ)^(j+1)-(2:ℝ)^j=(2:ℝ)^j:=by rw[zpow_add_one₀ (by norm_num:(2:ℝ)≠0)];ring
 let a:RR->RR:=λ t=>√(∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),p s^2);have H:a6 {z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}:=(aC mC (aI.sub aJ)).inter (aF (aI.sub aJ) mC);have hlen':∀ s:RR,(vl (Ico (s+(2:RR)^j) (s+(2:RR)^(j+1)))).toReal=(2:RR)^j:=λ s=>by rw[Real.volume_Ico,ap (by linarith)];linarith [y]
 have F:Integrable (λ z:RR × RR=>({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2^2) z) (vl.prod vl):=by
  rw[integrable_prod_iff' (by
   have m:a5 (λ z:RR × RR=>({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2^2) z):=((I.comp aJ).pC 2).indicator H;exact m.aM)]
  refine ⟨oF λ s=>?_,?_⟩
  ·have e:(λ t:RR=>({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)) = (Ico (s+(2:RR)^j) (s+(2:RR)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,cb,Set.mem_Ico];have d:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j<=t/\t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨q,u⟩ <;> constructor <;> linarith
    by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
    ·rw[if_pos h,if_pos (d.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (d.mpr h'))]
   rw[e];exact (aW measurableSet_Ico).mpr (b4 (hs:=measure_Ico_lt_top.ne))
  ·have e:(λ s:RR=>∫ t:RR,‖({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖)=λ s=>(2:RR)^j*p s^2:=by
    ext s;have n:(λ t:RR=>‖({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖)=(Ico (s+(2:RR)^j) (s+(2:RR)^(j+1))).indicator (λ _=>p s^2):=by
     ext t;simp only[indicator,cb,Set.mem_Ico];have d:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j<=t/\t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨q,u⟩ <;> constructor <;> linarith
     by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
     ·rw[if_pos h,if_pos (d.mp h),rN (sN _)]
     ·rw[if_neg h,if_neg (λ h'=>h (d.mpr h')),nZ]
    rw[n,aV measurableSet_Ico,bt,aG,Measure.real,hlen' s]
   rw[e];exact N.const_mul _
 have D:Integrable (λ t=>a t^2) vl:=by
  refine F.integral_prod_left.congr (oF λ t=>?_);dsimp only [a];rw[bT (sIN aB λ _ _=>sN _),<- aV aB];congr 1;ext s;simp only[indicator,cb,c5];have d:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s/\s<=t-(2:ℝ)^j):=by constructor <;> intro ⟨q,u⟩ <;> constructor <;> linarith
  by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
  ·rw[if_pos h,if_pos (d.mp h)]
  ·rw[if_neg h,if_neg (λ h'=>h (d.mpr h'))]
 have J:a4 a vl:=by
  have e:a=λ t=>√(a t^2):=by ext t;exact (b7 (b6 _)).symm
  rw[e];exact rCS.comp_aestronglyMeasurable D.aestronglyMeasurable
 have hg:∫ t,a t^2=(2:RR)^j*∫ s,p s^2:=by
  have q:∫ t,a t^2=∫ z:RR × RR,({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2^2) z ∂(vl.prod vl):=by
   rw[integral_prod _ F];congr 1;ext t;dsimp only [a];rw[bT (sIN aB λ _ _=>sN _),<- aV aB];congr 1;ext s;simp only[indicator,cb,c5];have d:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s/\s<=t-(2:ℝ)^j):=by constructor <;> intro ⟨q,u⟩ <;> constructor <;> linarith
   by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
   ·rw[if_pos (d.mp h),if_pos h]
   ·rw[if_neg (λ h'=>h (d.mpr h')),if_neg h]
  rw[q,integral_prod_symm _ F];have e:(λ s:RR=>∫ t:RR,({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2^2) (t,s))=λ s=>(2:RR)^j*p s^2:=by
   ext s;have n:(λ t:RR=>({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>p z.2^2) (t,s))=(Ico (s+(2:RR)^j) (s+(2:RR)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,cb,Set.mem_Ico];have d:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j<=t/\t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨q,u⟩ <;> constructor <;> linarith
    by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
    ·rw[if_pos h,if_pos (d.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (d.mpr h'))]
   rw[n,aV measurableSet_Ico,bt,aG,Measure.real,hlen' s]
  rw[e,b1]
 have R:∀ t:RR,‖∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖ <= b*(2:RR)^((j:RR)/4)*(a t*‖Q t‖):=by
  intro t;set E:=Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j);have Z:a3 (λ s=>q0 (-s) (P s)) E vl:=qh hP_int.iO;have Y:(∫ s in E,⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC) = ⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_CC:=by
   let L:L2R3 →L[RR] CC:=
    {toLinearMap:=
      {toFun:=λ v=>⟪v,q0 (-t) (Q t)⟫_CC
       map_add':=λ v w=>inner_add_left v w _
       map_smul':=λ r v=>by simp only[RingHom.id_apply];change ⟪(r:ℂ) • v,q0 (-t) (Q t)⟫_ℂ=(r:ℂ)*⟪v,q0 (-t) (Q t)⟫_ℂ;rw[inner_smul_left,bp] }
     cont:=aQ.inner cC }
   exact L.integral_comp_comm Z
  rw[Y];have A:‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖ <= ‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=by
   calc
    ‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖
     <= ‖∫ s in E,q0 (-s) (P s)‖*‖q0 (-t) (Q t)‖:=bo _ _
    _=‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=by rw[(q0 (-t)).norm_map]
  have hh:∀ s∈E,∀ r∈E,|r-s|<=(2:RR)^j:=λ s hs r hr=>abs_le.mpr ⟨by linarith [hs.1,hs.2,hr.1,hr.2,y],by linarith [hs.1,hs.2,hr.1,hr.2,y]⟩;have S:=zk aB K hh hP_int.iO (λ s _=>hP1 s) I X (ae_restrict_of_ae G) N.iO;have V:((2:ℝ)^j)^(1/4:ℝ)=(2:ℝ)^((j:ℝ)/4):=by rw[<- rpow_intCast,<- rpow_mul (by norm_num:(0:ℝ)<=2)];congr 1;ring
  rw[V] at S
  calc
   ‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖
    <= ‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=A
   _<=(b*(2:RR)^((j:RR)/4)*a t)*‖Q t‖:=mR S (nN _)
   _=b*(2:RR)^((j:RR)/4)*(a t*‖Q t‖):=r0
 have M:Integrable (λ t=>a t*‖Q t‖) vl:=by refine ((D.add hQ2_L2).const_mul (1/2:ℝ)).mono' (J.mul hQ_int.aestronglyMeasurable.norm) (oF λ t=>?_);dsimp only [Pi.add_apply];rw[rN (mN (b6 _) (nN _))];nlinarith [sN (a t-‖Q t‖)]
 have h3:Integrable (λ t=>‖∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖) vl:=by
  have hc:a4 (λ z:RR × RR=>({z:RR × RR | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)}).indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_CC) z) (vl.prod vl):=(AEStronglyMeasurable.inner (q1 hP_int.aM).comp_snd (q1 hQ_int.aM).comp_fst).indicator H;have m:a4 (λ t=>∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC) vl:=by
   refine hc.integral_prod_right'.congr (oF λ t=>?_);dsimp only;rw[<- aV aB];congr 1;ext s;simp only[indicator,cb,c5];have d:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s/\s<=t-(2:ℝ)^j):=by constructor <;> intro ⟨q,u⟩ <;> constructor <;> linarith
   by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
   ·rw[if_pos h,if_pos (d.mp h)]
   ·rw[if_neg h,if_neg (λ h'=>h (d.mpr h'))]
  exact (M.const_mul _).mono' m.norm (oF λ t=>by rw[rN (nN _)];exact R t)
 have W:=z5 J hQ_int.aM.norm (λ _=>b6 _) (λ _=>nN _) D hQ2_L2;have hd:∫ s,p s^2=∫ s,(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR):=aU G
 calc
  ‖Tj j P Q‖
   <= ∫ t,‖∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),
     ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC‖:=aY _
  _<=∫ t,b*(2:RR)^((j:RR)/4)*(a t*‖Q t‖):=
    bn h3 (M.const_mul _) R
  _=b*(2:RR)^((j:RR)/4)*∫ t,a t*‖Q t‖:=b1 _ _
  _<=b*(2:RR)^((j:RR)/4)*(√(∫ t,a t^2)*√(∫ t,‖Q t‖^2)):=
    mL W P0
  _=b*(2:RR)^(3*(j:RR)/4) *
     √(∫ s,(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR)) *
     √(∫ t,‖Q t‖^2):=by
    rw[hg,b9 K.le,hd]
    have U:√((2:ℝ)^j)=(2:ℝ)^((j:ℝ)/2):=by rw[bS,<- rpow_intCast,<- rpow_mul (by norm_num:(0:ℝ)<=2)];congr 1;ring
    rw[U]
    have T:(2:ℝ)^((j:ℝ)/4)*(2:ℝ)^((j:ℝ)/2)=(2:ℝ)^(3*(j:ℝ)/4):=by rw[<- rpow_add (by norm_num:(0:ℝ)<2)];congr 1;ring
    calc
     b*(2:RR)^((j:RR)/4) *
       ((2:RR)^((j:RR)/2) *
        √(∫ s,(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR)) *
        √(∫ t,‖Q t‖^2))
      = b*((2:RR)^((j:RR)/4)*(2:RR)^((j:RR)/2)) *
        √(∫ s,(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR)) *
        √(∫ t,‖Q t‖^2):=r0
     _=_:=by rw[T]
lemma vr:∃ C > (0:RR),∀ (j:ℤ) (P Q:RR -> L2R3),Integrable P vl->Integrable Q vl->Integrable (λ s=>‖P s‖^2) vl->(∀ t,Integrable (Q t:R3->CC) vl)->Integrable (λ t=>(∫ x,‖(Q t:R3->CC) x‖)^(2/3:RR)*‖Q t‖^(4/3:RR)) vl->‖Tj j P Q‖<=C*(2:RR)^(3*(j:RR)/4) *√(∫ s,‖P s‖^2) *√(∫ t,(∫ x,‖(Q t:R3->CC) x‖)^(2/3:RR)*‖Q t‖^(4/3:RR)):=by
 obtain ⟨C,y,c⟩:=zE;refine ⟨C,y,λ j P Q hP_int hQ_int hP2_L2 hQ1 hQ12_L2=>?_⟩;let P':RR -> L2R3:=λ s=>wF (Q (-s));let Q':RR -> L2R3:=λ t=>wF (P (-t));have k:Integrable P' vl:=wF.integrable_comp hQ_int.comp_neg;have m:Integrable Q' vl:=wF.integrable_comp hP_int.comp_neg;have r:∀ s,Integrable (P' s:R3->CC) vl:=λ s=>((hQ1 (-s)).norm.mono' (af.comp_aestronglyMeasurable (hQ1 (-s)).aM) (oF λ x=>by simp)).congr (wp (Q (-s))).symm;have q:∀ s,∫ x,‖(P' s:R3->CC) x‖=∫ x,‖(Q (-s):R3->CC) x‖:=λ s=>aU ((wp (Q (-s))).mono λ x hx=>by dsimp only;rw[hx,ah])
 have v:Integrable (λ s=>(∫ x,‖(P' s:R3->CC) x‖)^(2/3:RR)*‖P' s‖^(4/3:RR)) vl:=by
  have a:(λ s=>(∫ x,‖(P' s:R3->CC) x‖)^(2/3:RR)*‖P' s‖^(4/3:RR))=λ s=>(∫ x,‖(Q (-s):R3->CC) x‖)^(2/3:RR)*‖Q (-s)‖^(4/3:RR):=by ext s;rw[q s,zo]
  rw[a];exact hQ12_L2.comp_neg
 have u:Integrable (λ t=>‖Q' t‖^2) vl:=by
  have a:(λ t=>‖Q' t‖^2)=λ t=>‖P (-t)‖^2:=by ext t;rw[zo]
  rw[a];exact hP2_L2.comp_neg
 have E:Tj j P Q=Tj j P' Q':=by
  set D:Set (RR × RR):={z | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)};have n:a6 D:=(aC mC (aI.sub aJ)).inter (aF (aI.sub aJ) mC);have H:Integrable (λ z:RR × RR=>D.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_CC) z) (vl.prod vl):=by
   have b:=(AEStronglyMeasurable.inner (𝕜:=CC) (q1 hP_int.aM).comp_snd (q1 hQ_int.aM).comp_fst).indicator n;refine (hQ_int.norm.mul_prod hP_int.norm).mono' b (oF λ z=>?_)
   by_cases hz:z∈D
   ·rw[iM hz]
    calc
     _<=‖q0 (-z.2) (P z.2)‖*‖q0 (-z.1) (Q z.1)‖:=bo _ _
     _=‖Q z.1‖*‖P z.2‖:=by rw[(q0 _).norm_map,(q0 _).norm_map,ce]
   ·rw[aR hz,nZ];exact mN (nN _) (nN _)
  have A:Tj j P Q=∫ z:RR × RR,D.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_CC) z ∂(vl.prod vl):=by
   rw[integral_prod _ H];dsimp only [Tj];refine aU (oF λ t=>?_);dsimp only;rw[<- aV aB];congr 1;ext s;simp only[indicator,D,cb,c5]
   by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
   ·rw[if_pos ⟨by linarith [h.2],by linarith [h.1]⟩,if_pos h]
   ·rw[if_neg (λ h'=>h ⟨by linarith [h'.2],by linarith [h'.1]⟩),if_neg h]
  let e:RR × RR ≃ᵐ RR × RR:=(MeasurableEquiv.prodComm).trans ((MeasurableEquiv.neg RR).prodCongr (MeasurableEquiv.neg RR));have w:MeasurePreserving e (vl.prod vl) (vl.prod vl):=Measure.measurePreserving_swap.trans ((mPN vl).prod (mPN vl));rw[A,<- w.integral_comp e.measurableEmbedding];have G:Integrable (λ z:RR × RR=>D.indicator (λ z=>⟪q0 (-z.2) (P' z.2),q0 (-z.1) (Q' z.1)⟫_CC) z) (vl.prod vl):=by
   have b:=(AEStronglyMeasurable.inner (𝕜:=CC) (q1 k.aM).comp_snd (q1 m.aM).comp_fst).indicator n;refine (m.norm.mul_prod k.norm).mono' b (oF λ z=>?_)
   by_cases hz:z∈D
   ·rw[iM hz]
    calc
     _<=‖q0 (-z.2) (P' z.2)‖*‖q0 (-z.1) (Q' z.1)‖:=bo _ _
     _=‖Q' z.1‖*‖P' z.2‖:=by rw[(q0 _).norm_map,(q0 _).norm_map,ce]
   ·rw[aR hz,nZ];exact mN (nN _) (nN _)
  have B:Tj j P' Q'=∫ z:RR × RR,D.indicator (λ z=>⟪q0 (-z.2) (P' z.2),q0 (-z.1) (Q' z.1)⟫_CC) z ∂(vl.prod vl):=by
   rw[integral_prod _ G];dsimp only [Tj];refine aU (oF λ t=>?_);dsimp only;rw[<- aV aB];congr 1;ext s;simp only[indicator,D,cb,c5]
   by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
   ·rw[if_pos ⟨by linarith [h.2],by linarith [h.1]⟩,if_pos h]
   ·rw[if_neg (λ h'=>h ⟨by linarith [h'.2],by linarith [h'.1]⟩),if_neg h]
  rw[B];refine aU (oF λ z=>?_);dsimp only;have F:e z=(-z.2,-z.1):=rfl;rw[F];have p:((-z.2,-z.1)∈D)↔(z∈D):=by simp only[D,cb,sub_neg_eq_add,show -z.2+z.1=z.1-z.2 by ring]
  by_cases hz:z∈D
  ·rw[iM (p.mpr hz),iM hz]
   dsimp only [P',Q'];rw[neg_neg,neg_neg,<- zF z.2,<- zF z.1,vG]
  ·rw[aR (λ h=>hz (p.mp h)),aR hz]
 rw[E];have h:=c j P' Q' k m r v u;have g:∫ s,(∫ x,‖(P' s:R3->CC) x‖)^(2/3:RR)*‖P' s‖^(4/3:RR) = ∫ t,(∫ x,‖(Q t:R3->CC) x‖)^(2/3:RR)*‖Q t‖^(4/3:RR):=by
  have a:(λ s=>(∫ x,‖(P' s:R3->CC) x‖)^(2/3:RR)*‖P' s‖^(4/3:RR))=λ s=>(∫ x,‖(Q (-s):R3->CC) x‖)^(2/3:RR)*‖Q (-s)‖^(4/3:RR):=by ext s;rw[q s,zo]
  rw[a];exact integral_neg_eq_self (λ t=>(∫ x,‖(Q t:R3->ℂ) x‖)^(2/3:ℝ)*‖Q t‖^(4/3:ℝ)) vl
 have d:∫ t,‖Q' t‖^2=∫ s,‖P s‖^2:=by
  have a:(λ t=>‖Q' t‖^2)=λ t=>‖P (-t)‖^2:=by ext t;rw[zo]
  rw[a];exact integral_neg_eq_self (λ s=>‖P s‖^2) vl
 rw[g,d] at h;linarith only [h]
lemma vp (S:Finset ℤ) (k m:ℤ):∑ j∈S,min ((2:RR)^(-(j:RR)/2-((k:RR)+(m:RR))/5)) ((2:RR)^(3*(j:RR)/4+((k:RR)+(m:RR)+min (k:RR) (m:RR))/5)) <= 7*(2:RR)^(-|(k:RR)-(m:RR)|/25):=by
 set X:RR:=((k:RR)+(m:RR))/5;set Y:RR:=min (k:RR) (m:RR)/5;have A:X-2*Y=|(k:RR)-(m:RR)|/5:=by
  dsimp only [X,Y];rcases le_total (k:ℝ) (m:ℝ) with E | C
  ·rw[min_eq_left E,abs_of_nonpos (by linarith)];ring
  ·rw[min_eq_right C,aO (by linarith)];ring
 set g:ℝ:=-(8/5:ℝ)*X-(4/5:ℝ)*Y;set a:ℤ:=Int.floor g;have hk:(a:ℝ)<=g:=Int.floor_le g;have hl:g<(a:ℝ)+1:=Int.lt_floor_add_one g;have U:-g/2-X=-|(k:ℝ)-(m:ℝ)|/25:=by dsimp only [g];linarith [A]
 have V:3*g/4+(X+Y)=-|(k:ℝ)-(m:ℝ)|/25:=by dsimp only [g];linarith [A]
 have I:∀ (r:RR),0<=r -> r<1->∀ (T:Finset ℕ),∑ n∈T,r^n<=(1-r)⁻¹:=by
  intro r z B T;obtain ⟨N,hN⟩:∃ N:ℕ,T ⊆ Finset.range N:=by refine ⟨(T.sup id)+1,λ n hn=>Finset.mem_range.mpr ?_⟩;exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn)
  calc
   ∑ n∈T,r^n<=∑ n∈Finset.range N,r^n:=
     bL hN (λ _ _ _=>bs z _)
   _=(1-r^N)/(1-r):=by rw[geom_sum_eq B.ne,<- neg_div_neg_eq];ring
   _<=1/(1-r):=bB (by linarith [bs z N]) l0
   _=(1-r)⁻¹:=co _
 set d:=S.filter (λ j=>a<j);set e:=S.filter (λ j=>j<=a);have ha:∑ j∈S,min ((2:RR)^(-(j:RR)/2-X)) ((2:RR)^(3*(j:RR)/4+(X+Y)))=(∑ j∈d,min ((2:RR)^(-(j:RR)/2-X)) ((2:RR)^(3*(j:RR)/4+(X+Y)))) +(∑ j∈e,min ((2:RR)^(-(j:RR)/2-X)) ((2:RR)^(3*(j:RR)/4+(X+Y)))):=by
  have M:Disjoint d e:=Finset.disjoint_filter.mpr λ j _ y x=>not_lt_of_ge x y;have h9:d ∪ e=S:=by
   ext j;simp only[d,e,Finset.mem_union,bO];constructor
   ·rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
   ·intro h;rcases lt_or_ge a j with D | F
    ·exact Or.inl ⟨h,D⟩
    ·exact Or.inr ⟨h,F⟩
  rw[<- Finset.sum_union M,h9]
 have W:(2:RR)^(-(1/2:RR))<1:=rLO n0 n0;have Z:(2:RR)^(-(3/4:RR))<1:=rLO n0 n0;have Q:(1-(2:RR)^(-(1/2:RR)))⁻¹<=4:=by
  rw[inv_le_iff_one_le_mul₀ (by linarith)];have K:((2:ℝ)^(-(1/2:ℝ)))^2=1/2:=by rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:ℝ)<=2)];norm_num
  have hm:(2:RR)^(-(1/2:RR))<=3/4:=by nlinarith [sN ((2:RR)^(-(1/2:RR))-3/4),aw (by norm_num:(0:RR)<=2) (-(1/2:RR))]
  linarith
 have R:(1-(2:RR)^(-(3/4:RR)))⁻¹<=3:=by
  rw[inv_le_iff_one_le_mul₀ (by linarith)];have h4:((2:ℝ)^(-(3/4:ℝ)))^4=1/8:=by rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:ℝ)<=2)];norm_num
  have ho:(2:RR)^(-(3/4:RR))<=2/3:=by
   have H:0<=(2:RR)^(-(3/4:RR)):=P0
   by_contra hgt;push_neg at hgt
   have J:(2/3:RR)^4<((2:RR)^(-(3/4:RR)))^4:=pow_lt_pow_left₀ hgt n0 n0;rw[h4] at J;norm_num at J
  linarith
 have P:∑ j∈d,min ((2:RR)^(-(j:RR)/2-X)) ((2:RR)^(3*(j:RR)/4+(X+Y))) <= 4*(2:RR)^(-|(k:RR)-(m:RR)|/25):=by
  let q:ℤ->ℕ:=λ j=>(j-(a+1)).toNat;have G:Set.InjOn q (d:Set ℤ):=by intro t v s u w;have y:a+1<=t:=bC (bO.mp v).2;have x:a+1<=s:=bC (bO.mp u).2;dsimp only [q] at w;have h1':((t-(a+1)).toNat:ℤ)=t-(a+1):=cD (by omega);have h2':((s-(a+1)).toNat:ℤ)=s-(a+1):=cD (by omega);omega
  calc
   ∑ j∈d,min ((2:RR)^(-(j:RR)/2-X)) ((2:RR)^(3*(j:RR)/4+(X+Y)))
    <= ∑ j∈d,(2:RR)^(-|(k:RR)-(m:RR)|/25)*((2:RR)^(-(1/2:RR)))^(q j):=by
     refine ck λ j hj=>(min_le_left _ _).trans ?_
     have hq:a+1<=j:=bC (bO.mp hj).2
     have c:(q j:RR)=(j:RR)-((a:RR)+1):=by
      dsimp only [q]
      have y:((j-(a+1)).toNat:ℤ)=j-(a+1):=cD (by omega)
      have x:((j-(a+1)).toNat:RR)=((j-(a+1):ℤ):RR):=by exact_mod_cast y
      rw[x];push_cast;ring
     rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:ℝ)<=2),<- rpow_add (by norm_num:(0:ℝ)<2)]
     refine rpow_le_rpow_of_exponent_le (by norm_num:(1:RR)<=2) ?_
     rw[c,<- U];linarith
   _=(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*∑ j∈d,((2:ℝ)^(-(1/2:ℝ)))^(q j):=by rw[cP]
   _=(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*∑ n∈d.image q,((2:ℝ)^(-(1/2:ℝ)))^n:=by rw[Finset.sum_image G]
   _<=(2:RR)^(-|(k:RR)-(m:RR)|/25)*(1-(2:RR)^(-(1/2:RR)))⁻¹:=
     mL (I _ P0 W _) P0
   _<=4*(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25):=by rw[ce 4];exact mL Q (by positivity)
 have L:∑ j∈e,min ((2:RR)^(-(j:RR)/2-X)) ((2:RR)^(3*(j:RR)/4+(X+Y))) <= 3*(2:RR)^(-|(k:RR)-(m:RR)|/25):=by
  let p:ℤ->ℕ:=λ j=>(a-j).toNat;have G:Set.InjOn p (e:Set ℤ):=by intro t v s u w;have y:t<=a:=(bO.mp v).2;have x:s<=a:=(bO.mp u).2;dsimp only [p] at w;have h1':((a-t).toNat:ℤ)=a-t:=cD (by omega);have h2':((a-s).toNat:ℤ)=a-s:=cD (by omega);omega
  calc
   ∑ j∈e,min ((2:RR)^(-(j:RR)/2-X)) ((2:RR)^(3*(j:RR)/4+(X+Y)))
    <= ∑ j∈e,(2:RR)^(-|(k:RR)-(m:RR)|/25)*((2:RR)^(-(3/4:RR)))^(p j):=by
     refine ck λ j hj=>(min_le_right _ _).trans ?_
     have hp:j<=a:=(bO.mp hj).2
     have b:(p j:RR)=(a:RR)-(j:RR):=by
      dsimp only [p]
      have y:((a-j).toNat:ℤ)=a-j:=cD (by omega)
      have x:((a-j).toNat:RR)=((a-j:ℤ):RR):=by exact_mod_cast y
      rw[x];push_cast;ring
     rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:ℝ)<=2),<- rpow_add (by norm_num:(0:ℝ)<2)]
     refine rpow_le_rpow_of_exponent_le (by norm_num:(1:RR)<=2) ?_
     rw[b,<- V];linarith
   _=(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*∑ j∈e,((2:ℝ)^(-(3/4:ℝ)))^(p j):=by rw[cP]
   _=(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*∑ n∈e.image p,((2:ℝ)^(-(3/4:ℝ)))^n:=by rw[Finset.sum_image G]
   _<=(2:RR)^(-|(k:RR)-(m:RR)|/25)*(1-(2:RR)^(-(3/4:RR)))⁻¹:=
     mL (I _ P0 Z _) P0
   _<=3*(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25):=by rw[ce 3];exact mL R (by positivity)
 have h6:((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5=X+Y:=by dsimp only [X,Y];ring
 rw[h6];change ∑ j∈S,min ((2:ℝ)^(-(j:ℝ)/2-X)) ((2:ℝ)^(3*(j:ℝ)/4+(X+Y)))<=_;rw[ha];linarith
lemma vB (hl:ℕ) {A B:ℤ->RR} (hA:∀ k,0<=A k) (hB:∀ m,0<=B m):∑ k∈a8 (-(hl:ℤ)) hl,∑ m∈a8 (-(hl:ℤ)) hl,(2:RR)^(-|(k:RR)-(m:RR)|/25)*(A k*B m) <= 80*√(∑ k∈a8 (-(hl:ℤ)) hl,A k^2) *√(∑ m∈a8 (-(hl:ℤ)) hl,B m^2):=by
 set S:=a8 (-(hl:ℤ)) hl;set r:RR:=(2:RR)^(-(1/25:RR));have u:0<=r:=P0;have hc:r<1:=rLO n0 n0;have hi:(1-r)⁻¹<=39:=by
  rw[inv_le_iff_one_le_mul₀ (by linarith)];have hj:r<=38/39:=by
   by_contra hgt;push_neg at hgt
   have x:(38/39:ℝ)^25<r^25:=pow_lt_pow_left₀ hgt (by norm_num) (by norm_num);have hg:r^25=1/2:=by dsimp only [r];rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:ℝ)<=2)];norm_num
   rw[hg] at x;norm_num at x
  linarith
 have Q:∀ k:ℤ,∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25)<=80:=by
  intro k;have R:∀ (T:Finset ℕ),∑ n∈T,r^n<=(1-r)⁻¹:=by
   intro T;obtain ⟨N,hN⟩:∃ N:ℕ,T ⊆ Finset.range N:=⟨(T.sup id)+1,λ n hn=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))⟩
   calc
    ∑ n∈T,r^n<=∑ n∈Finset.range N,r^n:=
      bL hN (λ _ _ _=>bs u _)
    _=(1-r^N)/(1-r):=by rw[geom_sum_eq hc.ne,<- neg_div_neg_eq];ring
    _<=1/(1-r):=bB (by linarith [bs u N]) l0
    _=(1-r)⁻¹:=co _
  set e:=S.filter (λ m=>k<=m);set d:=S.filter (λ m=>m<k);have h6:∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25)=(∑ m∈e,(2:RR)^(-|(k:RR)-(m:RR)|/25)) +(∑ m∈d,(2:RR)^(-|(k:RR)-(m:RR)|/25)):=by
   have hd:Disjoint e d:=Finset.disjoint_filter.mpr λ m _ E V=>not_lt_of_ge E V;have h5:e ∪ d=S:=by
    ext m;simp only[e,d,Finset.mem_union,bO];constructor
    ·rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    ·intro h;rcases le_or_gt k m with I | H
     ·exact Or.inl ⟨h,I⟩
     ·exact Or.inr ⟨h,H⟩
   rw[<- Finset.sum_union hd,h5]
  have E:∑ m∈e,(2:RR)^(-|(k:RR)-(m:RR)|/25)<=(1-r)⁻¹:=by
   let q:ℤ->ℕ:=λ m=>(m-k).toNat;have M:Set.InjOn q (e:Set ℤ):=by intro t j s g b;have h1':=(bO.mp j).2;have h2':=(bO.mp g).2;dsimp only [q] at b;have z:((t-k).toNat:ℤ)=t-k:=cD (by omega);have y:((s-k).toNat:ℤ)=s-k:=cD (by omega);omega
   have b:∑ m∈e,(2:RR)^(-|(k:RR)-(m:RR)|/25)=∑ m∈e,r^(q m):=by
    refine bf rfl λ m hm=>?_;have Z:k<=m:=(bO.mp hm).2;have G:(q m:RR)=(m:RR)-(k:RR):=by
     dsimp only [q];have z:((m-k).toNat:ℤ)=m-k:=cD (by omega);have y:((m-k).toNat:ℝ)=((m-k:ℤ):ℝ):=by exact_mod_cast z
     rw[y];push_cast;ring
    have L:|(k:ℝ)-(m:ℝ)|=(m:ℝ)-(k:ℝ):=by rw[abs_of_nonpos (by exact_mod_cast (show k-m<=0 by omega))];ring
    dsimp only [r];rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:ℝ)<=2),G,L];congr 1;ring
   rw[b,<- Finset.sum_image M];exact R _
  have V:∑ m∈d,(2:RR)^(-|(k:RR)-(m:RR)|/25)<=(1-r)⁻¹:=by
   let p:ℤ->ℕ:=λ m=>(k-m).toNat;have M:Set.InjOn p (d:Set ℤ):=by intro t j s g b;have h1':=(bO.mp j).2;have h2':=(bO.mp g).2;dsimp only [p] at b;have z:((k-t).toNat:ℤ)=k-t:=cD (by omega);have y:((k-s).toNat:ℤ)=k-s:=cD (by omega);omega
   have b:∑ m∈d,(2:RR)^(-|(k:RR)-(m:RR)|/25)=∑ m∈d,r^(p m):=by
    refine bf rfl λ m hm=>?_;have Y:m<k:=(bO.mp hm).2;have F:(p m:RR)=(k:RR)-(m:RR):=by
     dsimp only [p];have z:((k-m).toNat:ℤ)=k-m:=cD (by omega);have y:((k-m).toNat:ℝ)=((k-m:ℤ):ℝ):=by exact_mod_cast z
     rw[y];push_cast;ring
    have L:|(k:RR)-(m:RR)|=(k:RR)-(m:RR):=aO (by exact_mod_cast (show 0<=k-m by omega));dsimp only [r];rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:ℝ)<=2),F,L];congr 1;ring
   rw[b,<- Finset.sum_image M];exact R _
  rw[h6];linarith
 have hh:∀ a > (0:RR),∑ k∈S,∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25)*(A k*B m) <= 80*((a/2)*(∑ k∈S,A k^2)+(1/(2*a))*(∑ m∈S,B m^2)):=by
  intro a c
  calc
   ∑ k∈S,∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25)*(A k*B m)
    <= ∑ k∈S,∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25) *
      ((a/2)*A k^2+(1/(2*a))*B m^2):=by
     refine ck λ k _=>ck λ m _=>
      mL ?_ P0
     have X:0<=(a*A k-B m)^2/(2*a):=dN (sN _) P0
     have P:(a/2)*A k^2+(1/(2*a))*B m^2-A k*B m =
       (a*A k-B m)^2/(2*a):=by field_simp [c.ne'];ring
     linarith
   _=(a/2)*(∑ k∈S,A k^2*∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25)) +
     (1/(2*a))*(∑ m∈S,B m^2*∑ k∈S,(2:RR)^(-|(m:RR)-(k:RR)|/25)):=by
     have E:∀ k∈S,∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25) *
       ((a/2)*A k^2+(1/(2*a))*B m^2) =
       (a/2)*(A k^2*∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25)) +
       (1/(2*a))*∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25)*B m^2:=λ k _=>by
      simp_rw [mul_add,fSA]
      have:∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25)*(a/2*A k^2) =
        a/2*(A k^2*∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25)):=by
       rw[<- bR];ring
      have h2':∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25)*(1/(2*a)*B m^2) =
        1/(2*a)*∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25)*B m^2:=by
       rw[cP];refine bf rfl λ m _=>by ring
      rw[this,h2']
     rw[bf rfl E,fSA,<- cP,<- cP]
     congr 2
     rw[bQ]
     refine bf rfl λ m _=>?_
     rw[cP]
     refine bf rfl λ k _=>?_
     rw[abs_sub_comm];ring
   _<=(a/2)*(∑ k∈S,A k^2*80)+(1/(2*a))*(∑ m∈S,B m^2*80):=by
     refine c9
      (mL (ck λ k _=>mL (Q k) (sN _)) P0)
      (mL (ck λ m _=>mL (Q m) (sN _)) P0)
   _=80*((a/2)*(∑ k∈S,A k^2)+(1/(2*a))*(∑ m∈S,B m^2)):=by rw[<- bR,<- bR];ring
 set D:=∑ k∈S,A k^2;set C:=∑ m∈S,B m^2;have w:0<=D:=bi λ _ _=>sN _;have v:0<=C:=bi λ _ _=>sN _
 by_cases hSA0:D=0
 ·have K:∀ k∈S,A k=0:=λ k hk=>sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (λ _ _=>sN _)).mp hSA0 k hk)
  rw[hSA0,bX,ci,cK];have:∑ k∈S,∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25)*(A k*B m)=0:=bj λ k hk=>bj λ m _=>by rw[K k hk,cK,ci]
  linarith
 ·by_cases hSB0:C=0
  ·have J:∀ m∈S,B m=0:=λ m hm=>sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (λ _ _=>sN _)).mp hSB0 m hm)
   rw[hSB0,bX,ci];have:∑ k∈S,∑ m∈S,(2:RR)^(-|(k:RR)-(m:RR)|/25)*(A k*B m)=0:=bj λ k _=>bj λ m hm=>by rw[J m hm,ci,ci]
   linarith
  ·have U:0<D:=cf w (Ne.symm hSA0)
   have W:0<C:=cf v (Ne.symm hSB0);set a:=√C/√D;refine (hh a (dPs (bY.mpr W) (bY.mpr U))).trans_eq ?_;have hf:=rMS w;have he:=rMS v;have ha:√D≠0:=(bY.mpr U).ne';have h9:√C≠0:=(bY.mpr W).ne';dsimp only [a];field_simp [ha,h9];nlinarith [hf,he]
def q5 (F:RR->R3->CC) (k:ℤ) (s:RR) (x:R3):CC:=
 let c:=(∫ y,‖F s y‖^(6/5:RR))^(5/6:RR)
 if 0<c/\(2:RR)^k*c<=‖F s x‖/\‖F s x‖<(2:RR)^(k+1)*c then F s x else 0
set_option maxHeartbeats 1200000 in
lemma wz:∃ C_KT > (0:RR),∀ (a b:RR),a<=b->∀ (F G:RR->R3->CC),a5 (uncurry F)->a5 (uncurry G)->(∀ s∉Icc a b,F s=0)->(∀ t∉Icc a b,G t=0)->(∀ s,MemLp (F s) 2 vl)->(∀ t,MemLp (G t) 2 vl)->Integrable (λ s=>‖q6 (F s)‖) vl->Integrable (λ t=>‖q6 (G t)‖) vl->(∀ s,Integrable (λ x:R3=>‖F s x‖^(6/5:RR)) vl)->(∀ t,Integrable (λ x:R3=>‖G t x‖^(6/5:RR)) vl) -> Integrable (λ s=>(∫ x,‖F s x‖^(6/5:RR))^(5/3:RR)) vl -> Integrable (λ t=>(∫ x,‖G t x‖^(6/5:RR))^(5/3:RR)) vl -> ‖∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q6 (F s)),q0 (-t) (q6 (G t))⟫_CC‖ <= C_KT*√(∫ s in Icc a b,(∫ x,‖F s x‖^(6/5:RR))^(5/3:RR)) *√(∫ t in Icc a b,(∫ x,‖G t x‖^(6/5:RR))^(5/3:RR)):=by
 obtain ⟨xz,y1,xq⟩:=zE;obtain ⟨y0,y2,xr⟩:=vr;set T:RR:=max ((4*π)^(-(3/2:RR))) (max xz y0);have vz:0<T:=lT P0 (bd _ _);set C_KT:RR:=4*T*7*80;have pz:0<C_KT:=P0;refine ⟨C_KT,pz,λ a b hab F G hFm hGm hFsupp hGsupp hF2 hG2 hFL1 hGL1 hF65 hG65 hF65_L2 hG65_L2=>?_⟩;let cF:RR->RR:=λ s=>(∫ x,‖F s x‖^(6/5:RR))^(5/6:RR);let cG:RR->RR:=λ t=>(∫ x,‖G t x‖^(6/5:RR))^(5/6:RR);have xc:a5 cF:=by
  have K:a5 (λ s=>∫ x,‖F s x‖^(6/5:RR)):=((cN.measurable.comp hFm).pC (6/5:RR)).stronglyMeasurable.integral_prod_right.measurable;exact K.pC (5/6:RR)
 have xb:a5 cG:=by
  have K:a5 (λ t=>∫ x,‖G t x‖^(6/5:RR)):=((cN.measurable.comp hGm).pC (6/5:RR)).stronglyMeasurable.integral_prod_right.measurable;exact K.pC (5/6:RR)
 have he:∀ (H:RR->R3->CC),a5 (uncurry H)->(∀ s∉Icc a b,H s=0)->(∀ s,MemLp (H s) 2 vl)->(∀ s,Integrable (λ x:R3=>‖H s x‖^(6/5:RR)) vl)->Integrable (λ s=>(∫ x,‖H s x‖^(6/5:RR))^(5/3:RR)) vl ->
   let e:RR->RR:=λ s=>(∫ x,‖H s x‖^(6/5:RR))^(5/6:RR);let v:ℤ->RR->RR:=λ k s=>if 0<e s then (2:RR)^((6:RR)*(k:RR)/5) *(vl {x:R3 | (2:RR)^k*e s<=‖H s x‖/\‖H s x‖<(2:RR)^(k+1)*e s}).toReal else 0
   ∀ k:ℤ,a5 (uncurry (q5 H k)) /\(∀ s,MemLp (q5 H k s) 2 vl) /\Integrable (λ s=>q6 (q5 H k s)) vl /\a5 (v k) /\(∀ s,0<=v k s/\v k s<=1) /\Integrable (λ s=>e s^2*v k s) vl /\(∀ s,Integrable (q5 H k s) vl) /\(∀ s,Integrable (λ x:R3=>‖q5 H k s x‖^(3/2:RR)) vl) /\Integrable (λ s=>(∫ x,‖q5 H k s x‖)^2) vl /\Integrable (λ s=>(∫ x,‖q5 H k s x‖^(3/2:RR))^(4/3:RR)) vl /\ Integrable (λ s=>‖q6 (q5 H k s)‖^2) vl /\ (∫ s,(∫ x,‖q5 H k s x‖)^2)<=4*((2:RR)^(-(k:RR)/5))^2*∫ s,e s^2*v k s /\ (∫ s,(∫ x,‖q5 H k s x‖^(3/2:RR))^(4/3:RR))<=4*((2:RR)^((k:RR)/5))^2*∫ s,e s^2*v k s /\ (∫ s,‖q6 (q5 H k s)‖^2)<=4*((2:RR)^(2*(k:RR)/5))^2*∫ s,e s^2*v k s:=by
  intro H Z xi xh A U e v k;have pi:a5 e:=(((cN.measurable.comp Z).pC (6/5:RR)).stronglyMeasurable.integral_prod_right.measurable).pC (5/6:RR);have v3:∀ s,0<=e s:=λ s=>aw (iN λ _=>aw (nN _) _) _;have v2:∀ s,e s^2=(∫ x,‖H s x‖^(6/5:RR))^(5/3:RR):=λ s=>by dsimp only [e];rw[<- rpow_natCast,<- rpow_mul (iN λ _=>aw (nN _) _)];congr 1;norm_num
  have v4:∀ s,e s^(6/5:RR)=∫ x,‖H s x‖^(6/5:RR):=λ s=>by dsimp only [e];rw[<- rpow_mul (iN λ _=>aw (nN _) _)];norm_num
  let pf:Set (RR × R3):={p | 0<e p.1/\(2:RR)^k*e p.1<=‖H p.1 p.2‖/\‖H p.1 p.2‖<(2:RR)^(k+1)*e p.1};have pk:a6 pf:=(aF mC (pi.comp aI)).inter ((aC (mC.mul (pi.comp aI)) (cN.measurable.comp Z)).inter (aF (cN.measurable.comp Z) (mC.mul (pi.comp aI))));have hd:a5 (uncurry (q5 H k)):=by
   have g:uncurry (q5 H k)=pf.indicator (uncurry H):=by ext ⟨s,x⟩;simp[q5,pf,e,indicator]
   rw[g];exact Z.indicator pk
  have uv:∀ s x,‖q5 H k s x‖<=‖H s x‖:=λ s x=>by
   dsimp only [q5];split_ifs
   ·exact le_rfl
   ·rw[nZ];exact nN _
  have pq:∀ s,MemLp (q5 H k s) 2 vl:=λ s=>(xh s).mono (hd.comp (mC.prodMk aK)).aM (oF λ x=>uv s x);let C:RR->Set R3:=λ s=>{x:R3 | (2:RR)^k*e s<=‖H s x‖/\‖H s x‖<(2:RR)^(k+1)*e s};have hi:∀ s,a6 (C s):=λ s=>(aC mC (cN.measurable.comp (Z.comp (mC.prodMk aK)))).inter (aF (cN.measurable.comp (Z.comp (mC.prodMk aK))) mC);have pg:∀ s,0<e s->vl (C s)<=eR ((2:RR)^(-(6:RR)*(k:RR)/5)):=λ s hcs=>by
   have h7:eR (((2:RR)^k*e s)^(6/5:RR))*vl (C s) <= ∫⁻ x,eR (‖H s x‖^(6/5:RR)):=by
    calc
     eR (((2:RR)^k*e s)^(6/5:RR))*vl (C s)
      = ∫⁻ x in C s,eR (((2:ℝ)^k*e s)^(6/5:ℝ)):=by rw[setLIntegral_const]
     _<=∫⁻ x in C s,eR (‖H s x‖^(6/5:RR)):=by
       refine sLM (hi s) λ x J=>ao ?_
       exact ax P0 J.1 n0
     _<=∫⁻ x,eR (‖H s x‖^(6/5:RR)):=setLIntegral_le_lintegral _ _
   have uc:∫⁻ x,eR (‖H s x‖^(6/5:RR))=eR (e s^(6/5:RR)):=by rw[<- aX (A s) (oF λ _=>aw (nN _) _),v4 s]
   rw[uc,mul_rpow (by positivity) hcs.le,aj (by positivity)] at h7;have v1:eR (e s^(6/5:RR))≠0:=(ar.mpr (rpow_pos_of_pos hcs _)).ne';have v0:eR (e s^(6/5:RR))≠⊤:=au;have u0:(0:RR)<((2:RR)^k)^(6/5:RR):=P0;have vb:eR (((2:RR)^k)^(6/5:RR))≠0:=(ar.mpr u0).ne';have yq:eR (((2:RR)^k)^(6/5:RR))*vl (C s)<=1:=by
    have K:eR (e s^(6/5:RR))*(eR (((2:RR)^k)^(6/5:RR))*vl (C s))<=eR (e s^(6/5:RR))*1:=by rw[cv,<- ca,ce (eR (e s^(6/5:ℝ)))];exact h7
    exact (ENNReal.mul_le_mul_iff_right v1 v0).mp K
   calc
    vl (C s)
     = (eR (((2:RR)^k)^(6/5:RR)))⁻¹ *
       (eR (((2:RR)^k)^(6/5:RR))*vl (C s)):=by
      rw[<- ca,ENNReal.inv_mul_cancel vb au,cw]
    _<=(eR (((2:RR)^k)^(6/5:RR)))⁻¹*1:=by gcongr
    _=eR ((2:RR)^(-(6:RR)*(k:RR)/5)):=by
      rw[cv,<- ENNReal.ofReal_inv_of_pos u0]
      congr 1
      rw[<- rpow_intCast,<- rpow_mul (by norm_num:(0:ℝ)<=2),<- rpow_neg (by norm_num:(0:ℝ)<=2)]
      congr 1;ring
  have hα_m':a5 (v k):=by
   have g:v k=λ s=>(2:RR)^((6:RR)*(k:RR)/5) *(∫⁻ x:R3,pf.indicator (λ _=>(1:EE)) (s,x)).toReal:=by
    ext s;dsimp only [v]
    by_cases hcs:0<e s
    ·rw[if_pos hcs];congr 2
     rw[<- lintegral_indicator_one (hi s)];refine lC λ x=>?_;simp[indicator,C,pf,hcs]
    ·rw[if_neg hcs]
     have h0:∀ x,pf.indicator (λ _=>(1:EE)) (s,x)=0:=λ x=>by simp[indicator,pf,hcs]
     simp[h0]
   rw[g];exact mC.mul (Measurable.lintegral_prod_right' (mC.indicator pk)).ennreal_toReal
  have w:∀ s,0<=v k s/\v k s<=1:=λ s=>by
   dsimp only [v]
   by_cases hcs:0<e s
   ·rw[if_pos hcs]
    refine ⟨by positivity,?_⟩;have hv:=eTm au (pg s hcs);rw[ap (by positivity)] at hv
    calc
     (2:RR)^((6:RR)*(k:RR)/5)*(vl (C s)).toReal
      <= (2:RR)^((6:RR)*(k:RR)/5)*(2:RR)^(-(6:RR)*(k:RR)/5):=
       mL hv P0
     _=1:=by rw[<- rpow_add (by norm_num:(0:ℝ)<2),show (6:ℝ)*(k:ℝ)/5+-(6:ℝ)*(k:ℝ)/5=0 by ring,rpow_zero]
   ·rw[if_neg hcs];exact ⟨le_rfl,zero_le_one⟩
  have q:Integrable (λ s=>e s^2*v k s) vl:=by
   have ud:Integrable (λ s=>e s^2) vl:=U.congr (oF λ s=>(v2 s).symm);refine ud.mono' ((pi.pow_const 2).mul hα_m').aestronglyMeasurable (oF λ s=>?_);rw[rN (mN (sN _) (w s).1)];exact mL1 (sN _) (w s).2
  have h5:∀ (p:RR),1<=p->p<=2->∀ s,Integrable (λ x:R3=>‖q5 H k s x‖^p) vl /\(∫ x,‖q5 H k s x‖^p)^(2/p) <= 4*((2:RR)^((k:RR)*(1-6/(5*p))))^2*(e s^2*v k s):=by
   intro p yu yc s;have xp:0<p:=l0
   by_cases hcs:0<e s
   ·have ho:vl (C s)≠⊤:=(lLL (pg s hcs) ENNReal.ofReal_lt_top).ne
    have p4:Integrable (λ x:R3=>(C s).indicator (λ _=>((2:RR)^(k+1)*e s)^p) x) vl:=(aW (hi s)).mpr (b4 (hs:=ho));have u8:a5 (q5 H k s):=hd.comp (mC.prodMk aK);have pp:∀ x,‖q5 H k s x‖^p<=(C s).indicator (λ _=>((2:RR)^(k+1)*e s)^p) x:=λ x=>by
     by_cases J:x∈C s
     ·rw[iM J]
      have g:q5 H k s x=H s x:=by dsimp only [q5];rw[if_pos ⟨hcs,J.1,J.2⟩]
      rw[g];exact ax (nN _) J.2.le xp.le
     ·rw[aR J]
      have g:q5 H k s x=0:=by dsimp only [q5];rw[if_neg (λ h=>J ⟨h.2.1,h.2.2⟩)]
      rw[g,nZ,ba xp.ne']
    have pr:Integrable (λ x:R3=>‖q5 H k s x‖^p) vl:=p4.mono' ((cN.measurable.comp u8).pC p).aM (oF λ x=>by rw[rN (aw (nN _) _)];exact pp x)
    refine ⟨pr,?_⟩;have p0:∫ x,‖q5 H k s x‖^p<=((2:RR)^(k+1)*e s)^p*(vl (C s)).toReal:=by
     calc
      ∫ x,‖q5 H k s x‖^p
       <= ∫ x,(C s).indicator (λ _=>((2:RR)^(k+1)*e s)^p) x:=
        bn pr p4 pp
      _=((2:ℝ)^(k+1)*e s)^p*(vl (C s)).toReal:=by rw[aV (hi s),bt,aG,Measure.real,ce]
    have u1:(vl (C s)).toReal=(2:RR)^(-(6:RR)*(k:RR)/5)*v k s:=by
     dsimp only [v];rw[if_pos hcs,<- ca,<- rpow_add (by norm_num:(0:ℝ)<2),
      show -(6:RR)*(k:RR)/5+(6:RR)*(k:RR)/5=0 by ring,rpow_zero,cw]
    rw[u1] at p0;have up:((2:RR)^(k+1)*e s)^p*((2:RR)^(-(6:RR)*(k:RR)/5)*v k s)=(2:RR)^p*(2:RR)^((k:RR)*(p-6/5))*e s^p*v k s:=by
     rw[zpow_add_one₀ (by norm_num:(2:ℝ)≠0),ce ((2:ℝ)^k) 2,ca,mul_rpow (by norm_num) (by positivity),mul_rpow (by positivity) hcs.le,<- rpow_intCast (2:ℝ) k,<- rpow_mul (by norm_num:(0:ℝ)<=2)];have:(2:ℝ)^((k:ℝ)*p)*(2:ℝ)^(-(6:ℝ)*(k:ℝ)/5)=(2:ℝ)^((k:ℝ)*(p-6/5)):=by rw[<- rpow_add (by norm_num:(0:ℝ)<2)];congr 1;ring
     calc
      (2:RR)^p*((2:RR)^((k:RR)*p)*e s^p)*((2:RR)^(-(6:RR)*(k:RR)/5)*v k s)
       = (2:RR)^p*((2:RR)^((k:RR)*p)*(2:RR)^(-(6:RR)*(k:RR)/5))*e s^p*v k s:=r0
      _=_:=by rw[this]
    rw[up] at p0
    calc
     (∫ x,‖q5 H k s x‖^p)^(2/p)
      <= ((2:RR)^p*(2:RR)^((k:RR)*(p-6/5))*e s^p*v k s)^(2/p):=
       ax (iN λ _=>aw (nN _) _) p0 P0
     _=4*((2:RR)^((k:RR)*(1-6/(5*p))))^2*e s^2*(v k s)^(2/p):=by
       rw[mul_rpow (by positivity) (w s).1,mul_rpow (by positivity) (by positivity),
        mul_rpow P0 P0,
        <- rpow_mul (by norm_num:(0:RR)<=2),<- rpow_mul (by norm_num:(0:RR)<=2),
        <- rpow_mul (v3 s)]
       have K:p*(2/p)=2:=by field_simp [xp.ne']
       have h2:(2:ℝ)^(p*(2/p))=4:=by rw[K];norm_num
       have h3:(2:ℝ)^((k:ℝ)*(p-6/5)*(2/p))=((2:ℝ)^((k:ℝ)*(1-6/(5*p))))^2:=by rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:ℝ)<=2)];congr 1;field_simp [xp.ne'];ring
       have h4:e s^(p*(2/p))=e s^2:=by rw[K,rpow_two]
       rw[h2,h3,h4]
     _<=4*((2:RR)^((k:RR)*(1-6/(5*p))))^2*(e s^2*v k s):=by
       rw[ca (4*_)]
       refine mL (mL ?_ (sN _)) P0
       have x2:(1:RR)<=2/p:=(one_le_div xp).mpr yc
       calc
        (v k s)^(2/p)<=(v k s)^(1:RR):=
          rpow_le_rpow_of_exponent_ge' (w s).1 (w s).2 zero_le_one x2
        _=v k s:=rpow_one _
   ·have h0:∀ x,q5 H k s x=0:=λ x=>by dsimp only [q5];rw[if_neg (λ h=>hcs h.1)]
    have yp:∀ x:R3,‖q5 H k s x‖^p=0:=λ x=>by simp[h0 x,ba xp.ne']
    simp_rw [yp];refine ⟨integrable_zero _ _ _,?_⟩;rw[iZr,ba (by positivity:(2/p:ℝ)≠0)];exact mN (by positivity) (mN (sN _) (w s).1)
  have vc:∀ s,Integrable (q5 H k s) vl:=λ s=>by
   have h:=(h5 1 le_rfl n0 s).1;have hm:a4 (q5 H k s) vl:=(hd.comp (mC.prodMk aK)).aM;exact (h.congr (oF λ x=>by dsimp only;rw[rpow_one])).mono' hm (oF λ _=>le_rfl)
  have ug:∀ s,Integrable (λ x:R3=>‖q5 H k s x‖^(3/2:RR)) vl:=λ s=>(h5 (3/2) n0 n0 s).1;have hp:Integrable (λ s=>(∫ x,‖q5 H k s x‖)^2) vl:=by
   have N:a4 (λ s=>(∫ x,‖q5 H k s x‖)^2) vl:=((show SMs (λ p:RR × R3=>‖q5 H k p.1 p.2‖) from (cN.measurable.comp hd).stronglyMeasurable).integral_prod_right.pow 2).aM;refine (q.const_mul (4*((2:ℝ)^(-(k:ℝ)/5))^2)).mono' N (oF λ s=>?_);rw[rN (sN _)];have h:=(h5 1 le_rfl (by norm_num) s).2;simp only[rpow_one,div_one,rpow_two] at h;rwa [show (k:ℝ)*(1-6/(5*1))=-(k:ℝ)/5 by ring] at h
  have hf:Integrable (λ s=>(∫ x,‖q5 H k s x‖^(3/2:RR))^(4/3:RR)) vl:=by
   have N:a4 (λ s=>(∫ x,‖q5 H k s x‖^(3/2:RR))^(4/3:RR)) vl:=(((show SMs (λ p:RR × R3=>‖q5 H k p.1 p.2‖^(3/2:RR)) from ((cN.measurable.comp hd).pC (3/2:RR)).stronglyMeasurable).integral_prod_right.measurable).pC (4/3:RR)).aM;refine (q.const_mul (4*((2:ℝ)^((k:ℝ)/5))^2)).mono' N (oF λ s=>?_);rw[rN (aw (iN λ _=>aw (nN _) _) _)];have h:=(h5 (3/2) (by norm_num) (by norm_num) s).2;rwa [show (2:ℝ)/(3/2:ℝ)=4/3 by norm_num,show (k:ℝ)*(1-6/(5*(3/2:ℝ)))=(k:ℝ)/5 by ring] at h
  have h6:Integrable (λ s=>‖q6 (q5 H k s)‖^2) vl:=by
   have N:a4 (λ s=>‖q6 (q5 H k s)‖^2) vl:=((q7 hd pq).norm.pow 2).aM;refine (q.const_mul (4*((2:ℝ)^(2*(k:ℝ)/5))^2)).mono' N (oF λ s=>?_);rw[rN (sN _),w6 (pq s)];have h:=(h5 2 (by norm_num) le_rfl s).2;simp only[rpow_two,div_self (by norm_num:(2:ℝ)≠0),rpow_one] at h;rwa [show (k:ℝ)*(1-6/(5*2:ℝ))=2*(k:ℝ)/5 by ring] at h
  have pe:Integrable (λ s=>q6 (q5 H k s)) vl:=by
   have N:a4 (λ s=>q6 (q5 H k s)) vl:=(q7 hd pq).aM;have vf:∀ s∉Icc a b,q6 (q5 H k s)=0:=λ s hs=>by
    have h0:q5 H k s=0:=by ext x;simp[q5,xi s hs]
    rw[h0,wt]
   have p4:Integrable (λ s=>(Icc a b).indicator (λ s=>1+‖q6 (q5 H k s)‖^2) s) vl:=(aW az).mpr ((b4 (hs:=measure_Icc_lt_top.ne)).add h6.iO);refine p4.mono' N (oF λ s=>?_)
   by_cases hs:s∈Icc a b
   ·rw[iM hs];nlinarith [sN (‖q6 (q5 H k s)‖-1)]
   ·rw[aR hs,vf s hs,nZ]
  have v6:(∫ s,(∫ x,‖q5 H k s x‖)^2)<=4*((2:RR)^(-(k:RR)/5))^2*∫ s,e s^2*v k s:=by rw[<- b1];refine bn hp (q.const_mul _) λ s=>?_;have h:=(h5 1 le_rfl (by norm_num) s).2;simp only[rpow_one,div_one,rpow_two] at h;rwa [show (k:ℝ)*(1-6/(5*1))=-(k:ℝ)/5 by ring] at h
  have ue:(∫ s,(∫ x,‖q5 H k s x‖^(3/2:RR))^(4/3:RR)) <= 4*((2:RR)^((k:RR)/5))^2*∫ s,e s^2*v k s:=by rw[<- b1];refine bn hf (q.const_mul _) λ s=>?_;have h:=(h5 (3/2) (by norm_num) (by norm_num) s).2;rwa [show (2:ℝ)/(3/2:ℝ)=4/3 by norm_num,show (k:ℝ)*(1-6/(5*(3/2:ℝ)))=(k:ℝ)/5 by ring] at h
  have v5:(∫ s,‖q6 (q5 H k s)‖^2)<=4*((2:RR)^(2*(k:RR)/5))^2*∫ s,e s^2*v k s:=by rw[<- b1];refine bn h6 (q.const_mul _) λ s=>?_;rw[w6 (pq s)];have h:=(h5 2 (by norm_num) le_rfl s).2;simp only[rpow_two,div_self (by norm_num:(2:ℝ)≠0),rpow_one] at h;rwa [show (k:ℝ)*(1-6/(5*2:ℝ))=2*(k:ℝ)/5 by ring] at h
  exact ⟨hd,pq,pe,hα_m',w,q,vc,ug,hp,hf,h6,v6,ue,v5⟩
 have Y:=he F hFm hFsupp hF2 hF65 hF65_L2;have xj:=he G hGm hGsupp hG2 hG65 hG65_L2;let xt:ℤ->RR->RR:=λ k s=>if 0<cF s then (2:RR)^((6:RR)*(k:RR)/5) *(vl {x:R3 | (2:RR)^k*cF s<=‖F s x‖/\‖F s x‖<(2:RR)^(k+1)*cF s}).toReal else 0;let xs:ℤ->RR->RR:=λ m t=>if 0<cG t then (2:RR)^((6:RR)*(m:RR)/5) *(vl {x:R3 | (2:RR)^m*cG t<=‖G t x‖/\‖G t x‖<(2:RR)^(m+1)*cG t}).toReal else 0;have xl:∀ (H:RR->R3->CC),a5 (uncurry H)->(∀ s,Integrable (λ x:R3=>‖H s x‖^(6/5:RR)) vl)->∀ (S:Finset ℤ) (s:RR),
   let e:=(∫ x,‖H s x‖^(6/5:RR))^(5/6:RR)
   ∑ k∈S,(if 0<e then (2:RR)^((6:RR)*(k:RR)/5) *(vl {x:R3 | (2:RR)^k*e<=‖H s x‖/\‖H s x‖<(2:RR)^(k+1)*e}).toReal else 0)<=1:=by
  intro H Z A S s e
  by_cases hcs:0<e
  ·simp only[if_pos hcs]
   let C:ℤ->Set R3:=λ k=>{x:R3 | (2:RR)^k*e<=‖H s x‖/\‖H s x‖<(2:RR)^(k+1)*e};have hi:∀ k,a6 (C k):=λ k=>(aC mC (cN.measurable.comp (Z.comp (mC.prodMk aK)))).inter (aF (cN.measurable.comp (Z.comp (mC.prodMk aK))) mC);have vs:PairwiseDisjoint (S:Set ℤ) C:=by
    intro k1 _ k2 _ X;dsimp only [Function.onFun];rw[disjoint_left];intro x K h2;rcases lt_or_gt_of_ne X with xm | xn
    ·have R:k1+1<=k2:=bC xm
     have:(2:RR)^(k1+1)*e<=(2:RR)^k2*e:=mR (zpow_le_zpow_right₀ (by norm_num:(1:RR)<=2) R) hcs.le;linarith [K.2,h2.1]
    ·have R:k2+1<=k1:=bC xn
     have:(2:RR)^(k2+1)*e<=(2:RR)^k1*e:=mR (zpow_le_zpow_right₀ (by norm_num:(1:RR)<=2) R) hcs.le;linarith [h2.2,K.1]
   have u7:∀ k∈S,(2:RR)^((6:RR)*(k:RR)/5)*e^(6/5:RR)*(vl (C k)).toReal <= ∫ x in C k,‖H s x‖^(6/5:RR):=by
    intro k _;have ho:vl (C k)≠⊤:=by
     have h7:eR (((2:RR)^k*e)^(6/5:RR))*vl (C k) <= ∫⁻ x,eR (‖H s x‖^(6/5:RR)):=by
      calc
       _=∫⁻ x in C k,eR (((2:ℝ)^k*e)^(6/5:ℝ)):=by rw[setLIntegral_const]
       _<=∫⁻ x in C k,eR (‖H s x‖^(6/5:RR)):=
        sLM (hi k) λ x J=>ao (ax P0 J.1 n0)
       _<=_:=setLIntegral_le_lintegral _ _
     have x3:∫⁻ x,eR (‖H s x‖^(6/5:RR))<⊤:=by rw[<- aX (A s) (oF λ _=>aw (nN _) _)];exact ENNReal.ofReal_lt_top
     intro y3;rw[y3,ENNReal.mul_top (ar.mpr (by positivity)).ne'] at h7;exact not_top_lt (lLL h7 x3)
    have uy:(2:RR)^((6:RR)*(k:RR)/5)*e^(6/5:RR)=((2:RR)^k*e)^(6/5:RR):=by rw[mul_rpow (by positivity) hcs.le,<- rpow_intCast (2:ℝ) k,<- rpow_mul (by norm_num:(0:ℝ)<=2)];congr 2;ring
    rw[uy]
    calc
     ((2:RR)^k*e)^(6/5:RR)*(vl (C k)).toReal
      = ∫ _x in C k,((2:ℝ)^k*e)^(6/5:ℝ):=by rw[bt,aG,Measure.real,ce]
     _<=∫ x in C k,‖H s x‖^(6/5:RR):=by
       refine sIM (b4 (hs:=ho)) (A s).iO (hi k) λ x J=>?_
       exact ax P0 J.1 n0
   have u2:e^(6/5:RR)*∑ k∈S,(2:RR)^((6:RR)*(k:RR)/5)*(vl (C k)).toReal <= e^(6/5:RR):=by
    calc
     e^(6/5:RR)*∑ k∈S,(2:RR)^((6:RR)*(k:RR)/5)*(vl (C k)).toReal
      = ∑ k∈S,(2:ℝ)^((6:ℝ)*(k:ℝ)/5)*e^(6/5:ℝ)*(vl (C k)).toReal:=by rw[cP];refine bf rfl λ k _=>by ring
     _<=∑ k∈S,∫ x in C k,‖H s x‖^(6/5:RR):=ck u7
     _=∫ x in ⋃ k∈S,C k,‖H s x‖^(6/5:RR):=
       (integral_biUnion_finset S (λ k _=>hi k) vs (λ k _=>(A s).iO)).symm
     _<=∫ x,‖H s x‖^(6/5:RR):=
       setIntegral_le_integral (A s) (oF λ _=>aw (nN _) _)
     _=e^(6/5:ℝ):=by dsimp only [e];rw[<- rpow_mul (iN λ _=>aw (nN _) _)];norm_num
   exact le_of_mul_le_mul_left (by simpa [cv] using u2) (rpow_pos_of_pos hcs (6/5:ℝ))
  ·simp only[if_neg hcs,Finset.sum_const_zero];exact zero_le_one
 let M:ℤ->RR:=λ k=>√(∫ s,cF s^2*xt k s);let L:ℤ->RR:=λ m=>√(∫ t,cG t^2*xs m t);have po:∀ (H:RR->R3->CC) (Z:a5 (uncurry H)) (xi:∀ s∉Icc a b,H s=0) (A:∀ s,Integrable (λ x:R3=>‖H s x‖^(6/5:RR)) vl) (U:Integrable (λ s=>(∫ x,‖H s x‖^(6/5:RR))^(5/3:RR)) vl),
   let e:RR->RR:=λ s=>(∫ x,‖H s x‖^(6/5:RR))^(5/6:RR);let v:ℤ->RR->RR:=λ k s=>if 0<e s then (2:RR)^((6:RR)*(k:RR)/5) *(vl {x:R3 | (2:RR)^k*e s<=‖H s x‖/\‖H s x‖<(2:RR)^(k+1)*e s}).toReal else 0
   (∀ k s,0<=v k s)->(∀ k,Integrable (λ s=>e s^2*v k s) vl) ->
   ∀ c:ℕ,∑ k∈a8 (-(c:ℤ)) c,(√(∫ s,e s^2*v k s))^2 <= ∫ s in Icc a b,(∫ x,‖H s x‖^(6/5:RR))^(5/3:RR):=by
  intro H Z xi A U e v xv q c;set S:=a8 (-(c:ℤ)) c;have ux:∀ k∈S,(√(∫ s,e s^2*v k s))^2=∫ s,e s^2*v k s:=λ k _=>bT (iN λ s=>mN (sN _) (xv k s));rw[bf rfl ux,<- bl S (λ k _=>q k)];have R:∫ s,∑ k∈S,e s^2*v k s<=∫ s,(∫ x,‖H s x‖^(6/5:RR))^(5/3:RR):=by
   refine bn (bk S λ k _=>q k) U λ s=>?_;rw[<- cP];have K:=xl H Z A S s;have yg:e s^2=(∫ x,‖H s x‖^(6/5:RR))^(5/3:RR):=by dsimp only [e];rw[<- rpow_natCast,<- rpow_mul (iN λ _=>aw (nN _) _)];congr 1;norm_num
   rw[<- yg];exact mL1 (sN _) K
  refine R.trans_eq ?_;rw[<- aV az];congr 1;ext s
  by_cases hs:s∈Icc a b
  ·rw[iM hs]
  ·rw[aR hs,xi s hs]
   simp[ba (by norm_num:(6/5:ℝ)≠0),ba (by norm_num:(5/3:ℝ)≠0)]
 have u5:∀ c:ℕ,∑ k∈a8 (-(c:ℤ)) c,M k^2 <= ∫ s in Icc a b,(∫ x,‖F s x‖^(6/5:RR))^(5/3:RR):=po F hFm hFsupp hF65 hF65_L2 (λ k s=>((Y k).2.2.2.2.1 s).1) (λ k=>(Y k).2.2.2.2.2.1);have u4:∀ c:ℕ,∑ m∈a8 (-(c:ℤ)) c,L m^2 <= ∫ t in Icc a b,(∫ x,‖G t x‖^(6/5:RR))^(5/3:RR):=po G hGm hGsupp hG65 hG65_L2 (λ m t=>((xj m).2.2.2.2.1 t).1) (λ m=>(xj m).2.2.2.2.2.1);have pu:∀ j k m:ℤ,‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖ <= 4*T*min ((2:RR)^(-(j:RR)/2-((k:RR)+(m:RR))/5)) ((2:RR)^(3*(j:RR)/4+((k:RR)+(m:RR)+min (k:RR) (m:RR))/5)) *(M k*L m):=by
  intro j k m;have u:=Y k;have hGm':=xj m;have xg:√(∫ s,(∫ x,‖((q6 (q5 F k s):L2R3):R3->CC) x‖)^2) <= 2*(2:RR)^(-(k:RR)/5)*M k:=by
   have g:(∫ s,(∫ x,‖((q6 (q5 F k s):L2R3):R3->CC) x‖)^2) = ∫ s,(∫ x,‖q5 F k s x‖)^2:=by congr 1;ext s;congr 1;exact aU ((qm (u.2.1 s)).mono λ x J=>by dsimp only;rw[J])
   rw[g]
   calc
    √(∫ s,(∫ x,‖q5 F k s x‖)^2)
     <= √(4*((2:RR)^(-(k:RR)/5))^2*∫ s,cF s^2*xt k s):=
      b8 u.2.2.2.2.2.2.2.2.2.2.2.1
    _=2*(2:RR)^(-(k:RR)/5)*M k:=by
      rw[b9 (by positivity),b9 (by norm_num),
       show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,b7 (by norm_num)],
       b7 P0]
  have xe:√(∫ t,(∫ x,‖((q6 (q5 G m t):L2R3):R3->CC) x‖)^2) <= 2*(2:RR)^(-(m:RR)/5)*L m:=by
   have g:(∫ t,(∫ x,‖((q6 (q5 G m t):L2R3):R3->CC) x‖)^2) = ∫ t,(∫ x,‖q5 G m t x‖)^2:=by congr 1;ext t;congr 1;exact aU ((qm (hGm'.2.1 t)).mono λ x J=>by dsimp only;rw[J])
   rw[g]
   calc
    √(∫ t,(∫ x,‖q5 G m t x‖)^2)
     <= √(4*((2:RR)^(-(m:RR)/5))^2*∫ t,cG t^2*xs m t):=
      b8 hGm'.2.2.2.2.2.2.2.2.2.2.2.1
    _=2*(2:RR)^(-(m:RR)/5)*L m:=by
      rw[b9 (by positivity),b9 (by norm_num),
       show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,b7 (by norm_num)],
       b7 P0]
  have xf:√(∫ s,‖q6 (q5 F k s)‖^2)<=2*(2:RR)^(2*(k:RR)/5)*M k:=by
   calc
    √(∫ s,‖q6 (q5 F k s)‖^2)
     <= √(4*((2:RR)^(2*(k:RR)/5))^2*∫ s,cF s^2*xt k s):=
      b8 u.2.2.2.2.2.2.2.2.2.2.2.2.2
    _=2*(2:RR)^(2*(k:RR)/5)*M k:=by
      rw[b9 (by positivity),b9 (by norm_num),
       show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,b7 (by norm_num)],
       b7 P0]
  have xd:√(∫ t,‖q6 (q5 G m t)‖^2)<=2*(2:RR)^(2*(m:RR)/5)*L m:=by
   calc
    √(∫ t,‖q6 (q5 G m t)‖^2)
     <= √(4*((2:RR)^(2*(m:RR)/5))^2*∫ t,cG t^2*xs m t):=
      b8 hGm'.2.2.2.2.2.2.2.2.2.2.2.2.2
    _=2*(2:RR)^(2*(m:RR)/5)*L m:=by
      rw[b9 (by positivity),b9 (by norm_num),
       show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,b7 (by norm_num)],
       b7 P0]
  have x6:‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖ <= 4*T*(2:RR)^(-(j:RR)/2-((k:RR)+(m:RR))/5)*(M k*L m):=by
   have K:=vD j u.2.2.1 hGm'.2.2.1 (λ s=>(u.2.2.2.2.2.2.1 s).congr (qm (u.2.1 s)).symm) (λ t=>(hGm'.2.2.2.2.2.2.1 t).congr (qm (hGm'.2.1 t)).symm) (u.2.2.2.2.2.2.2.2.1.congr (oF λ s=>by
     dsimp only;congr 1;exact aU ((qm (u.2.1 s)).symm.mono λ x J=>by dsimp only;rw[J])))
    (hGm'.2.2.2.2.2.2.2.2.1.congr (oF λ t=>by dsimp only;congr 1;exact aU ((qm (hGm'.2.1 t)).symm.mono λ x J=>by dsimp only;rw[J])))
   refine K.trans ?_;have yt:(4*π)^(-(3/2:RR))<=T:=bd _ _
   calc
    (4*π)^(-(3/2:RR))*(2:RR)^(-(j:RR)/2) *
      √(∫ s,(∫ x,‖((q6 (q5 F k s):L2R3):R3->CC) x‖)^2) *
      √(∫ t,(∫ x,‖((q6 (q5 G m t):L2R3):R3->CC) x‖)^2)
     <= T*(2:RR)^(-(j:RR)/2)*(2*(2:RR)^(-(k:RR)/5)*M k) *
      (2*(2:RR)^(-(m:RR)/5)*L m):=by
      gcongr
    _=4*T*((2:RR)^(-(j:RR)/2)*(2:RR)^(-(k:RR)/5)*(2:RR)^(-(m:RR)/5)) *
      (M k*L m):=r0
    _=4*T*(2:RR)^(-(j:RR)/2-((k:RR)+(m:RR))/5)*(M k*L m):=by
      rw[<- rpow_add (by norm_num:(0:ℝ)<2),<- rpow_add (by norm_num:(0:ℝ)<2)]
      congr 2;ring
  have h8:∀ (P:RR -> L2R3) (I1 I2:RR),Integrable (λ s=>(∫ x,‖(P s:R3->CC) x‖)^2) vl->Integrable (λ s=>‖P s‖^2) vl->a4 (λ s=>∫ x,‖(P s:R3->CC) x‖) vl->a4 (λ s=>‖P s‖) vl->(∫ s,(∫ x,‖(P s:R3->CC) x‖)^2)<=I1->(∫ s,‖P s‖^2)<=I2->0<=I1->0<=I2->Integrable (λ s=>(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR)) vl /\ (∫ s,(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR)) <= I1^(1/3:RR)*I2^(2/3:RR):=by
   intro P I1 I2 y9 y7 y8 y6 yo xy xw yk;have p4:Integrable (λ s=>(∫ x,‖(P s:R3->CC) x‖)^2+‖P s‖^2) vl:=y9.add y7;have ur:∀ s,(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR)<=(∫ x,‖(P s:R3->CC) x‖)^2+‖P s‖^2:=λ s=>by
    set a:=∫ x,‖(P s:R3->CC) x‖;set b:=‖P s‖;have ha:0<=a:=iN λ _=>nN _;have hb:0<=b:=nN _;rcases le_total a b with h | h
    ·calc
      a^(2/3:RR)*b^(4/3:RR)<=b^(2/3:RR)*b^(4/3:RR):=
       mR (ax ha h n0) (aw hb _)
      _=b^2:=by
       by_cases hb0:b=0
       ·rw[hb0,ba (by norm_num),cK,zPw (by norm_num)]
       ·rw[<- rpow_add (cf hb (Ne.symm hb0))];norm_num
      _<=a^2+b^2:=lAL' (sN _)
    ·calc
      a^(2/3:RR)*b^(4/3:RR)<=a^(2/3:RR)*a^(4/3:RR):=
       mL (ax hb h n0) (aw ha _)
      _=a^2:=by
       by_cases ha0:a=0
       ·rw[ha0,ba (by norm_num),cK,zPw (by norm_num)]
       ·rw[<- rpow_add (cf ha (Ne.symm ha0))];norm_num
      _<=a^2+b^2:=lAN (sN _)
   have vn:Integrable (λ s=>(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR)) vl:=p4.mono' (((y8.aE.pC _).mul (y6.aE.pC _)).aM) (oF λ s=>by rw[rN (mN (aw (iN λ _=>nN _) _) (aw (nN _) _))];exact ur s)
   refine ⟨vn,?_⟩;have vt:Real.HolderConjugate 3 (3/2:ℝ):=by rw[rHC];constructor <;> norm_num
   have x1:=c2 vl vt ((y8.aE.pC (2/3:RR)).ennreal_ofReal) ((y6.aE.pC (4/3:RR)).ennreal_ofReal);have x0:∫⁻ s,eR ((∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR))=eR (∫ s,(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR)):=(aX vn (oF λ _=>by positivity)).symm;have vq:(∫⁻ s,(eR ((∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)))^(3:RR))^(1/3:RR)<=eR (I1^(1/3:RR)):=by
    have g:∀ s,(eR ((∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)))^(3:RR)=eR ((∫ x,‖(P s:R3->CC) x‖)^2):=λ s=>by rw[am (by positivity) (by norm_num),<- rpow_mul (iN λ _=>nN _)];norm_num
    simp_rw [g];rw[<- aX y9 (oF λ _=>sN _),am (iN λ _=>sN _) (by norm_num)];exact ao (ax (iN λ _=>sN _) yo (by norm_num))
   have vo:(∫⁻ s,(eR (‖P s‖^(4/3:RR)))^(3/2:RR))^(1/(3/2:RR))<=eR (I2^(2/3:RR)):=by
    have g:∀ s,(eR (‖P s‖^(4/3:RR)))^(3/2:RR)=eR (‖P s‖^2):=λ s=>by rw[am (by positivity) (by norm_num),<- rpow_mul (nN _)];norm_num
    simp_rw [g];rw[<- aX y7 (oF λ _=>sN _),
     show (1:RR)/(3/2:RR)=2/3 by norm_num,
     am (iN λ _=>sN _) n0]
    exact ao (ax (iN λ _=>sN _) xy n0)
   have vu:eR (∫ s,(∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR))<=eR (I1^(1/3:RR)*I2^(2/3:RR)):=by rw[<- x0,aj (aw xw _)];have up:∀ s,eR ((∫ x,‖(P s:R3->CC) x‖)^(2/3:RR)*‖P s‖^(4/3:RR))=eR ((∫ x,‖(P s:R3->CC) x‖)^(2/3:RR))*eR (‖P s‖^(4/3:RR)):=λ s=>aj;simp_rw [up];exact x1.trans (mM' vq vo)
   exact (c3 (mN (aw xw _) (aw yk _))).mp vu
  have um:=h8 (λ s=>q6 (q5 F k s)) (4*((2:RR)^(-(k:RR)/5))^2*∫ s,cF s^2*xt k s) (4*((2:RR)^(2*(k:RR)/5))^2*∫ s,cF s^2*xt k s) (u.2.2.2.2.2.2.2.2.1.congr (oF λ s=>by
    dsimp only;congr 1;exact aU ((qm (u.2.1 s)).symm.mono λ x J=>by dsimp only;rw[J])))
   u.2.2.2.2.2.2.2.2.2.2.1
   (((show a5 (uncurry λ s x=>‖q5 F k s x‖) from cN.measurable.comp u.1).stronglyMeasurable.integral_prod_right.aM).congr (oF λ s=>aU ((qm (u.2.1 s)).symm.mono λ x J=>by dsimp only;rw[J])))
   u.2.2.1.aM.norm
   (by
    have g:(∫ s,(∫ x,‖((q6 (q5 F k s):L2R3):R3->ℂ) x‖)^2)=∫ s,(∫ x,‖q5 F k s x‖)^2:=by congr 1;ext s;congr 1;exact aU ((qm (u.2.1 s)).mono λ x J=>by dsimp only;rw[J])
    rw[g];exact u.2.2.2.2.2.2.2.2.2.2.2.1)
   u.2.2.2.2.2.2.2.2.2.2.2.2.2
   (mN P0 (iN λ s=>mN (sN _) (u.2.2.2.2.1 s).1))
   (mN P0 (iN λ s=>mN (sN _) (u.2.2.2.2.1 s).1))
  have ul:=h8 (λ t=>q6 (q5 G m t)) (4*((2:RR)^(-(m:RR)/5))^2*∫ t,cG t^2*xs m t) (4*((2:RR)^(2*(m:RR)/5))^2*∫ t,cG t^2*xs m t) (hGm'.2.2.2.2.2.2.2.2.1.congr (oF λ t=>by
    dsimp only;congr 1;exact aU ((qm (hGm'.2.1 t)).symm.mono λ x J=>by dsimp only;rw[J])))
   hGm'.2.2.2.2.2.2.2.2.2.2.1
   (((show a5 (uncurry λ t x=>‖q5 G m t x‖) from cN.measurable.comp hGm'.1).stronglyMeasurable.integral_prod_right.aM).congr (oF λ t=>aU ((qm (hGm'.2.1 t)).symm.mono λ x J=>by dsimp only;rw[J])))
   hGm'.2.2.1.aM.norm
   (by
    have g:(∫ t,(∫ x,‖((q6 (q5 G m t):L2R3):R3->ℂ) x‖)^2)=∫ t,(∫ x,‖q5 G m t x‖)^2:=by congr 1;ext t;congr 1;exact aU ((qm (hGm'.2.1 t)).mono λ x J=>by dsimp only;rw[J])
    rw[g];exact hGm'.2.2.2.2.2.2.2.2.2.2.2.1)
   hGm'.2.2.2.2.2.2.2.2.2.2.2.2.2
   (mN P0 (iN λ t=>mN (sN _) (hGm'.2.2.2.2.1 t).1))
   (mN P0 (iN λ t=>mN (sN _) (hGm'.2.2.2.2.1 t).1))
  have p3:∀ (r:ℤ) (I:RR),0<=I->√((4*((2:RR)^(-(r:RR)/5))^2*I)^(1/3:RR) *(4*((2:RR)^(2*(r:RR)/5))^2*I)^(2/3:RR)) = 2*(2:RR)^((r:RR)/5)*√I:=λ r I hI=>by
   have K:(4*((2:RR)^(-(r:RR)/5))^2*I)^(1/3:RR) *(4*((2:RR)^(2*(r:RR)/5))^2*I)^(2/3:RR)=(2*(2:RR)^((r:RR)/5))^2*I:=by
    rw[mul_rpow (by positivity) hI,mul_rpow (by norm_num) (by positivity),mul_rpow (by positivity) hI,mul_rpow (by norm_num) (by positivity)];have xw:I ^ (1/3:RR)*I ^ (2/3:RR)=I:=by
     by_cases h0:I=0
     ·rw[h0,ba (by norm_num),cK]
     ·rw[<- rpow_add (cf hI (Ne.symm h0))];norm_num
    have h4:(4:ℝ)^(1/3:ℝ)*(4:ℝ)^(2/3:ℝ)=4:=by rw[<- rpow_add (by norm_num:(0:ℝ)<4)];norm_num
    have yn:(((2:RR)^(-(r:RR)/5))^2)^(1/3:RR)=(2:RR)^(-2*(r:RR)/15):=by rw[<- rpow_natCast _ 2,<- rpow_mul (by norm_num:(0:ℝ)<=2),<- rpow_mul (by norm_num:(0:ℝ)<=2)];congr 1;ring
    have xy:(((2:RR)^(2*(r:RR)/5))^2)^(2/3:RR)=(2:RR)^(8*(r:RR)/15):=by rw[<- rpow_natCast _ 2,<- rpow_mul (by norm_num:(0:ℝ)<=2),<- rpow_mul (by norm_num:(0:ℝ)<=2)];congr 1;ring
    have ym:(2:RR)^(-2*(r:RR)/15)*(2:RR)^(8*(r:RR)/15)=((2:RR)^((r:RR)/5))^2:=by rw[<- rpow_add (by norm_num:(0:ℝ)<2),<- rpow_natCast _ 2,<- rpow_mul (by norm_num:(0:ℝ)<=2)];congr 1;ring
    rw[yn,xy]
    calc
     (4:RR)^(1/3:RR)*(2:RR)^(-2*(r:RR)/15)*I ^ (1/3:RR) *
       ((4:RR)^(2/3:RR)*(2:RR)^(8*(r:RR)/15)*I ^ (2/3:RR))
      = ((4:RR)^(1/3:RR)*(4:RR)^(2/3:RR)) *
       ((2:RR)^(-2*(r:RR)/15)*(2:RR)^(8*(r:RR)/15)) *
       (I ^ (1/3:RR)*I ^ (2/3:RR)):=r0
     _=4*((2:ℝ)^((r:ℝ)/5))^2*I:=by rw[h4,ym,xw]
     _=(2*(2:RR)^((r:RR)/5))^2*I:=r0
   rw[K,b9 (sN _),b7 (by positivity)]
  have ve:√(∫ s,(∫ x,‖((q6 (q5 F k s):L2R3):R3->CC) x‖)^(2/3:RR) *‖q6 (q5 F k s)‖^(4/3:RR))<=2*(2:RR)^((k:RR)/5)*M k:=(b8 um.2).trans_eq (p3 k _ (iN λ s=>mN (sN _) (u.2.2.2.2.1 s).1));have vd:√(∫ t,(∫ x,‖((q6 (q5 G m t):L2R3):R3->CC) x‖)^(2/3:RR) *‖q6 (q5 G m t)‖^(4/3:RR))<=2*(2:RR)^((m:RR)/5)*L m:=(b8 ul.2).trans_eq (p3 m _ (iN λ t=>mN (sN _) (hGm'.2.2.2.2.1 t).1));have x5:‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖ <= 4*T*(2:RR)^(3*(j:RR)/4+((k:RR)+2*(m:RR))/5)*(M k*L m):=by
   have h2:=xq j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t)) u.2.2.1 hGm'.2.2.1 (λ s=>(u.2.2.2.2.2.2.1 s).congr (qm (u.2.1 s)).symm) um.1 hGm'.2.2.2.2.2.2.2.2.2.2.1;refine h2.trans ?_;have ys:xz<=T:=(bd _ _).trans (be _ _)
   calc
    xz*(2:RR)^(3*(j:RR)/4) *
      √(∫ s,(∫ x,‖((q6 (q5 F k s):L2R3):R3->CC) x‖)^(2/3:RR) *
       ‖q6 (q5 F k s)‖^(4/3:RR)) *
      √(∫ t,‖q6 (q5 G m t)‖^2)
     <= T*(2:RR)^(3*(j:RR)/4)*(2*(2:RR)^((k:RR)/5)*M k) *
      (2*(2:RR)^(2*(m:RR)/5)*L m):=by gcongr
    _=4*T*((2:RR)^(3*(j:RR)/4)*(2:RR)^((k:RR)/5)*(2:RR)^(2*(m:RR)/5)) *
      (M k*L m):=r0
    _=4*T*(2:RR)^(3*(j:RR)/4+((k:RR)+2*(m:RR))/5)*(M k*L m):=by
      rw[<- rpow_add (by norm_num:(0:ℝ)<2),<- rpow_add (by norm_num:(0:ℝ)<2)]
      congr 2;ring
  have x4:‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖ <= 4*T*(2:RR)^(3*(j:RR)/4+(2*(k:RR)+(m:RR))/5)*(M k*L m):=by
   have h3:=xr j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t)) u.2.2.1 hGm'.2.2.1 u.2.2.2.2.2.2.2.2.2.2.1 (λ t=>(hGm'.2.2.2.2.2.2.1 t).congr (qm (hGm'.2.1 t)).symm) ul.1;refine h3.trans ?_;have yr:y0<=T:=(be _ _).trans (be _ _)
   calc
    y0*(2:RR)^(3*(j:RR)/4) *
      √(∫ s,‖q6 (q5 F k s)‖^2) *
      √(∫ t,(∫ x,‖((q6 (q5 G m t):L2R3):R3->CC) x‖)^(2/3:RR) *
       ‖q6 (q5 G m t)‖^(4/3:RR))
     <= T*(2:RR)^(3*(j:RR)/4)*(2*(2:RR)^(2*(k:RR)/5)*M k) *
      (2*(2:RR)^((m:RR)/5)*L m):=by gcongr
    _=4*T*((2:RR)^(3*(j:RR)/4)*(2:RR)^(2*(k:RR)/5)*(2:RR)^((m:RR)/5)) *
      (M k*L m):=r0
    _=4*T*(2:RR)^(3*(j:RR)/4+(2*(k:RR)+(m:RR))/5)*(M k*L m):=by
      rw[<- rpow_add (by norm_num:(0:ℝ)<2),<- rpow_add (by norm_num:(0:ℝ)<2)]
      congr 2;ring
  have vv:‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖ <= 4*T*(2:RR)^(3*(j:RR)/4+((k:RR)+(m:RR)+min (k:RR) (m:RR))/5)*(M k*L m):=by
   rcases le_total (k:RR) (m:RR) with yf | ye
   ·rw[min_eq_left yf,show (k:ℝ)+(m:ℝ)+(k:ℝ)=2*(k:ℝ)+(m:ℝ) by ring];exact x4
   ·rw[min_eq_right ye,show (k:ℝ)+(m:ℝ)+(m:ℝ)=(k:ℝ)+2*(m:ℝ) by ring];exact x5
  rw[mul_min_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ (mN (b6 _) (b6 _))];exact le_min x6 vv
 let W:ℕ->RR->R3->CC:=λ c s x=>∑ k∈a8 (-(c:ℤ)) c,q5 F k s x;let V:ℕ->RR->R3->CC:=λ c t x=>∑ m∈a8 (-(c:ℤ)) c,q5 G m t x;have hc:∀ c s,q6 (W c s)=∑ k∈a8 (-(c:ℤ)) c,q6 (q5 F k s):=λ c s=>zD _ _ (λ k _=>(Y k).2.1 s);have h9:∀ c t,q6 (V c t)=∑ m∈a8 (-(c:ℤ)) c,q6 (q5 G m t):=λ c t=>zD _ _ (λ m _=>(xj m).2.1 t);have pc:∀ d c:ℕ,‖∑ j∈a8 (-(d:ℤ)) d,Tj j (λ s=>q6 (W c s)) (λ t=>q6 (V c t))‖ <= C_KT*√(∫ s in Icc a b,(∫ x,‖F s x‖^(6/5:RR))^(5/3:RR)) *√(∫ t in Icc a b,(∫ x,‖G t x‖^(6/5:RR))^(5/3:RR)):=by
  intro d c;set SJ:=a8 (-(d:ℤ)) d;set B:=a8 (-(c:ℤ)) c;have pd:∀ j:ℤ,Tj j (λ s=>q6 (W c s)) (λ t=>q6 (V c t)) = ∑ k∈B,∑ m∈B,Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t)):=by
   intro j;unfold Tj;have uw:∀ t:RR,(∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),⟪q0 (-s) (q6 (W c s)),q0 (-t) (q6 (V c t))⟫_CC) = ∑ k∈B,∑ m∈B,∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_CC:=by
    intro t;have yb:∀ s,⟪q0 (-s) (q6 (W c s)),q0 (-t) (q6 (V c t))⟫_CC = ∑ k∈B,∑ m∈B,⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_CC:=λ s=>by rw[hc,h9,map_sum,map_sum,sum_inner];refine bf rfl λ k _=>inner_sum _ _ _
    simp_rw [yb];have ph:∀ k∈B,∀ m∈B,a3 (λ s=>⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_CC) (Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j)) vl:=λ k _ m _=>by
     have N:a4 (λ s=>⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_CC) (vl.restrict (Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j))):=(q1 (Y k).2.2.1.aM.restrict).inner aestronglyMeasurable_const;have p4:a3 (λ s=>‖q6 (q5 G m t)‖*‖q6 (q5 F k s)‖) (Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j)) vl:=((Y k).2.2.1.norm.const_mul ‖q6 (q5 G m t)‖).iO;exact p4.mono' N (oF λ s=>
      calc
       ‖⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_CC‖
        <= ‖q0 (-s) (q6 (q5 F k s))‖*‖q0 (-t) (q6 (q5 G m t))‖:=bo _ _
       _=‖q6 (q5 G m t)‖*‖q6 (q5 F k s)‖:=by rw[(q0 (-s)).norm_map,(q0 (-t)).norm_map,ce])
    rw[bl B (λ k hk=>bk B (λ m hm=>ph k hk m hm))];refine bf rfl λ k hk=>bl B (λ m hm=>ph k hk m hm)
   simp_rw [uw];have hu:∀ k∈B,∀ m∈B,Integrable (λ t=>∫ s in Ioc (t-(2:RR)^(j+1)) (t-(2:RR)^j),⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_CC) vl:=λ k _ m _=>by
    set D:Set (RR × RR):={z | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)};have x9:a6 D:=(aC mC (aI.sub aJ)).inter (aF (aI.sub aJ) mC);have vh:Integrable (λ z:RR × RR=>D.indicator (λ z=>⟪q0 (-z.2) (q6 (q5 F k z.2)),q0 (-z.1) (q6 (q5 G m z.1))⟫_CC) z) (vl.prod vl):=by
     have N:a4 (λ z:RR × RR=>D.indicator (λ z=>⟪q0 (-z.2) (q6 (q5 F k z.2)),q0 (-z.1) (q6 (q5 G m z.1))⟫_CC) z) (vl.prod vl):=(AEStronglyMeasurable.inner (𝕜:=CC) (q1 (Y k).2.2.1.aM).comp_snd (q1 (xj m).2.2.1.aM).comp_fst).indicator x9;refine ((xj m).2.2.1.norm.mul_prod (Y k).2.2.1.norm).mono' N (oF λ z=>?_)
     by_cases hz:z∈D
     ·rw[iM hz]
      calc
       _<=‖q0 (-z.2) (q6 (q5 F k z.2))‖*‖q0 (-z.1) (q6 (q5 G m z.1))‖:=bo _ _
       _=‖q6 (q5 G m z.1)‖*‖q6 (q5 F k z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,ce]
     ·rw[aR hz,nZ];exact mN (nN _) (nN _)
    refine vh.integral_prod_left.congr (oF λ t=>?_);dsimp only;rw[<- aV aB];congr 1;ext s;simp only[indicator,D,cb,c5];have ps:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s/\s<=t-(2:ℝ)^j):=by constructor <;> intro ⟨K,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
    ·rw[if_pos h,if_pos (ps.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (ps.mpr h'))]
   rw[bl B (λ k hk=>bk B (λ m hm=>hu k hk m hm))];refine bf rfl λ k hk=>bl B (λ m hm=>hu k hk m hm)
  calc
   ‖∑ j∈SJ,Tj j (λ s=>q6 (W c s)) (λ t=>q6 (V c t))‖
    = ‖∑ k∈B,∑ m∈B,∑ j∈SJ,
      Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖:=by
     congr 1
     simp_rw [pd]
     rw[bQ]
     refine bf rfl λ k _=>bQ
   _<=∑ k∈B,∑ m∈B,∑ j∈SJ,
      ‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖:=by
     refine (norm_sum_le _ _).trans (ck λ k _=>?_)
     exact (norm_sum_le _ _).trans (ck λ m _=>norm_sum_le _ _)
   _<=∑ k∈B,∑ m∈B,∑ j∈SJ,
      (4*T*min ((2:RR)^(-(j:RR)/2-((k:RR)+(m:RR))/5))
       ((2:RR)^(3*(j:RR)/4+((k:RR)+(m:RR)+min (k:RR) (m:RR))/5)) *
       (M k*L m)):=
     ck λ k _=>ck λ m _=>ck λ j _=>pu j k m
   _<=∑ k∈B,∑ m∈B,(4*T*7)*((2:RR)^(-|(k:RR)-(m:RR)|/25)*(M k*L m)):=by
     refine ck λ k _=>ck λ m _=>?_
     have vg:(∑ j∈SJ,
       4*T*min ((2:RR)^(-(j:RR)/2-((k:RR)+(m:RR))/5))
        ((2:RR)^(3*(j:RR)/4+((k:RR)+(m:RR)+min (k:RR) (m:RR))/5)) *
        (M k*L m)) =
       (4*T)*(∑ j∈SJ,
        min ((2:RR)^(-(j:RR)/2-((k:RR)+(m:RR))/5))
         ((2:RR)^(3*(j:RR)/4+((k:RR)+(m:RR)+min (k:RR) (m:RR))/5))) *
        (M k*L m):=by
      rw[<- bR,<- cP]
     rw[vg]
     have vm:=vp SJ k m
     calc
      (4*T)*(∑ j∈SJ,
        min ((2:RR)^(-(j:RR)/2-((k:RR)+(m:RR))/5))
         ((2:RR)^(3*(j:RR)/4+((k:RR)+(m:RR)+min (k:RR) (m:RR))/5))) *
        (M k*L m)
       <= (4*T)*(7*(2:RR)^(-|(k:RR)-(m:RR)|/25))*(M k*L m):=by
        have va:0<=M k*L m:=mN (b6 _) (b6 _)
        exact mR (mL vm P0) va
      _=(4*T*7)*((2:RR)^(-|(k:RR)-(m:RR)|/25)*(M k*L m)):=r0
   _=(4*T*7)*∑ k∈B,∑ m∈B,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(M k*L m):=by rw[cP];refine bf rfl λ k _=>(cP _ _ _).symm
   _<=(4*T*7)*(80*√(∑ k∈B,M k^2)*√(∑ m∈B,L m^2)):=
     mL (vB c (λ _=>b6 _) (λ _=>b6 _)) P0
   _<=C_KT*√(∫ s in Icc a b,(∫ x,‖F s x‖^(6/5:RR))^(5/3:RR)) *√(∫ t in Icc a b,(∫ x,‖G t x‖^(6/5:RR))^(5/3:RR)):=by
     have K:=b8 (u5 c);have h2:=b8 (u4 c);dsimp only [C_KT]
     calc
      (4*T*7)*(80*√(∑ k∈B,M k^2)*√(∑ m∈B,L m^2))
       = (4*T*7*80)*√(∑ k∈B,M k^2)*√(∑ m∈B,L m^2):=r0
      _<=(4*T*7*80) *
        √(∫ s in Icc a b,(∫ x,‖F s x‖^(6/5:RR))^(5/3:RR)) *
        √(∫ t in Icc a b,(∫ x,‖G t x‖^(6/5:RR))^(5/3:RR)):=by gcongr
 have uq:∀ c:ℕ,‖∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q6 (W c s)),q0 (-t) (q6 (V c t))⟫_CC‖ <= C_KT*√(∫ s in Icc a b,(∫ x,‖F s x‖^(6/5:RR))^(5/3:RR)) *√(∫ t in Icc a b,(∫ x,‖G t x‖^(6/5:RR))^(5/3:RR)):=by
  intro c;set B:=a8 (-(c:ℤ)) c;have hn:Integrable (λ s=>q6 (W c s)) vl:=by
   have g:(λ s=>q6 (W c s))=λ s=>∑ k∈B,q6 (q5 F k s):=funext (hc c);rw[g];exact bk B λ k _=>(Y k).2.2.1
  have hl:Integrable (λ t=>q6 (V c t)) vl:=by
   have g:(λ t=>q6 (V c t))=λ t=>∑ m∈B,q6 (q5 G m t):=funext (h9 c);rw[g];exact bk B λ m _=>(xj m).2.2.1
  have px:∀ s∉Icc a b,q6 (W c s)=0:=λ s hs=>by
   have h0:W c s=0:=by ext x;dsimp only [W];exact bj λ k _=>by simp[q5,hFsupp s hs]
   rw[h0,wt]
  have pw:∀ t∉Icc a b,q6 (V c t)=0:=λ t ht=>by
   have h0:V c t=0:=by ext x;dsimp only [V];exact bj λ m _=>by simp[q5,hGsupp t ht]
   rw[h0,wt]
  let Φ:RR × RR->CC:=λ z=>⟪q0 (-z.2) (q6 (W c z.2)),q0 (-z.1) (q6 (V c z.1))⟫_CC;have E:Integrable Φ (vl.prod vl):=by
   have N:a4 Φ (vl.prod vl):=AEStronglyMeasurable.inner (q1 hn.aM).comp_snd (q1 hl.aM).comp_fst;refine (hl.norm.mul_prod hn.norm).mono' N (oF λ z=>?_)
   calc
    ‖Φ z‖<=‖q0 (-z.2) (q6 (W c z.2))‖*‖q0 (-z.1) (q6 (V c z.1))‖:=bo _ _
    _=‖q6 (V c z.1)‖*‖q6 (W c z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,ce]
  let DJ:ℕ->Set (RR × RR):=λ d=>{z | (2:RR)^(-(d:ℤ))<=z.1-z.2/\z.1-z.2<(2:RR)^((d:ℤ)+1)};let pb:Set (RR × RR):={z | 0<z.1-z.2};have vx:∀ d,a6 (DJ d):=λ d=>(aC mC (aI.sub aJ)).inter (aF (aI.sub aJ) mC);have uf:a6 pb:=aF mC (aI.sub aJ);have u3:∀ d:ℕ,∑ j∈a8 (-(d:ℤ)) d,Tj j (λ s=>q6 (W c s)) (λ t=>q6 (V c t)) = ∫ z:RR × RR,(DJ d).indicator Φ z ∂(vl.prod vl):=by
   intro d;let Dj:ℤ->Set (RR × RR):=λ j=>{z | (2:RR)^j<=z.1-z.2/\z.1-z.2<(2:RR)^(j+1)};have un:∀ j,a6 (Dj j):=λ j=>(aC mC (aI.sub aJ)).inter (aF (aI.sub aJ) mC);have pt:∀ j:ℤ,Tj j (λ s=>q6 (W c s)) (λ t=>q6 (V c t)) = ∫ z:RR × RR,(Dj j).indicator Φ z ∂(vl.prod vl):=λ j=>by
    rw[integral_prod _ (E.indicator (un j))];unfold Tj;congr 1;ext t;rw[<- aV aB];congr 1;ext s;simp only[indicator,Dj,Φ,cb,c5];have ps:((2:ℝ)^j<=t-s/\t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s/\s<=t-(2:ℝ)^j):=by constructor <;> intro ⟨K,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:RR)^j<=t-s/\t-s<(2:RR)^(j+1)
    ·rw[if_pos (ps.mp h),if_pos h]
    ·rw[if_neg (λ h'=>h (ps.mpr h')),if_neg h]
   simp_rw [pt];rw[<- bl _ (λ j _=>E.indicator (un j))];congr 1;ext z
   by_cases hz:z∈DJ d
   ·rw[iM hz]
    have hy:0<z.1-z.2:=lT P0 hz.1;set j0:ℤ:=Int.floor (Real.logb 2 (z.1-z.2));have ua:j0∈a8 (-(d:ℤ)) d:=by
     rw[bN];have hw:∀ n:ℤ,Real.logb 2 ((2:RR)^n)=(n:RR):=λ n=>by rw[<- rpow_intCast,Real.logb_rpow (by norm_num) (by norm_num)]
     have vk:(-(d:ℤ):RR)<=Real.logb 2 (z.1-z.2):=by
      have:=Real.logb_le_logb_of_le (by norm_num:(1:RR)<2) P0 hz.1;rw[hw] at this;push_cast at this ⊢;exact this
     have vj:Real.logb 2 (z.1-z.2)<((d:ℤ)+1:RR):=by
      have:=Real.logb_lt_logb (by norm_num:(1:RR)<2) hy hz.2;rw[hw] at this;push_cast at this ⊢;exact this
     exact ⟨Int.le_floor.mpr (by exact_mod_cast vk),Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by exact_mod_cast vj))⟩
    have pn:z∈Dj j0:=by
     refine ⟨?_,?_⟩
     ·have K:(j0:RR)<=Real.logb 2 (z.1-z.2):=Int.floor_le _
      have h2:=rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)<=2) K;rwa [rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) hy] at h2
     ·have K:Real.logb 2 (z.1-z.2)<(j0:RR)+1:=Int.lt_floor_add_one _
      have h2:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:ℝ)<2) K;rwa [Real.rpow_logb (by norm_num) (by norm_num) hy,<- show ((j0+1:ℤ):ℝ)=(j0:ℝ)+1 by push_cast;ring,rpow_intCast] at h2
    rw[Finset.sum_eq_single j0]
    ·rw[iM pn]
    ·intro j _ X
     rw[aR];intro xu;rcases lt_or_gt_of_ne X with xm | xn
     ·have R:j+1<=j0:=bC xm
      have:(2:RR)^(j+1)<=(2:RR)^j0:=zpow_le_zpow_right₀ (by norm_num:(1:RR)<=2) R;linarith [xu.2,pn.1]
     ·have R:j0+1<=j:=bC xn
      have:(2:RR)^(j0+1)<=(2:RR)^j:=zpow_le_zpow_right₀ (by norm_num:(1:RR)<=2) R;linarith [pn.2,xu.1]
    ·intro y5;exact absurd ua y5
   ·rw[aR hz]
    refine bj λ j hj=>?_;rw[aR];intro xu;apply hz;rw[bN] at hj;exact ⟨(zpow_le_zpow_right₀ (by norm_num:(1:ℝ)<=2) hj.1).trans xu.1,lT xu.2 (zpow_le_zpow_right₀ (by norm_num:(1:ℝ)<=2) (by omega))⟩
  have uu:Tendsto (λ d:ℕ=>∫ z:RR × RR,(DJ d).indicator Φ z ∂(vl.prod vl)) atTop (𝓝 (∫ z:RR × RR,pb.indicator Φ z ∂(vl.prod vl))):=by
   refine bM (λ z=>‖Φ z‖) (λ d=>(E.indicator (vx d)).aM) E.norm (λ d=>oF λ z=>by
     by_cases hz:z∈DJ d <;> simp[indicator,hz])
    (oF λ z=>?_)
   by_cases hz:z∈pb
   ·rw[iM hz]
    change Tendsto _ _ _;have hz':0<z.1-z.2:=hz;obtain ⟨N1,yv⟩:=exists_nat_gt (z.1-z.2);obtain ⟨N2,yi⟩:=exists_nat_gt ((z.1-z.2)⁻¹);refine c7.congr' (eventually_atTop.mpr ⟨max N1 N2,λ d hJ₀=>?_⟩);have us:z∈DJ d:=by
     have K:(2:RR)^(-(d:ℤ))<=z.1-z.2:=by
      have yj:(N2:RR)<=(d:RR):=by exact_mod_cast (be N1 N2).trans hJ₀
      have vi:(d:RR)<(2:RR)^d:=by
       have:=Nat.lt_two_pow_self (n:=d);exact_mod_cast this
      have ub:(z.1-z.2)⁻¹<(2:ℝ)^d:=lt_trans (lT yi yj) vi;rw[zpow_neg,zpow_natCast];exact lOL ((inv_lt_comm₀ hz' (by positivity:(0:ℝ)<(2:ℝ)^d)).mp ub)
     have h2:z.1-z.2<(2:RR)^((d:ℤ)+1):=by
      have yw:(N1:RR)<=(d:RR):=by exact_mod_cast (bd N1 N2).trans hJ₀
      have vi:(d:RR)<(2:RR)^d:=by
       have:=Nat.lt_two_pow_self (n:=d);exact_mod_cast this
      have xa:(2:ℝ)^d<=(2:ℝ)^((d:ℤ)+1):=by rw[zpow_add_one₀ (by norm_num:(2:ℝ)≠0),zpow_natCast];linarith [pP (by norm_num:(0:ℝ)<2) d]
      linarith
     exact ⟨K,h2⟩
    dsimp only;rw[iM us]
   ·rw[aR hz]
    refine c7.congr λ d=>?_;rw[aR];intro us;exact hz (lT (by positivity) us.1)
  have py:∫ z:RR × RR,pb.indicator Φ z ∂(vl.prod vl) = ∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q6 (W c s)),q0 (-t) (q6 (V c t))⟫_CC:=by
   rw[integral_prod _ (E.indicator uf),<- aV az];congr 1;ext t
   by_cases ht:t∈Icc a b
   ·rw[iM ht,<- aV mIoo]
    have uz:(λ s=>pb.indicator Φ (t,s)) =ᵐ[vl] (Ioo a t).indicator (λ s=>⟪q0 (-s) (q6 (W c s)),q0 (-t) (q6 (V c t))⟫_CC):=by
     have vw:∀ᵐ s:ℝ ∂vl,s≠a:=by rw[ae_iff];simp
     filter_upwards [vw] with s ya;simp only[indicator,pb,Φ,cb,mem_Ioo]
     by_cases hst:s<t
     ·rw[if_pos (sPs.mpr hst)]
      by_cases hsa':a<s
      ·rw[if_pos ⟨hsa',hst⟩]
      ·rw[if_neg (λ h=>hsa' h.1)]
       have uo:s∉Icc a b:=λ hs=>ya (le_antisymm (not_lt.mp hsa') hs.1);rw[px s uo,map_zero,inner_zero_left]
     ·rw[if_neg (λ h=>hst (sPs.mp h)),if_neg (λ h=>hst h.2)]
    exact aU uz
   ·rw[aR ht]
    have h0:∀ s,pb.indicator Φ (t,s)=0:=λ s=>by
     by_cases h:(t,s)∈pb
     ·rw[iM h];dsimp only [Φ];rw[pw t ht,map_zero,inner_zero_right]
     ·rw[aR h]
    simp[h0]
  rw[<- py];have pm:=uu.norm;refine le_of_tendsto pm (oF λ d=>?_);rw[<- u3 d];exact pc d c
 let xo:RR × RR->CC:=λ z=>⟪q0 (-z.2) (q6 (F z.2)),q0 (-z.1) (q6 (G z.1))⟫_CC;let xx:ℕ->RR × RR->CC:=λ c z=>⟪q0 (-z.2) (q6 (W c z.2)),q0 (-z.1) (q6 (V c z.1))⟫_CC;have p8:Integrable (λ s=>q6 (F s)) vl:=hFL1.mono' (q7 hFm hF2).aM (oF λ _=>le_rfl);have p5:Integrable (λ t=>q6 (G t)) vl:=hGL1.mono' (q7 hGm hG2).aM (oF λ _=>le_rfl);have pv:∀ (H:RR->R3->CC) (c:ℕ) (s:RR) (x:R3),‖∑ k∈a8 (-(c:ℤ)) c,q5 H k s x‖<=‖H s x‖:=λ H c s x=>by
  set e:RR:=(∫ y,‖H s y‖^(6/5:RR))^(5/6:RR)
  by_cases hcs:0<e
  ·by_cases hfx:H s x=0
   ·have h0:∀ k∈a8 (-(c:ℤ)) c,q5 H k s x=0:=λ k _=>by
     dsimp only [q5];split_ifs <;> [exact hfx;rfl]
    rw[bj h0,hfx]
   ·have hy:0<‖H s x‖:=norm_pos_iff.mpr hfx
    set k0:ℤ:=Int.floor (Real.logb 2 (‖H s x‖/e));have uh:∀ k:ℤ,k≠k0->q5 H k s x=0:=λ k X=>by
     dsimp only [q5];rw[if_neg];rintro ⟨_,K,h2⟩;have uk:(2:RR)^k0*e<=‖H s x‖:=by
      have:=rpow_le_rpow_of_exponent_le (by norm_num:(1:RR)<=2) (Int.floor_le (Real.logb 2 (‖H s x‖/e)));rw[rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) (dPs hy hcs)] at this;exact (cq hcs).mp this
     have uj:‖H s x‖<(2:RR)^(k0+1)*e:=by
      have:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:RR)<2) (Int.lt_floor_add_one (Real.logb 2 (‖H s x‖/e)));rw[Real.rpow_logb (by norm_num) (by norm_num) (dPs hy hcs),<- show ((k0+1:ℤ):ℝ)=(k0:ℝ)+1 by push_cast;ring,rpow_intCast] at this
      exact (dLt hcs).mp this
     rcases lt_or_gt_of_ne X with xm | xn
     ·have R:=mR (zpow_le_zpow_right₀ (by norm_num:(1:RR)<=2) (bC xm)) hcs.le
      linarith
     ·have R:=mR (zpow_le_zpow_right₀ (by norm_num:(1:RR)<=2) (bC xn)) hcs.le
      linarith
    by_cases hk0:k0∈a8 (-(c:ℤ)) c
    ·rw[Finset.sum_eq_single k0 (λ k _ X=>uh k X) (λ h=>absurd hk0 h)]
     dsimp only [q5];split_ifs
     ·exact le_rfl
     ·rw[nZ];exact nN _
    ·rw[bj (λ k hk=>uh k (λ g=>hk0 (g ▸ hk))),nZ]
     exact nN _
  ·have h0:∀ k∈a8 (-(c:ℤ)) c,q5 H k s x=0:=λ k _=>by
    dsimp only [q5];rw[if_neg (λ h=>hcs h.1)]
   rw[bj h0,nZ];exact nN _
 have hh:∀ (H:RR->R3->CC) (xh:∀ s,MemLp (H s) 2 vl) (xk:∀ k s,MemLp (q5 H k s) 2 vl) (c:ℕ) (s:RR),‖q6 (λ x=>∑ k∈a8 (-(c:ℤ)) c,q5 H k s x)‖<=‖q6 (H s)‖:=λ H xh xk c s=>by
  have p2:MemLp (λ x=>∑ k∈a8 (-(c:ℤ)) c,q5 H k s x) 2 vl:=memLp_finset_sum _ λ k _=>xk k s;have y4:‖q6 (λ x=>∑ k∈a8 (-(c:ℤ)) c,q5 H k s x)‖^2<=‖q6 (H s)‖^2:=by rw[w6 p2,w6 (xh s)];exact bn p2.norm.integrable_sq (xh s).norm.integrable_sq λ x=>aS (nN _) (pv H c s x) 2
  nlinarith [nN (q6 (λ x=>∑ k∈a8 (-(c:ℤ)) c,q5 H k s x)),nN (q6 (H s))]
 have hg:∀ (H:RR->R3->CC) (xh:∀ s,MemLp (H s) 2 vl) (A:∀ s,Integrable (λ x:R3=>‖H s x‖^(6/5:RR)) vl) (xk:∀ k s,MemLp (q5 H k s) 2 vl) (s:RR),Tendsto (λ c:ℕ=>q6 (λ x=>∑ k∈a8 (-(c:ℤ)) c,q5 H k s x)) atTop (𝓝 (q6 (H s))):=by
  intro H xh A xk s;let HK:ℕ->R3->ℂ:=λ c x=>∑ k∈a8 (-(c:ℤ)) c,q5 H k s x;set e:ℝ:=(∫ x,‖H s x‖^(6/5:ℝ))^(5/6:ℝ);rw[tNS]
  by_cases hcs:0<e
  ·have y4:∀ c:ℕ,‖q6 (HK c)-q6 (H s)‖^2=∫ x,‖HK c x-H s x‖^2:=λ c=>by
    have p2:MemLp (HK c) 2 vl:=memLp_finset_sum _ λ k _=>xk k s;have p1:MemLp (λ x=>HK c x-H s x) 2 vl:=p2.sub (xh s);have g:q6 (HK c)-q6 (H s)=q6 (λ x=>HK c x-H s x):=by apply Lp.ext;filter_upwards [lCS (q6 (HK c)) (q6 (H s)),qm p2,qm (xh s),qm p1] with x K h2 h3 h4;rw[K,pSA,h2,h3,h4]
    rw[g,w6 p1]
   have u6:Tendsto (λ c:ℕ=>∫ x,‖HK c x-H s x‖^2) atTop (𝓝 0):=by
    have h0:(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
    rw[h0];refine bM (λ x=>4*‖H s x‖^2) (λ c=>((memLp_finset_sum _ λ k _=>xk k s).sub (xh s)).norm.integrable_sq.aM) ((xh s).norm.integrable_sq.const_mul 4) (λ c=>oF λ x=>by
      rw[rN (sN _)];have R:‖HK c x-H s x‖<=2*‖H s x‖:=(nS _ _).trans (by linarith [pv H c s x]);nlinarith [aS (nN _) R 2])
     (oF λ x=>?_)
    by_cases hfx:H s x=0
    ·refine c7.congr λ c=>?_
     have h0':HK c x=0:=bj λ k _=>by dsimp only [q5];split_ifs <;> [exact hfx;rfl]
     simp[h0',hfx]
    ·have hy:0<‖H s x‖:=norm_pos_iff.mpr hfx
     set k0:ℤ:=Int.floor (Real.logb 2 (‖H s x‖/e));refine c7.congr' (eventually_atTop.mpr ⟨k0.natAbs,λ c hK₀=>?_⟩);have u9:k0∈a8 (-(c:ℤ)) c:=by rw[bN];omega
     have uk:(2:RR)^k0*e<=‖H s x‖:=by
      have:=rpow_le_rpow_of_exponent_le (by norm_num:(1:RR)<=2) (Int.floor_le (Real.logb 2 (‖H s x‖/e)));rw[rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) (dPs hy hcs)] at this;exact (cq hcs).mp this
     have uj:‖H s x‖<(2:RR)^(k0+1)*e:=by
      have:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:RR)<2) (Int.lt_floor_add_one (Real.logb 2 (‖H s x‖/e)));rw[Real.rpow_logb (by norm_num) (by norm_num) (dPs hy hcs),<- show ((k0+1:ℤ):ℝ)=(k0:ℝ)+1 by push_cast;ring,rpow_intCast] at this
      exact (dLt hcs).mp this
     have v7:HK c x=H s x:=by
      dsimp only [HK];rw[Finset.sum_eq_single k0]
      ·dsimp only [q5];rw[if_pos ⟨hcs,uk,uj⟩]
      ·intro k _ X
       dsimp only [q5];rw[if_neg];rintro ⟨_,K,h2⟩;rcases lt_or_gt_of_ne X with xm | xn
       ·have R:=mR (zpow_le_zpow_right₀ (by norm_num:(1:RR)<=2) (bC xm)) hcs.le
        linarith
       ·have R:=mR (zpow_le_zpow_right₀ (by norm_num:(1:RR)<=2) (bC xn)) hcs.le
        linarith
      ·intro h;exact absurd u9 h
     simp[v7]
   have ui:=(rCS.tendsto 0).comp u6;rw[bX] at ui;exact ui.congr λ c=>by dsimp only [Function.comp_apply];rw[<- y4 c,b7 (nN _)]
  ·have yh:∫ x,‖H s x‖^(6/5:RR)=0:=by
    have yd:0<=∫ x,‖H s x‖^(6/5:RR):=iN λ _=>aw (nN _) _
    by_contra X
    exact hcs (rpow_pos_of_pos (cf yd (Ne.symm X)) _)
   have x7:H s =ᵐ[vl] 0:=by
    have h:=(integral_eq_zero_iff_of_nonneg (λ _=>aw (nN _) _) (A s)).mp yh;filter_upwards [h] with x J;simp only[pZA] at J ⊢
    by_contra X
    exact (rpow_pos_of_pos (norm_pos_iff.mpr X) (6/5:RR)).ne' J
   have yl:q6 (H s)=0:=by apply Lp.ext;filter_upwards [qm (xh s),x7,Lp.coeFn_zero ℂ 2 (vl:Measure R3)] with x K h2 h3;rw[K,h2,h3]
   have x8:∀ c,q6 (HK c)=0:=λ c=>by
    have h0:HK c=0:=by ext x;exact bj λ k _=>by dsimp only [q5];rw[if_neg (λ h=>hcs h.1)]
    rw[h0,wt]
   have vy:(λ c:ℕ=>‖q6 (λ x=>∑ k∈a8 (-(c:ℤ)) c,q5 H k s x)-q6 (H s)‖)=λ _=>0:=funext λ c=>by change ‖q6 (HK c)-q6 (H s)‖=0;rw[x8 c,yl,cx,nZ]
   rw[vy];exact c7
 have pa:∀ c s,‖q6 (W c s)‖<=‖q6 (F s)‖:=hh F hF2 (λ k s=>(Y k).2.1 s);have p7:∀ c t,‖q6 (V c t)‖<=‖q6 (G t)‖:=hh G hG2 (λ m t=>(xj m).2.1 t);have p9:∀ s:RR,Tendsto (λ c=>q6 (W c s)) atTop (𝓝 (q6 (F s))):=hg F hF2 hF65 (λ k s=>(Y k).2.1 s);have p6:∀ t:RR,Tendsto (λ c=>q6 (V c t)) atTop (𝓝 (q6 (G t))):=hg G hG2 hG65 (λ m t=>(xj m).2.1 t);let hq:Set (RR × RR):={z | z.1∈Icc a b/\z.2∈Ioo a z.1};have pj:a6 hq:=(az.preimage aI).inter ((aF mC aJ).inter (aF aJ aI));have ut:Tendsto (λ c:ℕ=>∫ z:RR × RR,hq.indicator (xx c) z ∂(vl.prod vl)) atTop (𝓝 (∫ z:RR × RR,hq.indicator xo z ∂(vl.prod vl))):=by
  refine bM (λ z=>‖q6 (G z.1)‖*‖q6 (F z.2)‖) (λ c=>?_) (hGL1.mul_prod hFL1) (λ c=>oF λ z=>?_) (oF λ z=>?_)
  ·have v9:a4 (λ s=>q6 (W c s)) vl:=by
    have g:(λ s=>q6 (W c s))=λ s=>∑ k∈a8 (-(c:ℤ)) c,q6 (q5 F k s):=funext (hc c);rw[g];exact (bk _ λ k _=>(Y k).2.2.1).aestronglyMeasurable
   have v8:a4 (λ t=>q6 (V c t)) vl:=by
    have g:(λ t=>q6 (V c t))=λ t=>∑ m∈a8 (-(c:ℤ)) c,q6 (q5 G m t):=funext (h9 c);rw[g];exact (bk _ λ m _=>(xj m).2.2.1).aestronglyMeasurable
   exact (AEStronglyMeasurable.inner (q1 v9).comp_snd (q1 v8).comp_fst).indicator pj
  ·by_cases hz:z∈hq
   ·rw[iM hz]
    calc
     ‖xx c z‖
      <= ‖q0 (-z.2) (q6 (W c z.2))‖*‖q0 (-z.1) (q6 (V c z.1))‖:=bo _ _
     _=‖q6 (V c z.1)‖*‖q6 (W c z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,ce]
     _<=‖q6 (G z.1)‖*‖q6 (F z.2)‖:=
       cl (p7 c z.1) (pa c z.2) (nN _) (nN _)
   ·rw[aR hz,nZ];exact mN (nN _) (nN _)
  ·by_cases hz:z∈hq
   ·simp only[iM hz,xx,xo]
    have K:Tendsto (λ c=>q0 (-z.2) (q6 (W c z.2))) atTop (𝓝 (q0 (-z.2) (q6 (F z.2)))):=((q0 (-z.2)).cn.tendsto _).comp (p9 z.2);have h2:Tendsto (λ c=>q0 (-z.1) (q6 (V c z.1))) atTop (𝓝 (q0 (-z.1) (q6 (G z.1)))):=((q0 (-z.1)).cn.tendsto _).comp (p6 z.1);exact K.inner h2
   ·simp[aR hz]
 have hr:∀ (P Q:RR -> L2R3),Integrable P vl->Integrable Q vl->∫ z:RR × RR,hq.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_CC) z ∂(vl.prod vl) = ∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_CC:=by
  intro P Q hP hQ;have pl:Integrable (λ z:RR × RR=>hq.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_CC) z) (vl.prod vl):=by
   have N:=(AEStronglyMeasurable.inner (𝕜:=CC) (q1 hP.aM).comp_snd (q1 hQ.aM).comp_fst).indicator pj;refine (hQ.norm.mul_prod hP.norm).mono' N (oF λ z=>?_)
   by_cases hz:z∈hq
   ·rw[iM hz]
    calc
     _<=‖q0 (-z.2) (P z.2)‖*‖q0 (-z.1) (Q z.1)‖:=bo _ _
     _=‖Q z.1‖*‖P z.2‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,ce]
   ·rw[aR hz,nZ];exact mN (nN _) (nN _)
  rw[integral_prod _ pl,<- aV az];congr 1;ext t
  by_cases ht:t∈Icc a b
  ·rw[iM ht,<- aV mIoo]
   congr 1;ext s;simp only[indicator,hq,cb,ht,true_and]
  ·rw[aR ht]
   have h0:∀ s,hq.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_CC) (t,s)=0:=λ s=>by rw[aR];intro h;exact ht h.1
   simp[h0]
 rw[<- hr (λ s=>q6 (F s)) (λ t=>q6 (G t)) p8 p5];refine le_of_tendsto ut.norm (oF λ c=>?_);have hn:Integrable (λ s=>q6 (W c s)) vl:=by
  have g:(λ s=>q6 (W c s))=λ s=>∑ k∈a8 (-(c:ℤ)) c,q6 (q5 F k s):=funext (hc c);rw[g];exact bk _ λ k _=>(Y k).2.2.1
 have hl:Integrable (λ t=>q6 (V c t)) vl:=by
  have g:(λ t=>q6 (V c t))=λ t=>∑ m∈a8 (-(c:ℤ)) c,q6 (q5 G m t):=funext (h9 c);rw[g];exact bk _ λ m _=>(xj m).2.2.1
 rw[hr _ _ hn hl];exact uq c
lemma zx:∃ C_D > (0:RR),∀ (a b:RR),a<=b->∀ (F:RR->R3->CC),a5 (uncurry F)->(∀ s∉Icc a b,F s=0)->(∀ s,MemLp (F s) 2 vl)->Integrable (λ s=>‖q6 (F s)‖) vl->(∀ s,Integrable (λ x:R3=>‖F s x‖^(6/5:RR)) vl)->Integrable (λ s=>(∫ x,‖F s x‖^(6/5:RR))^(5/3:RR)) vl->‖∫ s in Icc a b,q0 (-s) (q6 (F s))‖^2 <= C_D*∫ s in Icc a b,(∫ x,‖F s x‖^(6/5:RR))^(5/3:RR):=by
 obtain ⟨j,p,u⟩:=wz;refine ⟨2*j,P0,λ a b hab F hFm hFsupp hF2 hFL1 hF65 hF65_L2=>?_⟩;have J:Integrable (λ s=>q6 (F s)) vl:=hFL1.mono' (q7 hFm hF2).aM (oF λ _=>le_rfl);have S:a3 (λ s=>q0 (-s) (q6 (F s))) (Icc a b) vl:=qh J.iO;set V:L2R3:=∫ s in Icc a b,q0 (-s) (q6 (F s));have U:(‖V‖^2:RR)=(∫ t in Icc a b,∫ s in Icc a b,⟪q0 (-s) (q6 (F s)),q0 (-t) (q6 (F t))⟫_CC).re:=by
  have Q:(‖V‖^2:ℝ)=(⟪V,V⟫_ℂ).re:=by rw[inner_self_eq_norm_sq_to_K];norm_cast
  rw[Q];congr 1;have N:⟪V,V⟫_CC=∫ t in Icc a b,⟪V,q0 (-t) (q6 (F t))⟫_CC:=((innerSL CC V).integral_comp_comm S).symm;rw[N];refine bm az λ t _=>?_;let L:L2R3 →L[RR] CC:=
   {toLinearMap:=
     {toFun:=λ v=>⟪v,q0 (-t) (q6 (F t))⟫_CC
      map_add':=λ v w=>inner_add_left v w _
      map_smul':=λ r v=>by simp only[RingHom.id_apply];change ⟪(r:ℂ) • v,q0 (-t) (q6 (F t))⟫_ℂ=(r:ℂ)*⟪v,q0 (-t) (q6 (F t))⟫_ℂ;rw[inner_smul_left,bp] }
    cont:=aQ.inner cC }
  exact (L.integral_comp_comm S).symm
 let d:RR × RR->CC:=λ z=>⟪q0 (-z.2) (q6 (F z.2)),q0 (-z.1) (q6 (F z.1))⟫_CC;have c:a3 d (Icc a b ×ˢ Icc a b) (vl.prod vl):=by
  have B:a4 d ((vl.prod vl).restrict (Icc a b ×ˢ Icc a b)):=(AEStronglyMeasurable.inner (q1 J.aM).comp_snd (q1 J.aM).comp_fst).restrict;refine (hFL1.mul_prod hFL1).iO.mono' B (oF λ z=>?_)
  calc
   ‖d z‖<=‖q0 (-z.2) (q6 (F z.2))‖*‖q0 (-z.1) (q6 (F z.1))‖:=bo _ _
   _=‖q6 (F z.1)‖*‖q6 (F z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,ce]
 have hd:(∫ t in Icc a b,∫ s in Icc a b,d (t,s))=(∫ t in Icc a b,∫ s in Ioo a t,d (t,s)) +sR (∫ t in Icc a b,∫ s in Ioo a t,d (t,s)):=by
  have h9:(∫ t in Icc a b,∫ s in Icc a b,d (t,s)) = ∫ z in Icc a b ×ˢ Icc a b,d z ∂(vl.prod vl):=(setIntegral_prod d c).symm;let g:Set (RR × RR):={z | z.1∈Icc a b/\z.2∈Ioo a z.1};let m:Set (RR × RR):={z | z.2∈Icc a b/\z.1∈Ioo a z.2};have A:a6 g:=(az.preimage aI).inter ((aF mC aJ).inter (aF aJ aI));have I:a6 m:=(az.preimage aJ).inter ((aF mC aI).inter (aF aI aJ));have Y:Disjoint g m:=disjoint_left.mpr λ z Q N=>by linarith [Q.2.2,N.2.2]
  have y:g ⊆ Icc a b ×ˢ Icc a b:=λ z e=>⟨e.1,e.2.1.le,e.2.2.le.trans e.1.2⟩;have K:m ⊆ Icc a b ×ˢ Icc a b:=λ z e=>⟨⟨e.2.1.le,e.2.2.le.trans e.1.2⟩,e.1⟩;have h8:(vl.prod vl) ((Icc a b ×ˢ Icc a b) \ (g ∪ m))=0:=by
   have T:(Icc a b ×ˢ Icc a b) \ (g ∪ m) ⊆ ({z:RR × RR | z.1=z.2} ∪ {z:RR × RR | z.1=a} ∪ {z:RR × RR | z.2=a}):=by
    intro z ⟨e,n⟩;simp only[mem_union,cb]
    by_contra hall;push_neg at hall
    rcases hall with ⟨⟨E,P⟩,M⟩;rcases lt_or_gt_of_ne E with G | H
    ·exact n (Or.inr ⟨e.2,cf e.1.1 (Ne.symm P),G⟩)
    ·exact n (Or.inl ⟨e.1,cf e.2.1 (Ne.symm M),H⟩)
   refine measure_mono_null T (measure_union_null (measure_union_null ?_ ?_) ?_)
   ·have q:a6 {z:RR × RR | z.1=z.2}:=isClosed_eq aL aP |>.measurableSet
    rw[Measure.prod_apply q];have k:∀ t:RR,vl (Prod.mk t ⁻¹' {z:RR × RR | z.1=z.2})=0:=λ t=>by
     have:Prod.mk t ⁻¹' {z:ℝ × ℝ | z.1=z.2}={t}:=by ext s;simp[eq_comm]
     rw[this];simp
    simp[k]
   ·have q:a6 {z:RR × RR | z.1=a}:=isClosed_eq aL cC |>.measurableSet
    rw[Measure.prod_apply_symm q];have k:∀ s:RR,vl ((λ t=>(t,s)) ⁻¹' {z:RR × RR | z.1=a})=0:=λ s=>by
     have:(λ t=>(t,s)) ⁻¹' {z:ℝ × ℝ | z.1=a}={a}:=by ext t;simp
     rw[this];simp
    simp[k]
   ·have q:a6 {z:RR × RR | z.2=a}:=isClosed_eq aP cC |>.measurableSet
    rw[Measure.prod_apply q];have k:∀ t:RR,vl (Prod.mk t ⁻¹' {z:RR × RR | z.2=a})=0:=λ t=>by
     have:Prod.mk t ⁻¹' {z:ℝ × ℝ | z.2=a}={a}:=by ext s;simp
     rw[this];simp
    simp[k]
  have hc:(Icc a b ×ˢ Icc a b:Set (RR × RR)) =ᵐ[vl.prod vl] ((g ∪ m:Set (RR × RR))):=by refine Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨?_,h8⟩);have k:(g ∪ m) \ (Icc a b ×ˢ Icc a b)=∅:=Set.diff_eq_empty.mpr (Set.union_subset y K);rw[k,measure_empty]
  have R:∫ z in g,d z ∂(vl.prod vl)=∫ t in Icc a b,∫ s in Ioo a t,d (t,s):=by
   rw[<- aV A,integral_prod _ (c.mono_set y |> λ h=>(aW A).mpr h),<- aV az];congr 1;ext t
   by_cases ht:t∈Icc a b
   ·rw[iM ht,<- aV mIoo]
    congr 1;ext s;simp only[indicator,g,cb,ht,true_and]
   ·rw[aR ht]
    have k:∀ s,g.indicator d (t,s)=0:=λ s=>by rw[aR];intro h;exact ht h.1
    simp[k]
  have he:∫ z in m,d z ∂(vl.prod vl)=sR (∫ t in Icc a b,∫ s in Ioo a t,d (t,s)):=by
   have X:sR (∫ z in g,d z ∂(vl.prod vl)) = ∫ z in g,sR (d z) ∂(vl.prod vl):=(Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (c.mono_set y)).symm;rw[<- R,X,<- aV I,<- aV A];rw[integral_prod_symm _ ((aW I).mpr (c.mono_set K)),integral_prod _ ((aW A).mpr (show a3 (λ z=>sR (d z)) g (vl.prod vl) from Complex.conjCLE.toContinuousLinearMap.integrable_comp (c.mono_set y)))];congr 1;ext s;congr 1;ext t;simp only[indicator,g,m,cb]
   by_cases h:s∈Icc a b/\t∈Ioo a s
   ·rw[if_pos h,if_pos h];dsimp only [d];rw[inner_conj_symm]
   ·rw[if_neg h,if_neg h]
  rw[h9,setIntegral_congr_set hc,setIntegral_union Y I (c.mono_set y) (c.mono_set K),R,he]
 rw[U,hd];set Z:ℂ:=∫ t in Icc a b,∫ s in Ioo a t,d (t,s);have C:(Z+sR Z).re=2*Z.re:=by simp;ring
 rw[C];have W:=u a b hab F F hFm hFm hFsupp hFsupp hF2 hF2 hFL1 hFL1 hF65 hF65 hF65_L2 hF65_L2;have D:0<=∫ s in Icc a b,(∫ x,‖F s x‖^(6/5:RR))^(5/3:RR):=sIN az λ _ _=>aw (iN λ _=>aw (nN _) _) _
 calc
  2*Z.re<=2*‖Z‖:=mL (Complex.re_le_norm Z) n0
  _<=2*(j*√(∫ s in Icc a b,(∫ x,‖F s x‖^(6/5:RR))^(5/3:RR)) *
      √(∫ s in Icc a b,(∫ x,‖F s x‖^(6/5:RR))^(5/3:RR))):=
    mL W n0
  _=(2*j)*∫ s in Icc a b,(∫ x,‖F s x‖^(6/5:ℝ))^(5/3:ℝ):=by rw[ca j,rMS D];ring

end EndpointStrichartz
end
end OMA.EndpointStrichartz

namespace OMA.EndpointStrichartz
noncomputable section
open Metric OMA.CA
section WeakDuhamel
open MeasureTheory Filter Set Real Complex EuclideanGeometry FourierTransform Laplacian
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
open Filter.Eventually (of_forall)
open EuclideanSpace (single)
open Function (uncurry)
open ENNReal (ofReal_rpow_of_nonneg ofReal_ne_top ofReal_le_ofReal ofReal_toReal ofReal_pos ofReal_le_ofReal_iff ofReal_lt_ofReal_iff ofReal_lt_top toReal_ofReal toReal_nonneg toReal_pos toReal_mul toReal_pow toReal_rpow lintegral_mul_le_Lp_mul_Lq mul_rpow_of_nonneg zero_rpow_of_pos top_rpow_of_pos)
open scoped RealInnerProductSpace InnerProductSpace
def q3 (b:SW R3 CC) (c:RR) (x:R3):CC:=
 ∫ a,fC ⟪a,x⟫_RR • (q2 c a*((𝓕 b:SW R3 CC):R3->CC) a)
def q4 (b:SW R3 CC) (j:F3) (c:RR) (x:R3):CC:=
 ∫ a,fC ⟪a,x⟫_RR • (((2*π*a j:RR):CC)*cI*q2 c a*((𝓕 b:SW R3 CC):R3->CC) a)
def qv (b:SW R3 CC) (j:F3) (c:RR) (x:R3):CC:=
 ∫ a,fC ⟪a,x⟫_RR • (((-(4*π^2*(a j)^2):RR):CC)*q2 c a*((𝓕 b:SW R3 CC):R3->CC) a)
def ql (b:SW R3 CC) (c:RR) (x:R3):CC:=
 ∫ a,fC ⟪a,x⟫_RR • (((-(4*π^2*‖a‖^2):RR):CC)*cI*q2 c a*((𝓕 b:SW R3 CC):R3->CC) a)
lemma zB (h:SW R3 CC) (g:RR):ContDiff RR 2 (q3 h g):=by
 let a:SW R3 CC:=𝓕 h;have d:=VectorFourier.contDiff_fourierIntegral (V:=R3) (W:=R3) (E:=CC) (N:=2) (μ:=vl) (-innerSL RR) (f:=λ b=>q2 g b*(a:R3->CC) b) (λ n _=>by
   have e:Integrable (λ b:R3=>‖b‖^n*‖(a:R3->CC) b‖) vl:=a.integrable_pow_mul vl n;refine e.congr (oF λ b=>?_);dsimp only;rw[nM,qe,cw])
 have c:VectorFourier.fourierIntegral fC vl (-innerSL RR).toLinearMap₁₂ (λ b=>q2 g b*(a:R3->CC) b)=q3 h g:=by ext x;unfold VectorFourier.fourierIntegral q3;refine aU (oF λ b=>?_);simp[a]
 rwa [c] at d
lemma qO (n:SW R3 CC) (m:RR):(q0 m (n.toLp 2 vl):R3->CC) =ᵐ[vl] q3 n m:=by
 let a:SW R3 CC:=𝓕 n;have j:q0 m (n.toLp 2 vl)=(FT).symm (qa m (a.toLp 2 vl)):=by show (FT).symm (qa m (FT (n.toLp 2 vl)))=_;congr 2;exact SchwartzMap.toLp_fourier_eq n
 have d:Integrable (λ b=>q2 m b*(a:R3->CC) b) vl:=by refine a.integrable.norm.mono' ((qx m).aestronglyMeasurable.mul a.continuous.aestronglyMeasurable) (oF λ b=>by rw[nM,qe,cw])
 have c:MemLp (λ b=>q2 m b*(a:R3->CC) b) 2 vl:=by refine (a.memLp 2 vl).mono ((qx m).aestronglyMeasurable.mul a.continuous.aestronglyMeasurable) (oF λ b=>by rw[nM,qe,cw])
 have k:qa m (a.toLp 2 vl) = c.toLp (λ b=>q2 m b*(a:R3->CC) b):=by apply Lp.ext;filter_upwards [qn m (a.toLp 2 vl),sCL a 2 vl,c.coeFn_toLp] with b h g e;rw[h,g,e]
 rw[j,k];refine (qt d c).trans (oF λ x=>?_);exact fIv _ _
lemma qK (e:SW R3 CC):Continuous (uncurry (q3 e)):=by
 let a:SW R3 CC:=𝓕 e;refine continuous_of_dominated (bound:=λ c=>‖(a:R3->CC) c‖) ?_ ?_ a.integrable.norm ?_
 ·intro ⟨b,x⟩
  exact ((ag.comp (aQ.inner cC)).smul ((qd b).mul a.cn)).aM
 ·intro ⟨b,x⟩
  exact oF λ c=>by simp[a,cc,qb,qe]
 ·refine oF λ c=>?_
  have d:Continuous (λ b:RR=>q2 b c):=by unfold q2;exact ad.comp ((aa.comp (((cC.mul aQ).mul cC).neg)).mul cC)
  exact (ag.comp (cC.inner aP)).smul ((d.comp aL).mul cC)
lemma wy (k:SW R3 CC) (j:F3):Continuous (uncurry (q4 k j)):=by
 let b:SW R3 CC:=𝓕 k;have g:Integrable (λ a:R3=>(2*π)*(‖a‖^1*‖(b:R3->CC) a‖)) vl:=(b.integrable_pow_mul vl 1).const_mul (2*π);refine continuous_of_dominated (bound:=λ a=>(2*π)*(‖a‖^1*‖(b:R3->CC) a‖)) ?_ ?_ g ?_
 ·intro ⟨d,x⟩
  have c:Continuous (λ a:R3=>(((2*π*a j:RR):CC)*cI)):=(aa.comp (cC.mul (bH 2 _ j))).mul cC;exact ((ag.comp (aQ.inner cC)).smul ((c.mul (qd d)).mul b.cn)).aM
 ·intro ⟨d,x⟩
  exact oF λ a=>by
   simp only[aH,nM,qb,c0,qe,cw,cv,norm_real,norm_eq_abs,pow_one];rw[bF two_pos,bF pi_pos];have e:|a j|<=‖a‖:=by simpa [norm_eq_abs] using bI (p:=2) a j
   calc 2*π*|a j| * ‖((𝓕 k:SW R3 CC):R3->CC) a‖
     = (2*π)*(|a j| * ‖(b:R3->ℂ) a‖):=by dsimp only [b];ring
    _<=(2*π)*(‖a‖*‖(b:R3->CC) a‖):=
      mL (mR e (nN _)) P0
 ·refine oF λ a=>?_
  have h:Continuous (λ d:RR=>q2 d a):=by unfold q2;exact ad.comp ((aa.comp (((cC.mul aQ).mul cC).neg)).mul cC)
  exact (ag.comp (cC.inner aP)).smul (((cC.mul (h.comp aL))).mul cC)
lemma wx (h:SW R3 CC):Continuous (uncurry (ql h)):=by
 let b:SW R3 CC:=𝓕 h;have e:Integrable (λ a:R3=>(4*π^2)*(‖a‖^2*‖(b:R3->CC) a‖)) vl:=(b.integrable_pow_mul vl 2).const_mul (4*π^2);refine continuous_of_dominated (bound:=λ a=>(4*π^2)*(‖a‖^2*‖(b:R3->CC) a‖)) ?_ ?_ e ?_
 ·intro ⟨d,x⟩
  have c:Continuous (λ a:R3=>(((-(4*π^2*‖a‖^2):RR):CC)*cI)):=(aa.comp ((cC.mul (cN.pow 2)).neg)).mul cC;exact ((ag.comp (aQ.inner cC)).smul ((c.mul (qd d)).mul b.cn)).aM
 ·intro ⟨d,x⟩
  exact oF λ a=>by simp only[aH,nM,qb,c0,qe,cw,cv,norm_real,norm_eq_abs,abs_neg];rw[aO (by positivity),ca]
 ·refine oF λ a=>?_
  have g:Continuous (λ d:RR=>q2 d a):=by unfold q2;exact ad.comp ((aa.comp (((cC.mul aQ).mul cC).neg)).mul cC)
  exact (ag.comp (cC.inner aP)).smul (((cC.mul (g.comp aL))).mul cC)
lemma zd (t:SW R3 CC) (q:RR) (x:R3):HasDerivAt (λ s=>q3 t s x) (ql t q x) q:=by
 let b:SW R3 CC:=𝓕 t;have h:Integrable (λ a:R3=>(4*π^2)*(‖a‖^2*‖(b:R3->CC) a‖)) vl:=(b.integrable_pow_mul vl 2).const_mul (4*π^2);have k:=hDI' (s:=Set.univ) Filter.univ_mem (F:=λ s a=>fC ⟪a,x⟫_RR • (q2 s a*(b:R3->CC) a)) (F':=λ s a=>fC ⟪a,x⟫_RR • (((-(4*π^2*‖a‖^2):RR):CC)*cI*q2 s a*(b:R3->CC) a)) (bound:=λ a=>(4*π^2)*(‖a‖^2*‖(b:R3->CC) a‖)) (oF λ s=>((ag.comp (aQ.inner cC)).smul ((qd s).mul b.cn)).aM) (b.integrable.norm.mono' ((ag.comp (aQ.inner cC)).smul ((qd q).mul b.cn)).aM (oF λ a=>by simp[cc,qb,qe])) (by
   have c:Continuous (λ a:R3=>(((-(4*π^2*‖a‖^2):RR):CC)*cI)):=(aa.comp ((cC.mul (cN.pow 2)).neg)).mul cC;exact ((ag.comp (aQ.inner cC)).smul ((c.mul (qd q)).mul b.cn)).aM)
  (oF λ a s _=>by simp only[aH,nM,qb,c0,qe,cw,cv,norm_real,norm_eq_abs,abs_neg];rw[aO (by positivity),ca])
  h
  (oF λ a s _=>by
   have g:HasDerivAt (λ r:RR=>((-(4*π^2*r*‖a‖^2):RR):CC)*cI) (((-(4*π^2*‖a‖^2):RR):CC)*cI) s:=by
    have p:HasDerivAt (λ r:RR=>-(4*π^2*r*‖a‖^2)) (-(4*π^2*‖a‖^2)) s:=by
     have h0:HasDerivAt (λ r:ℝ=>-(4*π^2*‖a‖^2)*r) (-(4*π^2*‖a‖^2)) s:=by simpa using (cz s).const_mul (-(4*π^2*‖a‖^2))
     have d:(λ r:RR=>-(4*π^2*r*‖a‖^2))=λ r=>-(4*π^2*‖a‖^2)*r:=by ext r;ring
     rwa [d]
    have e:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s p).mul_const cI;exact e
   have j:HasDerivAt (λ r:RR=>q2 r a) (q2 s a*(((-(4*π^2*‖a‖^2):RR):CC)*cI)) s:=g.cexp;have e:=(j.mul_const ((b:R3->CC) a)).const_mul (fC ⟪a,x⟫_RR:CC);have m:(λ r:RR=>(fC ⟪a,x⟫_RR:CC)*(q2 r a*(b:R3->CC) a))=(λ r:RR=>fC ⟪a,x⟫_RR • (q2 r a*(b:R3->CC) a)):=by ext r;simp[cc]
   have n:(fC ⟪a,x⟫_RR:CC) *(q2 s a*(((-(4*π^2*‖a‖^2):RR):CC)*cI)*(b:R3->CC) a) = fC ⟪a,x⟫_RR • (((-(4*π^2*‖a‖^2):RR):CC)*cI*q2 s a*(b:R3->CC) a):=by simp only[aH];ring
   rw[<- m,<- n];exact e)
 exact k.2
set_option maxHeartbeats 600000 in
lemma wk (z:SW R3 CC) (j:F3) (y:RR) (x:R3):HasDerivAt (λ s:RR=>q3 z y (x+s • single j (1:RR))) (q4 z j y x) 0:=by
 let b:SW R3 CC:=𝓕 z;have m:Integrable (λ a:R3=>(2*π)*(‖a‖^1*‖(b:R3->CC) a‖)) vl:=(b.integrable_pow_mul vl 1).const_mul (2*π);have q:=hDI' (x₀:=(0:RR)) (s:=Set.univ) Filter.univ_mem (F:=λ s a=>fC ⟪a,x+s • single j (1:RR)⟫_RR • (q2 y a*(b:R3->CC) a)) (F':=λ s a=>fC ⟪a,x+s • single j (1:RR)⟫_RR • (((2*π*a j:RR):CC)*cI*q2 y a*(b:R3->CC) a)) (bound:=λ a=>(2*π)*(‖a‖^1*‖(b:R3->CC) a‖)) (oF λ s=>((ag.comp (aQ.inner cC)).smul ((qd y).mul b.cn)).aM) (b.integrable.norm.mono' ((ag.comp (aQ.inner cC)).smul ((qd y).mul b.cn)).aM (oF λ a=>by simp[cc,qb,qe])) (by
   have c:Continuous (λ a:R3=>(((2*π*a j:RR):CC)*cI)):=(aa.comp (cC.mul (bH 2 _ j))).mul cC;exact ((ag.comp (aQ.inner cC)).smul ((c.mul (qd y)).mul b.cn)).aM)
  (oF λ a s _=>by
   simp only[aH,nM,qb,c0,qe,cw,cv,norm_real,norm_eq_abs,pow_one];rw[bF two_pos,bF pi_pos];have g:|a j|<=‖a‖:=by simpa [norm_eq_abs] using bI (p:=2) a j
   calc 2*π*|a j| * ‖(b:R3->CC) a‖
     = (2*π)*(|a j| * ‖(b:R3->CC) a‖):=r0
    _<=(2*π)*(‖a‖*‖(b:R3->CC) a‖):=
      mL (mR g (nN _)) P0)
  m
  (oF λ a s _=>by
   have t:∀ r:RR,⟪a,x+r • single j (1:RR)⟫_RR=⟪a,x⟫_RR+r*a j:=λ r=>by rw[inner_add_right,inner_smul_right,EuclideanSpace.inner_single_right];simp
   have h:∀ r:RR,(fC ⟪a,x+r • single j (1:RR)⟫_RR:CC) = Complex.exp (2*π*cI*((⟪a,x⟫_RR+r*a j:RR):CC)):=λ r=>by rw[ai,t r];congr 1;push_cast;ring
   have k:HasDerivAt (λ r:RR=>2*π*cI*((⟪a,x⟫_RR+r*a j:RR):CC)) (((2*π*a j:RR):CC)*cI) s:=by
    have w:HasDerivAt (λ r:ℝ=>⟪a,x⟫_ℝ+r*a j) (a j) s:=by simpa using ((cz s).mul_const (a j)).const_add ⟪a,x⟫_ℝ
    have d:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s w).const_mul (2*π*cI);have e:(2*↑π*cI)*(Complex.ofRealCLM (a j))=(((2*π*a j:RR):CC)*cI):=by rw[Complex.ofRealCLM_apply];push_cast;ring
    rwa [e] at d
   have n:=k.cexp.mul_const (q2 y a*(b:R3->CC) a);have u:(λ r:RR=>Complex.exp (2*π*cI*((⟪a,x⟫_RR+r*a j:RR):CC)) *(q2 y a*(b:R3->CC) a))=(λ r:RR=>fC ⟪a,x+r • single j 1⟫_RR • (q2 y a*(b:R3->CC) a)):=by ext r;simp only[aH,h r]
   have v:Complex.exp (2*π*cI*((⟪a,x⟫_RR+s*a j:RR):CC)) *(((2*π*a j:RR):CC)*cI)*(q2 y a*(b:R3->CC) a) = fC ⟪a,x+s • single j 1⟫_RR • (((2*π*a j:RR):CC)*cI*q2 y a*(b:R3->CC) a):=by simp only[aH,h s];ring
   rw[<- u,<- v];exact n)
 have d:=q.2;simp only[zero_smul,cu] at d;exact d
lemma wO (B:SW R3 CC) (j:F3) (A:RR) (x:R3):HasDerivAt (λ s:RR=>q4 B j A (x+s • single j (1:RR))) (qv B j A x) 0:=by
 let b:SW R3 CC:=𝓕 B;have q:Integrable (λ a:R3=>(4*π^2)*(‖a‖^2*‖(b:R3->CC) a‖)) vl:=(b.integrable_pow_mul vl 2).const_mul (4*π^2);have u:=hDI' (x₀:=(0:RR)) (s:=Set.univ) Filter.univ_mem (F:=λ s a=>fC ⟪a,x+s • single j (1:RR)⟫_RR • (((2*π*a j:RR):CC)*cI*q2 A a*(b:R3->CC) a)) (F':=λ s a=>fC ⟪a,x+s • single j (1:RR)⟫_RR • (((-(4*π^2*(a j)^2):RR):CC)*q2 A a*(b:R3->CC) a)) (bound:=λ a=>(4*π^2)*(‖a‖^2*‖(b:R3->CC) a‖)) (oF λ s=>by
   have c:Continuous (λ a:R3=>(((2*π*a j:RR):CC)*cI)):=(aa.comp (cC.mul (bH 2 _ j))).mul cC;exact ((ag.comp (aQ.inner cC)).smul ((c.mul (qd A)).mul b.cn)).aM)
  (by
   have v:Integrable (λ a:R3=>(2*π)*(‖a‖^1*‖(b:R3->CC) a‖)) vl:=(b.integrable_pow_mul vl 1).const_mul (2*π);have c:Continuous (λ a:R3=>(((2*π*a j:RR):CC)*cI)):=(aa.comp (cC.mul (bH 2 _ j))).mul cC;refine v.mono' ((ag.comp (aQ.inner cC)).smul ((c.mul (qd A)).mul b.cn)).aM (oF λ a=>by
     simp only[aH,nM,qb,c0,qe,cw,cv,norm_real,norm_eq_abs,pow_one];rw[bF two_pos,bF pi_pos];have d:|a j|<=‖a‖:=by simpa [norm_eq_abs] using bI (p:=2) a j
     calc 2*π*|a j| * ‖(b:R3->CC) a‖
       = (2*π)*(|a j| * ‖(b:R3->CC) a‖):=r0
      _<=(2*π)*(‖a‖*‖(b:R3->CC) a‖):=
        mL (mR d (nN _)) P0))
  (by
   have c:Continuous (λ a:R3=>(((-(4*π^2*(a j)^2):RR):CC))):=aa.comp ((cC.mul ((bH 2 _ j).pow 2)).neg);exact ((ag.comp (aQ.inner cC)).smul ((c.mul (qd A)).mul b.cn)).aM)
  (oF λ a s _=>by
   simp only[aH,nM,qb,qe,cw,cv,norm_real,norm_eq_abs,abs_neg];rw[aO (by positivity),ca];have d:(a j)^2<=‖a‖^2:=by
    have k:|a j|<=‖a‖:=by simpa [norm_eq_abs] using bI (p:=2) a j
    nlinarith [cs (a j),aN (a j),nN a]
   exact mL (mR d (nN _)) P0)
  q
  (oF λ a s _=>by
   have w:∀ r:RR,⟪a,x+r • single j (1:RR)⟫_RR=⟪a,x⟫_RR+r*a j:=λ r=>by rw[inner_add_right,inner_smul_right,EuclideanSpace.inner_single_right];simp
   have m:∀ r:RR,(fC ⟪a,x+r • single j (1:RR)⟫_RR:CC) = Complex.exp (2*π*cI*((⟪a,x⟫_RR+r*a j:RR):CC)):=λ r=>by rw[ai,w r];congr 1;push_cast;ring
   have n:HasDerivAt (λ r:RR=>2*π*cI*((⟪a,x⟫_RR+r*a j:RR):CC)) (((2*π*a j:RR):CC)*cI) s:=by
    have k:HasDerivAt (λ r:ℝ=>⟪a,x⟫_ℝ+r*a j) (a j) s:=by simpa using ((cz s).mul_const (a j)).const_add ⟪a,x⟫_ℝ
    have e:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s k).const_mul (2*π*cI);have g:(2*↑π*cI)*(Complex.ofRealCLM (a j))=(((2*π*a j:RR):CC)*cI):=by rw[Complex.ofRealCLM_apply];push_cast;ring
    rwa [g] at e
   have t:=n.cexp.mul_const ((((2*π*a j:RR):CC)*cI)*q2 A a*(b:R3->CC) a);have y:(λ r:RR=>Complex.exp (2*π*cI*((⟪a,x⟫_RR+r*a j:RR):CC)) *((((2*π*a j:RR):CC)*cI)*q2 A a*(b:R3->CC) a))=(λ r:RR=>fC ⟪a,x+r • single j 1⟫_RR • (((2*π*a j:RR):CC)*cI*q2 A a*(b:R3->CC) a)):=by ext r;simp only[aH,m r]
   have z:Complex.exp (2*π*cI*((⟪a,x⟫_RR+s*a j:RR):CC)) *(((2*π*a j:RR):CC)*cI) *((((2*π*a j:RR):CC)*cI)*q2 A a*(b:R3->CC) a) = fC ⟪a,x+s • single j 1⟫_RR • (((-(4*π^2*(a j)^2):RR):CC)*q2 A a*(b:R3->CC) a):=by
    simp only[aH,m s];have h:cI*cI=-1:=Complex.I_mul_I;push_cast
    calc Complex.exp (2*π*cI*(↑⟪a,x⟫_RR+↑s*↑(a j))) *
        (2*↑π*↑(a j)*cI)*(2*↑π*↑(a j)*cI*q2 A a*b a)
      = Complex.exp (2*π*cI*(↑⟪a,x⟫_RR+↑s*↑(a j))) *
        (4*↑π^2*↑(a j)^2*(cI*cI)*q2 A a*b a):=r0
     _=Complex.exp (2*π*cI*(↑⟪a,x⟫_RR+↑s*↑(a j))) *
        (-(4*↑π^2*↑(a j)^2)*q2 A a*b a):=by rw[h];ring
   rw[<- y,<- z];exact t)
 have e:=u.2;simp only[zero_smul,cu] at e;exact e
lemma wQ (n:SW R3 CC) (m:RR) (x:R3):ql n m x=cI*∑ j,qv n j m x:=by
 let b:SW R3 CC:=𝓕 n;have g:∀ j:F3,Integrable (λ a:R3=>fC ⟪a,x⟫_RR • (((-(4*π^2*(a j)^2):RR):CC)*q2 m a*(b:R3->CC) a)) vl:=by
  intro j;have e:Integrable (λ a:R3=>(4*π^2)*(‖a‖^2*‖(b:R3->CC) a‖)) vl:=(b.integrable_pow_mul vl 2).const_mul (4*π^2);have c:Continuous (λ a:R3=>(((-(4*π^2*(a j)^2):RR):CC))):=aa.comp ((cC.mul ((bH 2 _ j).pow 2)).neg);refine e.mono' ((ag.comp (aQ.inner cC)).smul ((c.mul (qd m)).mul b.cn)).aM (oF λ a=>by
    simp only[aH,nM,qb,qe,cw,cv,norm_real,norm_eq_abs,abs_neg];rw[aO (by positivity),ca];have d:(a j)^2<=‖a‖^2:=by
     have h1:|a j|<=‖a‖:=by simpa [norm_eq_abs] using bI (p:=2) a j
     nlinarith [cs (a j),aN (a j),nN a]
    exact mL (mR d (nN _)) P0)
 unfold ql qv;rw[<- bl _ λ j _=>g j,<- b1];refine aU (oF λ a=>?_);have k:∑ j,(a j)^2=‖a‖^2:=by rw[EuclideanSpace.norm_sq_eq];refine bf rfl λ j _=>?_;rw[norm_eq_abs,cs]
 simp only[aH,cP];have h:(∑ j,(((-(4*π^2*(a j)^2):RR):CC)))=(((-(4*π^2*‖a‖^2):RR):CC)):=by rw[<- Complex.ofReal_sum];congr 1;rw[<- k,Finset.sum_neg_distrib,<- cP]
 calc (fC ⟪a,x⟫_RR:CC)*(((-(4*π^2*‖a‖^2):RR):CC)*cI*q2 m a*(b:R3->CC) a)
   = cI*((fC ⟪a,x⟫_RR:CC)*(∑ j,(((-(4*π^2*(a j)^2):RR):CC))) *
     q2 m a*(b:R3->ℂ) a):=by rw[h];ring
  _=∑ j,cI*((fC ⟪a,x⟫_RR:CC)*(((-(4*π^2*(a j)^2):RR):CC) *
     q2 m a*(b:R3->CC) a)):=by
    rw[cP,bR,bR,cP]
    refine bf rfl λ j _=>by ring
lemma wm (h:SW R3 CC) (j:RR):Integrable (λ x:R3=>‖q3 h j x‖^2) vl /\ ∫ x,‖q3 h j x‖^2=‖h.toLp 2 vl‖^2:=by
 have a:=qO h j;have e:MemLp (q3 h j) 2 vl:=(bz _).ae_eq a;refine ⟨e.norm.integrable_sq,?_⟩;have d:∫⁻ x,eR (‖q3 h j x‖^2) = ∫⁻ x,eR (‖(h.toLp 2 vl:R3->CC) x‖^2):=by
  have b:=zG j (bz (h.toLp 2 vl));rw[wq j (bz _),Lp.toLp_coeFn] at b;rw[<- b];refine lCA ?_;filter_upwards [a] with x g;rw[g]
 have b:∫⁻ x,eR (‖(h.toLp 2 vl:R3->CC) x‖^2)=eR (‖h.toLp 2 vl‖^2):=by
  have c:eLpNorm (h.toLp 2 vl:R3->CC) 2 vl=(∫⁻ x,eR (‖(h.toLp 2 vl:R3->CC) x‖^2))^(1/2:RR):=by rw[b5 (by norm_num) (by norm_num)];simp only[c1];congr 1;refine lC λ x=>?_;rw[<- cJ,am (nN _) (by norm_num),rpow_two]
  rw[bA,aq toReal_nonneg,eRt (Lp.eLpNorm_ne_top _),c,<- bu,<- eRM'];norm_num
 rw[b,<- aX e.norm.integrable_sq (oF λ _=>sN _)] at d;exact (ENNReal.ofReal_eq_ofReal_iff (iN λ _=>sN _) (sN _)).mp d
lemma zn (H:SW R3 CC) (j:F3):∃ M:RR,0<=M/\∀ τ:RR,Integrable (λ x:R3=>‖q4 H j τ x‖^2) vl /\∫ x,‖q4 H j τ x‖^2=M:=by
 let c:SW R3 CC:=𝓕 H;let e:R3->CC:=λ a=>(((2*π*a j:RR):CC)*cI)*(c:R3->CC) a;have q:Continuous e:=((aa.comp (cC.mul (bH 2 _ j))).mul cC).mul c.cn;have D:Integrable e vl:=by
  have t:Integrable (λ a:R3=>(2*π)*(‖a‖^1*‖(c:R3->CC) a‖)) vl:=(c.integrable_pow_mul vl 1).const_mul (2*π);refine t.mono' q.aestronglyMeasurable (oF λ a=>?_);dsimp only [e];simp only[nM,c0,cv,norm_real,norm_eq_abs,pow_one];rw[bF two_pos,bF pi_pos];have h:|a j|<=‖a‖:=by simpa [norm_eq_abs] using bI (p:=2) a j
  calc 2*π*|a j| * ‖(c:R3->CC) a‖
    = (2*π)*(|a j| * ‖(c:R3->CC) a‖):=r0
   _<=(2*π)*(‖a‖*‖(c:R3->CC) a‖):=
     mL (mR h (nN _)) P0
 have k:MemLp e 2 vl:=by
  rw[memLp_two_iff_integrable_sq_norm q.aestronglyMeasurable];obtain ⟨C,w⟩:=c.decay' 0 0;set B:=max C 0;have t:Integrable (λ a:R3=>(4*π^2*B)*(‖a‖^2*‖(c:R3->CC) a‖)) vl:=(c.integrable_pow_mul vl 2).const_mul (4*π^2*B);refine t.mono' (q.norm.pow 2).aestronglyMeasurable (oF λ a=>?_);rw[rN (sN _)];dsimp only [e];simp only[nM,c0,cv,norm_real,norm_eq_abs,cm];rw[bF two_pos,bF pi_pos,cs];have y:‖(c:R3->CC) a‖<=B:=by
   have r:=w a;simp only[pow_zero,cw,bK] at r;exact r.trans (bd _ _)
  have h:(a j)^2<=‖a‖^2:=by
   have n:|a j|<=‖a‖:=by simpa [norm_eq_abs] using bI (p:=2) a j
   nlinarith [cs (a j),aN (a j),nN a]
  have v:(a j)^2*‖(c:R3->CC) a‖^2<=B*(‖a‖^2*‖(c:R3->CC) a‖):=by
   calc (a j)^2*‖(c:R3->CC) a‖^2
     = (a j)^2*‖(c:R3->CC) a‖*‖(c:R3->CC) a‖:=r0
    _<=‖a‖^2*‖(c:R3->CC) a‖*B:=
      cl (mR h (nN _)) y (nN _) P0
    _=B*(‖a‖^2*‖(c:R3->CC) a‖):=r0
  calc 2^2*π^2*(a j)^2*‖(c:R3->CC) a‖^2
    = 4*π^2*((a j)^2*‖(c:R3->CC) a‖^2):=r0
   _<=4*π^2*(B*(‖a‖^2*‖(c:R3->CC) a‖)):=
     mL v P0
   _=4*π^2*B*(‖a‖^2*‖(c:R3->CC) a‖):=r0
 refine ⟨‖k.toLp e‖^2,sN _,λ τ=>?_⟩;let d:R3->CC:=λ a=>q2 τ a*e a;have g:Integrable d vl:=D.norm.mono' ((qx τ).aM.mul q.aM) (oF λ a=>by dsimp only [d];rw[nM,qe,cw]);have b:MemLp d 2 vl:=k.mono ((qx τ).aM.mul q.aM) (oF λ a=>by dsimp only [d];rw[nM,qe,cw]);have m:(((FT).symm (b.toLp d):L2R3):R3->CC) =ᵐ[vl] q4 H j τ:=by refine (qt g b).trans (oF λ x=>?_);rw[fIv];unfold q4;refine aU (oF λ a=>?_);dsimp only [d,e];congr 1;ring
 have u:MemLp (q4 H j τ) 2 vl:=(bz _).ae_eq m;refine ⟨u.norm.integrable_sq,?_⟩;have E:‖(FT).symm (b.toLp d)‖=‖k.toLp e‖:=by
  rw[(FT).symm.norm_map];have z:b.toLp d=qa τ (k.toLp e):=by apply Lp.ext;filter_upwards [b.coeFn_toLp,qn τ (k.toLp e),k.coeFn_toLp] with a n G F;rw[n,G,F]
  rw[z,(qa τ).norm_map]
 have n:∫⁻ x,eR (‖q4 H j τ x‖^2)=eR (‖k.toLp e‖^2):=by
  rw[<- E];have A:∫⁻ x,eR (‖q4 H j τ x‖^2) = ∫⁻ x,eR (‖(((FT).symm (b.toLp d):L2R3):R3->CC) x‖^2):=by refine lCA ?_;filter_upwards [m] with x r;rw[r]
  rw[A];have s:eLpNorm (((FT).symm (b.toLp d):L2R3):R3->CC) 2 vl=(∫⁻ x,eR (‖(((FT).symm (b.toLp d):L2R3):R3->CC) x‖^2))^(1/2:RR):=by rw[b5 (by norm_num) (by norm_num)];simp only[c1];congr 1;refine lC λ x=>?_;rw[<- cJ,am (nN _) (by norm_num),rpow_two]
  rw[bA,aq toReal_nonneg,eRt (Lp.eLpNorm_ne_top _),s,<- bu,<- eRM'];norm_num
 rw[<- aX u.norm.integrable_sq (oF λ _=>sN _)] at n;exact (ENNReal.ofReal_eq_ofReal_iff (iN λ _=>sN _) (sN _)).mp n
lemma wJ {u:R3->CC} (k:ContDiff RR 2 u) (x:R3):Δ u x=∑ j,deriv (λ s:RR=>deriv (λ r:RR=>u ((x+s • single j 1) +r • single j 1)) 0) 0:=by
 have d:=cj (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 3) ℝ)) x;rw[d];refine bf rfl λ j _=>?_;rw[EuclideanSpace.basisFun_apply];set v:R3:=single j 1;rw[iteratedFDeriv_two_apply];have h:∀ y:R3,deriv (λ r:RR=>u (y+r • v)) 0=fderiv RR u y v:=λ y=>by
  have b:HasDerivAt (λ r:ℝ=>y+r • v) v 0:=by simpa using (cz (0:ℝ)).smul_const v |>.const_add y
  have a:HasFDerivAt u (fderiv RR u y) (y+(0:RR) • v):=by rw[zero_smul,cu];exact (k.differentiable (by norm_num) y).hasFDerivAt
  exact (a.comp_hasDerivAt 0 b).deriv
 simp_rw [h];have g:ContDiff ℝ 1 (fderiv ℝ u):=k.fderiv_right (m:=1) (by norm_num);have b:HasDerivAt (λ s:ℝ=>x+s • v) v 0:=by simpa using (cz (0:ℝ)).smul_const v |>.const_add x
 have c:HasFDerivAt (λ y:R3=>fderiv RR u y v) ((ContinuousLinearMap.apply RR CC v).comp (fderiv RR (fderiv RR u) x)) (x+(0:RR) • v):=by rw[zero_smul,cu];exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x (g.differentiable (by simp) x).hasFDerivAt
 have e:HasDerivAt (λ s:RR=>fderiv RR u (x+s • v) v) (fderiv RR (fderiv RR u) x v v) 0:=by simpa [Function.comp_def] using c.comp_hasDerivAt 0 b
 exact e.deriv.symm
lemma qg {F:Type*} [NormedAddCommGroup F] [NormedSpace RR F] {f:R3->F} (a:a7 f) (v:R3):a7 (λ x=>fderiv RR f x v):=
 (a.fderiv RR).comp_left (g:=λ L:R3 →L[RR] F=>L v) rfl
lemma qf {F:Type*} [NormedAddCommGroup F] [NormedSpace RR F] {f:R3->F} (a:ContDiff RR 2 f) (v:R3):ContDiff RR 1 (λ x=>fderiv RR f x v):=
 (a.fderiv_right (m:=1) n0).clm_apply dC
lemma vy {g u:R3->CC} (Y:ContDiff RR 2 g) (W:a7 g) (X:ContDiff RR 2 u) (j:F3) (V:R3):∫ t:RR,g (V+t • single j (1:RR)) *fderiv RR (λ y=>fderiv RR u y (single j (1:RR))) (V+t • single j (1:RR)) (single j (1:RR)) = ∫ t:RR,fderiv RR (λ y=>fderiv RR g y (single j (1:RR))) (V+t • single j (1:RR)) (single j (1:RR)) *u (V+t • single j (1:RR)):=by
 set v:R3:=single j (1:ℝ);let h:R3->ℂ:=λ y=>fderiv ℝ g y v;let d:R3->ℂ:=λ y=>fderiv ℝ h y v;let n:R3->ℂ:=λ y=>fderiv ℝ u y v;let k:R3->ℂ:=λ y=>fderiv ℝ n y v;have q:ContDiff ℝ 1 h:=qf Y v;have r:ContDiff ℝ 1 n:=qf X v;have x:Continuous h:=q.cn;have P:Continuous d:=(q.continuous_fderiv (by simp)).clm_apply cC;have z:Continuous n:=r.cn;have S:Continuous k:=(r.continuous_fderiv (by simp)).clm_apply cC;have E:a7 h:=qg W v;have Q:a7 d:=qg E v;let a:ℝ->ℂ:=λ t=>g (V+t • v);let a':ℝ->ℂ:=λ t=>h (V+t • v);let a'':ℝ->ℂ:=λ t=>d (V+t • v);let b:ℝ->ℂ:=λ t=>u (V+t • v);let b':ℝ->ℂ:=λ t=>n (V+t • v);let b'':RR->CC:=λ t=>k (V+t • v);have m:∀ t:RR,HasDerivAt (λ s:RR=>V+s • v) v t:=λ t=>by simpa using (cz t).smul_const v |>.const_add V
 have J:∀ t,HasDerivAt a (a' t) t:=λ t=>(Y.df n0 _).hasFDerivAt.comp_hasDerivAt t (m t);have L:∀ t,HasDerivAt a' (a'' t) t:=λ t=>(q.df (by simp) _).hasFDerivAt.comp_hasDerivAt t (m t);have K:∀ t,HasDerivAt b (b' t) t:=λ t=>(X.df n0 _).hasFDerivAt.comp_hasDerivAt t (m t);have M:∀ t,HasDerivAt b' (b'' t) t:=λ t=>(r.df (by simp) _).hasFDerivAt.comp_hasDerivAt t (m t);have A:∀ {e:R3->CC},a7 e->a7 (λ t:RR=>e (V+t • v)):=by
  intro e p;obtain ⟨R,T⟩:=p.isBounded.subset_closedBall (0:R3);refine hSC (isCompact_Icc (a:=-(max R 0+‖V‖)) (b:=max R 0+‖V‖)) ?_;intro t F;have G:V+t • v∈tsupport e:=subset_tsupport e F;have B:‖V+t • v‖<=R:=by simpa [mem_closedBall,aT] using T G
  have C:|t|<=‖V+t • v‖+‖V‖:=by
   have U:|t|=‖t • v‖:=by rw[cd,norm_eq_abs,PiLp.norm_single,norm_one,cv]
   calc |t|=‖t • v‖:=U
    _=‖(V+t • v)-V‖:=by congr 1;abel
    _<=‖V+t • v‖+‖V‖:=nS (V+t • v) V
  exact abs_le.mp (by linarith [bd R 0])
 have c:Continuous (λ t:RR=>V+t • v):=cC.add (aQ.smul cC);have D:a7 a:=A W;have w:a7 a':=A E;have N:a7 a'':=A Q;have H:∫ t:RR,a t*b'' t=- ∫ t:RR,a' t*b' t:=iMD' (λ t _=>J t) (λ t _=>M t) (((Y.cn.comp c).mul (S.comp c)).iC D.mul_right) (((x.comp c).mul (z.comp c)).iC w.mul_right) (((Y.cn.comp c).mul (z.comp c)).iC D.mul_right);have I:∫ t:RR,a' t*b' t=- ∫ t:RR,a'' t*b t:=iMD' (λ t _=>L t) (λ t _=>K t) (((x.comp c).mul (z.comp c)).iC w.mul_right) (((P.comp c).mul (X.cn.comp c)).iC N.mul_right) (((x.comp c).mul (X.cn.comp c)).iC w.mul_right);rw[H,I,neg_neg]
lemma v2 {g u:R3->CC} (L:ContDiff RR 2 g) (J:a7 g) (K:ContDiff RR 2 u) (j:F3):∫ x,g x *deriv (λ s:RR=>deriv (λ r:RR=>u ((x+s • single j 1) +r • single j 1)) 0) 0 = ∫ x,deriv (λ s:RR=>deriv (λ r:RR=>g ((x+s • single j 1) +r • single j 1)) 0) 0*u x:=by
 set v:R3:=single j (1:RR);have c:∀ (f:R3->CC),ContDiff RR 1 f->∀ y:R3,deriv (λ r:RR=>f (y+r • v)) 0=fderiv RR f y v:=λ f hf y=>by
  have n:HasDerivAt (λ r:ℝ=>y+r • v) v 0:=by simpa using (cz (0:ℝ)).smul_const v |>.const_add y
  have d:HasFDerivAt f (fderiv ℝ f y) (y+(0:ℝ) • v):=by rw[zero_smul,cu];exact (hf.differentiable (by simp) y).hasFDerivAt
  exact (d.comp_hasDerivAt 0 n).deriv
 have b:∀ (f:R3->CC),ContDiff RR 2 f->∀ y:R3,deriv (λ s:RR=>deriv (λ r:RR=>f ((y+s • v)+r • v)) 0) 0 = fderiv RR (λ z=>fderiv RR f z v) y v:=λ f hf y=>by simp_rw [c f (hf.of_le n0)];exact c (λ z=>fderiv RR f z v) (qf hf v) y
 simp_rw [b u K,b g L];have A:ContDiff RR 1 (λ y=>fderiv RR g y v):=qf L v;have B:ContDiff RR 1 (λ y=>fderiv RR u y v):=qf K v;have E:Continuous (λ y:R3=>fderiv RR (λ z=>fderiv RR g z v) y v):=(A.continuous_fderiv (by simp)).clm_apply cC;have H:Continuous (λ y:R3=>fderiv RR (λ z=>fderiv RR u z v) y v):=(B.continuous_fderiv (by simp)).clm_apply cC;have G:a7 (λ y:R3=>fderiv RR (λ z=>fderiv RR g z v) y v):=qg (qg J v) v;have C:Integrable (λ x:R3=>g x*fderiv RR (λ z=>fderiv RR u z v) x v) vl:=(L.cn.mul H).iC (J.mul_right);have D:Integrable (λ x:R3=>fderiv RR (λ z=>fderiv RR g z v) x v*u x) vl:=(E.mul K.cn).iC (G.mul_right);let a:R3 ≃ᵐ RR × (Fin 2->RR):=(MeasurableEquiv.toLp 2 (F3->RR)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:F3=>RR) j);have e:MeasurePreserving a (vl:Measure R3) ((vl:Measure RR).prod vl):=(eVP (F3)).trans (volume_preserving_piFinSuccAbove (λ _:F3=>RR) j);have m:∀ (F:R3->CC),Integrable F vl->∫ x,F x=∫ y:Fin 2->RR,∫ t:RR,F (a.symm (t,y)):=λ F hF=>by rw[<- e.symm.integral_comp a.symm.measurableEmbedding F];have hF':Integrable (λ p:RR × (Fin 2->RR)=>F (a.symm p)) (vl.prod vl):=(e.symm.integrable_comp_emb a.symm.measurableEmbedding).mpr hF;rw[integral_prod_symm _ hF']
 rw[m _ C,m _ D];refine aU (oF λ y=>?_);have h:∀ t:RR,a.symm (t,y)=a.symm (0,y)+t • v:=λ t=>by
  ext i;dsimp only [a,MeasurableEquiv.trans_symm,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_symm,MeasurableEquiv.coe_toLp,MeasurableEquiv.piFinSuccAbove_symm_apply];simp only[WithLp.ofLp_add,WithLp.ofLp_smul,cg,pSm,aG]
  by_cases hij:i=j
  ·subst hij;simp[v]
  ·obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij
   simp[v,Fin.succAbove_ne]
 have w:∫ t:RR,g (a.symm (t,y))*fderiv RR (λ z=>fderiv RR u z v) (a.symm (t,y)) v = ∫ t:RR,g (a.symm (0,y)+t • v)*fderiv RR (λ z=>fderiv RR u z v) (a.symm (0,y)+t • v) v:=aU (oF λ t=>by dsimp only;rw[h t]);have q:∫ t:RR,fderiv RR (λ z=>fderiv RR g z v) (a.symm (t,y)) v*u (a.symm (t,y)) = ∫ t:RR,fderiv RR (λ z=>fderiv RR g z v) (a.symm (0,y)+t • v) v*u (a.symm (0,y)+t • v):=aU (oF λ t=>by dsimp only;rw[h t]);dsimp only;rw[w,q];exact vy L J K j (a.symm (0,y))
def qq:ContDiffBump (0:R3) where
 rIn:=1
 rOut:=2
 rIn_pos:=cM
 rIn_lt_rOut:=n0
def q9 (R:RR) (x:R3):RR:=
 qq (R⁻¹ • x)
lemma qr (R:RR):ContDiff RR 2 (q9 R):=
 (qq.contDiff (n:=2)).comp (dI.const_smul R⁻¹)
lemma w0 (R:RR) (x:R3):0<=q9 R x:=qq.nonneg
lemma w3 (R:RR) (x:R3):q9 R x<=1:=qq.le_one
lemma qP {R:RR} (a:0<R) {x:R3} (b:‖x‖<=R):q9 R x=1:=by apply qq.one_of_mem_closedBall;simp only[qq,mem_closedBall,aT,cd,norm_eq_abs,abs_inv,bF a,inv_mul_le_iff₀ a,cv];exact b
lemma qy {R:RR} (a:0<R) {x:R3} (hx:2*R<=‖x‖):q9 R x=0:=by apply qq.zero_of_le_dist;simp only[qq,aT,cd,norm_eq_abs,abs_inv,bF a,le_inv_mul_iff₀ a];linarith
lemma wc {R:RR} (b:0<R):a7 (q9 R):=by
 refine hSC (iCB (0:R3) (2*R)) ?_;intro x a;simp only[mem_closedBall,aT]
 by_contra hgt;push Not at hgt
 exact a (qy b hgt.le)
lemma w8 {R:RR} (q:0<R) (j:F3) {x:R3} (p:‖x‖<R\/2*R<‖x‖):deriv (λ s:RR=>q9 R (x+s • single j (1:RR))) 0=0 /\ deriv (λ s:RR=>deriv (λ r:RR=>q9 R ((x+s • single j (1:RR)) +r • single j (1:RR))) 0) 0=0:=by
 set v:R3:=single j (1:RR);have k:∃ c:RR,q9 R =ᶠ[𝓝 x] λ _=>c:=by
  rcases p with d | e
  ·refine ⟨1,Filter.eventually_of_mem ((Metric.isOpen_ball (x:=(0:R3)) (ε:=R)).mem_nhds (by simpa [mem_ball,aT] using d)) λ y a=>?_⟩
   exact qP q (by rw[mem_ball,aT] at a;exact a.le)
  ·refine ⟨0,Filter.eventually_of_mem ((Metric.isClosed_closedBall (x:=(0:R3)) (ε:=2*R)).isOpen_compl.mem_nhds (by simp[mem_closedBall,aT,not_le.mpr e])) λ y a=>?_⟩
   exact qy q (by simp[mem_closedBall,aT] at a;linarith)
 obtain ⟨c,h⟩:=k;have g:∀ᶠ y in 𝓝 x,deriv (λ s:RR=>q9 R (y+s • v)) 0=0:=by
  filter_upwards [h.eventually_nhds] with y a;have n:(λ s:RR=>q9 R (y+s • v)) =ᶠ[𝓝 (0:RR)] λ _=>c:=by
   have b:Tendsto (λ s:RR=>y+s • v) (𝓝 (0:RR)) (𝓝 (y+(0:RR) • v)):=(cC.add (aQ.smul cC)).continuousAt;rw[zero_smul,cu] at b;exact b.eventually a
  rw[n.deriv_eq,deriv_const]
 refine ⟨g.self_of_nhds,?_⟩;have m:(λ s:RR=>deriv (λ r:RR=>q9 R ((x+s • v)+r • v)) 0) =ᶠ[𝓝 (0:RR)] λ _=>0:=by
  have b:Tendsto (λ s:RR=>x+s • v) (𝓝 (0:RR)) (𝓝 (x+(0:RR) • v)):=(cC.add (aQ.smul cC)).continuousAt;rw[zero_smul,cu] at b;exact b.eventually g
 rw[m.deriv_eq,deriv_const]
lemma zC:∃ M:RR,0<M/\∀ (R:RR),0<R->∀ (j:F3) (x:R3),(‖x‖<R\/2*R<‖x‖->deriv (λ s:RR=>q9 R (x+s • single j (1:RR))) 0=0 /\deriv (λ s:RR=>deriv (λ r:RR=>q9 R ((x+s • single j (1:RR)) +r • single j (1:RR))) 0) 0=0) /\ |deriv (λ s:RR=>q9 R (x+s • single j (1:RR))) 0|<=M/R /\ |deriv (λ s:RR=>deriv (λ r:RR=>q9 R ((x+s • single j (1:RR)) +r • single j (1:RR))) 0) 0|<=M/R^2:=by
 have a:ContDiff RR 2 qq:=qq.contDiff (n:=2);have t:∀ j:F3,∃ M:RR,∀ y:R3,|fderiv RR qq y (single j (1:RR))|<=M:=by intro j;have c:Continuous (λ y:R3=>fderiv RR qq y (single j (1:RR))):=(qf a (single j (1:RR))).cn;have h:a7 (λ y:R3=>fderiv RR qq y (single j (1:RR))):=qg qq.hasCompactSupport _;obtain ⟨M,d⟩:=h.exists_bound_of_continuous c;exact ⟨M,λ y=>by simpa [norm_eq_abs] using d y⟩
 have u:∀ j:F3,∃ M:RR,∀ y:R3,
   |fderiv RR (λ z=>fderiv RR qq z (single j (1:RR))) y (single j (1:RR))|<=M:=by
  intro j;set v:R3:=single j (1:RR);have p:ContDiff RR 1 (λ z=>fderiv RR qq z v):=qf a v;have c:Continuous (λ y:R3=>fderiv RR (λ z=>fderiv RR qq z v) y v):=(p.continuous_fderiv (by simp)).clm_apply cC;have h:a7 (λ y:R3=>fderiv RR (λ z=>fderiv RR qq z v) y v):=qg (qg qq.hasCompactSupport v) v;obtain ⟨M,d⟩:=h.exists_bound_of_continuous c;exact ⟨M,λ y=>by simpa [norm_eq_abs] using d y⟩
 choose M1 hM1 using t
 choose M2 hM2 using u
 set M:RR:=max 1 (fU.sup' ⟨0,f1 0⟩ λ j:F3=>max (M1 j) (M2 j));have D:0<M:=lT cM (bd _ _);have B:∀ j:F3,M1 j<=M:=λ j=>(bd _ _).trans ((fLS (λ k:F3=>max (M1 k) (M2 k)) (f1 j)).trans (be _ _));have C:∀ j:F3,M2 j<=M:=λ j=>(be _ _).trans ((fLS (λ k:F3=>max (M1 k) (M2 k)) (f1 j)).trans (be _ _));refine ⟨M,D,λ R hR j x=>?_⟩;set v:R3:=single j (1:RR);have q:∀ y:R3,deriv (λ s:RR=>q9 R (y+s • v)) 0 = R⁻¹*fderiv RR qq (R⁻¹ • y) v:=λ y=>by
  have g:HasDerivAt (λ s:RR=>R⁻¹ • (y+s • v)) (R⁻¹ • v) 0:=by
   have m:HasDerivAt (λ s:ℝ=>y+s • v) v 0:=by simpa using (cz (0:ℝ)).smul_const v |>.const_add y
   exact m.const_smul R⁻¹
  have b:HasFDerivAt qq (fderiv ℝ qq (R⁻¹ • y)) (R⁻¹ • (y+(0:ℝ) • v)):=by rw[zero_smul,cu];exact (a.differentiable (by norm_num) _).hasFDerivAt
  have e:=b.comp_hasDerivAt 0 g;change deriv (qq ∘ λ s:ℝ=>R⁻¹ • (y+s • v)) 0=_;rw[e.deriv,map_smul,aG]
 have E:deriv (λ s:RR=>deriv (λ r:RR=>q9 R ((x+s • v)+r • v)) 0) 0 = R⁻¹*R⁻¹*fderiv RR (λ z=>fderiv RR qq z v) (R⁻¹ • x) v:=by
  simp_rw [q];have g:HasDerivAt (λ s:RR=>R⁻¹ • (x+s • v)) (R⁻¹ • v) 0:=by
   have m:HasDerivAt (λ s:ℝ=>x+s • v) v 0:=by simpa using (cz (0:ℝ)).smul_const v |>.const_add x
   exact m.const_smul R⁻¹
  have p:ContDiff RR 1 (λ z=>fderiv RR qq z v):=qf a v;have w:HasFDerivAt (λ z:R3=>fderiv RR qq z v) (fderiv RR (λ z=>fderiv RR qq z v) (R⁻¹ • x)) (R⁻¹ • (x+(0:RR) • v)):=by rw[zero_smul,cu];exact (p.differentiable (by simp) _).hasFDerivAt
  have e:=(w.comp_hasDerivAt 0 g).const_mul R⁻¹;have A:R⁻¹*(fderiv RR (λ z=>fderiv RR qq z v) (R⁻¹ • x) (R⁻¹ • v)) = R⁻¹*R⁻¹*fderiv RR (λ z=>fderiv RR qq z v) (R⁻¹ • x) v:=by rw[map_smul,aG];ring
  rw[<- A];exact e.deriv
 refine ⟨λ hor=>w8 hR j hor,?_,?_⟩
 ·rw[q x,ct,abs_inv,bF hR,cA]
  exact bB ((hM1 j _).trans (B j)) hR.le
 ·rw[E,ct,ct,abs_inv,bF hR,<- sq,inv_pow,cA]
  exact bB ((hM2 j _).trans (C j)) (sN R)
lemma wT {l:RR} (s:a0 l) {t:RR} (b:t∈Icc (-l) l):MemLp (s.u t) 2 vl:=by
 obtain ⟨f,a⟩:=s.schwartz t b;rw[a];exact f.memLp 2 vl
lemma qF {l:RR} (s:a0 l) {t:RR} (g:t∈Icc (-l) l):MemLp (λ x=>‖s.u t x‖^4*s.u t x) 2 vl:=by
 obtain ⟨f,b⟩:=s.schwartz t g;rw[b];obtain ⟨C,d⟩:=f.decay' 0 0;set M:=max C 0;have c:∀ x,‖(f:R3->CC) x‖<=M:=λ x=>by
  have a:=d x;simp only[pow_zero,cw,bK] at a;exact a.trans (bd _ _)
 have e:MemLp (λ x:R3=>(M^4:RR) • (f:R3->CC) x) 2 vl:=(f.memLp 2 vl).const_smul (M^4);refine e.mono ?_ (oF λ x=>?_)
 ·exact (((aa.comp f.cn.norm).pow 4).mul f.cn).aM
 ·rw[nM,norm_pow,norm_real,rN (nN _),cd,rN (by positivity)]
  exact mR (aS (nN _) (c x) 4) (nN _)
open Classical in
def wZ {l:RR} (s:a0 l) (t:RR):L2R3:=
 if h:MemLp (s.u t) 2 vl then h.toLp (s.u t) else 0
open Classical in
def qG {l:RR} (s:a0 l) (t:RR):L2R3:=
 if h:MemLp (λ x=>‖s.u t x‖^4*s.u t x) 2 vl then h.toLp (λ x=>‖s.u t x‖^4*s.u t x) else 0
lemma vk {l:RR} (s:a0 l) {t:RR} (a:t∈Icc (-l) l):(wZ s t:R3->CC) =ᵐ[vl] s.u t:=by
 have h:=wT s a;simp only[wZ,dif_pos h];exact h.coeFn_toLp
lemma zN {l:RR} (s:a0 l) {t:RR} (a:t∈Icc (-l) l):(qG s t:R3->CC) =ᵐ[vl] λ x=>‖s.u t x‖^4*s.u t x:=by
 have h:=qF s a;simp only[qG,dif_pos h];exact h.coeFn_toLp
lemma zZ {l:RR} (s:a0 l) {t:RR} (e:t∈Icc (-l) l):‖qG s t‖^2=∫ x,‖s.u t x‖^10:=by
 have h:=qF s e;have a:=zN s e;have b:∀ x:R3,‖(‖s.u t x‖^4:CC)*s.u t x‖^2=‖s.u t x‖^10:=λ x=>by rw[nM,norm_pow,norm_real,rN (nN _)];ring
 have d:Integrable (λ x:R3=>‖s.u t x‖^10) vl:=h.norm.integrable_sq.congr (oF λ x=>by dsimp only;exact b x);have c:eLpNorm (qG s t:R3->CC) 2 vl=(∫⁻ x:R3,eR (‖s.u t x‖^10))^(1/2:RR):=by rw[bG a,b5 (by norm_num) (by norm_num)];simp only[c1];congr 1;refine lC λ x=>?_;rw[<- cJ,am (nN _) (by norm_num),rpow_two,b]
 rw[bA,<- toReal_pow,c,<- bu,<- eRM',
  show (1/2:RR)*(2:ℕ)=1 by norm_num,eR1',
  <- aX d (oF λ _=>by positivity),
  ap (iN λ _=>by positivity)]
open Classical in
lemma w4 {l:RR} (s:a0 l):a3 (qG s) (Icc (-l) l) vl:=by
 have P:ContinuousOn (uncurry s.u) (Icc (-l) l ×ˢ univ):=s.smooth.cO;let g:ℕ->RR->R3->CC:=λ n a x=>((q9 ((n:RR)+1) x:RR):CC)*(‖s.u a x‖^4*s.u a x);have C:∀ n:ℕ,∀ a∈Icc (-l) l,MemLp (g n a) 2 vl:=λ n a c=>by
  refine (qF s c).mono ?_ (oF λ x=>?_)
  ·have M:Continuous (s.u a):=by
    obtain ⟨f,F⟩:=s.schwartz a c;rw[F];exact f.continuous
   exact ((aa.comp (qr ((n:RR)+1)).cn).mul (((aa.comp M.norm).pow 4).mul M)).aM
  ·dsimp only [g]
   rw[nM,norm_real,rN (w0 _ _)];exact br (nN _) (w3 _ _)
 let d:ℕ->RR -> L2R3:=λ n a=>if h:MemLp (g n a) 2 vl then h.toLp (g n a) else 0;have h9:∀ n:ℕ,ContinuousOn (d n) (Icc (-l) l):=by
  intro n;set R:RR:=(n:RR)+1;have Y:0<R:=P0;have W:IsCompact (Icc (-l) l ×ˢ closedBall (0:R3) (2*R)):=isCompact_Icc.prod (iCB _ _);obtain ⟨B,Z⟩:=W.exists_bound_of_continuousOn (P.mono (prod_mono_right (subset_univ _)));set t:=max B 0;have z:∀ a∈Icc (-l) l,∀ x∈closedBall (0:R3) (2*R),‖s.u a x‖<=t:=λ a c x hx=>(Z (a,x) ⟨c,hx⟩).trans (bd _ _);have h8:Integrable (λ x:R3=>if ‖x‖<=2*R then (1:RR) else 0) vl:=by
   have Q:(λ x:R3=>if ‖x‖<=2*R then (1:RR) else 0)=(closedBall (0:R3) (2*R)).indicator (λ _=>(1:RR)):=by ext x;simp[indicator,mem_closedBall,aT]
   rw[Q];exact (aW mCB).mpr (b4 (hs:=measure_closedBall_lt_top.ne))
  intro b e;rw[ContinuousWithinAt,tNS];have r:∀ a∈Icc (-l) l,‖d n a-d n b‖^2=∫ x,‖g n a x-g n b x‖^2:=λ a c=>by
   have m:=C n a c;have q:=C n b e;have k:((d n a-d n b:L2R3):R3->CC) =ᵐ[vl] λ x=>g n a x-g n b x:=by simp only[d,dif_pos m,dif_pos q];filter_upwards [lCS (m.toLp (g n a)) (q.toLp (g n b)),m.coeFn_toLp,q.coeFn_toLp] with x J I H;rw[J,pSA,I,H]
   have G:=(bz (d n a-d n b)).ae_eq k;have D:eLpNorm ((d n a-d n b:L2R3):R3->CC) 2 vl=(∫⁻ x:R3,eR (‖g n a x-g n b x‖^2))^(1/2:RR):=by rw[bG k,b5 (by norm_num) (by norm_num)];simp only[c1];congr 1;refine lC λ x=>?_;rw[<- cJ,am (nN _) (by norm_num),rpow_two]
   rw[bA,<- toReal_pow,D,<- bu,<- eRM',
    show (1/2:RR)*(2:ℕ)=1 by norm_num,eR1',
    <- aX G.norm.integrable_sq (oF λ _=>sN _),
    ap (iN λ _=>sN _)]
  have K:Tendsto (λ a=>∫ x,‖g n a x-g n b x‖^2) (𝓝[Icc (-l) l] b) (𝓝 0):=by
   have q:(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
   rw[q];refine tIF (λ x=>(2*t^5)^2*if ‖x‖<=2*R then (1:RR) else 0) (eNW λ a c=>(((C n a c).aM.sub (C n b e).aM).norm.pow 2)) (eNW λ a c=>oF λ x=>by
     rw[rN (sN _)]
     by_cases hx:‖x‖<=2*R
     ·rw[if_pos hx,cv]
      have y:x∈closedBall (0:R3) (2*R):=by simpa [mem_closedBall,aT]
      have p:‖g n a x-g n b x‖<=2*t^5:=by
       have j:∀ v∈Icc (-l) l,‖g n v x‖<=t^5:=λ v hσ=>by
        dsimp only [g];rw[nM,nM,norm_pow,norm_real,norm_real,rN (w0 _ _),rN (nN _)]
        calc
         q9 R x*(‖s.u v x‖^4*‖s.u v x‖)
          <= 1*(t^4*t):=cl (w3 _ _)
           (cl (aS (nN _) (z v hσ x y) 4) (z v hσ x y)
            (nN _) P0) P0 zero_le_one
         _=t^5:=r0
       exact (nS _ _).trans (by linarith [j a c,j b e])
      exact aS (nN _) p 2
     ·rw[if_neg hx,ci]
      have w:q9 ((n:ℝ)+1) x=0:=qy Y (le_of_not_ge hx);simp[g,w])
    (h8.const_mul _)
    (oF λ x=>by
     have L:ContinuousOn (λ a=>s.u a x) (Icc (-l) l):=P.comp (continuousOn_id.prodMk continuousOn_const) (λ a c=>⟨c,mem_univ x⟩);have V:ContinuousOn (λ a=>g n a x) (Icc (-l) l):=
      continuousOn_const.mul (((aa.cC L.norm).pow 4).mul L)
     have m:=((V b e).tendsto.sub (c7 (x:=g n b x))).norm.pow 2;simpa using m)
  have A:=(rCS.tendsto 0).comp K;rw[bX] at A;refine A.congr' (eNW λ a c=>?_);dsimp only [Function.comp_apply];rw[<- r a c,b7 (nN _)]
 have h5:∀ a∈Icc (-l) l,Tendsto (λ n=>d n a) atTop (𝓝 (qG s a)):=by
  intro a c;rw[tNS];have r:∀ n:ℕ,‖d n a-qG s a‖^2 = ∫ x,(1-q9 ((n:RR)+1) x)^2*‖s.u a x‖^10:=λ n=>by
   have m:=C n a c;have D:=qF s c;have k:((d n a-qG s a:L2R3):R3->CC) =ᵐ[vl] λ x=>((q9 ((n:RR)+1) x-1:RR):CC)*(‖s.u a x‖^4*s.u a x):=by simp only[d,dif_pos m,qG,dif_pos D];filter_upwards [lCS (m.toLp (g n a)) (D.toLp (λ x=>‖s.u a x‖^4*s.u a x)),m.coeFn_toLp,D.coeFn_toLp] with x J I H;rw[J,pSA,I,H];dsimp only [g];push_cast;ring
   have G:=(bz (d n a-qG s a)).ae_eq k;have j:∀ x:R3,‖((q9 ((n:RR)+1) x-1:RR):CC)*(‖s.u a x‖^4*s.u a x)‖^2=(1-q9 ((n:RR)+1) x)^2*‖s.u a x‖^10:=λ x=>by rw[nM,nM,norm_pow,norm_real,norm_real,norm_eq_abs,rN (nN _),cm,cs];ring
   have S:Integrable (λ x:R3=>(1-q9 ((n:RR)+1) x)^2*‖s.u a x‖^10) vl:=G.norm.integrable_sq.congr (oF λ x=>by dsimp only;exact j x);have X:eLpNorm ((d n a-qG s a:L2R3):R3->CC) 2 vl=(∫⁻ x:R3,eR ((1-q9 ((n:RR)+1) x)^2*‖s.u a x‖^10))^(1/2:RR):=by rw[bG k,b5 (by norm_num) (by norm_num)];simp only[c1];congr 1;refine lC λ x=>?_;rw[<- cJ,am (nN _) (by norm_num),rpow_two,j]
   rw[bA,<- toReal_pow,X,<- bu,<- eRM',
    show (1/2:RR)*(2:ℕ)=1 by norm_num,eR1',
    <- aX S (oF λ _=>by positivity),
    ap (iN λ _=>by positivity)]
  have E:Integrable (λ x:R3=>‖s.u a x‖^10) vl:=by
   have h:=(qF s c).norm.integrable_sq;refine h.congr (oF λ x=>?_);dsimp only;rw[nM,norm_pow,norm_real,rN (nN _)];ring
  have K:Tendsto (λ n:ℕ=>∫ x,(1-q9 ((n:RR)+1) x)^2*‖s.u a x‖^10) atTop (𝓝 0):=by
   have q:(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
   rw[q];refine bM (λ x=>‖s.u a x‖^10) (λ n=>by
     obtain ⟨f,F⟩:=s.schwartz a c;rw[F];exact (((cC.sub (qr _).continuous).pow 2).mul (f.continuous.norm.pow 10)).aestronglyMeasurable)
    E
    (λ n=>oF λ x=>by
     rw[rN (by positivity)];have T:(1-q9 ((n:RR)+1) x)^2<=1:=by
      have q:=w0 ((n:RR)+1) x;have m:=w3 ((n:RR)+1) x;nlinarith
     exact br P0 T)
    (oF λ x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine c7.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have p:‖x‖<=(n:RR)+1:=by
      have:(N:RR)<=(n:RR):=by exact_mod_cast hn
      linarith
     dsimp only;rw[qP (by positivity) p];ring)
  have A:=(rCS.tendsto 0).comp K;rw[bX] at A;refine A.congr λ n=>?_;dsimp only [Function.comp_apply];rw[<- r n,b7 (nN _)]
 have U:a4 (qG s) (vl.restrict (Icc (-l) l)):=aestronglyMeasurable_of_tendsto_ae atTop (λ n=>(h9 n).aM az) (aRoM az h5);have E:a3 (λ a=>1+∫ x,‖s.u a x‖^10) (Icc (-l) l) vl:=(b4 (hs:=measure_Icc_lt_top.ne)).add s.L10_loc;refine E.mono' U (aRoM az λ a c=>?_);have hl:=zZ s c;have p:‖qG s a‖<=1+‖qG s a‖^2:=by nlinarith [sN (‖qG s a‖-1)]
 linarith
lemma qw (a:SW R3 CC) (b:RR):Continuous (q3 a b):=by
 have h:q3 a b=uncurry (q3 a) ∘ Prod.mk b:=rfl;rw[h];exact (qK a).comp (Continuous.prodMk_right b)
lemma wn (a:SW R3 CC) (j:F3) (b:RR):Continuous (q4 a j b):=by
 have h:q4 a j b=uncurry (q4 a j) ∘ Prod.mk b:=rfl;rw[h];exact (wy a j).comp (Continuous.prodMk_right b)
lemma z6 (a:SW R3 CC) (b:RR):Continuous (ql a b):=by
 have h:ql a b=uncurry (ql a) ∘ Prod.mk b:=rfl;rw[h];exact (wx a).comp (Continuous.prodMk_right b)
def qz (R:RR) (j:F3) (x:R3):RR:=
 deriv (λ a:RR=>q9 R (x+a • single j (1:RR))) 0
def we (R:RR) (j:F3) (x:R3):RR:=
 deriv (λ a:RR=>qz R j (x+a • single j (1:RR))) 0
lemma zj (R:RR) (j:F3) (x:R3):qz R j x=fderiv RR (q9 R) x (single j (1:RR)):=by
 set v:R3:=single j (1:ℝ);have c:HasDerivAt (λ a:ℝ=>x+a • v) v 0:=by simpa using (cz (0:ℝ)).smul_const v |>.const_add x
 have b:HasFDerivAt (q9 R) (fderiv ℝ (q9 R) x) (x+(0:ℝ) • v):=by rw[zero_smul,cu];exact ((qr R).differentiable (by norm_num) x).hasFDerivAt
 exact (b.comp_hasDerivAt 0 c).deriv
lemma wv (R:RR) (j:F3):ContDiff RR 1 (qz R j):=by
 have a:qz R j=λ x=>fderiv RR (q9 R) x (single j (1:RR)):=funext (zj R j);rw[a];exact qf (qr R) _
lemma za (R:RR) (j:F3):Continuous (qz R j):=
 (wv R j).cn
lemma zi (R:RR) (j:F3) (x:R3):we R j x=fderiv RR (qz R j) x (single j (1:RR)):=by
 set v:R3:=single j (1:ℝ);have c:HasDerivAt (λ a:ℝ=>x+a • v) v 0:=by simpa using (cz (0:ℝ)).smul_const v |>.const_add x
 have b:HasFDerivAt (qz R j) (fderiv ℝ (qz R j) x) (x+(0:ℝ) • v):=by rw[zero_smul,cu];exact ((wv R j).differentiable (by simp) x).hasFDerivAt
 exact (b.comp_hasDerivAt 0 c).deriv
lemma z9 (R:RR) (j:F3):Continuous (we R j):=by
 have a:we R j=λ x=>fderiv RR (qz R j) x (single j (1:RR)):=funext (zi R j);rw[a];exact ((wv R j).continuous_fderiv (by simp)).clm_apply cC
lemma qQ {a b R:RR} (q:0<R) {H:RR->R3->CC} (n:ContinuousOn (uncurry H) (Icc a b ×ˢ univ)) (p:∀ τ∈Icc a b,∀ x:R3,2*R<‖x‖->H τ x=0):ContinuousOn (λ τ=>∫ x,H τ x) (Icc a b):=by
 have k:IsCompact (Icc a b ×ˢ closedBall (0:R3) (2*R)):=isCompact_Icc.prod (iCB _ _);obtain ⟨B,j⟩:=k.exists_bound_of_continuousOn (n.mono (prod_mono_right (subset_univ _)));set h:=max B 0;have m:Integrable ((closedBall (0:R3) (2*R)).indicator (λ _=>h)) vl:=(aW mCB).mpr (b4 (hs:=measure_closedBall_lt_top.ne));intro d c;refine tIF ((closedBall (0:R3) (2*R)).indicator (λ _=>h)) (eNW λ τ hτ=>by
   have g:Continuous (H τ):=continuousOn_univ.mp (n.comp (continuousOn_const.prodMk continuousOn_id) (λ x _=>⟨hτ,mem_univ x⟩));exact g.aM)
  (eNW λ τ hτ=>oF λ x=>by
   by_cases hx:x∈closedBall (0:R3) (2*R)
   ·rw[iM hx]
    exact (j (τ,x) ⟨hτ,hx⟩).trans (bd _ _)
   ·rw[aR hx]
    have e:2*R<‖x‖:=by simpa [mem_closedBall,aT,not_le] using hx
    rw[p τ hτ x e,nZ])
  m
  (oF λ x=>by
   have g:ContinuousOn (λ τ=>H τ x) (Icc a b):=n.comp (continuousOn_id.prodMk continuousOn_const) (λ τ hτ=>⟨hτ,mem_univ x⟩);exact (g d c).tendsto)
lemma vf (f:SW R3 CC):∫ x,‖(f:R3->CC) x‖^2/(‖x‖^2+1) <= 4*∫ x,∑ j,‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2:=by
 have hq:∀ x:R3,DifferentiableAt RR (f:R3->CC) x:=λ x=>(f.smooth 1).df n0 x;have C:∀ x:R3,‖x‖^2=∑ j,(x j)^2:=λ x=>by rw[EuclideanSpace.norm_sq_eq];exact bf rfl λ j _=>by rw[bb,cs]
 have A:∀ j:F3,Integrable (λ x:R3=>‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2) vl:=λ j=>(SchwartzMap.evalCLM RR R3 CC (single j (1:RR)) (SchwartzMap.fderivCLM RR R3 CC f)).memLp 2 vl |>.norm.integrable_sq;have n:Integrable (λ x:R3=>‖(f:R3->CC) x‖^2) vl:=(f.memLp 2 vl).norm.integrable_sq;have he:∀ j:F3,∫ x,((‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2 = - ∫ x,(x j/(‖x‖^2+1))*(2*⟪(f:R3->CC) x,fderiv RR (f:R3->CC) x (single j (1:RR))⟫_RR):=λ j=>by
  set v:R3:=single j (1:RR);let a:R3->RR:=λ x=>x j/(‖x‖^2+1);let a':R3->RR:=λ x=>(‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2;let b:R3->RR:=λ x=>‖(f:R3->CC) x‖^2;let b':R3->RR:=λ x=>2*⟪(f:R3->CC) x,fderiv RR (f:R3->CC) x v⟫_RR;have M:∀ x:R3,|a x|<=1:=λ x=>by
   dsimp only [a];rw[abs_div,bF (by positivity:(0:ℝ)<‖x‖^2+1),div_le_one (by positivity)];have e:|x j|<=‖x‖:=by
    have:=bI x j;simpa [bb] using this
   nlinarith only [sN (‖x‖-1),e,aN (x j)]
  have hx:∀ x:R3,|a' x|<=2:=λ x=>by
   dsimp only [a'];rw[abs_div,bF (by positivity:(0:ℝ)<(‖x‖^2+1)^2),cp (by positivity)];have e:(x j)^2<=‖x‖^2:=by rw[C];exact fK (λ i _=>sN (x i)) (f1 j)
   have m:‖x‖^2+1-2*(x j)^2<=2*(‖x‖^2+1)^2:=by nlinarith only [sN ‖x‖,sN (x j)]
   have q:-(2*(‖x‖^2+1)^2)<=‖x‖^2+1-2*(x j)^2:=by nlinarith only [e,sN ‖x‖]
   exact abs_le.mpr ⟨q,m⟩
  have R:Continuous a:=(bH 2 (λ _:F3=>RR) j).div ((cN.pow 2).add cC) (λ x=>by positivity);have hl:Continuous a':=(((cN.pow 2).add cC).sub (cC.mul ((bH 2 (λ _:F3=>RR) j).pow 2))).div (((cN.pow 2).add cC).pow 2) (λ x=>by positivity);have S:Continuous b:=f.cn.norm.pow 2;have hk:Continuous b':=cC.mul (f.cn.inner (SchwartzMap.evalCLM RR R3 CC v (SchwartzMap.fderivCLM RR R3 CC f)).cn);have hr:Integrable (λ x=>a x*b x) vl:=n.mono' (R.mul S).aM (oF λ x=>by rw[bb,ct,aO (sN ‖(f:R3->ℂ) x‖)];exact br (sN _) (M x))
  have T:Integrable (λ x=>a' x*b x) vl:=(n.const_mul 2).mono' (hl.mul S).aM (oF λ x=>by rw[bb,ct,aO (sN ‖(f:R3->ℂ) x‖)];exact mR (hx x) (sN _))
  have U:Integrable (λ x=>a x*b' x) vl:=by
   refine (n.add (A j)).mono' (R.mul hk).aestronglyMeasurable (oF λ x=>?_);rw[bb,ct];have p1:|b' x|<=‖(f:R3->CC) x‖^2+‖fderiv RR (f:R3->CC) x v‖^2:=by dsimp only [b'];rw[ct,bF (by norm_num:(0:ℝ)<2)];have g:|⟪(f:R3->CC) x,fderiv RR (f:R3->CC) x v⟫_RR| <= ‖(f:R3->CC) x‖*‖fderiv RR (f:R3->CC) x v‖:=abs_real_inner_le_norm _ _;nlinarith only [g,sN (‖(f:R3->CC) x‖-‖fderiv RR (f:R3->CC) x v‖)]
   exact (br (aN _) (M x)).trans p1
  let d:R3 ≃ᵐ RR × (Fin 2->RR):=(MeasurableEquiv.toLp 2 (F3->RR)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:F3=>RR) j);have r:MeasurePreserving d (vl:Measure R3) ((vl:Measure RR).prod vl):=(eVP (F3)).trans (volume_preserving_piFinSuccAbove (λ _:F3=>RR) j);have w:∀ (F:R3->RR),Integrable F vl->∫ x,F x=∫ y:Fin 2->RR,∫ t:RR,F (d.symm (t,y)):=λ F hF=>by rw[<- r.symm.integral_comp d.symm.measurableEmbedding F];exact integral_prod_symm _ ((r.symm.integrable_comp_emb d.symm.measurableEmbedding).mpr hF)
  rw[w _ T,w _ U,<- integral_neg];refine aU ?_;have m:=((r.symm.integrable_comp_emb d.symm.measurableEmbedding).mpr hr).prod_left_ae;have q:=((r.symm.integrable_comp_emb d.symm.measurableEmbedding).mpr T).prod_left_ae;have h3:=((r.symm.integrable_comp_emb d.symm.measurableEmbedding).mpr U).prod_left_ae;filter_upwards [m,q,h3] with y G E D;have z:∀ t:RR,d.symm (t,y)=d.symm (0,y)+t • v:=λ t=>by
   ext i;dsimp only [d,MeasurableEquiv.trans_symm,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_symm,MeasurableEquiv.coe_toLp,MeasurableEquiv.piFinSuccAbove_symm_apply];simp only[WithLp.ofLp_add,WithLp.ofLp_smul,cg,pSm,aG]
   by_cases hij:i=j
   ·subst hij;simp[v]
   ·obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij;simp[v,Fin.succAbove_ne]
  set c:R3:=d.symm (0,y);have hz:∀ t:RR,HasDerivAt (λ s:RR=>c+s • v) v t:=λ t=>by simpa using (cz t).smul_const v |>.const_add c
  have hw:∀ t:RR,HasDerivAt (λ s=>a (d.symm (s,y))) (a' (d.symm (t,y))) t:=λ t=>by
   have Q:∀ s:RR,(d.symm (s,y)) j=s:=λ s=>by rw[z s];simp[c,v,d,mPA]
   have u:∀ s:RR,‖d.symm (s,y)‖^2=s^2+‖c‖^2:=λ s=>by
    rw[z s,norm_add_sq_real,cd,bb,PiLp.norm_single,norm_one,cv,cs,inner_smul_right,EuclideanSpace.inner_single_right,cw];have Z:c j=0:=by dsimp only [c,d];simp[mPA]
    simp[Z,add_comm]
   have p:(λ s:ℝ=>a (d.symm (s,y)))=λ s=>s/(s^2+(‖c‖^2+1)):=by ext s;dsimp only [a];rw[Q s,u s];ring
   rw[p];have K:HasDerivAt (λ s:ℝ=>s^2+(‖c‖^2+1)) (2*t) t:=by simpa using ((hasDerivAt_pow 2 t).add_const (‖c‖^2+1))
   have hd:=(cz t).div K (by positivity:t^2+(‖c‖^2+1)≠0);exact hd.congr_deriv (by dsimp only [a',id];rw[Q t,u t];ring)
  have hv:∀ t:RR,HasDerivAt (λ s=>b (d.symm (s,y))) (b' (d.symm (t,y))) t:=λ t=>by
   have p:(λ s:ℝ=>b (d.symm (s,y)))=λ s=>‖(f:R3->ℂ) (c+s • v)‖^2:=by ext s;dsimp only [b];rw[z s]
   rw[p];have J:HasDerivAt (λ s=>(f:R3->CC) (c+s • v)) (fderiv RR (f:R3->CC) (c+t • v) v) t:=(hq (c+t • v)).hasFDerivAt.comp_hasDerivAt t (hz t);have u:=J.norm_sq;dsimp only [b'];rw[z t];simpa [real_inner_comm] using u
  have X:=iMD' (λ t _=>hw t) (λ t _=>hv t) D E G;linarith only [X]
 have hm:∫ x,((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2 = ∫ x,∑ j,-(x j/(‖x‖^2+1))*(2*⟪(f:R3->CC) x,fderiv RR (f:R3->CC) x (single j (1:RR))⟫_RR):=by
  have hL:∫ x,((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2 = ∑ j,∫ x,((‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2:=by
   rw[<- bl]
   ·refine aU (oF λ x=>?_)
    dsimp only;rw[<- bR,<- Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,<- cP,<- C x];congr 1;push_cast;ring
   ·intro j _
    refine (n.const_mul 2).mono' (((((cN.pow 2).add cC).sub (cC.mul ((bH 2 (λ _:Fin 3=>ℝ) j).pow 2))).div (((cN.pow 2).add cC).pow 2) (λ x=>(by positivity:(0:ℝ)<(‖x‖^2+1)^2).ne')).mul (f.continuous.norm.pow 2)).aestronglyMeasurable (oF λ x=>?_);rw[bb,ct,aO (sN ‖(f:R3->ℂ) x‖)];have e:(x j)^2<=‖x‖^2:=by rw[C];exact fK (λ i _=>sN (x i)) (f1 j)
    have L:|(‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2|<=2:=by rw[abs_div,bF (by positivity:(0:ℝ)<(‖x‖^2+1)^2),cp (by positivity)];exact abs_le.mpr ⟨by nlinarith only [e,sN ‖x‖],by nlinarith only [sN ‖x‖,sN (x j)]⟩
    exact mR L (sN _)
  rw[hL];simp_rw [he];rw[Finset.sum_neg_distrib,<- bl]
  ·rw[<- integral_neg];refine aU (oF λ x=>?_)
   dsimp only;rw[<- Finset.sum_neg_distrib];refine bf rfl λ j _=>by ring
  ·intro j _
   refine (n.add (A j)).mono' ((((bH 2 (λ _:Fin 3=>ℝ) j).div ((cN.pow 2).add cC) (λ x=>(by positivity:(0:ℝ)<‖x‖^2+1).ne')).mul (cC.mul (f.continuous.inner (SchwartzMap.evalCLM ℝ R3 ℂ (single j (1:ℝ)) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).continuous))).aestronglyMeasurable) (oF λ x=>?_);rw[bb,ct,ct,bF (by norm_num:(0:ℝ)<2)];have e:|x j/(‖x‖^2+1)|<=1:=by rw[abs_div,bF (by positivity:(0:ℝ)<‖x‖^2+1),div_le_one (by positivity)];have h:=bI x j;simp only[bb] at h;nlinarith only [sN (‖x‖-1),h,aN (x j)]
   have g:=abs_real_inner_le_norm ((f:R3->CC) x) (fderiv RR (f:R3->CC) x (single j (1:RR)));have q:2*|⟪(f:R3->CC) x,fderiv RR (f:R3->CC) x (single j (1:RR))⟫_RR| <= ‖(f:R3->CC) x‖^2+‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2:=by nlinarith only [g,sN (‖(f:R3->CC) x‖-‖fderiv RR (f:R3->CC) x (single j (1:RR))‖)]
   exact (br P0 e).trans q
 have I:∀ x:R3,∑ j,-(x j/(‖x‖^2+1))*(2*⟪(f:R3->CC) x,fderiv RR (f:R3->CC) x (single j (1:RR))⟫_RR)<=(1/2)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2 +2*∑ j,‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2:=λ x=>by
  have hy:∀ j:F3,-(x j/(‖x‖^2+1))*(2*⟪(f:R3->CC) x,fderiv RR (f:R3->CC) x (single j (1:RR))⟫_RR)<=(1/2)*((x j)^2/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2 +2*‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2:=λ j=>by
   have m:-(x j/(‖x‖^2+1))*(2*⟪(f:R3->CC) x,fderiv RR (f:R3->CC) x (single j (1:RR))⟫_RR) <= 2*(|x j|/(‖x‖^2+1))*‖(f:R3->CC) x‖*‖fderiv RR (f:R3->CC) x (single j (1:RR))‖:=by
    calc
     _<=|-(x j/(‖x‖^2+1))*(2*⟪(f:R3->CC) x,fderiv RR (f:R3->CC) x (single j (1:RR))⟫_RR)|:=le_abs_self _
     _=2*(|x j|/(‖x‖^2+1))*|⟪(f:R3->CC) x,fderiv RR (f:R3->CC) x (single j (1:RR))⟫_RR|:=by
       rw[ct,abs_neg,abs_div,bF (by positivity:(0:ℝ)<‖x‖^2+1),ct,bF (by norm_num:(0:ℝ)<2)]
       ring
     _<=2*(|x j|/(‖x‖^2+1))*(‖(f:R3->CC) x‖*‖fderiv RR (f:R3->CC) x (single j (1:RR))‖):=
       mL (abs_real_inner_le_norm _ _) P0
     _=_:=r0
   have H:((|x j|/(‖x‖^2+1))*‖(f:R3->ℂ) x‖)^2=((x j)^2/(‖x‖^2+1)^2)*‖(f:R3->ℂ) x‖^2:=by rw[cm,dPw,cs]
   have N:2*((|x j|/(‖x‖^2+1))*‖(f:R3->CC) x‖)*‖fderiv RR (f:R3->CC) x (single j (1:RR))‖<=(1/2)*((|x j|/(‖x‖^2+1))*‖(f:R3->CC) x‖)^2+2*‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2:=by nlinarith only [sN ((|x j|/(‖x‖^2+1))*‖(f:R3->CC) x‖-2*‖fderiv RR (f:R3->CC) x (single j (1:RR))‖)]
   rw[H] at N;linarith only [m,N]
  calc
   _<=∑ j,((1/2)*((x j)^2/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2 +
      2*‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2):=ck λ j _=>hy j
   _=(1/2)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2 +
      2*∑ j,‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2:=by
     rw[fSA,<- cP,<- bR,<- cP,<- Finset.sum_div,<- C x]
 have hi:Integrable (λ x:R3=>‖(f:R3->CC) x‖^2/(‖x‖^2+1)) vl:=n.mono' ((f.cn.norm.pow 2).div ((cN.pow 2).add cC) (λ x=>(by positivity:(0:RR)<‖x‖^2+1).ne')).aM (oF λ x=>by rw[rN (by positivity)];exact div_le_self (sN _) (by linarith [sN ‖x‖]))
 have V:Integrable (λ x:R3=>((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2) vl:=(n.const_mul 3).mono' (((((cN.pow 2).add cC).div (((cN.pow 2).add cC).pow 2) (λ x=>(by positivity:(0:RR)<(‖x‖^2+1)^2).ne')).mul (f.cn.norm.pow 2))).aM (oF λ x=>by
    rw[rN (by positivity)];have m:(‖x‖^2+3)/(‖x‖^2+1)^2<=3:=by rw[cp (by positivity)];nlinarith only [sN ‖x‖]
    exact mR m (sN _))
 have B:Integrable (λ x:R3=>(1/2:RR)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2) vl:=n.mono' (((cC.mul ((cN.pow 2).div (((cN.pow 2).add cC).pow 2) (λ x=>(by positivity:(0:RR)<(‖x‖^2+1)^2).ne'))).mul (f.cn.norm.pow 2))).aM (oF λ x=>by
    rw[rN (by positivity)];have m:(1/2:RR)*(‖x‖^2/(‖x‖^2+1)^2)<=1:=by
     have:‖x‖^2/(‖x‖^2+1)^2<=1:=by rw[div_le_one (by positivity)];nlinarith only [sN ‖x‖]
     linarith only [this]
    exact br (sN _) m)
 have W:Integrable (λ x:R3=>∑ j,‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2) vl:=bk _ λ j _=>A j;have hh:Integrable (λ x:R3=>∑ j,-(x j/(‖x‖^2+1))*(2*⟪(f:R3->CC) x,fderiv RR (f:R3->CC) x (single j (1:RR))⟫_RR)) vl:=by
  refine bk _ λ j _=>?_;refine (n.add (A j)).mono' ((((bH 2 (λ _:F3=>RR) j).div ((cN.pow 2).add cC) (λ x=>(by positivity:(0:RR)<‖x‖^2+1).ne')).neg.mul (cC.mul (f.cn.inner (SchwartzMap.evalCLM RR R3 CC (single j (1:RR)) (SchwartzMap.fderivCLM RR R3 CC f)).cn))).aM) (oF λ x=>?_);rw[bb,ct,abs_neg,ct,bF (by norm_num:(0:ℝ)<2)];have e:|x j/(‖x‖^2+1)|<=1:=by rw[abs_div,bF (by positivity:(0:ℝ)<‖x‖^2+1),div_le_one (by positivity)];have h:=bI x j;simp only[bb] at h;nlinarith only [sN (‖x‖-1),h,aN (x j)]
  have g:=abs_real_inner_le_norm ((f:R3->CC) x) (fderiv RR (f:R3->CC) x (single j (1:RR)));have q:2*|⟪(f:R3->CC) x,fderiv RR (f:R3->CC) x (single j (1:RR))⟫_RR| <= ‖(f:R3->CC) x‖^2+‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2:=by nlinarith only [g,sN (‖(f:R3->CC) x‖-‖fderiv RR (f:R3->CC) x (single j (1:RR))‖)]
  exact (br P0 e).trans q
 have hp:∫ x,((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2<=(∫ x,(1/2:RR)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2) +2*∫ x,∑ j,‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2:=by rw[hm,<- b1,<- iA B (W.const_mul 2)];exact bn hh (B.add (W.const_mul 2)) I
 have P:∫ x,(1/2:RR)*(‖(f:R3->CC) x‖^2/(‖x‖^2+1)) <= ∫ x,(((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2 - (1/2:RR)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2):=by
  refine bn (hi.const_mul _) (V.sub B) λ x=>?_;have Y:0<(‖x‖^2+1)^2:=P0;have w:((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2-(1/2:RR)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2=((‖x‖^2/2+3)/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2:=r0;rw[w];have p0:(1/2:ℝ)*(1/(‖x‖^2+1))<=(‖x‖^2/2+3)/(‖x‖^2+1)^2:=by rw[<- mul_div_mul_comm,cw,div_le_div_iff₀ (by positivity) Y];nlinarith only [sN ‖x‖]
  calc
   (1/2:RR)*(‖(f:R3->CC) x‖^2/(‖x‖^2+1))
    = ((1/2:RR)*(1/(‖x‖^2+1)))*‖(f:R3->CC) x‖^2:=r0
   _<=((‖x‖^2/2+3)/(‖x‖^2+1)^2)*‖(f:R3->CC) x‖^2:=
     mR p0 (sN _)
 rw[b1,iS V B] at P;linarith only [P,hp]
lemma zS {l:RR} (s:a0 l):∃ MH:RR,0<=MH/\∀ τ∈Icc (-l) l,∫ x,‖s.u τ x‖^2/(‖x‖^2+1)<=MH:=by
  obtain ⟨v,m⟩:=s.C0H1;obtain ⟨w,d⟩:=isCompact_Icc.exists_bound_of_continuousOn (v.continuous.norm.continuousOn (s:=Icc (-l) l));set a:ℝ:=max w 0;refine ⟨12*a^2,by positivity,λ τ hτ=>?_⟩;obtain ⟨f,e⟩:=s.schwartz τ hτ;rw[e];refine (vf f).trans ?_;have p:∫ x,‖(v τ:R3->(R3 →L[RR] CC)) x‖^2=‖v τ‖^2:=by
    have r:eLpNorm (v τ:R3->(R3 →L[RR] CC)) 2 vl=(∫⁻ x:R3,eR (‖(v τ:R3->(R3 →L[RR] CC)) x‖^2))^(1/2:RR):=by rw[b5 (by norm_num) (by norm_num)];simp only[c1];congr 1;refine lC λ x=>by rw[<- cJ,am (nN _) (by norm_num),rpow_two]
    rw[bA,<- toReal_pow,r,<- bu,<- eRM',
      show (1/2:RR)*(2:ℕ)=1 by norm_num,eR1',
      <- aX (bz (v τ)).norm.integrable_sq (oF λ _=>sN _),
      ap (iN λ _=>sN _)]
  have q:∀ j:F3,∫ x,‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2<=a^2:=λ j=>by
    have g:∫ x,‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2 <= ∫ x,‖(v τ:R3->(R3 →L[RR] CC)) x‖^2:=by
      refine iMA ((SchwartzMap.evalCLM ℝ R3 ℂ (single j (1:ℝ)) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 vl |>.norm.integrable_sq) (bz (v τ)).norm.integrable_sq ?_;filter_upwards [m τ hτ] with x k;rw[<- e,k];have c:‖((v τ:R3->(R3 →L[RR] CC)) x) (single j (1:RR))‖<=‖(v τ:R3->(R3 →L[RR] CC)) x‖:=by
        calc _<=‖(v τ:R3->(R3 →L[RR] CC)) x‖*‖single j (1:RR)‖:=cON _ _
          _=_:=by rw[PiLp.norm_single,norm_one,cv]
      exact aS (nN _) c 2
    rw[p] at g;have b:‖v τ‖<=a:=by
      have h:=d τ hτ;rw[rN (nN _)] at h;exact h.trans (bd _ _)
    exact g.trans (aS (nN _) b 2)
  have t:∀ j:F3,Integrable (λ x:R3=>‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2) vl:=λ j=>(SchwartzMap.evalCLM RR R3 CC (single j (1:RR)) (SchwartzMap.fderivCLM RR R3 CC f)).memLp 2 vl |>.norm.integrable_sq;rw[bl _ λ j _=>t j];have n:∑ j,∫ x,‖fderiv RR (f:R3->CC) x (single j (1:RR))‖^2<=3*a^2:=by
    calc _<=∑ _j:F3,a^2:=ck λ j _=>q j
      _=3*a^2:=by simp
  linarith only [n]
lemma zb {R:RR} (r:1<=R) {g u:R3->CC} (q:a4 g vl) (p:a4 u vl) (n:Integrable (λ x:R3=>‖u x‖^2/(‖x‖^2+1)) vl):∫⁻ x in {x:R3 | R<=‖x‖/\‖x‖<=2*R},eR (‖g x‖*‖u x‖) <= (∫⁻ x in {x:R3 | R<=‖x‖},eR (‖g x‖^2))^(1/2:RR) *eR (√(5*∫ x,‖u x‖^2/(‖x‖^2+1))) *eR R:=by
  let A:Set R3:={x:R3 | R<=‖x‖/\‖x‖<=2*R};have c:a6 A:=(aC mC cN.measurable).inter (aC cN.measurable mC);have b:∫⁻ x in A,eR (‖g x‖*‖u x‖)<=(∫⁻ x in A,eR (‖g x‖^2))^(1/2:RR) *(∫⁻ x in A,eR (‖u x‖^2))^(1/2:RR):=by
    have e:Real.HolderConjugate 2 2:=by constructor <;> norm_num
    have k:=lintegral_mul_le_Lp_mul_Lq (vl.restrict A) e (q.norm.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self) (p.norm.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self);refine (lM λ x=>by rw[aj (nN _)];rfl).trans (k.trans ?_)
    refine mM' ?_ ?_
    · refine eL (lM λ x=>?_) n0
      rw[am (nN _) (by norm_num),rpow_two]
    · refine eL (lM λ x=>?_) n0
      rw[am (nN _) (by norm_num),rpow_two]
  have j:∫⁻ x in A,eR (‖u x‖^2)<=eR (5*R^2*∫ x,‖u x‖^2/(‖x‖^2+1)):=by
    rw[aj (by positivity),aX n (oF λ _=>by positivity),<- cB _ _ au];refine (sLM c λ x hx=>?_).trans (setLIntegral_le_lintegral A _);rw[<- aj (by positivity)];refine ao ?_;have a:‖x‖^2+1<=5*R^2:=by nlinarith only [hx.2,r,nN x]
    have d:0<‖x‖^2+1:=P0;rw[mul_div_assoc',cq d];nlinarith only [a,sN ‖u x‖]
  have m:(∫⁻ x in A,eR (‖u x‖^2))^(1/2:RR)<=eR (√(5*∫ x,‖u x‖^2/(‖x‖^2+1)))*eR R:=by
    refine (eL j (by norm_num:(0:RR)<=1/2)).trans_eq ?_;have h5:0<=∫ x,‖u x‖^2/(‖x‖^2+1):=iN λ _=>by positivity
    rw[am (by positivity) (by norm_num),<- bS,<- aj (b6 _)];congr 1;rw[show 5*R^2*∫ x,‖u x‖^2/(‖x‖^2+1) = (5*∫ x,‖u x‖^2/(‖x‖^2+1))*R^2 by ring,b9 P0,b7 (by linarith only [r])]
  have h:(∫⁻ x in A,eR (‖g x‖^2))^(1/2:RR)<=(∫⁻ x in {x:R3 | R<=‖x‖},eR (‖g x‖^2))^(1/2:RR):=eL (lintegral_mono_set λ _ hx=>hx.1) n0
  calc ∫⁻ x in A,eR (‖g x‖*‖u x‖)
      <= _:=b
    _<=(∫⁻ x in {x:R3 | R<=‖x‖},eR (‖g x‖^2))^(1/2:RR) *
        (eR (√(5*∫ x,‖u x‖^2/(‖x‖^2+1)))*eR R):=
        mM' h m
    _=_:=r0
def wl {l:RR} (s:a0 l) (b:SW R3 CC) (t R a:RR):CC:=
 ∫ x,(q9 R x:CC)*sR (q3 b (a-t) x)*s.u a x
def wo {l:RR} (s:a0 l) (b:SW R3 CC) (t R a:RR):CC:=
 ∑ j,∫ x,((we R j x:CC)*sR (q3 b (a-t) x) +2*(qz R j x:CC)*sR (q4 b j (a-t) x))*s.u a x
def wP {l:RR} (s:a0 l) (b:SW R3 CC) (t R a:RR):CC:=
 ∫ x,(q9 R x:CC)*sR (q3 b (a-t) x)*(‖s.u a x‖^4*s.u a x)
lemma zJ {l:RR} (s:a0 l) (d:SW R3 CC) (t:RR) {R:RR} (e:0<R):ContinuousOn (wl s d t R) (Icc (-l) l):=by
 have b:Continuous (λ p:RR × R3=>q3 d (p.1-t) p.2):=(qK d).comp ((aL.sub cC).prodMk aP);refine qQ e (H:=λ a x=>(q9 R x:CC)*sR (q3 d (a-t) x)*s.u a x) ?_ ?_
 ·exact (((aa.comp ((qr R).cn.comp aP)).mul (af.comp b)).cO).mul s.smooth.cO
 ·intro a _ x c;rw[qy e c.le,bq,cK,cK]
lemma wU {l:RR} (s:a0 l) (e:SW R3 CC) (t:RR) {R:RR} (g:0<R):ContinuousOn (wP s e t R) (Icc (-l) l):=by
 have b:Continuous (λ p:RR × R3=>q3 e (p.1-t) p.2):=(qK e).comp ((aL.sub cC).prodMk aP);have c:=s.smooth.cO;refine qQ g (H:=λ a x=>(q9 R x:CC)*sR (q3 e (a-t) x)*(‖s.u a x‖^4*s.u a x)) ?_ ?_
 ·exact (((aa.comp ((qr R).cn.comp aP)).mul (af.comp b)).cO).mul (((aa.cC c.norm).pow 4).mul c)
 ·intro a _ x d;rw[qy g d.le,bq,cK,cK]
lemma wN {l:RR} (s:a0 l) (g:SW R3 CC) (t:RR) {R:RR} (h:0<R):ContinuousOn (wo s g t R) (Icc (-l) l):=by
 have b:Continuous (λ p:RR × R3=>q3 g (p.1-t) p.2):=(qK g).comp ((aL.sub cC).prodMk aP);refine cFS _ λ j _=>?_;have c:Continuous (λ p:RR × R3=>q4 g j (p.1-t) p.2):=(wy g j).comp ((aL.sub cC).prodMk aP);refine qQ h (H:=λ a x=>((we R j x:CC)*sR (q3 g (a-t) x) +2*(qz R j x:CC)*sR (q4 g j (a-t) x))*s.u a x) ?_ ?_
 ·exact ((((aa.comp ((z9 R j).comp aP)).mul (af.comp b)).add ((cC.mul (aa.comp ((za R j).comp aP))).mul (af.comp c))).cO).mul s.smooth.cO
 ·intro a _ x e
  have d:=w8 h j (Or.inr e);change qz R j x=0/\we R j x=0 at d;rw[d.1,d.2];simp
lemma zm {l:RR} (s:a0 l) (ψ:SW R3 CC) (t:RR) {R:RR} (hR:0<R) {τ:RR} (hj:τ∈Ioo (-l) l):HasDerivAt (wl s ψ t R) (∫ x,(q9 R x:CC) *(sR (ql ψ (τ - t) x)*s.u τ x +sR (q3 ψ (τ - t) x)*deriv (s.u · x) τ)) τ:=by
 have b:τ∈Icc (-l) l:=Ioo_subset_Icc_self hj;set g:RR:=min (τ - (-l)) (l - τ)/2;have c:0<g:=by
  dsimp only [g];have h:0<τ - (-l):=by linarith [hj.1]
  have C:0<l - τ:=by linarith [hj.2]
  linarith [lt_min h C]
 have I:Icc (τ - g) (τ+g) ⊆ Ioo (-l) l:=λ a hσ=>by
  have h:g<=(τ - (-l))/2:=bB (min_le_left _ _) n0;have C:g<=(l - τ)/2:=bB (min_le_right _ _) n0;exact ⟨by linarith [hσ.1,hj.1],by linarith [hσ.2,hj.2]⟩
 have J:Metric.ball τ g ⊆ Icc (τ - g) (τ+g):=λ a hσ=>by rw[mem_ball,Real.dist_eq,abs_lt] at hσ;exact ⟨by linarith,by linarith⟩
 have B:IsOpen (Ioo (-l) l ×ˢ (Set.univ:Set R3)):=isOpen_Ioo.prod isOpen_univ;have H:ContDiffOn RR 2 (uncurry s.u) (Ioo (-l) l ×ˢ univ):=(s.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).mono (prod_mono_left Ioo_subset_Icc_self);have P:ContinuousOn (λ p:RR × R3=>fderiv RR (uncurry s.u) p (1,0)) (Ioo (-l) l ×ˢ univ):=by
  have T:ContDiffOn RR 1 (uncurry s.u) (Ioo (-l) l ×ˢ univ):=H.of_le n0;have h:ContinuousOn (fderiv RR (uncurry s.u)) (Ioo (-l) l ×ˢ univ):=(T.continuousOn_fderivWithin B.uniqueDiffOn (by simp)).congr λ p hp=>(fderivWithin_of_isOpen B hp).symm;exact h.clm_apply continuousOn_const
 have Q:∀ a∈Ioo (-l) l,∀ x:R3,HasDerivAt (λ r:RR=>s.u r x) (fderiv RR (uncurry s.u) (a,x) (1,0)) a:=λ a hσ x=>by
  have V:DifferentiableAt RR (uncurry s.u) (a,x):=(H.differentiableOn n0).differentiableAt (B.mem_nhds ⟨hσ,mem_univ x⟩);exact V.hasFDerivAt.comp_hasDerivAt a ((cz a).prodMk (hasDerivAt_const a x))
 let K:Set (RR × R3):=Icc (τ - g) (τ+g) ×ˢ closedBall (0:R3) (2*R);have A:IsCompact K:=isCompact_Icc.prod (iCB _ _);have N:K ⊆ Ioo (-l) l ×ˢ univ:=Set.prod_mono I (subset_univ _);obtain ⟨Bu,G⟩:=A.exists_bound_of_continuousOn (H.cO.mono N);obtain ⟨M,y⟩:=A.exists_bound_of_continuousOn (P.mono N);have e:Continuous (λ p:RR × R3=>q3 ψ (p.1-t) p.2):=(qK ψ).comp ((aL.sub cC).prodMk aP);have d:Continuous (λ p:RR × R3=>ql ψ (p.1-t) p.2):=(wx ψ).comp ((aL.sub cC).prodMk aP);obtain ⟨L,w⟩:=A.exists_bound_of_continuousOn e.cO;obtain ⟨z,q⟩:=A.exists_bound_of_continuousOn d.cO;set S:RR:=max z 0*max Bu 0+max L 0*max M 0;have X:Integrable ((closedBall (0:R3) (2*R)).indicator (λ _=>S)) vl:=(aW mCB).mpr (b4 (hs:=measure_closedBall_lt_top.ne));have Y:=hDI' (x₀:=τ) (s:=Metric.ball τ g) (ball_mem_nhds τ c) (F:=λ a x=>(q9 R x:CC)*sR (q3 ψ (a-t) x)*s.u a x) (F':=λ a x=>(q9 R x:CC) *(sR (ql ψ (a-t) x)*s.u a x +sR (q3 ψ (a-t) x)*fderiv RR (uncurry s.u) (a,x) (1,0))) (bound:=(closedBall (0:R3) (2*R)).indicator (λ _=>S)) (Filter.eventually_of_mem (ball_mem_nhds τ c) λ a hσ=>by
   have m:a∈Icc (-l) l:=Ioo_subset_Icc_self (I (J hσ));obtain ⟨f,v⟩:=s.schwartz a m;rw[v];have h:Continuous (q3 ψ (a-t)):=qw ψ (a-t);exact (((aa.comp (qr R).continuous).mul (af.comp h)).mul f.continuous).aestronglyMeasurable)
  (by
   obtain ⟨f,v⟩:=s.schwartz τ b;rw[v];have h:Continuous (q3 ψ (τ - t)):=qw ψ (τ - t);exact (((aa.comp (qr R).continuous).mul (af.comp h)).mul f.continuous).integrable_of_hasCompactSupport ((((wc hR).comp_left bq).mul_right).mul_right))
  (by
   have h:Continuous (q3 ψ (τ - t)):=qw ψ (τ - t);have C:Continuous (ql ψ (τ - t)):=z6 ψ (τ - t);have h3:Continuous (λ x=>s.u τ x):=by
    obtain ⟨f,v⟩:=s.schwartz τ b;rw[v];exact f.continuous
   have Z:Continuous (λ x=>fderiv RR (uncurry s.u) (τ,x) (1,0)):=
    continuous_iff_continuousAt.mpr λ x=>(P.continuousAt (B.mem_nhds ⟨hj,mem_univ x⟩)).comp (cC.prodMk aQ).continuousAt
   exact ((aa.comp (qr R).cn).mul (((af.comp C).mul h3).add ((af.comp h).mul Z))).aM)
  (oF λ x a hσ=>by
   by_cases hx:x∈closedBall (0:R3) (2*R)
   ·rw[iM hx]
    have n:(a,x)∈K:=⟨J hσ,hx⟩;rw[nM,norm_real,rN (w0 R x)];refine (br (nN _) (w3 R x)).trans ((nA _ _).trans ?_);rw[nM,nM,ah,ah];exact c9 (cl ((q (a,x) n).trans (bd _ _)) ((G (a,x) n).trans (bd _ _)) (nN _) (be _ _)) (cl ((w (a,x) n).trans (bd _ _)) ((y (a,x) n).trans (bd _ _)) (nN _) (be _ _))
   ·rw[aR hx]
    have D:2*R<=‖x‖:=by
     have:¬ ‖x‖<=2*R:=by simpa [mem_closedBall,aT] using hx
     linarith
    rw[qy hR D,bq,cK,nZ])
  X
  (oF λ x a hσ=>by
   have k:a∈Ioo (-l) l:=I (J hσ);have j:HasDerivAt (λ r:RR=>sR (q3 ψ (r-t) x)) (sR (ql ψ (a-t) x)) a:=by
    have U:HasDerivAt (λ r:ℝ=>r-t) 1 a:=(cz a).sub_const t;have h:HasDerivAt (λ r:ℝ=>q3 ψ (r-t) x) (ql ψ (a-t) x) a:=by simpa [Function.comp_def] using (zd ψ (a-t) x).scomp a U
    simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt a h
   have W:=(j.mul (Q a k x)).const_mul (q9 R x:ℂ);exact W.congr_of_eventuallyEq (oF λ r=>by simp[Pi.mul_apply,ca]))
 have E:(∫ x,(q9 R x:CC) *(sR (ql ψ (τ - t) x)*s.u τ x +sR (q3 ψ (τ - t) x)*fderiv RR (uncurry s.u) (τ,x) (1,0))) = ∫ x,(q9 R x:CC) *(sR (ql ψ (τ - t) x)*s.u τ x +sR (q3 ψ (τ - t) x)*deriv (s.u · x) τ):=aU (oF λ x=>by dsimp only;rw[(Q τ hj x).deriv])
 rw[<- E];exact Y.2
lemma v4 {l:RR} (s:a0 l) (ψ:SW R3 CC) (t:RR) {R:RR} (hR:0<R) {τ:RR} (hc:τ∈Icc (-l) l):(∫ x,(q9 R x:CC) *(sR (ql ψ (τ - t) x)*s.u τ x +sR (q3 ψ (τ - t) x)*deriv (s.u · x) τ)) = cI*wo s ψ t R τ - cI*wP s ψ t R τ:=by
 obtain ⟨f,W⟩:=s.schwartz τ hc;have D:ContDiff ℝ 2 (s.u τ):=by rw[W];exact f.smooth 2
 have G:Continuous (s.u τ):=D.cn;let g:R3->CC:=λ x=>(q9 R x:CC)*sR (q3 ψ (τ - t) x);have C:ContDiff RR 2 g:=(Complex.ofRealCLM.contDiff.comp (qr R)).mul (Complex.conjCLE.contDiff.comp (zB ψ (τ - t)));have F:a7 g:=((wc hR).comp_left bq).mul_right;have Q:∀ x:R3,deriv (s.u · x) τ = cI*Δ (s.u τ) x-cI*(‖s.u τ x‖^4*s.u τ x):=λ x=>by
  have K:=congrArg (λ z:ℂ=>-cI*z) (s.solution τ hc x);simp only[mul_add,<- ca,nMl,Complex.I_mul_I,neg_neg,cw] at K
  linear_combination K
 have n:∀ x:R3,sR (ql ψ (τ - t) x) = -cI*∑ j,sR (qv ψ j (τ - t) x):=λ x=>by rw[wQ,map_mul,Complex.conj_I,map_sum]
 have h8:∀ x:R3,(q9 R x:CC) *(sR (ql ψ (τ - t) x)*s.u τ x +sR (q3 ψ (τ - t) x)*deriv (s.u · x) τ) = cI*(∑ j,(g x*deriv (λ a:RR=>deriv (λ b:RR=>s.u τ ((x+a • single j (1:RR)) +b • single j (1:RR))) 0) 0 - (q9 R x:CC)*sR (qv ψ j (τ - t) x)*s.u τ x)) - cI*((q9 R x:CC)*sR (q3 ψ (τ - t) x) *(‖s.u τ x‖^4*s.u τ x)):=λ x=>by
  rw[Q x,n x,wJ D x];have V:(q9 R x:CC)*(-cI*∑ j,sR (qv ψ j (τ - t) x))*s.u τ x +(q9 R x:CC)*sR (q3 ψ (τ - t) x) *(cI*∑ j,deriv (λ a:RR=>deriv (λ b:RR=>s.u τ ((x+a • single j (1:RR)) +b • single j (1:RR))) 0) 0) = cI*∑ j,(g x*deriv (λ a:RR=>deriv (λ b:RR=>s.u τ ((x+a • single j (1:RR)) +b • single j (1:RR))) 0) 0 - (q9 R x:CC)*sR (qv ψ j (τ - t) x)*s.u τ x):=by simp only[g,cP,bR,Finset.sum_sub_distrib,mul_sub];rw[<- fSA,<- Finset.sum_sub_distrib];refine bf rfl λ j _=>by ring
  linear_combination V
 have P:∀ j:F3,Continuous (λ x=>qv ψ j (τ - t) x):=λ j=>by
  let r:SW R3 CC:=𝓕 ψ;have N:Integrable (λ d:R3=>(4*π^2)*(‖d‖^2*‖(r:R3->CC) d‖)) vl:=(r.integrable_pow_mul vl 2).const_mul (4*π^2);refine continuous_of_dominated (bound:=λ d=>(4*π^2)*(‖d‖^2*‖(r:R3->CC) d‖)) ?_ ?_ N ?_
  ·intro x
   have A:Continuous (λ d:R3=>(((-(4*π^2*(d j)^2):RR):CC))):=aa.comp ((cC.mul ((bH 2 _ j).pow 2)).neg);exact ((ag.comp (aQ.inner cC)).smul ((A.mul (qd (τ - t))).mul r.cn)).aM
  ·intro x
   exact oF λ d=>by
    simp only[aH,nM,qb,qe,cw,cv,norm_real,norm_eq_abs,abs_neg];rw[aO (by positivity),ca];have H:(d j)^2<=‖d‖^2:=by
     have h1:|d j|<=‖d‖:=by simpa [norm_eq_abs] using bI (p:=2) d j
     nlinarith [cs (d j),aN (d j),nN d]
    exact mL (mR H (nN _)) P0
  ·exact oF λ d=>(ag.comp (cC.inner aQ)).smul cC
 have L:∀ (f0:R3->CC),ContDiff RR 2 f0->∀ (j:F3) (x:R3),deriv (λ a:RR=>deriv (λ b:RR=>f0 ((x+a • single j (1:RR)) +b • single j (1:RR))) 0) 0 = fderiv RR (λ y=>fderiv RR f0 y (single j (1:RR))) x (single j (1:RR)):=λ f0 hf0 j x=>by
   set v:R3:=single j (1:RR);have I:∀ y:R3,deriv (λ b:RR=>f0 (y+b • v)) 0=fderiv RR f0 y v:=λ y=>by
    have w:HasDerivAt (λ b:ℝ=>y+b • v) v 0:=by simpa using (cz (0:ℝ)).smul_const v |>.const_add y
    have e:HasFDerivAt f0 (fderiv ℝ f0 y) (y+(0:ℝ) • v):=by rw[zero_smul,cu];exact (hf0.differentiable (by norm_num) y).hasFDerivAt
    exact (e.comp_hasDerivAt 0 w).deriv
   simp_rw [I];have w:HasDerivAt (λ a:ℝ=>x+a • v) v 0:=by simpa using (cz (0:ℝ)).smul_const v |>.const_add x
   have M:=qf hf0 v;have e:HasFDerivAt (λ y=>fderiv ℝ f0 y v) (fderiv ℝ (λ y=>fderiv ℝ f0 y v) x) (x+(0:ℝ) • v):=by rw[zero_smul,cu];exact (M.differentiable (by simp) x).hasFDerivAt
   exact (e.comp_hasDerivAt 0 w).deriv
 have J:∀ j:F3,Integrable (λ x:R3=>g x*deriv (λ a:RR=>deriv (λ b:RR=>s.u τ ((x+a • single j (1:RR)) +b • single j (1:RR))) 0) 0) vl:=λ j=>by simp_rw [L (s.u τ) D j];exact (C.cn.mul (((qf D _).continuous_fderiv (by simp)).clm_apply cC)).iC F.mul_right
 have E:∀ j:F3,Integrable (λ x:R3=>(q9 R x:CC)*sR (qv ψ j (τ - t) x)*s.u τ x) vl:=λ j=>(((aa.comp (qr R).cn).mul (af.comp (P j))).mul G).iC ((((wc hR).comp_left bq).mul_right).mul_right);have U:Integrable (λ x:R3=>(q9 R x:CC)*sR (q3 ψ (τ - t) x)*(‖s.u τ x‖^4*s.u τ x)) vl:=(C.cn.mul (((aa.comp G.norm).pow 4).mul G)).iC F.mul_right;have Y:Integrable (λ x:R3=>∑ j,(g x*deriv (λ a:RR=>deriv (λ b:RR=>s.u τ ((x+a • single j (1:RR)) +b • single j (1:RR))) 0) 0-(q9 R x:CC)*sR (qv ψ j (τ - t) x)*s.u τ x)) vl:=bk _ λ j _=>(J j).sub (E j);rw[aU (oF h8),iS (Y.const_mul cI) (U.const_mul cI),b1,b1];have Z:∫ x,∑ j,(g x*deriv (λ a:RR=>deriv (λ b:RR=>s.u τ ((x+a • single j (1:RR)) +b • single j (1:RR))) 0) 0-(q9 R x:CC)*sR (qv ψ j (τ - t) x)*s.u τ x) = ∑ j,∫ x,(g x*deriv (λ a:RR=>deriv (λ b:RR=>s.u τ ((x+a • single j (1:RR)) +b • single j (1:RR))) 0) 0 - (q9 R x:CC)*sR (qv ψ j (τ - t) x)*s.u τ x):=bl fU λ j _=>(J j).sub (E j);rw[Z];congr 2;refine bf rfl λ j _=>?_;rw[iS (J j) (E j),v2 C F D j];set v:R3:=single j (1:ℝ);have h:∀ y:R3,HasDerivAt (λ b:RR=>(q9 R (y+b • v):CC)) ((qz R j y:RR):CC) 0:=λ y=>by
  have w:HasDerivAt (λ b:ℝ=>y+b • v) v 0:=by simpa using (cz (0:ℝ)).smul_const v |>.const_add y
  have e:HasFDerivAt (q9 R) (fderiv ℝ (q9 R) y) (y+(0:ℝ) • v):=by rw[zero_smul,cu];exact ((qr R).differentiable (by norm_num) y).hasFDerivAt
  have B:=e.comp_hasDerivAt 0 w;have q:fderiv ℝ (q9 R) y v=qz R j y:=(zj R j y).symm;rw[q] at B;exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 B
 have S:∀ y:R3,deriv (λ b:RR=>g (y+b • v)) 0=(qz R j y:CC)*sR (q3 ψ (τ - t) y) +(q9 R y:CC)*sR (q4 ψ j (τ - t) y):=λ y=>by
  have c:HasDerivAt (λ b:RR=>sR (q3 ψ (τ - t) (y+b • v))) (sR (q4 ψ j (τ - t) y)) 0:=Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (wk ψ j (τ - t) y);have q:=((h y).mul c).deriv;change deriv (λ b:ℝ=>g (y+b • v)) 0=_ at q;simpa only [zero_smul,cu] using q
 have T:∀ x:R3,deriv (λ a:RR=>deriv (λ b:RR=>g ((x+a • v)+b • v)) 0) 0=(we R j x:CC)*sR (q3 ψ (τ - t) x) +2*(qz R j x:CC)*sR (q4 ψ j (τ - t) x) +(q9 R x:CC)*sR (qv ψ j (τ - t) x):=λ x=>by
  simp_rw [S];have k:HasDerivAt (λ a:RR=>(qz R j (x+a • v):CC)) (we R j x:CC) 0:=by
   have w:HasDerivAt (λ a:ℝ=>x+a • v) v 0:=by simpa using (cz (0:ℝ)).smul_const v |>.const_add x
   have e:HasFDerivAt (qz R j) (fderiv ℝ (qz R j) x) (x+(0:ℝ) • v):=by rw[zero_smul,cu];exact ((wv R j).differentiable (by simp) x).hasFDerivAt
   have B:=e.comp_hasDerivAt 0 w;have q:fderiv ℝ (qz R j) x v=we R j x:=(zi R j x).symm;rw[q] at B;exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 B
  have c:HasDerivAt (λ a:RR=>sR (q3 ψ (τ - t) (x+a • v))) (sR (q4 ψ j (τ - t) x)) 0:=Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (wk ψ j (τ - t) x);have m:HasDerivAt (λ a:RR=>sR (q4 ψ j (τ - t) (x+a • v))) (sR (qv ψ j (τ - t) x)) 0:=Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (wO ψ j (τ - t) x);have q:=((k.mul c).add ((h x).mul m)).deriv;change deriv (λ a:ℝ=>(qz R j (x+a • v):CC)*sR (q3 ψ (τ - t) (x+a • v)) +(q9 R (x+a • v):CC)*sR (q4 ψ j (τ - t) (x+a • v))) 0=_ at q;rw[q];simp only[zero_smul,cu];ring
 have X:Integrable (λ x:R3=>deriv (λ a:RR=>deriv (λ b:RR=>g ((x+a • v)+b • v)) 0) 0*s.u τ x) vl:=by dsimp only [v];simp_rw [L g C j];exact ((((qf C _).continuous_fderiv (by simp)).clm_apply cC).mul G).iC ((qg (qg F _) _).mul_right)
 rw[<- iS X (E j)];refine aU (oF λ x=>?_);dsimp only;rw[T x];ring
lemma vh {l:RR} (s:a0 l) (k:SW R3 CC) {t:RR} (m:t∈Icc (-l) l) {R:RR} (n:0<R):wl s k t R t-wl s k t R 0 = cI*(∫ τ in (0:RR)..t,wo s k t R τ) - cI*(∫ τ in (0:RR)..t,wP s k t R τ):=by
 have b:(0:RR)∈Icc (-l) l:=⟨by linarith [m.1,m.2],by linarith [m.1,m.2]⟩;have g:=zJ s k t n;have d:IntervalIntegrable (wo s k t R) vl 0 t:=((wN s k t n).mono (c6 b m)).intervalIntegrable;have c:IntervalIntegrable (wP s k t R) vl 0 t:=((wU s k t n).mono (c6 b m)).intervalIntegrable;have e:∀ τ∈Ioo (-l) l,HasDerivAt (wl s k t R) (cI*wo s k t R τ - cI*wP s k t R τ) τ:=λ τ hτ=>by rw[<- v4 s k t n (Ioo_subset_Icc_self hτ)];exact zm s k t n hτ
 have h:∫ τ in (0:RR)..t,(cI*wo s k t R τ - cI*wP s k t R τ) = wl s k t R t-wl s k t R 0:=by
  rcases le_total 0 t with a | a
  ·exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le a (g.mono (Icc_subset_Icc b.1 m.2)) (λ τ hτ=>e τ ⟨by linarith [hτ.1,m.1,m.2],by linarith [hτ.2,m.2]⟩) ((d.const_mul cI).sub (c.const_mul cI))
  ·rw[iIS]
   have j:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le a (g.mono (Icc_subset_Icc m.1 b.2)) (λ τ hτ=>e τ ⟨by linarith [hτ.1,m.1],by linarith [hτ.2,m.1,m.2]⟩) (((d.const_mul cI).sub (c.const_mul cI)).symm);rw[j];ring
 rw[<- h,intervalIntegral.integral_sub (d.const_mul cI) (c.const_mul cI),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
lemma zr {l:RR} (s:a0 l) (j:SW R3 CC) (t:RR) {h:RR} (k:h∈Icc (-l) l):Tendsto (λ n:ℕ=>wl s j t ((n:RR)+1) h) atTop (𝓝 (inner CC (q0 (h-t) (j.toLp 2 vl)) (wZ s h))):=by
 unfold wl;have g:inner CC (q0 (h-t) (j.toLp 2 vl)) (wZ s h) = ∫ x,sR (q3 j (h-t) x)*s.u h x:=by rw[L2.inner_def];refine aU ?_;filter_upwards [qO j (h-t),vk s k] with x b e;rw[b,e,RCLike.inner_apply,ce]
 rw[g];have d:Integrable (λ x:R3=>‖q3 j (h-t) x‖*‖s.u h x‖) vl:=((bz (q0 (h-t) (j.toLp 2 vl))).ae_eq (qO j (h-t))).norm.integrable_mul (wT s k).norm;refine bM (λ x=>‖q3 j (h-t) x‖*‖s.u h x‖) (λ n=>by
   obtain ⟨f,c⟩:=s.schwartz h k;rw[c];have b:Continuous (q3 j (h-t)):=qw j (h-t);exact (((aa.comp (qr ((n:ℝ)+1)).continuous).mul (af.comp b)).mul f.continuous).aestronglyMeasurable)
  d
  (λ n=>oF λ x=>by rw[nM,nM,norm_real,rN (w0 _ _),ah];exact mR (br (nN _) (w3 _ _)) (nN _))
  (oF λ x=>by
   obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine c7.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have a:‖x‖<=(n:RR)+1:=by
    have:(N:RR)<=(n:RR):=by exact_mod_cast hn
    linarith
   dsimp only;rw[qP (by positivity) a,Complex.ofReal_one,cw])
lemma vi {l:RR} (s:a0 l) (A:SW R3 CC) {t:RR} (B:t∈Icc (-l) l):Tendsto (λ n:ℕ=>∫ τ in (0:RR)..t,wP s A t ((n:RR)+1) τ) atTop (𝓝 (inner CC (A.toLp 2 vl) (q0 t (∫ τ in (0:RR)..t,q0 (-τ) (qG s τ))))):=by
 have d:(0:RR)∈Icc (-l) l:=⟨by linarith [B.1,B.2],by linarith [B.1,B.2]⟩;have y:IntervalIntegrable (λ τ=>q0 (-τ) (qG s τ)) vl 0 t:=((qh (w4 s)).mono_set (c6 d B)).intervalIntegrable;have v:inner CC (A.toLp 2 vl) (q0 t (∫ τ in (0:RR)..t,q0 (-τ) (qG s τ))) = ∫ τ in (0:RR)..t,inner CC (q0 (τ - t) (A.toLp 2 vl)) (qG s τ):=by
  have c:inner CC (A.toLp 2 vl) (q0 t (∫ τ in (0:RR)..t,q0 (-τ) (qG s τ))) = innerSL CC (q0 (-t) (A.toLp 2 vl)) (∫ τ in (0:RR)..t,q0 (-τ) (qG s τ)):=by dsimp only [innerSL_apply_apply];rw[wf,neg_neg]
  rw[c,<- (innerSL ℂ (q0 (-t) (A.toLp 2 vl))).intervalIntegral_comp_comm y];refine intervalIntegral.integral_congr λ τ _=>?_;dsimp only [innerSL_apply_apply];rw[<- wf τ,z1,show τ+-t=τ - t by ring]
 rw[v];have w:a3 (λ τ=>‖A.toLp 2 vl‖*‖qG s τ‖) (Icc (-l) l) vl:=(w4 s).norm.const_mul ‖A.toLp 2 vl‖;refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (λ τ=>‖A.toLp 2 vl‖*‖qG s τ‖) (oF λ n=>((wU s A t (by positivity:(0:RR)<(n:RR)+1)).mono (Set.uIoc_subset_uIcc.trans (c6 d B))).aM measurableSet_uIoc) (oF λ n=>oF λ τ hτ=>by
   have a:τ∈Icc (-l) l:=c6 d B (Set.uIoc_subset_uIcc hτ);have b:MemLp (q3 A (τ - t)) 2 vl:=(bz _).ae_eq (qO A (τ - t));have j:MemLp (λ x=>‖s.u τ x‖^4*s.u τ x) 2 vl:=qF s a;have c:‖wP s A t ((n:RR)+1) τ‖ <= ∫ x,‖q3 A (τ - t) x‖*‖‖s.u τ x‖^4*s.u τ x‖:=by refine (aY _).trans (iMN (oF λ _=>nN _) (b.norm.integrable_mul j.norm) (oF λ x=>by dsimp only;rw[nM,nM,norm_real,rN (w0 _ _),ah];exact mR (br (nN _) (w3 _ _)) (nN _)))
   have g:∫ x,‖q3 A (τ - t) x‖*‖‖s.u τ x‖^4*s.u τ x‖ <= ‖A.toLp 2 vl‖*‖qG s τ‖:=by
    have p:Real.HolderConjugate 2 2:=by constructor <;> norm_num
    have h:=MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg p (oF λ _=>nN _) (oF λ _=>nN _) (by rw[ENNReal.ofReal_ofNat];exact b.norm) (by rw[ENNReal.ofReal_ofNat];exact j.norm);simp only[rpow_two] at h;refine h.trans_eq ?_;rw[(wm A (τ - t)).2];have r:∫ x,‖(‖s.u τ x‖^4:CC)*s.u τ x‖^2=‖qG s τ‖^2:=by rw[zZ s a];refine aU (oF λ x=>?_);dsimp only;rw[nM,norm_pow,norm_real,rN (nN _)];ring
    rw[r,<- rpow_natCast ‖A.toLp 2 vl‖ 2,<- rpow_natCast ‖qG s τ‖ 2,<- rpow_mul (nN _),<- rpow_mul (nN _)];norm_num
   exact c.trans g)
  (w.mono_set (c6 d B)).intervalIntegrable
  (oF λ τ hτ=>by
   unfold wP;have a:τ∈Icc (-l) l:=c6 d B (Set.uIoc_subset_uIcc hτ);have q:inner CC (q0 (τ - t) (A.toLp 2 vl)) (qG s τ) = ∫ x,sR (q3 A (τ - t) x)*(‖s.u τ x‖^4*s.u τ x):=by rw[L2.inner_def];refine aU ?_;filter_upwards [qO A (τ - t),zN s a] with x c z;rw[c,z,RCLike.inner_apply,ce]
   rw[q];have m:Integrable (λ x:R3=>‖q3 A (τ - t) x‖*‖‖s.u τ x‖^4*s.u τ x‖) vl:=((bz (q0 (τ - t) (A.toLp 2 vl))).ae_eq (qO A (τ - t))).norm.integrable_mul (qF s a).norm;refine bM _ (λ n=>by
     obtain ⟨f,k⟩:=s.schwartz τ a;rw[k];have c:Continuous (q3 A (τ - t)):=qw A (τ - t);exact (((aa.comp (qr ((n:ℝ)+1)).continuous).mul (af.comp c)).mul (((aa.comp f.continuous.norm).pow 4).mul f.continuous)).aestronglyMeasurable)
    m
    (λ n=>oF λ x=>by rw[nM,nM,norm_real,rN (w0 _ _),ah];exact mR (br (nN _) (w3 _ _)) (nN _))
    (oF λ x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine c7.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have e:‖x‖<=(n:RR)+1:=by
      have:(N:RR)<=(n:RR):=by exact_mod_cast hn
      linarith
     dsimp only;rw[qP (by positivity) e,Complex.ofReal_one,cw]))
lemma ze {l:RR} (s:a0 l) (S:SW R3 CC) (t:RR) {M V:RR} (X:0<M) (Y:0<=V) (hj:∀ Q∈Icc (-l) l,∫ x,‖s.u Q x‖^2/(‖x‖^2+1)<=V) (T:∀ (R:RR),0<R->∀ (j:F3) (x:R3),(‖x‖<R\/2*R<‖x‖->qz R j x=0/\we R j x=0) /\ |qz R j x|<=M/R/\|we R j x|<=M/R^2) (U:∀ (j:F3) (σ:RR),Integrable (λ x:R3=>‖q4 S j σ x‖^2) vl) {R:RR} (Z:1<=R) {Q:RR} (W:Q∈Icc (-l) l):‖wo s S t R Q‖ <= ∑ j,(M/R*‖S.toLp 2 vl‖*√(5*V) +2*M*(∫ x in {x:R3 | R<=‖x‖},‖q4 S j (Q-t) x‖^2)^(1/2:RR) *√(5*V)):=by
 have h:0<R:=by linarith only [Z]
 refine (norm_sum_le _ _).trans (ck λ j _=>?_);obtain ⟨f,v⟩:=s.schwartz Q W;have w:a4 (s.u Q) vl:=by rw[v];exact f.continuous.aestronglyMeasurable
 have C:Integrable (λ x:R3=>‖s.u Q x‖^2/(‖x‖^2+1)) vl:=by rw[v];refine (f.memLp 2 vl).norm.integrable_sq.mono' ((f.continuous.norm.pow 2).div ((cN.pow 2).add cC) (λ x=>(by positivity:(0:ℝ)<‖x‖^2+1).ne')).aestronglyMeasurable (oF λ x=>by rw[rN (by positivity)];exact div_le_self (sN _) (by linarith [sN ‖x‖]))
 have b:a4 (q3 S (Q-t)) vl:=(qw S (Q-t)).aM;have H:a4 (q4 S j (Q-t)) vl:=(wn S j (Q-t)).aM;let A:Set R3:={x:R3 | R<=‖x‖/\‖x‖<=2*R};have D:a6 A:=(aC mC cN.measurable).inter (aC cN.measurable mC);have P:eR ‖∫ x,((we R j x:CC)*sR (q3 S (Q-t) x) +2*(qz R j x:CC)*sR (q4 S j (Q-t) x))*s.u Q x‖<=eR (M/R^2)*(∫⁻ x in A,eR (‖q3 S (Q-t) x‖*‖s.u Q x‖)) +eR (2*M/R)*(∫⁻ x in A,eR (‖q4 S j (Q-t) x‖*‖s.u Q x‖)):=by
  have N:Integrable (λ x:R3=>((we R j x:CC)*sR (q3 S (Q-t) x) +2*(qz R j x:CC)*sR (q4 S j (Q-t) x))*s.u Q x) vl:=by
   have I:Continuous (λ x:R3=>((we R j x:CC)*sR (q3 S (Q-t) x) +2*(qz R j x:CC)*sR (q4 S j (Q-t) x))*s.u Q x):=by
    have d:Continuous (q3 S (Q-t)):=qw S (Q-t);have G:Continuous (q4 S j (Q-t)):=wn S j (Q-t);have E:Continuous (s.u Q):=by rw[v];exact f.continuous
    exact (((aa.comp (z9 R j)).mul (af.comp d)).add ((cC.mul (aa.comp (za R j))).mul (af.comp G))).mul E
   refine I.iC (hSC (iCB (0:R3) (2*R)) λ x hx=>?_)
   by_contra hnot
   have r:2*R<‖x‖:=by simpa [mem_closedBall,aT,not_le] using hnot
   have k:=(T R h j x).1 (Or.inr r);exact hx (by dsimp only;rw[k.1,k.2];simp)
  refine (ao (aY _)).trans ?_;have q:AEMeasurable (λ a:R3=>eR (M/R^2) *eR (‖q3 S (Q-t) a‖*‖s.u Q a‖)) (vl.restrict A):=aemeasurable_const.mul ((b.norm.mul w.norm).aE.ennreal_ofReal.mono_measure Measure.restrict_le_self);rw[aX N.norm (oF λ _=>nN _),<- cB _ _ au,<- cB _ _ au,<- lAL q,<- lInd D];refine lM λ x=>?_
  by_cases hx:x∈A
  ·rw[iM hx]
   have g:=T R h j x;have m:‖((we R j x:CC)*sR (q3 S (Q-t) x) +2*(qz R j x:CC)*sR (q4 S j (Q-t) x))*s.u Q x‖<=(M/R^2)*(‖q3 S (Q-t) x‖*‖s.u Q x‖) +(2*M/R)*(‖q4 S j (Q-t) x‖*‖s.u Q x‖):=by
    rw[nM];refine (mR (nA _ _) (nN _)).trans ?_;rw[add_mul,nM,nM,nM,norm_real,norm_real,ah,ah,norm_eq_abs,norm_eq_abs,Complex.norm_ofNat];refine c9 ?_ ?_
    ·rw[ca];exact mR g.2.2 (by positivity)
    ·have y:2*|qz R j x|<=2*M/R:=by
      have:=mL g.2.1 (by norm_num:(0:RR)<=2);linarith [show 2*(M/R)=2*M/R by ring]
     rw[ca (2*|qz R j x|)];exact mR y (by positivity)
   refine (ao m).trans_eq ?_;rw[al (by positivity) (by positivity),aj (p:=M/R^2) (by positivity),aj (p:=2*M/R) (by positivity)]
  ·rw[aR hx]
   have n:‖x‖<R\/2*R<‖x‖:=by simp only[A,Set.mem_ofPred_eq,not_and_or,not_le] at hx;exact hx
   have k:=(T R h j x).1 n;rw[k.1,k.2];simp
 have e:=zb Z b w C;have F:=zb Z H w C;have B:eR (√(5*∫ x,‖s.u Q x‖^2/(‖x‖^2+1)))<=eR (√(5*V)):=ao (b8 (mL (hj Q W) n0));have c:(∫⁻ x in {x:R3 | R<=‖x‖},eR (‖q3 S (Q-t) x‖^2))^(1/2:RR)<=eR ‖S.toLp 2 vl‖:=by
  have y:∫⁻ x in {x:R3 | R<=‖x‖},eR (‖q3 S (Q-t) x‖^2)<=eR (‖S.toLp 2 vl‖^2):=by rw[<- (wm S (Q-t)).2,aX (wm S (Q-t)).1 (oF λ _=>sN _)];exact setLIntegral_le_lintegral _ _
  refine (eL y (by norm_num:(0:ℝ)<=1/2)).trans_eq ?_;rw[am (sN _) (by norm_num),<- rpow_natCast ‖S.toLp 2 vl‖ 2,<- rpow_mul (nN _)];norm_num
 have J:(∫⁻ x in {x:R3 | R<=‖x‖},eR (‖q4 S j (Q-t) x‖^2))^(1/2:RR)=eR ((∫ x in {x:R3 | R<=‖x‖},‖q4 S j (Q-t) x‖^2)^(1/2:RR)):=by rw[<- aX (U j (Q-t)).integrableOn (oF λ _=>sN _),am (iN λ _=>sN _) n0]
 have K:eR (M/R^2)*(∫⁻ x in A,eR (‖q3 S (Q-t) x‖*‖s.u Q x‖))<=eR (M/R*‖S.toLp 2 vl‖*√(5*V)):=by refine (mM' le_rfl e).trans ?_;refine (mM' le_rfl (mM' (mM' c B) le_rfl)).trans_eq ?_;rw[<- aj (by positivity),<- aj (by positivity),<- aj (by positivity)];congr 1;field_simp [h.ne']
 have L:eR (2*M/R)*(∫⁻ x in A,eR (‖q4 S j (Q-t) x‖*‖s.u Q x‖))<=eR (2*M*(∫ x in {x:R3 | R<=‖x‖},‖q4 S j (Q-t) x‖^2)^(1/2:RR) *√(5*V)):=by refine (mM' le_rfl F).trans ?_;rw[J];refine (mM' le_rfl (mM' (mM' le_rfl B) le_rfl)).trans_eq ?_;rw[<- aj (by positivity),<- aj (by positivity),<- aj (by positivity)];congr 1;field_simp [h.ne']
 have z:=P.trans (c9 K L);rw[<- al (by positivity) (by positivity)] at z;exact (ofReal_le_ofReal_iff (by positivity)).mp z
lemma zY {l:RR} (s:a0 l) (H:SW R3 CC) {t:RR} (J:t∈Icc (-l) l):Tendsto (λ n:ℕ=>∫ τ in (0:RR)..t,wo s H t ((n:RR)+1) τ) atTop (𝓝 0):=by
 have v:(0:RR)∈Icc (-l) l:=⟨by linarith [J.1,J.2],by linarith [J.1,J.2]⟩;obtain ⟨M,d,c⟩:=zC;obtain ⟨b,e,u⟩:=zS s
 choose MD1 hMD1_nn hMD1 using λ j:F3=>zn H j
 set p:RR:=fU.sup' ⟨0,f1 0⟩ λ j:F3=>√(MD1 j);set z:RR:=3*(M*‖H.toLp 2 vl‖+2*M*p)*√(5*b);have g:∀ (n:ℕ) (τ:RR),τ∈Icc (-l) l->‖wo s H t ((n:RR)+1) τ‖ <= ∑ j,(M/((n:RR)+1)*‖H.toLp 2 vl‖*√(5*b) +2*M*(∫ x in {x:R3 | (n:RR)+1<=‖x‖},‖q4 H j (τ - t) x‖^2)^(1/2:RR) *√(5*b)):=λ n τ hτ=>ze s H t d e u c (λ j σ=>(hMD1 j σ).1) (by linarith [Nat.cast_nonneg (α:=RR) n]) hτ;have F:(0:ℂ)=∫ G in (0:ℝ)..t,(0:ℂ):=by simp
 rw[F];refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (λ _=>z) (oF λ n=>((wN s H t (by positivity:(0:RR)<(n:RR)+1)).mono (Set.uIoc_subset_uIcc.trans (c6 v J))).aM measurableSet_uIoc) (oF λ n=>oF λ τ hτ=>by
   have a:τ∈Icc (-l) l:=c6 v J (Set.uIoc_subset_uIcc hτ);refine (g n τ a).trans ?_;have C:(1:RR)<=(n:RR)+1:=by linarith [Nat.cast_nonneg (α:=RR) n]
   have D:∑ j,(M/((n:RR)+1)*‖H.toLp 2 vl‖*√(5*b) +2*M*(∫ x in {x:R3 | (n:RR)+1<=‖x‖},‖q4 H j (τ - t) x‖^2)^(1/2:RR) *√(5*b)) <= ∑ _j:F3,((M*‖H.toLp 2 vl‖+2*M*p)*√(5*b)):=by
    refine ck λ j _=>?_;have y:M/((n:RR)+1)<=M:=div_le_self P0 C;have w:(∫ x in {x:R3 | (n:RR)+1<=‖x‖},‖q4 H j (τ - t) x‖^2)^(1/2:RR)<=p:=by
     have r:∫ x in {x:R3 | (n:RR)+1<=‖x‖},‖q4 H j (τ - t) x‖^2<=MD1 j:=by rw[<- (hMD1 j (τ - t)).2];exact setIntegral_le_integral (hMD1 j (τ - t)).1 (oF λ _=>sN _)
     have m:=ax (iN λ _=>sN _) r (by norm_num:(0:ℝ)<=1/2);rw[<- bS (MD1 j)] at m;exact m.trans (fLS (λ k:Fin 3=>√(MD1 k)) (f1 j))
    have hA:M/((n:RR)+1)*‖H.toLp 2 vl‖<=M*‖H.toLp 2 vl‖:=mR y (nN _);have hB:2*M*(∫ x in {x:R3 | (n:RR)+1<=‖x‖},‖q4 H j (τ - t) x‖^2)^(1/2:RR) <= 2*M*p:=mL w P0;have hC:0<=√(5*b):=b6 _;nlinarith
   exact D.trans_eq (by simp[z];ring))
  intervalIntegrable_const
  (oF λ τ hτ=>by
   have a:τ∈Icc (-l) l:=c6 v J (Set.uIoc_subset_uIcc hτ);rw[tendsto_zero_iff_norm_tendsto_zero];refine squeeze_zero (λ _=>nN _) (λ n=>g n τ a) ?_;have B:(0:ℝ)=∑ _j:Fin 3,(0:ℝ):=by simp
   rw[B];refine tendsto_finsetSum _ λ j _=>?_;have y:Tendsto (λ n:ℕ=>M/((n:RR)+1)*‖H.toLp 2 vl‖*√(5*b)) atTop (𝓝 0):=by
    have h:=tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M*‖H.toLp 2 vl‖*√(5*b));rw[ci] at h;exact h.congr λ n=>by ring
   have A:Tendsto (λ n:ℕ=>∫ x in {x:R3 | (n:RR)+1<=‖x‖},‖q4 H j (τ - t) x‖^2) atTop (𝓝 0):=by
    have h0':(0:ℝ)=∫ _x:R3,(0:ℝ):=(by simp);rw[h0'];have E:(λ n:ℕ=>∫ x in {x:R3 | (n:RR)+1<=‖x‖},‖q4 H j (τ - t) x‖^2)=λ n:ℕ=>∫ x,({x:R3 | (n:RR)+1<=‖x‖}).indicator (λ x=>‖q4 H j (τ - t) x‖^2) x:=by ext n;rw[aV (aC mC cN.measurable)]
    rw[E];refine bM (λ x=>‖q4 H j (τ - t) x‖^2) (λ n=>(hMD1 j (τ - t)).1.aM.indicator (aC mC cN.measurable)) (hMD1 j (τ - t)).1 (λ n=>oF λ x=>by
      rw[rN (Set.indicator_nonneg (λ _ _=>sN _) _)];exact Set.indicator_le_self' (λ _ _=>sN _) x)
     (oF λ x=>by
      obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine c7.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have q:‖x‖<(n:RR)+1:=by
       have:(N:RR)<=(n:RR):=by exact_mod_cast hn
       linarith
      dsimp only;exact (aR (by simp[not_le.mpr q]) _).symm)
   have w:Tendsto (λ n:ℕ=>2*M *(∫ x in {x:R3 | (n:RR)+1<=‖x‖},‖q4 H j (τ - t) x‖^2)^(1/2:RR) *√(5*b)) atTop (𝓝 0):=by
    have m:Tendsto (λ n:ℕ=>(∫ x in {x:R3 | (n:RR)+1<=‖x‖},‖q4 H j (τ - t) x‖^2)^(1/2:RR)) atTop (𝓝 0):=by
     have:=(rCS.tendsto 0).comp A;rw[bX] at this;exact this.congr λ n=>by dsimp only [Function.comp_apply];rw[bS]
    have h:=m.const_mul (2*M*√(5*b));rw[ci] at h;exact h.congr λ n=>by ring
   simpa using y.add w)
lemma vH {l:RR} (s:a0 l) (h:SW R3 CC) {t:RR} (j:t∈Icc (-l) l):inner CC (h.toLp 2 vl) (wZ s t) = inner CC (h.toLp 2 vl) (q0 t (wZ s 0)-cI • q0 t (∫ τ in (0:RR)..t,q0 (-τ) (qG s τ))):=by
 have d:(0:RR)∈Icc (-l) l:=⟨by linarith [j.1,j.2],by linarith [j.1,j.2]⟩;have e:Tendsto (λ n:ℕ=>wl s h t ((n:RR)+1) t-wl s h t ((n:RR)+1) 0) atTop (𝓝 (inner CC (h.toLp 2 vl) (wZ s t)-inner CC (h.toLp 2 vl) (q0 t (wZ s 0)))):=by
  have a:=zr s h t j;have c:=zr s h t d;rw[cx,vC] at a;rw[zero_sub,wf,neg_neg] at c;exact a.sub c
 have g:Tendsto (λ n:ℕ=>wl s h t ((n:RR)+1) t-wl s h t ((n:RR)+1) 0) atTop (𝓝 (-cI*inner CC (h.toLp 2 vl) (q0 t (∫ τ in (0:RR)..t,q0 (-τ) (qG s τ))))):=by
  have a:=((zY s h j).const_mul cI).sub ((vi s h j).const_mul cI);simp only[ci,zero_sub,<- nMl] at a;exact a.congr λ n=>(vh s h j (by positivity)).symm
 have b:=tendsto_nhds_unique e g;rw[inner_sub_right,inner_smul_right]
 linear_combination b
lemma v0 {l:RR} (s:a0 l) {t:RR} (g:t∈Icc (-l) l):wZ s t=q0 t (wZ s 0) - cI • q0 t (∫ τ in (0:RR)..t,q0 (-τ) (qG s τ)):=by
 set a:L2R3:=q0 t (wZ s 0) - cI • q0 t (∫ τ in (0:RR)..t,q0 (-τ) (qG s τ))
 suffices h0:wZ s t-a=0 from sub_eq_zero.mp h0
 rw[<- inner_self_eq_zero (𝕜:=ℂ)];have d:DenseRange (SchwartzMap.toLpCLM RR CC 2 (vl:Measure R3)):=SchwartzMap.denseRange_toLpCLM n0;have e:∀ b:SW R3 CC,inner CC (b.toLp 2 vl) (wZ s t-a)=0:=λ b=>by rw[inner_sub_right,vH s b g,cx]
 have c:Continuous (λ v:L2R3=>inner CC v (wZ s t-a)):=aQ.inner cC;exact cj (d.equalizer c cC (funext e)) (wZ s t-a)
lemma zX {l:RR} (s:a0 l) {t₀ t:RR} (n:t₀∈Icc (-l) l) (p:t∈Icc (-l) l):wZ s t=q0 (t-t₀) (wZ s t₀) - cI • q0 t (∫ τ in t₀..t,q0 (-τ) (qG s τ)):=by
 have m:=v0 s p;have e:=congr_arg (q0 (t-t₀)) (v0 s n);simp only[map_sub,map_smul,z1,sub_add_cancel] at e;have g:a3 (λ τ=>q0 (-τ) (qG s τ)) (Icc (-l) l) vl:=qh (w4 s);have h:(0:RR)∈Icc (-l) l:=⟨by linarith [p.1,p.2],by linarith [p.1,p.2]⟩;have hii':∀ a b:RR,a∈Icc (-l) l->b∈Icc (-l) l->IntervalIntegrable (λ τ=>q0 (-τ) (qG s τ)) vl a b:=λ a b ha hb=>by
  rcases le_total a b with d | c
  ·exact (intervalIntegrable_iff_integrableOn_Icc_of_le d).mpr (g.mono_set (Icc_subset_Icc ha.1 hb.2))
  ·exact ((intervalIntegrable_iff_integrableOn_Icc_of_le c).mpr (g.mono_set (Icc_subset_Icc hb.1 ha.2))).symm
 have j:=intervalIntegral.integral_add_adjacent_intervals (hii' 0 t₀ h n) (hii' t₀ t n p);have k:(∫ τ in (0:RR)..t,q0 (-τ) (qG s τ))-(∫ τ in (0:RR)..t₀,q0 (-τ) (qG s τ)) = ∫ τ in t₀..t,q0 (-τ) (qG s τ):=(eq_sub_of_add_eq' j).symm
 calc wZ s t
   = q0 (t-t₀) (wZ s t₀)+(wZ s t-q0 (t-t₀) (wZ s t₀)):=by abel
  _=q0 (t-t₀) (wZ s t₀) -
     cI • q0 t ((∫ τ in (0:RR)..t,q0 (-τ) (qG s τ)) -
      (∫ τ in (0:RR)..t₀,q0 (-τ) (qG s τ))):=by
    rw[m,e,map_sub,smul_sub];abel
  _=q0 (t-t₀) (wZ s t₀) -
     cI • q0 t (∫ τ in t₀..t,q0 (-τ) (qG s τ)):=by rw[k]
lemma v5 {l:RR} (s:a0 l) {a t:RR} (d:a∈Icc (-l) l) (c:t∈Icc (-l) l) (b:a<=t):wZ s t=q0 (t-a) (wZ s a) - cI • q0 t (∫ τ in Ioc a t,q0 (-τ) (qG s τ)):=by rw[zX s d c,iIOL b]
lemma qJ (m:R3->CC) {C:RR} (b:a4 m vl) (c:∀ ξ:R3,‖m ξ‖<=C) (f:L2R3):MemLp (λ ξ=>m ξ*(f:R3->CC) ξ) 2 vl:=by
  have a:0<=max C 0:=be _ _;refine ((bz f).norm.const_mul (max C 0)).mono' (b.mul (bz f).aestronglyMeasurable) (oF λ ξ=>?_);rw[nM];exact mR ((c ξ).trans (bd _ _)) (nN _)
def vu (m:R3->CC) {C:RR} (n:a4 m vl) (p:∀ ξ:R3,‖m ξ‖<=C):L2R3 →L[CC] L2R3:=
  LinearMap.mkContinuous
    { toFun:=λ f=>(qJ m n p f).toLp (λ ξ=>m ξ*(f:R3->CC) ξ)
      map_add':=λ f g=>by
        apply Lp.ext
        filter_upwards [(qJ m n p (f+g)).coeFn_toLp,(qJ m n p f).coeFn_toLp,(qJ m n p g).coeFn_toLp,lCA' f g,lCA' ((qJ m n p f).toLp _) ((qJ m n p g).toLp _)]
          with ξ k j h d h5
        rw[k,h5,cg,j,h,d,cg];ring
      map_smul':=λ c f=>by apply Lp.ext;filter_upwards [(qJ m n p (c • f)).coeFn_toLp,(qJ m n p f).coeFn_toLp,cy c f,cy c ((qJ m n p f).toLp _)] with ξ k j h d;simp only[RingHom.id_apply] at d ⊢;rw[k,d,pSm,j,h,pSm,aG,aG];ring }
    (max C 0)
    (λ f=>by
      have a:0<=max C 0:=be _ _;dsimp only [LinearMap.coe_mk,AddHom.coe_mk];rw[bA,bA];have e:eLpNorm ((qJ m n p f).toLp (λ ξ=>m ξ*(f:R3->CC) ξ):R3->CC) 2 vl<=eR (max C 0)*eLpNorm (f:R3->CC) 2 vl:=by
        rw[bG (qJ m n p f).coeFn_toLp]
        calc eLpNorm (λ ξ=>m ξ*(f:R3->CC) ξ) 2 vl
            <= eLpNorm (λ ξ=>(max C 0:RR) • (f:R3->CC) ξ) 2 vl:=
              eLpNorm_mono_ae (oF λ ξ=>by
                rw[nM,cd,rN a]
                exact mR ((p ξ).trans (bd _ _)) (nN _))
          _=eR (max C 0)*eLpNorm (f:R3->CC) 2 vl:=by
              have b:=eLpNorm_const_smul (max C 0) (f:R3->CC) 2 vl
              rw[eRe a] at b;exact b
      calc (eLpNorm _ 2 vl).toReal
          <= (eR (max C 0)*eLpNorm (f:R3->CC) 2 vl).toReal:=
            eTm (ENNReal.mul_ne_top au (Lp.eLpNorm_ne_top f)) e
        _=max C 0*(eLpNorm (f:R3->ℂ) 2 vl).toReal:=by rw[eTM,ap a])
lemma wB (m:R3->CC) {C:RR} (a:a4 m vl) (b:∀ ξ:R3,‖m ξ‖<=C) (f:L2R3):((vu m a b f:L2R3):R3->CC) =ᵐ[vl] λ ξ=>m ξ*(f:R3->CC) ξ:=
  (qJ m a b f).coeFn_toLp
def qR (m:R3->CC) {C:RR} (a:a4 m vl) (b:∀ ξ:R3,‖m ξ‖<=C):L2R3 →L[CC] L2R3:=
  ((FT).symm.toLinearIsometry.toContinuousLinearMap.comp (vu m a b)).comp (FT).toLinearIsometry.toContinuousLinearMap
lemma qU (m:R3->CC) {C:RR} (a:a4 m vl) (b:∀ ξ:R3,‖m ξ‖<=C) (f:L2R3):qR m a b f = (FT).symm (vu m a b (FT f)):=rfl
lemma qp (m:R3->CC) {C:RR} (e:a4 m vl) (g:∀ ξ:R3,‖m ξ‖<=C) (t:RR) (f:L2R3):qR m e g (q0 t f)=q0 t (qR m e g f):=by rw[qU,qU];change (FT).symm (vu m e g ((FT) ((FT).symm (qa t (FT f))))) = (FT).symm (qa t ((FT) ((FT).symm (vu m e g (FT f)))));simp only[LinearIsometryEquiv.apply_symm_apply];congr 1;apply Lp.ext;filter_upwards [wB m e g _,wB m e g _,qn t _,qn t _] with ξ d c b a;rw[d,a,b,c];ring
lemma qH (m:R3->CC) {C:RR} (n:a4 m vl) (p:∀ ξ:R3,‖m ξ‖<=C) (f:SW R3 CC):((qR m n p (f.toLp 2 vl):L2R3):R3->CC) =ᵐ[vl] fourierInv (λ ξ=>m ξ*fourier (f:R3->CC) ξ):=by
  set a:SW R3 CC:=fourier f;have d:0<=max C 0:=be _ _;have c:MemLp (λ ξ=>m ξ*(a:R3->CC) ξ) 2 vl:=by refine ((a.memLp 2 vl).norm.const_mul (max C 0)).mono' (n.mul a.continuous.aestronglyMeasurable) (oF λ ξ=>?_);rw[nM];exact mR ((p ξ).trans (bd _ _)) (nN _)
  have h:Integrable (λ ξ=>m ξ*(a:R3->CC) ξ) vl:=by refine (a.integrable.norm.const_mul (max C 0)).mono' (n.mul a.continuous.aestronglyMeasurable) (oF λ ξ=>?_);rw[nM];exact mR ((p ξ).trans (bd _ _)) (nN _)
  have g:qR m n p (f.toLp 2 vl)=(FT).symm (c.toLp (λ ξ=>m ξ*(a:R3->CC) ξ)):=by
    rw[qU];congr 1;apply Lp.ext;have e:((FT (f.toLp 2 vl):L2R3):R3->CC) =ᵐ[vl] (a:R3->CC):=by
      have b:=qD f.integrable (f.memLp 2 vl);exact b
    filter_upwards [wB m n p _,c.coeFn_toLp,e] with ξ b k j;rw[b,k,j]
  rw[g];exact qt h c
end WeakDuhamel
end
end OMA.EndpointStrichartz


namespace OMA.Energy3D
noncomputable section
open OMA.CA
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
abbrev R3:=EuclideanSpace RR (F3)
def e3 (j:F3):R3:=eSg j (1:RR)
def pdc (j:F3) (f:C3) (x:R3):CC:=fderiv RR f x (e3 j)
lemma jg (j:F3):‖e3 j‖=1:=by simp[e3,PiLp.norm_single]
lemma wE {F:Type*} [NormedAddCommGroup F] [NormedSpace RR F] {f:R3->F} (a:ContDiff RR ∞ f) (v:R3):ContDiff RR ∞ (λ x=>fderiv RR f x v):=
 (a.fderiv_right (m:=∞) (by simp)).clm_apply dC
lemma kl {l:RR} (s:NLSCritical.LocalSchwartzSolution l) {t:RR} (b:t∈Icc (-l) l):ContDiff RR ∞ (s.u t):=by
 have a:ContDiffOn RR ∞ (Function.uncurry s.u ∘ λ x:R3=>(t,x)) univ:=s.smooth.comp (dC.prodMk dI).contDiffOn (λ x _=>⟨b,mem_univ x⟩);exact contDiffOn_univ.mp a
def sP (j:F3) (f:SW R3 CC):SW R3 CC:=
 SchwartzMap.evalCLM RR R3 CC (e3 j) (SchwartzMap.fderivCLM RR R3 CC f)
lemma schwartz_integrable_pow (f:SW R3 CC) (k:ℕ) (hk:1<=k):Integrable (λ x:R3=>‖f x‖^k) vl:=by
 obtain ⟨C,d⟩:=f.decay' 0 0;have c:Integrable (λ x:R3=>‖f x‖) vl:=f.integrable.norm;refine (c.const_mul (C^(k-1))).mono' (c.aM.pow k) (oF λ x=>?_);have b:‖f x‖<=C:=by change ‖f.toFun x‖<=C;simpa using d x
 rw[rN (bs (nN _) k)];have a:‖f x‖^k=‖f x‖^(k-1)*‖f x‖:=by
  cases k with
  | zero=>omega
  | succ m=>simp[pSc]
 rw[a];exact mR (aS (nN _) b (k-1)) (nN _)
def zQ:R3 ≃ᵐ RR × (RR × RR):=
 ((MeasurableEquiv.toLp 2 (F3->RR)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:F3=>RR) 0)).trans ((MeasurableEquiv.refl RR).prodCongr (MeasurableEquiv.finTwoArrow))
lemma j6:MeasurePreserving zQ (vl:Measure R3) ((vl:Measure RR).prod ((vl:Measure RR).prod (vl:Measure RR))):=
 ((eVP (F3)).trans (volume_preserving_piFinSuccAbove (λ _:F3=>RR) 0)).trans ((MeasurePreserving.id vl).prod (volume_preserving_finTwoArrow RR))
def mkR3 (a b c:RR):R3:=zQ.symm (a,(b,c))
lemma mkR3_coord (a b c:RR):(mkR3 a b c).ofLp 0=a/\(mkR3 a b c).ofLp 1=b/\(mkR3 a b c).ofLp 2=c:=by
 refine ⟨?_,?_,?_⟩
 ·change (Fin.cons a ![b,c]:Fin 3->ℝ) 0=a;simp
 ·change (Fin.cons a ![b,c]:Fin 3->ℝ) 1=b;simp
 ·change (Fin.cons a ![b,c]:Fin 3->ℝ) 2=c;simp
lemma kJ (a b c s:RR):mkR3 (a+s) b c=mkR3 a b c+s • e3 0 /\ mkR3 a (b+s) c=mkR3 a b c+s • e3 1 /\ mkR3 a b (c+s)=mkR3 a b c+s • e3 2:=by
 refine ⟨?_,?_,?_⟩
 ·ext i;fin_cases i <;>
   simp[e3,(mkR3_coord (a+s) b c).1,(mkR3_coord (a+s) b c).2.1,(mkR3_coord (a+s) b c).2.2,(mkR3_coord a b c).1,(mkR3_coord a b c).2.1,(mkR3_coord a b c).2.2]
 ·ext i;fin_cases i <;>
   simp[e3,(mkR3_coord a (b+s) c).1,(mkR3_coord a (b+s) c).2.1,(mkR3_coord a (b+s) c).2.2,(mkR3_coord a b c).1,(mkR3_coord a b c).2.1,(mkR3_coord a b c).2.2]
 ·ext i;fin_cases i <;>
   simp[e3,(mkR3_coord a b (c+s)).1,(mkR3_coord a b (c+s)).2.1,(mkR3_coord a b (c+s)).2.2,(mkR3_coord a b c).1,(mkR3_coord a b c).2.1,(mkR3_coord a b c).2.2]
lemma wW (F:R3->EE) (g:a5 F):∫⁻ x:R3,F x=∫⁻ a:RR,∫⁻ b:RR,∫⁻ c:RR,F (mkR3 a b c):=by rw[<- j6.symm.lintegral_comp_emb zQ.symm.measurableEmbedding F];have d:a5 (λ p:RR × (RR × RR)=>F (zQ.symm p)):=g.comp zQ.symm.measurable;rw[lintegral_prod _ d.aemeasurable];refine lC λ a=>?_;have e:a5 (λ q:RR × RR=>F (zQ.symm (a,q))):=d.comp (mC.prodMk aK);rw[lintegral_prod _ e.aemeasurable];rfl
lemma kf {e:Type*} [MS e] {d:Measure e} {f g:e->EE} (k:AEMeasurable f d) (j:AEMeasurable g d):∫⁻ x,f x^(1/2:RR)*g x^(1/2:RR) ∂d <= (∫⁻ x,f x ∂d)^(1/2:RR)*(∫⁻ x,g x ∂d)^(1/2:RR):=by
 have b:(2:RR).HolderConjugate 2:=⟨n0,n0,n0⟩;have h:=c2 d b (k.pC (1/2:RR)) (j.pC (1/2:RR));have c:∀ a:EE,(a^(1/2:RR))^(2:RR)=a:=λ a=>by rw[<- eRM'];norm_num
 simp_rw [c] at h;exact h
lemma kt {u t s:RR->RR->EE} (x:a5 (Function.uncurry u)) (w:a5 (Function.uncurry t)) (v:a5 (Function.uncurry s)):(∫⁻ a:RR,∫⁻ b:RR,∫⁻ c:RR,u b c^(1/2:RR)*t a c^(1/2:RR)*s a b^(1/2:RR)) <= (∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR) *(∫⁻ a:RR,∫⁻ c:RR,t a c)^(1/2:RR) *(∫⁻ a:RR,∫⁻ b:RR,s a b)^(1/2:RR):=by
 have m:∀ b:RR,a5 (λ c:RR=>u b c):=λ b=>x.comp (mC.prodMk aK);have j:∀ a:RR,a5 (λ c:RR=>t a c):=λ a=>w.comp (mC.prodMk aK);have n:a5 (λ b:RR=>∫⁻ c:RR,u b c):=x.lintegral_prod_right';have k:a5 (λ a:RR=>∫⁻ c:RR,t a c):=w.lintegral_prod_right';have g:∀ a:RR,a5 (λ b:RR=>s a b):=λ a=>v.comp (mC.prodMk aK);have h:a5 (λ a:RR=>∫⁻ b:RR,s a b):=v.lintegral_prod_right';have q:∀ a b:RR,(∫⁻ c:RR,u b c^(1/2:RR)*t a c^(1/2:RR)*s a b^(1/2:RR)) <= s a b^(1/2:RR)*(∫⁻ c:RR,u b c)^(1/2:RR) *(∫⁻ c:RR,t a c)^(1/2:RR):=λ a b=>by
  have d:a5 (λ c:RR=>u b c^(1/2:RR)*t a c^(1/2:RR)):=((m b).pC _).mul ((j a).pC _);have r:(λ c:RR=>u b c^(1/2:RR)*t a c^(1/2:RR)*s a b^(1/2:RR)) = λ c=>s a b^(1/2:RR)*(u b c^(1/2:RR)*t a c^(1/2:RR)):=by funext c;ring
  rw[r,lCM' _ d,ca];exact mM' le_rfl (kf (m b).aE (j a).aE)
 have p:∀ a:RR,(∫⁻ b:RR,∫⁻ c:RR,u b c^(1/2:RR)*t a c^(1/2:RR)*s a b^(1/2:RR)) <= (∫⁻ c:RR,t a c)^(1/2:RR) *(∫⁻ b:RR,s a b)^(1/2:RR) *(∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR):=λ a=>by
  have d:a5 (λ b:RR=>s a b^(1/2:RR)*(∫⁻ c:RR,u b c)^(1/2:RR)):=((g a).pC _).mul (n.pC _)
  calc
   (∫⁻ b:RR,∫⁻ c:RR,
      u b c^(1/2:RR)*t a c^(1/2:RR)*s a b^(1/2:RR))
    <= ∫⁻ b:RR,s a b^(1/2:RR)*(∫⁻ c:RR,u b c)^(1/2:RR) *
      (∫⁻ c:RR,t a c)^(1/2:RR):=lM (q a)
   _=(∫⁻ c:RR,t a c)^(1/2:RR) *
      ∫⁻ b:RR,s a b^(1/2:RR)*(∫⁻ c:RR,u b c)^(1/2:RR):=by
     rw[<- lCM' _ d]
     refine lC λ b=>by ring
   _<=(∫⁻ c:RR,t a c)^(1/2:RR) *
      ((∫⁻ b:RR,s a b)^(1/2:RR) *
       (∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR)):=
     mM' le_rfl (kf (g a).aE n.aE)
   _=(∫⁻ c:RR,t a c)^(1/2:RR) *
      (∫⁻ b:RR,s a b)^(1/2:RR) *
      (∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR):=r0
 have e:a5 (λ a:RR=>(∫⁻ c:RR,t a c)^(1/2:RR)*(∫⁻ b:RR,s a b)^(1/2:RR)):=(k.pC _).mul (h.pC _)
 calc
  (∫⁻ a:RR,∫⁻ b:RR,∫⁻ c:RR,
     u b c^(1/2:RR)*t a c^(1/2:RR)*s a b^(1/2:RR))
   <= ∫⁻ a:RR,(∫⁻ c:RR,t a c)^(1/2:RR) *
     (∫⁻ b:RR,s a b)^(1/2:RR) *
     (∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR):=lM p
  _=(∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR) *
     ∫⁻ a:RR,(∫⁻ c:RR,t a c)^(1/2:RR)*(∫⁻ b:RR,s a b)^(1/2:RR):=by
    rw[<- lCM' _ e]
    refine lC λ a=>by ring
  _<=(∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR) *
     ((∫⁻ a:RR,∫⁻ c:RR,t a c)^(1/2:RR) *
      (∫⁻ a:RR,∫⁻ b:RR,s a b)^(1/2:RR)):=
    mM' le_rfl (kf k.aE h.aE)
  _=(∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR) *
     (∫⁻ a:RR,∫⁻ c:RR,t a c)^(1/2:RR) *
     (∫⁻ a:RR,∫⁻ b:RR,s a b)^(1/2:RR):=r0
lemma wY (f:SW R3 CC) (j:F3) (x:R3):eR (‖f x‖^4) <= ∫⁻ s:RR,eR (4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=by
 have z:ContDiff RR ∞ (f:C3):=f.smooth ⊤;have v:∀ s:RR,HasDerivAt (λ r:RR=>x+r • e3 j) (e3 j) s:=λ s=>by simpa using (hasDerivAt_id s).smul_const (e3 j) |>.const_add x
 have c:∀ s:RR,HasDerivAt (λ r:RR=>‖f (x+r • e3 j)‖^4) (4*‖f (x+s • e3 j)‖^2 *(sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re) s:=λ s=>by
  have t:HasDerivAt (λ r:RR=>f (x+r • e3 j)) (pdc j f (x+s • e3 j)) s:=(z.df (by simp) _).hasFDerivAt.comp_hasDerivAt s (v s);have u:HasDerivAt (λ r:RR=>(f (x+r • e3 j)).re) (pdc j f (x+s • e3 j)).re s:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt s t;have K:HasDerivAt (λ r:RR=>(f (x+r • e3 j)).im) (pdc j f (x+s • e3 j)).im s:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt s t;have B:HasDerivAt (λ r:RR=>‖f (x+r • e3 j)‖^2) (2*(sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re) s:=by
   have N:HasDerivAt (λ r:RR=>(f (x+r • e3 j)).re^2+(f (x+r • e3 j)).im^2) ((2:ℕ)*(f (x+s • e3 j)).re^(2-1)*(pdc j f (x+s • e3 j)).re +(2:ℕ)*(f (x+s • e3 j)).im^(2-1)*(pdc j f (x+s • e3 j)).im) s:=(u.pow 2).add (K.pow 2);have E:(λ r:RR=>‖f (x+r • e3 j)‖^2) = λ r=>(f (x+r • e3 j)).re^2+(f (x+r • e3 j)).im^2:=by ext r;rw[<- Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
   rw[E]
   convert N using 1
   simp[Complex.mul_re,Complex.conj_re,Complex.conj_im];ring
  have L:HasDerivAt (λ r:RR=>(‖f (x+r • e3 j)‖^2)^2) ((2:ℕ)*(‖f (x+s • e3 j)‖^2)^(2-1) *(2*(sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re)) s:=B.pow 2;have w:(λ r:RR=>‖f (x+r • e3 j)‖^4) = λ r=>(‖f (x+r • e3 j)‖^2)^2:=by ext r;ring
  rw[w]
  convert L using 1
  norm_num;ring
 have m:∀ R:RR,0<=R -> eR (‖f x‖^4-‖f (x+(-R) • e3 j)‖^4) <= ∫⁻ s:RR,eR (4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=by
  intro R hR;let g':RR->RR:=λ s=>4*‖f (x+s • e3 j)‖^2*(sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re;have b:Continuous g':=by
   have p:Continuous (λ s:RR=>x+s • e3 j):=cC.add (aQ.smul cC);have G:Continuous (λ s:RR=>f (x+s • e3 j)):=f.cn.comp p;have H:Continuous (λ s:RR=>pdc j f (x+s • e3 j)):=((wE z (e3 j)).cn).comp p;exact (cC.mul (G.norm.pow 2)).mul (Complex.continuous_re.comp ((Complex.conjCLE.cn.comp G).mul H))
  have F:∫ s in (-R)..0,g' s=‖f x‖^4-‖f (x+(-R) • e3 j)‖^4:=by
   have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (λ s _=>c s) (b.intervalIntegrable (-R) 0);simpa only [zero_smul,cu] using h
  have J:∀ s:RR,g' s<=4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖:=λ s=>by
   dsimp only [g'];have u:(sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re <= ‖f (x+s • e3 j)‖*‖pdc j f (x+s • e3 j)‖:=by
    calc
     (sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re
      <= ‖sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)‖:=
       (le_abs_self _).trans (Complex.abs_re_le_norm _)
     _=‖f (x+s • e3 j)‖*‖pdc j f (x+s • e3 j)‖:=by rw[nM,ah]
   calc
    4*‖f (x+s • e3 j)‖^2 *
       (sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re
     <= 4*‖f (x+s • e3 j)‖^2*(‖f (x+s • e3 j)‖*‖pdc j f (x+s • e3 j)‖):=
      mL u P0
    _=4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖:=r0
  have a:Continuous (λ s:RR=>4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=by
   have p:Continuous (λ s:RR=>x+s • e3 j):=cC.add (aQ.smul cC);exact (cC.mul ((f.cn.comp p).norm.pow 3)).mul (((wE z (e3 j)).cn.comp p).norm)
  have k:‖f x‖^4-‖f (x+(-R) • e3 j)‖^4 <= ∫ s in (-R)..0,4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖:=by rw[<- F];exact intervalIntegral.integral_mono_on l0 (b.intervalIntegrable (-R) 0) (a.intervalIntegrable (-R) 0) (λ s _=>J s)
  calc
   eR (‖f x‖^4-‖f (x+(-R) • e3 j)‖^4)
    <= eR (∫ s in (-R)..0,4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=
     ao k
   _=eR (∫ s in Ioc (-R) 0,4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=by rw[iIL (by linarith)]
   _=∫⁻ s in Ioc (-R) 0,eR (4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=
     aX
      (a.integrableOn_Ioc)
      (oF λ _=>by positivity)
   _<=∫⁻ s:RR,eR (4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=
     setLIntegral_le_lintegral _ _
 have d:Tendsto (λ n:ℕ=>‖f (x+(-(n:RR)) • e3 j)‖) atTop (𝓝 0):=by
  obtain ⟨C,P⟩:=f.decay' 1 0;have q:∀ n:ℕ,‖x‖+1<=(n:RR) -> ‖f (x+(-(n:RR)) • e3 j)‖<=C/((n:RR)-‖x‖):=λ n M=>by
   have I:=P (x+(-(n:RR)) • e3 j);have g:(n:RR)-‖x‖<=‖x+(-(n:RR)) • e3 j‖:=by
    have N:(n:RR)=‖(-(n:RR)) • e3 j‖:=by rw[cd,bb,abs_neg,aO (Nat.cast_nonneg n),jg,cv]
    have h2:‖(-(n:RR)) • e3 j‖<=‖x+(-(n:RR)) • e3 j‖+‖x‖:=by
     calc
      ‖(-(n:RR)) • e3 j‖=‖(x+(-(n:RR)) • e3 j)-x‖:=by congr 1;abel
      _<=‖x+(-(n:RR)) • e3 j‖+‖x‖:=nS _ _
    linarith
   have A:0<(n:RR)-‖x‖:=l0;have D:((n:RR)-‖x‖)*‖f (x+(-(n:RR)) • e3 j)‖<=C:=by
    have hdec':‖x+(-(n:RR)) • e3 j‖*‖f (x+(-(n:RR)) • e3 j)‖<=C:=by change ‖x+(-(n:ℝ)) • e3 j‖*‖f.toFun (x+(-(n:ℝ)) • e3 j)‖<=C;simpa only [pow_one,iteratedFDeriv_zero_eq_comp,fCA,LinearIsometryEquiv.norm_map] using I
    calc
     ((n:RR)-‖x‖)*‖f (x+(-(n:RR)) • e3 j)‖
      <= ‖x+(-(n:RR)) • e3 j‖*‖f (x+(-(n:RR)) • e3 j)‖:=
       mR g (nN _)
     _<=C:=hdec'
   exact (le_div_iff₀' A).mpr D
  have y:Tendsto (λ n:ℕ=>C/((n:RR)-‖x‖)) atTop (𝓝 0):=c7.div_atTop (tendsto_natCast_atTop_atTop.atTop_add c7);refine squeeze_zero_norm' ?_ y;filter_upwards [eventually_ge_atTop (Nat.ceil (‖x‖+1))] with n M;rw[rN (nN _)];exact q n (by linarith [Nat.le_ceil (‖x‖+1),Nat.cast_le (α:=RR).mpr M])
 have e:Tendsto (λ n:ℕ=>eR (‖f x‖^4-‖f (x+(-(n:RR)) • e3 j)‖^4)) atTop (𝓝 (eR (‖f x‖^4))):=by
  have L:Tendsto (λ n:ℕ=>‖f x‖^4-‖f (x+(-(n:RR)) • e3 j)‖^4) atTop (𝓝 (‖f x‖^4)):=by simpa using c7.sub (d.pow 4)
  exact ab.continuousAt.tendsto.comp L
 exact le_of_tendsto e (oF λ (n:ℕ)=>m (n:RR) (Nat.cast_nonneg n))
lemma ky (f:SW R3 CC):(∫⁻ x:R3,eR (‖f x‖^6)) <= (∫⁻ x:R3,eR (4*‖f x‖^3*‖pdc 0 f x‖))^(1/2:RR) *(∫⁻ x:R3,eR (4*‖f x‖^3*‖pdc 1 f x‖))^(1/2:RR) *(∫⁻ x:R3,eR (4*‖f x‖^3*‖pdc 2 f x‖))^(1/2:RR):=by
 have H:ContDiff RR ∞ (f:C3):=f.smooth ⊤;let G:F3->R3->EE:=λ j x=>eR (4*‖f x‖^3*‖pdc j f x‖);have d:∀ j:F3,a5 (G j):=λ j=>ab.measurable.comp (((cC.mul (f.cn.norm.pow 3)).mul ((wE H (e3 j)).cn.norm)).measurable);let B:RR->RR->EE:=λ b c=>∫⁻ a:RR,G 0 (mkR3 a b c);let A:RR->RR->EE:=λ a c=>∫⁻ b:RR,G 1 (mkR3 a b c);let z:RR->RR->EE:=λ a b=>∫⁻ c:RR,G 2 (mkR3 a b c);have e:a5 (λ p:RR × (RR × RR)=>mkR3 p.1 p.2.1 p.2.2):=zQ.symm.measurable;have n:a5 (Function.uncurry B):=by
  have D:a5 (λ p:(RR × RR) × RR=>G 0 (mkR3 p.2 p.1.1 p.1.2)):=(d 0).comp (e.comp (aJ.prodMk ((aI.comp aI).prodMk (aJ.comp aI))));exact D.lintegral_prod_right'
 have m:a5 (Function.uncurry A):=by
  have D:a5 (λ p:(RR × RR) × RR=>G 1 (mkR3 p.1.1 p.2 p.1.2)):=(d 1).comp (e.comp ((aI.comp aI).prodMk (aJ.prodMk (aJ.comp aI))));exact D.lintegral_prod_right'
 have k:a5 (Function.uncurry z):=by
  have D:a5 (λ p:(RR × RR) × RR=>G 2 (mkR3 p.1.1 p.1.2 p.2)):=(d 2).comp (e.comp ((aI.comp aI).prodMk ((aJ.comp aI).prodMk aJ)));exact D.lintegral_prod_right'
 have g:∀ a b c:RR,eR (‖f (mkR3 a b c)‖^6) <= B b c^(1/2:RR)*A a c^(1/2:RR)*z a b^(1/2:RR):=λ a b c=>by
  have K:eR (‖f (mkR3 a b c)‖^4)<=B b c:=by
   have h:=wY f 0 (mkR3 a b c);refine h.trans (cL ?_);dsimp only [B,G];have q:∀ s:RR,mkR3 a b c+s • e3 0=mkR3 (a+s) b c:=λ s=>(kJ a b c s).1.symm;simp_rw [q];exact MeasureTheory.lintegral_add_left_eq_self (λ r:RR=>eR (4*‖f (mkR3 r b c)‖^3*‖pdc 0 f (mkR3 r b c)‖)) a
  have J:eR (‖f (mkR3 a b c)‖^4)<=A a c:=by
   have h:=wY f 1 (mkR3 a b c);refine h.trans (cL ?_);dsimp only [A,G];have q:∀ s:RR,mkR3 a b c+s • e3 1=mkR3 a (b+s) c:=λ s=>(kJ a b c s).2.1.symm;simp_rw [q];exact MeasureTheory.lintegral_add_left_eq_self (λ r:RR=>eR (4*‖f (mkR3 a r c)‖^3*‖pdc 1 f (mkR3 a r c)‖)) b
  have I:eR (‖f (mkR3 a b c)‖^4)<=z a b:=by
   have h:=wY f 2 (mkR3 a b c);refine h.trans (cL ?_);dsimp only [z,G];have q:∀ s:RR,mkR3 a b c+s • e3 2=mkR3 a b (c+s):=λ s=>(kJ a b c s).2.2.symm;simp_rw [q];exact MeasureTheory.lintegral_add_left_eq_self (λ r:RR=>eR (4*‖f (mkR3 a b r)‖^3*‖pdc 2 f (mkR3 a b r)‖)) c
  have C:eR (‖f (mkR3 a b c)‖^6) = eR (‖f (mkR3 a b c)‖^4)^(1/2:RR) *eR (‖f (mkR3 a b c)‖^4)^(1/2:RR) *eR (‖f (mkR3 a b c)‖^4)^(1/2:RR):=by
   rw[<- c4 _ _ (by norm_num) (by norm_num),<- c4 _ _ n0 n0,
    show (1/2:RR)+1/2+1/2=3/2 by norm_num,
    am,
    <- bv ‖f (mkR3 a b c)‖ 4,<- bw (nN _)]
   congr 1;rw[<- bv ‖f (mkR3 a b c)‖ 6];congr 1;norm_num
  rw[C];exact mM' (mM' (eL K n0) (eL J n0)) (eL I n0)
 have v:(∫⁻ b:RR,∫⁻ c:RR,B b c)=∫⁻ x:R3,G 0 x:=by rw[wW (G 0) (d 0)];have F:a5 (λ p:(RR × RR) × RR=>G 0 (mkR3 p.1.1 p.1.2 p.2)):=(d 0).comp (e.comp ((aI.comp aI).prodMk ((aJ.comp aI).prodMk aJ)));have E:AEMeasurable (Function.uncurry λ a b:RR=>∫⁻ c:RR,G 0 (mkR3 a b c)) (vl.prod vl):=F.lintegral_prod_right'.aE;rw[aZ E];refine lC λ b=>?_;have w:AEMeasurable (Function.uncurry λ a c:RR=>G 0 (mkR3 a b c)) (vl.prod vl):=((d 0).comp (e.comp (aI.prodMk (mC.prodMk aJ)))).aE;exact (aZ w).symm
 have u:(∫⁻ a:RR,∫⁻ c:RR,A a c)=∫⁻ x:R3,G 1 x:=by rw[wW (G 1) (d 1)];refine lC λ a=>?_;have w:AEMeasurable (Function.uncurry λ b c:RR=>G 1 (mkR3 a b c)) (vl.prod vl):=((d 1).comp (e.comp (mC.prodMk (aI.prodMk aJ)))).aE;exact (aZ w).symm
 have t:(∫⁻ a:RR,∫⁻ b:RR,z a b)=∫⁻ x:R3,G 2 x:=by rw[wW (G 2) (d 2)]
 have y:a5 (λ x:R3=>eR (‖f x‖^6)):=ab.measurable.comp (f.cn.norm.pow 6).measurable;rw[wW (λ x:R3=>eR (‖f x‖^6)) y]
 calc
  (∫⁻ a:RR,∫⁻ b:RR,∫⁻ c:RR,eR (‖f (mkR3 a b c)‖^6))
   <= ∫⁻ a:RR,∫⁻ b:RR,∫⁻ c:RR,
     B b c^(1/2:RR)*A a c^(1/2:RR)*z a b^(1/2:RR):=
    lM λ a=>lM λ b=>lM λ c=>g a b c
  _<=(∫⁻ b:RR,∫⁻ c:RR,B b c)^(1/2:RR) *
    (∫⁻ a:RR,∫⁻ c:RR,A a c)^(1/2:RR) *
    (∫⁻ a:RR,∫⁻ b:RR,z a b)^(1/2:RR):=
    kt n m k
  _=_:=by rw[v,u,t]
lemma sobolev_L6_le_H1 (f:SW R3 CC):∫ x,‖f x‖^6<=4096*(∑ j,∫ x,‖pdc j f x‖^2)^3:=by
 have H:ContDiff RR ∞ (f:C3):=f.smooth ⊤;let G:F3->R3->EE:=λ j x=>eR (4*‖f x‖^3*‖pdc j f x‖);have F:(∫⁻ x:R3,eR (‖f x‖^6)) <= (∫⁻ x:R3,G 0 x)^(1/2:RR) *(∫⁻ x:R3,G 1 x)^(1/2:RR) *(∫⁻ x:R3,G 2 x)^(1/2:RR):=ky f;have t:∀ j:F3,(∫⁻ x:R3,G j x) <= eR 4 *(∫⁻ x:R3,eR (‖f x‖^6))^(1/2:RR) *(∫⁻ x:R3,eR (‖pdc j f x‖^2))^(1/2:RR):=λ j=>by
  have C:∀ x:R3,G j x = eR 4 *(eR (‖f x‖^6)^(1/2:RR)*eR (‖pdc j f x‖^2)^(1/2:RR)):=λ x=>by
   dsimp only [G];rw[am (by positivity) (by norm_num),am,<- aj P0,<- aj P0];congr 1;have M:(‖f x‖^6)^(1/2:RR)=‖f x‖^3:=by rw[<- bv ‖f x‖ 6,<- bw (nN _),<- bv ‖f x‖ 3];congr 1;norm_num
   have L:(‖pdc j f x‖^2)^(1/2:RR)=‖pdc j f x‖:=by rw[<- bv ‖pdc j f x‖ 2,<- bw (nN _)];norm_num
   rw[M,L];ring
  simp_rw [C];rw[cB _ _ au,ca];exact mM' le_rfl (kf (ab.measurable.comp (f.cn.norm.pow 6).measurable).aE (ab.measurable.comp ((wE H (e3 j)).cn.norm.pow 2).measurable).aE)
 have s:Integrable (λ x:R3=>‖f x‖^6) vl:=schwartz_integrable_pow f 6 n0;have r:∀ j:F3,Integrable (λ x:R3=>‖pdc j f x‖^2) vl:=λ j=>schwartz_integrable_pow (sP j f) 2 n0;set c:RR:=∫ x,‖f x‖^6;set D:F3->RR:=λ j=>∫ x,‖pdc j f x‖^2;have b:0<=c:=iN λ _=>by positivity
 have a:∀ j:F3,0<=D j:=λ j=>iN λ _=>by positivity
 have p:∫⁻ x:R3,eR (‖f x‖^6)=eR c:=(aX s (oF λ _=>by positivity)).symm;have z:∀ j:F3,∫⁻ x:R3,eR (‖pdc j f x‖^2)=eR (D j):=λ j=>(aX (r j) (oF λ _=>by positivity)).symm;have d:∀ j:F3,(∫⁻ x:R3,G j x)^(1/2:RR) <= eR (2*c^(1/4:RR)*D j^(1/4:RR)):=λ j=>by
  have h:=eL (t j) (show (0:RR)<=1/2 by norm_num)
  rw[p,z j] at h;refine h.trans (cL ?_);rw[eM _ _ (by norm_num),eM _ _,<- eRM',<- eRM',
   show (1/2:RR)*(1/2)=1/4 by norm_num,
   am,
   am b n0,
   am (a j) n0,
   <- aj P0,<- aj P0]
  congr 1;have K:(4:RR)^(1/2:RR)=2:=by rw[show (4:ℝ)=2^(2:ℝ) by norm_num,<- bw (by norm_num)];norm_num
  rw[K]
 have m:eR c <= eR (8*c^(3/4:RR)*(D 0^(1/4:RR)*D 1^(1/4:RR)*D 2^(1/4:RR))):=by
  rw[<- p]
  calc
   (∫⁻ x:R3,eR (‖f x‖^6))
    <= (∫⁻ x:R3,G 0 x)^(1/2:RR) *
     (∫⁻ x:R3,G 1 x)^(1/2:RR) *
     (∫⁻ x:R3,G 2 x)^(1/2:RR):=F
   _<=eR (2*c^(1/4:RR)*D 0^(1/4:RR)) *
     eR (2*c^(1/4:RR)*D 1^(1/4:RR)) *
     eR (2*c^(1/4:RR)*D 2^(1/4:RR)):=
     mM' (mM' (d 0) (d 1)) (d 2)
   _=_:=by
     rw[<- aj (by positivity),<- aj (by positivity)]
     congr 1
     have E:c^(1/4:RR)*c^(1/4:RR)*c^(1/4:RR)=c^(3/4:RR):=by
      rcases eq_or_lt_of_le b with J | k
      ·rw[<- J];norm_num
      ·rw[<- bU k,<- bU k];norm_num
     calc
      2*c^(1/4:RR)*D 0^(1/4:RR) *
        (2*c^(1/4:RR)*D 1^(1/4:RR)) *
        (2*c^(1/4:RR)*D 2^(1/4:RR))
       = 8*(c^(1/4:RR)*c^(1/4:RR)*c^(1/4:RR)) *
        (D 0^(1/4:RR)*D 1^(1/4:RR)*D 2^(1/4:RR)):=r0
      _=_:=by rw[E]
 have v:c<=8*c^(3/4:RR)*(D 0^(1/4:RR)*D 1^(1/4:RR)*D 2^(1/4:RR)):=by
  have h:=eTm au m;rwa [ap b,ap (by positivity)] at h
 have e:c<=4096*(D 0*D 1*D 2):=by
  rcases eq_or_lt_of_le b with J | k
  ·rw[<- J];positivity
  ·have I:c^(1/4:RR)<=8*(D 0^(1/4:RR)*D 1^(1/4:RR)*D 2^(1/4:RR)):=by
    have A:c^(1/4:RR)*c^(3/4:RR)=c:=by rw[<- bU k];norm_num
    have B:0<c^(3/4:RR):=Real.rpow_pos_of_pos k _;nlinarith [v,A]
   have u:=aS P0 I 4;have g:∀ y:RR,0<=y->(y^(1/4:RR))^4=y:=λ y hy=>by rw[<- bv (y^(1/4:ℝ)) 4,<- bw hy];norm_num
   calc
    c=(c^(1/4:RR))^4:=(g c b).symm
    _<=(8*(D 0^(1/4:RR)*D 1^(1/4:RR)*D 2^(1/4:RR)))^4:=u
    _=4096*((D 0^(1/4:RR))^4*(D 1^(1/4:RR))^4*(D 2^(1/4:RR))^4):=r0
    _=4096*(D 0*D 1*D 2):=by rw[g (D 0) (a 0),g (D 1) (a 1),g (D 2) (a 2)]
 set S:RR:=∑ j,D j;have n:∀ j:F3,D j<=S:=λ j=>fK (λ i _=>a i) (f1 j);have q:D 0*D 1*D 2<=S^3:=by
  have w:0<=S:=bi λ i _=>a i
  calc
   D 0*D 1*D 2<=S*S*S:=
     cl (cl (n 0) (n 1) (a 1) w) (n 2) (a 2) P0
   _=S^3:=r0
 exact e.trans (mL q n0)
lemma lp_norm_sq_eq_integral {F:Type*} [NormedAddCommGroup F] (g:Lp F 2 (vl:Measure R3)):∫ x,‖g x‖^2=‖g‖^2:=by
 have c:Integrable (λ x:R3=>‖g x‖^2) vl:=(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g);have b:∫⁻ x:R3,eR (‖g x‖^2)=eR (∫ x,‖g x‖^2):=(aX c (oF λ _=>by positivity)).symm;have d:eLpNorm g 2 vl=(∫⁻ x:R3,eR (‖g x‖^2))^(1/2:RR):=by rw[eLR (by norm_num) (by norm_num)];congr 1;refine lC λ x=>?_;rw[c1,<- cJ (g x),am,ay]
 have a:‖g‖=(∫ x,‖g x‖^2)^(1/2:RR):=by rw[Lp.norm_def,d,b,am (iN λ _=>sN _) n0,ap P0]
 rw[a,<- bv _ 2,<- bw (iN λ _=>sN _)];norm_num
lemma c0h1_grad_L2_le {l:RR} (s:NLSCritical.LocalSchwartzSolution l) {v:C(RR,R3 →₂[vl] (R3 →L[RR] CC))} (E:∀ t∈Icc (-l) l,∀ᵐ x,fderiv RR (s.u t) x=v t x) {A z:RR} (D:A∈Icc (-l) l) (B:z∈Icc (-l) l) (j:F3):∫ x,‖pdc j (s.u A) x-pdc j (s.u z) x‖^2<=‖v A-v z‖^2:=by
 obtain ⟨b,h⟩:=s.schwartz A D;obtain ⟨a,g⟩:=s.schwartz z B;have d:Integrable (λ x:R3=>‖pdc j (s.u A) x-pdc j (s.u z) x‖^2) vl:=by
  have k:(λ x:R3=>pdc j (s.u A) x-pdc j (s.u z) x) = λ x=>(sP j (b-a)) x:=by
   ext x;have e:(λ y:R3=>(b-a) y)=λ y=>s.u A y-s.u z y:=by ext y;change b y-a y=s.u A y-s.u z y;rw[h,g]
   change pdc j (s.u A) x-pdc j (s.u z) x=fderiv ℝ (λ y=>(b-a) y) x (e3 j);rw[e];have w:=(kl s D).df (by simp) x;have r:=(kl s B).df (by simp) x;rw[fderiv_fun_sub w r];rfl
  have m:(λ x:R3=>‖pdc j (s.u A) x-pdc j (s.u z) x‖^2) = λ x=>‖(sP j (b-a)) x‖^2:=by ext x;rw[cj k x]
  rw[m];exact schwartz_integrable_pow (sP j (b-a)) 2 n0
 have c:Integrable (λ x:R3=>‖(v A-v z) x‖^2) vl:=(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v A-v z))).mp (Lp.memLp (v A-v z));rw[<- lp_norm_sq_eq_integral (v A-v z)];refine iMA d c ?_;filter_upwards [E A D,E z B,lCS (v A) (v z)] with x p n e;have q:‖pdc j (s.u A) x-pdc j (s.u z) x‖<=‖(v A-v z) x‖:=by
  have k:pdc j (s.u A) x-pdc j (s.u z) x=((v A-v z) x) (e3 j):=by dsimp only [pdc];rw[p,n,e,pSA,ContinuousLinearMap.sub_apply]
  rw[k]
  calc
   ‖((v A-v z) x) (e3 j)‖<=‖(v A-v z) x‖*‖e3 j‖:=
     cON _ _
   _=‖(v A-v z) x‖:=by rw[jg,cv]
 exact aS (nN _) q 2
end
end OMA.Energy3D
alias sIP:=OMA.Energy3D.schwartz_integrable_pow
alias sP0:=OMA.Energy3D.sP
namespace OMA.LPToolkit
noncomputable section
open OMA.CA
open MeasureTheory Set Filter Topology FourierTransform NLSCritical
open scoped ENNReal NNReal ContDiff
abbrev R3:=EuclideanSpace RR (F3)
abbrev e3 (j:F3):R3:=eSg j (1:RR)
def qo (a:R3):RR:=Real.smoothTransition ((4-‖a‖^2)/3)
def vV (a:R3):RR:=qo a-qo ((2:RR) • a)
def wC (a:R3):RR:=qo ((2:RR)⁻¹ • a)-qo ((4:RR) • a)
lemma qE (a:R3):0<=qo a:=Real.smoothTransition.nonneg _
lemma qL (a:R3):qo a<=1:=Real.smoothTransition.le_one _
lemma wd {b:R3} (h:‖b‖<=1):qo b=1:=by
 apply Real.smoothTransition.one_of_one_le;have a:‖b‖^2<=1:=by nlinarith [nN b]
 linarith
lemma qM {b:R3} (h:2<=‖b‖):qo b=0:=by
 apply Real.smoothTransition.zero_of_nonpos;have a:4<=‖b‖^2:=by nlinarith [nN b]
 linarith
lemma k9 {b c:R3} (h:‖b‖<=‖c‖):qo c<=qo b:=by apply Real.smoothTransition.monotone;have a:‖b‖^2<=‖c‖^2:=aS (nN b) h 2;linarith
lemma k4 {c d:RR} (b:0<c) (a:c<=d) (e:R3):qo (c⁻¹ • e)<=qo (d⁻¹ • e):=by apply k9;rw[cd,cd,rN (iV (b.trans_le a).le),rN (iV b.le)];exact mR (inv_anti₀ b a) (nN e)
lemma kO (a:R3):0<=vV a:=by
 unfold vV;have h:qo ((2:RR) • a)<=qo a:=by apply k9;rw[cd,Real.norm_ofNat];linarith [nN a]
 linarith
lemma j8 (a:R3):vV a<=1:=by unfold vV;linarith [qL a,qE ((2:RR) • a)]
lemma kH {a:R3} (h:‖a‖<=1/2):vV a=0:=by
 unfold vV;have h1:qo a=1:=wd l0;have h2:qo ((2:RR) • a)=1:=by apply wd;rw[cd,Real.norm_ofNat];linarith
 linarith
lemma kI {a:R3} (h:2<=‖a‖):vV a=0:=by
 unfold vV;have h1:qo a=0:=qM h;have h2:qo ((2:RR) • a)=0:=by apply qM;rw[cd,Real.norm_ofNat];linarith
 linarith
lemma kY {a:R3} (b:1/2<=‖a‖) (c:‖a‖<=2):wC a=1:=by
 unfold wC;have h1:qo ((2:RR)⁻¹ • a)=1:=by apply wd;rw[cd,rN (by positivity)];linarith
 have h2:qo ((4:RR) • a)=0:=by apply qM;rw[cd,Real.norm_ofNat];linarith
 linarith
lemma vT {a:R3} (h:‖a‖<=1/4):wC a=0:=by
 unfold wC;have h1:qo ((2:RR)⁻¹ • a)=1:=by apply wd;rw[cd,rN (by positivity)];linarith
 have h2:qo ((4:RR) • a)=1:=by apply wd;rw[cd,Real.norm_ofNat];linarith
 linarith
lemma kw {a:R3} (h:4<=‖a‖):wC a=0:=by
 unfold wC;have h1:qo ((2:RR)⁻¹ • a)=0:=by apply qM;rw[cd,rN (by positivity)];linarith
 have h2:qo ((4:RR) • a)=0:=by apply qM;rw[cd,Real.norm_ofNat];linarith
 linarith
lemma kG (a:R3):wC a*vV a=vV a:=by
 by_cases hlo:‖a‖<=1/2
 ·rw[kH hlo,ci]
 ·by_cases hhi:2<=‖a‖
  ·rw[kI hhi,ci]
  ·rw[kY (by linarith) (by linarith),cw]
lemma kd:ContDiff RR ∞ (λ a:R3=>‖a‖^2):=by
 have h:(λ a:R3=>‖a‖^2)=λ a=>inner RR a a:=by ext a;exact (real_inner_self_eq_norm_sq a).symm
 rw[h];exact dI.inner RR dI
lemma kD:ContDiff RR ∞ qo:=by unfold qo;exact Real.smoothTransition.contDiff.comp ((dC.sub kd).div_const 3)
lemma ku:a7 qo:=by
 refine hSC (iCB (0:R3) 2) ?_;intro ξ a;rw[Function.mem_support] at a;rw[Metric.mem_closedBall,aT]
 by_contra hlt
 push_neg at hlt;exact a (qM hlt.le)
lemma qI (c:RR):ContDiff RR ∞ (λ a:R3=>qo (c • a)):=
 kD.comp (contDiff_const_smul c)
lemma vY {c:RR} (g:c≠0):a7 (λ e:R3=>qo (c • e)):=by
 refine hSC (iCB (0:R3) (2/|c|)) ?_;intro e b;rw[Function.mem_support] at b;rw[Metric.mem_closedBall,aT]
 by_contra hlt
 push_neg at hlt;have d:2<=‖c • e‖:=by rw[cd,bb];have a:0 < |c|:=abs_pos.mpr g;have:=(dLt a).mp hlt;linarith
 exact b (qM d)
def zM {f:C3} (a:a7 f) (b:ContDiff RR ∞ f):SW R3 CC:=
 a.toSchwartzMap b
def qV:SW R3 CC:=
 zM (ku.comp_left bq) (Complex.ofRealCLM.contDiff.comp kD)
lemma kZ (a:R3):(qV:C3) a=(qo a:CC):=rfl
def qj (M:RR) (a:0<M):SW R3 CC:=
 zM ((vY (inv_ne_zero a.ne')).comp_left bq) (Complex.ofRealCLM.contDiff.comp (qI M⁻¹))
lemma zy (M:RR) (b:0<M) (a:R3):(qj M b:C3) a=(qo (M⁻¹ • a):CC):=rfl
def kR:SW R3 CC:=
 qV-qj (1/2) P0
lemma k6 (a:R3):(kR:C3) a=(vV a:CC):=by simp only[kR,sSA,kZ,zy,co,inv_inv,vV,cOS]
def qN (k:ℤ):SW R3 CC:=
 qj ((2:RR)^k) P0-qj ((2:RR)^(k-1)) P0
lemma vO (k:ℤ) (a:R3):(qN k:C3) a = ((qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a):RR):CC):=by simp only[qN,sSA,zy,cOS]
lemma kp (k:ℤ) (b:R3):(qN k:C3) b=(kR:C3) (((2:RR)^k)⁻¹ • b):=by
 rw[vO,k6,vV];congr 2;rw[smul_smul];congr 1;have a:(2:RR)^(k-1)=(2:RR)^k/2:=by rw[zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_one]
 rw[a];field_simp
def wH:SW R3 CC:=
 qj 2 P0-qj (1/4) P0
lemma vL (a:R3):(wH:C3) a=(wC a:CC):=by simp only[wH,sSA,zy,co,inv_inv,wC,cOS]
def qB (k:ℤ):SW R3 CC:=
 qj ((2:RR)^(k+1)) P0-qj ((2:RR)^(k-2)) P0
lemma zg (k:ℤ) (a:R3):(qB k:C3) a=(wH:C3) (((2:RR)^k)⁻¹ • a):=by
 simp only[qB,sSA,zy,vL,wC,cOS];congr 2
 ·rw[smul_smul];congr 1
  rw[zAd0 (by norm_num:(2:ℝ)≠0),zpow_one];field_simp
 ·rw[smul_smul];congr 1
  rw[zpow_sub₀ (by norm_num:(2:ℝ)≠0),show ((2:ℝ)^(2:ℤ))=4 by norm_num];field_simp
lemma zP (k:ℤ) (a:R3):(qB k:C3) a*(qN k:C3) a=(qN k:C3) a:=by rw[zg,kp,vL,k6,<- cOM,kG]
def wA (j:F3) (a:R3):CC:=
 if ‖a‖<=1/8 then 0
 else (-Complex.I*(a j:CC)/(2*Real.pi*((‖a‖^2:RR):CC)))*(wC a:CC)
lemma vK (j:F3) {a:R3} (h:‖a‖<=1/4):wA j a=0:=by
 unfold wA;split_ifs with h8
 ·rfl
 ·rw[vT h,bq,ci]
lemma ko (j:F3) {a:R3} (h:4<=‖a‖):wA j a=0:=by
 unfold wA;split_ifs with h8
 ·rfl
 ·rw[kw h,bq,ci]
lemma ka (j:F3):ContDiff RR ∞ (wA j):=by
 rw[contDiff_iff_contDiffAt];intro g
 by_cases h:‖g‖<1/4
 ·have b:IsOpen {a:R3 | ‖a‖<1/4}:=isOpen_lt cN cC
  have n:wA j =ᶠ[𝓝 g] (λ _=>(0:CC)):=by filter_upwards [b.mem_nhds h] with a k;exact vK j k.le
  exact (contDiffAt_const (c:=(0:CC))).congr_of_eventuallyEq n
 ·push_neg at h
  have b:IsOpen {a:R3 | 1/8<‖a‖}:=isOpen_lt cC cN;have p:(1/8:RR)<‖g‖:=l0;have n:wA j =ᶠ[𝓝 g] (λ a:R3=>(-Complex.I:CC)*(((a j/(2*Real.pi*‖a‖^2)*wC a:RR):CC))):=by filter_upwards [b.mem_nhds p] with a k;unfold wA;rw[if_neg (not_le.mpr k)];push_cast;ring
  have d:(2*Real.pi*‖g‖^2:RR)≠0:=P0;have e:ContDiff RR ∞ (λ a:R3=>a j):=(EuclideanSpace.proj j:R3 →L[RR] RR).contDiff;have r:ContDiff RR ∞ (λ a:R3=>2*Real.pi*‖a‖^2):=dC.mul kd;have q:ContDiff RR ∞ wC:=(qI (2:RR)⁻¹).sub (qI 4);have m:ContDiffAt RR ∞ (λ a:R3=>a j/(2*Real.pi*‖a‖^2)*wC a) g:=(e.contDiffAt.div r.contDiffAt d).mul q.contDiffAt;have s:ContDiffAt RR ∞ (λ a:R3=>(-Complex.I:CC)*(((a j/(2*Real.pi*‖a‖^2)*wC a:RR):CC))) g:=
   contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp g m)
  exact s.congr_of_eventuallyEq n
lemma zu (j:F3):a7 (wA j):=by
 refine hSC (iCB (0:R3) 4) ?_;intro ξ a;rw[Function.mem_support] at a;rw[Metric.mem_closedBall,aT]
 by_contra hlt;push_neg at hlt
 exact a (ko j hlt.le)
def zI (j:F3):SW R3 CC:=
 zM (zu j) (ka j)
lemma kW (n:R3):∑ j,(zI j:C3) n*(2*Real.pi*Complex.I*(n j:CC)) = (wC n:CC):=by
 by_cases h:‖n‖<=1/4
 ·rw[vT h,bq]
  exact bj λ j _=>by change wA j n*_=0;rw[vK j h,cK]
 ·push_neg at h
  have m:¬ ‖n‖<=1/8:=l0;have a:((‖n‖^2:RR):CC)≠0:=by
   have:(0:RR)<‖n‖^2:=P0
   exact_mod_cast this.ne'
  have c:(2*(Real.pi:CC))≠0:=by
   have:(0:RR)<2*Real.pi:=P0
   exact_mod_cast this.ne'
  have d:∀ j:F3,(zI j:C3) n*(2*Real.pi*Complex.I*(n j:CC)) = (((n j)^2:RR):CC)/((‖n‖^2:RR):CC)*(wC n:CC):=λ j=>by
   change wA j n*_=_;unfold wA;rw[if_neg m];have k:Complex.I*Complex.I=-1:=Complex.I_mul_I;have g:((‖n‖^2:RR):CC)=(‖n‖:CC)^2:=by push_cast;rfl
   have e:(((n j)^2:RR):CC)=(n j:CC)^2:=by push_cast;rfl
   rw[e];field_simp [a,c]
   linear_combination -(n j:CC)^2*(wC n:CC)*k
  simp_rw [d,<- bR,<- Finset.sum_div];have b:∑ j,(((n j)^2:RR):CC)=((‖n‖^2:RR):CC):=by rw[<- Complex.ofReal_sum,EuclideanSpace.norm_sq_eq];congr 1;refine bf rfl λ j _=>by rw[bb,cs]
  rw[b,div_self a,cw]
def sP (j:F3) (f:SW R3 CC):SW R3 CC:=
 SchwartzMap.evalCLM RR R3 CC (e3 j) (SchwartzMap.fderivCLM RR R3 CC f)
lemma zA (j:F3) (f:SW R3 CC) (x:R3):(sP j f:C3) x=fderiv RR (f:C3) x (e3 j):=rfl
lemma zT (j:F3) (f:SW R3 CC) (e:R3):fourier ((sP j f:SW R3 CC):C3) e = (2*Real.pi*Complex.I*(e j:CC))*fourier (f:C3) e:=by
 have b:LineDeriv.lineDerivOp (e3 j) f=sP j f:=rfl;have h:=congr_arg (λ g:SW R3 CC=>g e) (SchwartzMap.fourier_lineDerivOp_eq f (e3 j));rw[b] at h;have d:(fourier (sP j f):SW R3 CC) e = fourier ((sP j f:SW R3 CC):C3) e:=cj (bE (sP j f)) e;have c:(inner ℝ e (e3 j):ℝ)=e j:=by rw[EuclideanSpace.inner_single_right];simp
 have a:Function.HasTemperateGrowth (λ y:R3=>inner RR y (e3 j)):=((innerSL RR).flip (e3 j)).hasTemperateGrowth;rw[<- d,h];simp only[SchwartzMap.smul_apply,aG];rw[sSL a,c,cj (bE f) e,bZ];ring
def qC (m f:SW R3 CC):SW R3 CC:=
 fourierInv (SchwartzMap.smulLeftCLM CC (m:C3) (fourier f))
lemma wI (m f:SW R3 CC) (x:R3):(qC m f:C3) x=fourierInv (λ a:R3=>m a*fourier (f:C3) a) x:=by unfold qC;rw[cj (c8 _) x];refine congr_arg (λ h:C3=>fourierInv h x) (funext λ a=>?_);rw[sSL m.hasTemperateGrowth,aG,cj (bE f) a]
lemma wM (m f:SW R3 CC) (b:R3):fourier (qC m f:C3) b=m b*fourier (f:C3) b:=by
 unfold qC;set g:SW R3 CC:=SchwartzMap.smulLeftCLM CC (m:C3) (fourier f);have a:fourier ((fourierInv g:SW R3 CC):C3) b=g b:=by rw[<- cj (bE (fourierInv g)) b];exact congr_arg (λ h:SW R3 CC=>h b) (FourierTransform.fourier_fourierInv_eq g)
 rw[a];change (SchwartzMap.smulLeftCLM ℂ (m:R3->ℂ) (fourier f)) b=_;rw[sSL m.hasTemperateGrowth,aG,cj (bE f) b]
lemma ja (j:F3) (m f:SW R3 CC):sP j (qC m f)=qC m (sP j f):=by
 refine SchwartzMap.ext λ x=>?_;have d:∀ a:R3,fourier ((sP j (qC m f):SW R3 CC):C3) a = fourier ((qC m (sP j f):SW R3 CC):C3) a:=λ a=>by rw[zT,wM,wM,zT];ring
 have c:(fourierInv (fourier (sP j (qC m f))):SW R3 CC) x = (sP j (qC m f)) x:=
  congr_arg (λ h:SW R3 CC=>h x) (FourierTransform.fourierInv_fourier_eq _)
 have b:(fourierInv (fourier (qC m (sP j f))):SW R3 CC) x = (qC m (sP j f)) x:=
  congr_arg (λ h:SW R3 CC=>h x) (FourierTransform.fourierInv_fourier_eq _)
 rw[<- c,<- b,cj (c8 _) x,cj (c8 _) x,bE,bE];exact congr_arg (λ g:C3=>fourierInv g x) (funext d)
lemma qY (m f:SW R3 CC) (x:R3):(qC m f:C3) x=∫ y,fourierInv (m:C3) (x-y)*(f:C3) y:=by
 rw[wI];simp only[bW,bV,cc,aG];have h:∀ a:R3,(fC (inner RR a x):CC)*(m a*∫ y,(fC (-inner RR y a):CC)*f y) = ∫ y,((fC (inner RR a (x-y)):CC)*m a)*f y:=λ a=>by
  rw[<- b1,<- b1];congr 1;ext y;have d:(fC (inner RR a x):CC)*(fC (-inner RR y a):CC) = (fC (inner RR a (x-y)):CC):=by
   have g:inner RR a x+-inner RR y a=inner RR a (x-y):=by rw[inner_sub_right,real_inner_comm y a];ring
   rw[<- g,AddChar.map_add_eq_mul,Circle.coe_mul]
  calc
   (fC (inner RR a x):CC)*(m a*((fC (-inner RR y a):CC)*f y))
    = ((fC (inner RR a x):CC)*(fC (-inner RR y a):CC))*m a*f y:=r0
   _=(fC (inner ℝ a (x-y)):ℂ)*m a*f y:=by rw[d]
 simp_rw [h];have b:Integrable (Function.uncurry λ a y:R3=>((fC (inner RR a (x-y)):CC)*m a)*f y) (vl.prod vl):=by
  have e:Integrable (Function.uncurry λ a y:R3=>‖m a‖*‖f y‖) (vl.prod vl):=m.integrable.norm.mul_prod f.integrable.norm;refine e.mono' ?_ (aA _ λ ⟨a,y⟩=>?_)
  ·have c:Continuous (λ p:R3 × R3=>((fC (inner RR p.1 (x-p.2)):CC)*m p.1)*f p.2):=by
    fun_prop
   exact c.aM
  ·change ‖((fC (inner ℝ a (x-y)):ℂ)*m a)*f y‖<=‖m a‖*‖f y‖
   rw[nM,nM,Circle.norm_coe,cw]
 rw[integral_integral_swap b];congr 1;ext y;rw[integral_mul_const]
lemma ws (m:SW R3 CC) {M:RR} (j:0<M) (z:R3):fourierInv (λ h:R3=>(m:C3) (M⁻¹ • h)) z = ((M^3:RR):CC)*fourierInv (m:C3) (M • z):=by
 simp only[bW,cc,aG];have c:(∫ h:R3,(fC (inner RR h z):CC)*m (M⁻¹ • h)) = (M^3:RR) • ∫ b:R3,(fC (inner RR b (M • z)):CC)*m b:=by
  have e:=Measure.integral_comp_smul vl (λ b:R3=>(fC (inner RR b (M • z)):CC)*m b) M⁻¹;have g:|(M⁻¹^Module.finrank RR R3)⁻¹|=M^3:=by
   have d:Module.finrank RR R3=3:=finrank_euclideanSpace_fin
   rw[d,inv_pow,inv_inv,bF (by positivity:0<M^3)]
  rw[g] at e;rw[<- e];congr 1;ext h;have a:inner RR (M⁻¹ • h) (M • z)=inner RR h z:=by rw[inner_smul_left,inner_smul_right];simp[j.ne']
  rw[a]
 rw[c,bZ]
lemma qW {K:C3} {M p:RR} (g:0<M):∫ z,‖((M^3:RR):CC)*K (M • z)‖^p = M^(3*p-3)*∫ w:R3,‖K w‖^p:=by
 have c:∫ z,‖K (M • z)‖^p=(M^3)⁻¹*∫ w:R3,‖K w‖^p:=by
  have h:=Measure.integral_comp_smul vl (λ w:R3=>‖K w‖^p) M;simp only[finrank_euclideanSpace_fin,aG] at h;have b:|(M^3)⁻¹|=(M^3)⁻¹:=bF P0;simpa only [b] using h
 have a:(λ z:R3=>‖((M^3:RR):CC)*K (M • z)‖^p) = λ z:R3=>(M^3)^p*‖K (M • z)‖^p:=by ext z;rw[nM,a9,rN (by positivity),rM P0 (nN _)]
 rw[a,b1,c,<- ca];congr 1;have e:(M^3)^p=M^(3*p):=by rw[<- bv M 3,<- bw g.le];simp
 have d:(M^3)⁻¹=M^(-3:RR):=by rw[<- bv M 3,<- rNg g.le];simp
 rw[e,d,<- bU g];rfl
lemma kc {K g:R3->EE} {p:RR} (C:1<=p) (B:a5 K) (A:a5 g):∫⁻ x:R3,(∫⁻ y:R3,K (x-y)*g y)^p <= (∫⁻ z:R3,K z)^p*∫⁻ y:R3,(g y)^p:=by
 have c:0<p:=l0;have e:∀ x:R3,∫⁻ y:R3,K (x-y)=∫⁻ z:R3,K z:=λ x=>lintegral_sub_left_eq_self K x;have s:∀ x:R3,(∫⁻ y:R3,K (x-y)*g y)^p <= (∫⁻ z:R3,K z)^(p-1)*∫⁻ y:R3,K (x-y)*(g y)^p:=λ x=>by
  by_cases hp1:p=1
  ·subst hp1;simp
  ·have j:1<p:=cf C (Ne.symm hp1)
   set q:RR:=p/(p-1);have b:p.HolderConjugate q:=by
    rw[rHC];refine ⟨j,?_⟩;dsimp only [q];field_simp [c.ne',show p-1≠0 by linarith]
    ring
   have k:AEMeasurable (λ y:R3=>K (x-y)) vl:=(B.comp (mC.sub aK)).aE;have t:(∫⁻ y:R3,K (x-y)*g y) = ∫⁻ y:R3,(K (x-y)^(1/p)*g y)*(K (x-y)^(1/q)):=by
    refine lC λ y=>?_;have n:0<=1/q:=by have:=b.symm.pos;positivity
    rw[mul_right_comm,<- c4 (x:=K (x-y)) (1/p) (1/q) (by positivity) n];simp only[co,b.inv_add_inv_eq_one,eR1']
   rw[t];have d:=c2 vl b ((k.pC (1/p)).mul A.aE) (k.pC (1/q));simp only[Pi.mul_apply] at d;have w:(∫⁻ y:R3,(K (x-y)^(1/p)*g y)^p)=∫⁻ y:R3,K (x-y)*(g y)^p:=by refine lC λ y=>?_;rw[eM _ _ c.le,<- eRM',one_div_mul_cancel c.ne',eR1']
   have v:(∫⁻ y:R3,(K (x-y)^(1/q))^q)=∫⁻ z:R3,K z:=by rw[<- e x];refine lC λ y=>?_;rw[<- eRM',one_div_mul_cancel b.symm.pos.ne',eR1']
   rw[w,v] at d;have h:=eL d c.le;rw[eM _ _ c.le,<- eRM',<- eRM'] at h;have hp1':1/p*p=1:=by field_simp [c.ne']
   have m:1/q*p=p-1:=by dsimp only [q];field_simp [c.ne',show p-1≠0 by linarith]
   rw[hp1',eR1',m,ce] at h;exact h
 have a:a5 (λ r:R3 × R3=>K (r.1-r.2)*(g r.2)^p):=(B.comp (aI.sub aJ)).mul ((A.comp aJ).pC p)
 calc
  ∫⁻ x:R3,(∫⁻ y:R3,K (x-y)*g y)^p
   <= ∫⁻ x:R3,(∫⁻ z:R3,K z)^(p-1)*∫⁻ y:R3,K (x-y)*(g y)^p:=
    lM s
  _=(∫⁻ z:R3,K z)^(p-1)*∫⁻ x:R3,∫⁻ y:R3,K (x-y)*(g y)^p:=
    lCM' _ (a.lintegral_prod_right')
  _=(∫⁻ z:R3,K z)^(p-1)*∫⁻ y:R3,∫⁻ x:R3,K (x-y)*(g y)^p:=by congr 1;exact aZ a.aE
  _=(∫⁻ z:R3,K z)^(p-1)*∫⁻ y:R3,(∫⁻ z:R3,K z)*(g y)^p:=by
    congr 1;refine lC λ y=>?_
    have u:a5 (λ x:R3=>K (x-y)):=B.comp (aK.sub_const y)
    rw[lintegral_mul_const (g y^p) u,lintegral_sub_right_eq_self K y]
  _=(∫⁻ z:R3,K z)^(p-1)*((∫⁻ z:R3,K z)*∫⁻ y:R3,(g y)^p):=by congr 1;exact lCM' _ (A.pC p)
  _=(∫⁻ z:R3,K z)^p*∫⁻ y:R3,(g y)^p:=by
    rw[<- ca]
    congr 1
    have t:(∫⁻ z:R3,K z)^(p-1)*(∫⁻ z:R3,K z) =
      (∫⁻ z:R3,K z)^(p-1)*(∫⁻ z:R3,K z)^(1:ℝ):=by rw[eR1']
    rw[t,<- c4 (x:=∫⁻ z:R3,K z) (p-1) 1 (by linarith) zero_le_one]
    congr 1;ring
lemma j4 {K g:C3} {p:RR} (q:1<=p) (s:Integrable K vl) (n:a5 K) (r:Integrable (λ y=>‖g y‖^p) vl) (m:a5 g) (k:a4 (λ x:R3=>∫ y,K (x-y)*g y) vl):Integrable (λ x:R3=>‖∫ y,K (x-y)*g y‖^p) vl /\ ∫ x,‖∫ y,K (x-y)*g y‖^p <= (∫ z,‖K z‖)^p*∫ y,‖g y‖^p:=by
 have b:0<p:=l0;have j:=kc q n.enorm m.enorm;have e:∫⁻ z:R3,‖K z‖ₑ=eR (∫ z,‖K z‖):=by rw[eFN s]
 have d:∫⁻ y:R3,‖g y‖ₑ^p=eR (∫ y,‖g y‖^p):=by rw[aX r (aA _ λ _=>by positivity)];refine lC λ y=>?_;rw[<- cJ,<- am (nN _) b.le]
 have a:∫⁻ x:R3,‖∫ y,K (x-y)*g y‖ₑ^p <= eR ((∫ z,‖K z‖)^p*∫ y,‖g y‖^p):=by
  calc
   ∫⁻ x:R3,‖∫ y,K (x-y)*g y‖ₑ^p
    <= ∫⁻ x:R3,(∫⁻ y:R3,‖K (x-y)‖ₑ*‖g y‖ₑ)^p:=by
     refine lM λ x=>eL ?_ b.le
     refine (eIL _).trans_eq ?_
     refine lC λ y=>enorm_mul _ _
   _<=(∫⁻ z:R3,‖K z‖ₑ)^p*∫⁻ y:R3,‖g y‖ₑ^p:=j
   _=eR ((∫ z,‖K z‖)^p*∫ y,‖g y‖^p):=by
     rw[e,d,aj (by positivity),
      am (iN λ _=>nN _) b.le]
 have c:Integrable (λ x:R3=>‖∫ y,K (x-y)*g y‖^p) vl:=by
  refine ⟨(k.norm.aE.pC p).aM,?_⟩;rw[HasFiniteIntegral];have h:(λ x:R3=>‖‖∫ y,K (x-y)*g y‖^p‖ₑ) = λ x:R3=>‖∫ y,K (x-y)*g y‖ₑ^p:=by ext x;rw[eRe (by positivity),<- cJ,<- am (nN _) b.le]
  rw[h];exact lLL a ENNReal.ofReal_lt_top
 refine ⟨c,?_⟩;rw[<- c3 (by positivity)];rw[aX c (aA _ λ _=>by positivity)];have h:(λ x:R3=>eR (‖∫ y,K (x-y)*g y‖^p)) = λ x:R3=>‖∫ y,K (x-y)*g y‖ₑ^p:=by ext x;rw[<- cJ,<- am (nN _) b.le]
 rw[h];exact a
lemma vW {K g:R3->EE} {p q r:RR} (hp:1<=p) (h9:p<=q) (h8:1/r=1+1/q-1/p) (hK:a5 K) (hg:a5 g):(∫⁻ x:R3,(∫⁻ y:R3,K (x-y)*g y)^q)^(1/q) <= (∫⁻ z:R3,(K z)^r)^(1/r)*(∫⁻ y:R3,(g y)^p)^(1/p):=by
 have j:0<p:=l0;have c:0<q:=l0
 by_cases hpeq:p=q
 ·subst hpeq
  have X:r=1:=by
   have E:1/r=1:=l0;rw[co] at E;exact inv_eq_one.mp E
  subst X
  simp only[eR1',div_self (by norm_num:(1:ℝ)≠0)];have E:=eL (kc hp hK hg) (by positivity:0<=1/p);rw[eM _ _ (by positivity),<- eRM',mul_one_div_cancel j.ne',eR1'] at E;exact E
 ·have u:p<q:=cf h9 hpeq
  have k:0<1/r:=by
   have:1/p<=1:=by rw[div_le_one j];exact hp
   have:0<1/q:=P0;linarith
  have L:0<r:=by
   have:=iPs.mpr k;simpa [co] using this
  have V:r<=q:=by
   have:1/q<=1/r:=by
    have:1/p<=1:=by rw[div_le_one j];exact hp
    linarith
   exact (one_div_le_one_div c L).mp this
  have Y:1<q:=lLL hp u;set q':RR:=q/(q-1);have e:q.HolderConjugate q':=by rw[rHC];refine ⟨Y,?_⟩;dsimp only [q'];field_simp [c.ne',show q-1≠0 by linarith];ring
  have b:0<q':=e.symm.pos;have I:0<1/p-1/q:=sPs.mpr ((one_div_lt_one_div c j).mpr u);have h7:0<=1-1/p:=by
   have:1/p<=1:=by rw[div_le_one j];exact hp
   linarith
  have hqq':1/q+1/q'=1:=by simpa [co] using e.inv_add_inv_eq_one
  have m:(1-1/p)+(1/p-1/q)=1/q':=l0;have t:∀ x:R3,∫⁻ y:R3,(K (x-y))^r=∫⁻ z:R3,(K z)^r:=λ x=>lintegral_sub_left_eq_self (λ z=>(K z)^r) x;have Z:∀ x:R3,(∫⁻ y:R3,K (x-y)*g y)^q <= (∫⁻ y:R3,(K (x-y))^r*(g y)^p) *(∫⁻ z:R3,(K z)^r)^(q*(1-1/p)) *(∫⁻ y:R3,(g y)^p)^(q*(1/p-1/q)):=λ x=>by
   have P:AEMeasurable (λ y:R3=>K (x-y)) vl:=(hK.comp (mC.sub aK)).aE;have A:∀ y:R3,K (x-y)*g y = (K (x-y)^(r/q)*g y^(p/q)) *(K (x-y)^(r*(1-1/p))*g y^(p*(1/p-1/q))):=λ y=>by
    have h3:r/q+r*(1-1/p)=1:=by
     have:r/q+r*(1-1/p)=r*(1+1/q-1/p):=r0;rw[this,<- h8];field_simp [L.ne']
    have h0:p/q+p*(1/p-1/q)=1:=by field_simp [j.ne',c.ne'];ring
    have E:K (x-y)=K (x-y)^(r/q)*K (x-y)^(r*(1-1/p)):=by rw[<- c4 (x:=K (x-y)) (r/q) (r*(1-1/p)) (by positivity) (by positivity),h3,eR1']
    have h2:g y=g y^(p/q)*g y^(p*(1/p-1/q)):=by rw[<- c4 (x:=g y) (p/q) (p*(1/p-1/q)) (by positivity) (by positivity),h0,eR1']
    conv_lhs=>rw[E,h2]
    ring
   simp_rw [A];have Q:=c2 vl e ((P.pC (r/q)).mul (hg.aE.pC (p/q))) ((P.pC (r*(1-1/p))).mul (hg.aE.pC (p*(1/p-1/q))));simp only[Pi.mul_apply] at Q;have hA:∫⁻ y:R3,(K (x-y)^(r/q)*g y^(p/q))^q = ∫⁻ y:R3,(K (x-y))^r*(g y)^p:=by refine lC λ y=>?_;rw[eM _ _ c.le,<- eRM',<- eRM',div_mul_cancel₀ _ c.ne',div_mul_cancel₀ _ c.ne']
   have hB:(∫⁻ y:R3,(K (x-y)^(r*(1-1/p))*g y^(p*(1/p-1/q)))^q')^(1/q') <= (∫⁻ z:R3,(K z)^r)^(1-1/p)*(∫⁻ y:R3,(g y)^p)^(1/p-1/q):=by
    by_cases hp1:p=1
    ·subst hp1
     simp only[div_one,cx,ci,ENNReal.rpow_zero,cw];have E:(1-1/q)*q'=1:=by
      have:1-1/q=1/q':=l0;rw[this,one_div_mul_cancel b.ne']
     have R:∫⁻ y:R3,(g y^(1-1/q))^q'=∫⁻ y:R3,(g y)^(1:RR):=by refine lC λ y=>?_;rw[<- eRM',E]
     rw[R,show (1-1/q:ℝ)=1/q' by linarith]
    ·have B:1<p:=cf hp (Ne.symm hp1)
     have h:0<1-1/p:=by
      have:1/p<1:=by rw[div_lt_one j];exact B
      linarith
     set F:RR:=(1/q')/(1-1/p);set S:RR:=(1/q')/(1/p-1/q);have n:F.HolderConjugate S:=by
      rw[rHC];have T:1<F:=by dsimp only [F];rw[one_lt_div h];linarith
      refine ⟨T,?_⟩;dsimp only [F,S];rw[inv_div,inv_div,<- add_div,m,div_self (by positivity)]
     have h6:∫⁻ y:R3,(K (x-y)^(r*(1-1/p))*g y^(p*(1/p-1/q)))^q' = ∫⁻ y:R3,(K (x-y)^(r*(1-1/p)*q'))*(g y^(p*(1/p-1/q)*q')):=by refine lC λ y=>?_;rw[eM _ _ b.le,<- eRM',<- eRM']
     rw[h6];have W:=c2 vl n (P.pC (r*(1-1/p)*q')) (hg.aE.pC (p*(1/p-1/q)*q'));have R:∫⁻ y:R3,(K (x-y)^(r*(1-1/p)*q'))^F=∫⁻ z:R3,(K z)^r:=by rw[<- t x];refine lC λ y=>?_;rw[<- eRM'];congr 1;dsimp only [F];field_simp [b.ne',h.ne']
     have h5:∫⁻ y:R3,(g y^(p*(1/p-1/q)*q'))^S=∫⁻ y:R3,(g y)^p:=by refine lC λ y=>?_;rw[<- eRM'];congr 1;dsimp only [S];field_simp [b.ne',I.ne']
     rw[R,h5] at W;have hH2':=eL W (by positivity:0<=1/q');rw[eM _ _ (by positivity),<- eRM',<- eRM'] at hH2';have N:1/F*(1/q')=1-1/p:=by dsimp only [F];field_simp [b.ne',h.ne']
     have M:1/S*(1/q')=1/p-1/q:=by dsimp only [S];field_simp [b.ne',I.ne']
     rw[N,M] at hH2';exact hH2'
   rw[hA] at Q;have h4:∫⁻ y:R3,K (x-y)^(r/q)*g y^(p/q) *(K (x-y)^(r*(1-1/p))*g y^(p*(1/p-1/q))) <= (∫⁻ y:R3,(K (x-y))^r*(g y)^p)^(1/q) *((∫⁻ z:R3,(K z)^r)^(1-1/p)*(∫⁻ y:R3,(g y)^p)^(1/p-1/q)):=Q.trans (mul_le_mul_right hB _);have G:=eL h4 c.le;rw[eM _ _ c.le,eM _ _ c.le,<- eRM',<- eRM',<- eRM',one_div_mul_cancel c.ne',eR1'] at G;have U:(∫⁻ y:R3,(K (x-y))^r*(g y)^p) *((∫⁻ z:R3,(K z)^r)^((1-1/p)*q)*(∫⁻ y:R3,(g y)^p)^((1/p-1/q)*q)) = (∫⁻ y:R3,(K (x-y))^r*(g y)^p) *(∫⁻ z:R3,(K z)^r)^(q*(1-1/p)) *(∫⁻ y:R3,(g y)^p)^(q*(1/p-1/q)):=by rw[ce (1-1/p) q,ce (1/p-1/q) q,ca]
   exact G.trans_eq U
  have d:a5 (λ w:R3 × R3=>(K (w.1-w.2))^r*(g w.2)^p):=((hK.comp (aI.sub aJ)).pC r).mul ((hg.comp aJ).pC p);have C:∫⁻ x:R3,(∫⁻ y:R3,K (x-y)*g y)^q <= (∫⁻ z:R3,(K z)^r)^(q/r)*(∫⁻ y:R3,(g y)^p)^(q/p):=by
   have J:∫⁻ x:R3,∫⁻ y:R3,(K (x-y))^r*(g y)^p = (∫⁻ z:R3,(K z)^r)*∫⁻ y:R3,(g y)^p:=by
    rw[aZ d.aemeasurable];have D:∀ y:R3,∫⁻ x:R3,(K (x-y))^r*(g y)^p = (∫⁻ z:R3,(K z)^r)*(g y)^p:=λ y=>by
     have hm:a5 (λ x:R3=>(K (x-y))^r):=(hK.comp (aK.sub_const y)).pC r;rw[lintegral_mul_const _ hm,lintegral_sub_right_eq_self (λ z=>(K z)^r) y]
    simp_rw [D];exact lCM' _ (hg.pC p)
   calc
    ∫⁻ x:R3,(∫⁻ y:R3,K (x-y)*g y)^q
     <= ∫⁻ x:R3,(∫⁻ y:R3,(K (x-y))^r*(g y)^p) *
       ((∫⁻ z:R3,(K z)^r)^(q*(1-1/p))*(∫⁻ y:R3,(g y)^p)^(q*(1/p-1/q))):=
      lM λ x=>by rw[<- ca];exact Z x
    _=(∫⁻ x:R3,∫⁻ y:R3,(K (x-y))^r*(g y)^p) *
       ((∫⁻ z:R3,(K z)^r)^(q*(1-1/p))*(∫⁻ y:R3,(g y)^p)^(q*(1/p-1/q))):=
      lintegral_mul_const _ d.lintegral_prod_right'
    _=((∫⁻ z:R3,(K z)^r)*(∫⁻ z:R3,(K z)^r)^(q*(1-1/p))) *
       ((∫⁻ y:R3,(g y)^p)*(∫⁻ y:R3,(g y)^p)^(q*(1/p-1/q))):=by
      rw[J];ring
    _=(∫⁻ z:R3,(K z)^r)^(q/r)*(∫⁻ y:R3,(g y)^p)^(q/p):=by
      have H:∀ a:EE,∀ s:RR,0<=s->a*a^s=a^(1+s):=λ a s hs=>by
       conv_lhs=>lhs;rw[<- eR1' a]
       exact (c4 (x:=a) 1 s zero_le_one hs).symm
      congr 1
      ·rw[H _ _ (by positivity)]
       congr 1
       have:1+q*(1-1/p)=q*(1+1/q-1/p):=by field_simp [c.ne'];ring
       rw[this,<- h8];ring
      ·rw[H _ _ (by positivity)]
       congr 1;field_simp [j.ne',c.ne'];ring
  have v:=eL C (by positivity:0<=1/q);rw[eM _ _ (by positivity),<- eRM',<- eRM'] at v;have N:q/r*(1/q)=1/r:=by field_simp [c.ne',L.ne']
  have M:q/p*(1/q)=1/p:=by field_simp [c.ne',j.ne']
  rw[N,M] at v;exact v
def qk (M:RR) (a:0<M) (f:SW R3 CC):SW R3 CC:=
 qC (qj M a) f
def zl (M:RR) (a:0<M) (f:SW R3 CC):SW R3 CC:=
 f-qk M a f
def qc (k:ℤ) (f:SW R3 CC):SW R3 CC:=
 qC (qN k) f
lemma ji (M:RR) (b:0<M) (f:SW R3 CC) (x:R3):(qk M b f:C3) x = fourierInv (λ a:R3=>((qo (M⁻¹ • a):RR):CC)*fourier (f:C3) a) x:=
 wI (qj M b) f x
lemma w5 (M:RR) (b:0<M) (f:SW R3 CC) (a:R3):fourier (qk M b f:C3) a=((qo (M⁻¹ • a):RR):CC)*fourier (f:C3) a:=
 wM (qj M b) f a
lemma j9 (M:RR) (c:0<M) (f:SW R3 CC) (b:R3):fourier (zl M c f:C3) b=((1-qo (M⁻¹ • b):RR):CC)*fourier (f:C3) b:=by
 have a:(fourier (zl M c f):SW R3 CC) b = (fourier f:SW R3 CC) b-(fourier (qk M c f):SW R3 CC) b:=by change (SchwartzMap.fourierTransformCLM ℂ (f-qk M c f)) b=_;rw[map_sub];rfl
 rw[<- cj (bE (zl M c f)) b,a,cj (bE f) b,cj (bE (qk M c f)) b,w5];push_cast;ring
lemma kP (k:ℤ) (f:SW R3 CC) (a:R3):fourier (qc k f:C3) a = ((qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a):RR):CC) *fourier (f:C3) a:=by rw[qc,wM,vO]
lemma kr (k:ℤ) (f:SW R3 CC):qc k f=qC (qB k) (qc k f):=by refine SchwartzMap.ext λ x=>?_;have b:(qC (qB k) (qc k f):C3) x = fourierInv (λ a:R3=>(qB k:C3) a*fourier (qc k f:C3) a) x:=wI _ _ x;rw[b,qc,wI];refine congr_arg (λ g:C3=>fourierInv g x) (funext λ a=>?_);rw[wM,<- ca,zP]
lemma zv {m n:ℤ} (D:m<=n) (f:SW R3 CC) (x:R3):(qk ((2:RR)^n) P0 f:C3) x - (qk ((2:RR)^m) P0 f:C3) x = ∑ k∈Finset.Ioc m n,(qc k f:C3) x:=by
 have q:qk ((2:RR)^n) P0 f-qk ((2:RR)^m) P0 f = ∑ k∈Finset.Ioc m n,qc k f:=by
  have j:qj ((2:RR)^n) P0-qj ((2:RR)^m) P0 = ∑ k∈Finset.Ioc m n,qN k:=by
   refine SchwartzMap.ext λ b=>?_;change (qo (((2:ℝ)^n)⁻¹ • b):ℂ)-(qo (((2:ℝ)^m)⁻¹ • b):ℂ) = (∑ k∈Finset.Ioc m n,qN k:SW R3 CC) b;rw[SchwartzMap.sum_apply];have h:∀ k:ℤ,(qN k:C3) b = (qo (((2:RR)^k)⁻¹ • b):CC)-(qo (((2:RR)^(k-1))⁻¹ • b):CC):=λ k=>by rw[vO];push_cast;rfl
   simp_rw [h];have e:∀ (g:ℤ -> CC) (d:ℕ),∑ k∈Finset.Ioc m (m+(d:ℤ)),(g k-g (k-1))=g (m+(d:ℤ))-g m:=λ g d=>by
    induction d with
    | zero=>simp
    | succ d ih=>
     have r:Finset.Ioc m (m+((d+1:ℕ):ℤ)) = insert (m+(d:ℤ)+1) (Finset.Ioc m (m+(d:ℤ))):=by ext k;simp only[bP,Finset.mem_insert];omega
     rw[r,Finset.sum_insert (by simp only[bP];omega),ih];have p:m+((d+1:ℕ):ℤ)=m+(d:ℤ)+1:=(by omega);rw[p,add_sub_cancel_right];ring
   have A:=e (λ k:ℤ=>(qo (((2:RR)^k)⁻¹ • b):CC)) (n-m).toNat;have u:m+((n-m).toNat:ℤ)=n:=(by omega);rw[u] at A;exact A.symm
  have t:∀ S:Finset ℤ,(∑ k∈S,qc k f)=qC (∑ k∈S,qN k) f:=λ S=>by
   induction S using Finset.cons_induction with
   | empty=>
    refine SchwartzMap.ext λ y=>?_;simp[wI,bW]
   | cons a s ha ih=>
    rw[Finset.sum_cons,Finset.sum_cons,ih];refine SchwartzMap.ext λ y=>?_;change (qc a f:R3->ℂ) y+(qC (∑ k∈s,qN k) f:R3->ℂ) y = (qC (qN a+∑ k∈s,qN k) f:C3) y;rw[qc,wI,wI,wI];simp only[bW,cc,aG,SchwartzMap.add_apply];have c:∀ m:SW R3 CC,Integrable (λ b:R3=>(fC (inner RR b y):CC)*(m b*fourier (f:C3) b)) vl:=λ m=>by
     obtain ⟨C,z⟩:=m.decay' 0 0;refine ((fourier f).integrable.norm.const_mul (max C 0)).mono' ?_ (aA _ λ b=>?_)
     ·rw[<- bE f]
      exact (((continuous_subtype_val.comp ag).comp (aQ.inner cC)).mul (m.cn.mul (fourier f).cn)).aM
     ·rw[nM,nM,Circle.norm_coe,cw,<- cj (bE f) b]
      have v:‖m b‖<=C:=by change ‖m.toFun b‖<=C;simpa [bK] using z b
      exact mR (v.trans (bd _ _)) (nN _)
    rw[<- iA (c _) (c _)];congr 1;ext b;ring
  rw[t,<- j];refine SchwartzMap.ext λ y=>?_;change (qk ((2:ℝ)^n) _ f:R3->ℂ) y-(qk ((2:ℝ)^m) _ f:R3->ℂ) y=_;rw[qk,qk,wI,wI,wI];simp only[bW,cc,aG,sSA];have c:∀ g:SW R3 CC,Integrable (λ b:R3=>(fC (inner RR b y):CC)*(g b*fourier (f:C3) b)) vl:=λ g=>by
   obtain ⟨C,z⟩:=g.decay' 0 0;refine ((fourier f).integrable.norm.const_mul (max C 0)).mono' ?_ (aA _ λ b=>?_)
   ·rw[<- bE f]
    exact (((continuous_subtype_val.comp ag).comp (aQ.inner cC)).mul (g.cn.mul (fourier f).cn)).aM
   ·rw[nM,nM,Circle.norm_coe,cw,<- cj (bE f) b]
    have w:‖g b‖<=C:=by change ‖g.toFun b‖<=C;simpa [bK] using z b
    exact mR (w.trans (bd _ _)) (nN _)
  rw[<- iS (c _) (c _)];congr 1;ext b;ring
 have B:=congr_arg (λ g:SW R3 CC=>g x) q;simpa only [sSA,SchwartzMap.sum_apply] using B
lemma vU (f:SW R3 CC) (x:R3):Tendsto (λ m:ℕ=>(qk ((2:RR)^(-(m:ℤ))) P0 f:C3) x) atTop (nhds 0):=by
 have g:∀ m:ℕ,‖(qk ((2:RR)^(-(m:ℤ))) P0 f:C3) x‖ <= ∫ b:R3,(if ‖b‖<=2*(2:RR)^(-(m:ℤ)) then ‖fourier (f:C3) b‖ else 0):=λ m=>by
  rw[ji];simp only[bW,cc,aG];refine (aY _).trans ?_;have j:Integrable (λ b:R3=>‖(fC (inner RR b x):CC) *(((qo (((2:RR)^(-(m:ℤ)))⁻¹ • b):RR):CC)*fourier (f:C3) b)‖) vl:=by
   refine ((fourier f).integrable.norm).mono' ?_ (aA _ λ b=>?_)
   ·rw[<- bE f]
    have t:Continuous (λ b:R3=>((qo (((2:RR)^(-(m:ℤ)))⁻¹ • b):RR):CC)):=Complex.ofRealCLM.cn.comp (qI _).cn;exact (((continuous_subtype_val.comp ag).comp (aQ.inner cC)).mul (t.mul (fourier f).cn)).norm.aM
   ·rw[rN (nN _),nM,nM,Circle.norm_coe,cw,a9,rN (qE _),<- cj (bE f) b]
    exact br (nN _) (qL _)
  have h:Integrable (λ b:R3=>if ‖b‖<=2*(2:RR)^(-(m:ℤ)) then ‖fourier (f:C3) b‖ else 0) vl:=by
   refine ((fourier f).integrable.norm).mono' ?_ (aA _ λ b=>?_)
   ·exact ((fourier f).cn.norm.aM.indicator (aC cN.measurable (mC (a:=2*(2:RR)^(-(m:ℤ)))))).congr (aA _ λ b=>by rw[Set.indicator_apply,cj (bE f) b];change (if ‖b‖<=2*(2:ℝ)^(-(m:ℤ)) then ‖fourier (f:R3->ℂ) b‖ else 0)=_;rfl)
   ·rw[<- cj (bE f) b]
    split_ifs <;> simp[nN]
  refine bn j h λ b=>?_;rw[nM,nM,Circle.norm_coe,cw,a9,rN (qE _)];split_ifs with hle
  ·exact br (nN _) (qL _)
  ·push_neg at hle
   have n:2<=‖((2:RR)^(-(m:ℤ)))⁻¹ • b‖:=by rw[cd,rN (by positivity)];have k:(0:RR)<(2:RR)^(-(m:ℤ)):=P0;rw[cA,cq k];linarith
   rw[qM n,cK]
 have e:Tendsto (λ m:ℕ=>∫ b:R3,if ‖b‖<=2*(2:RR)^(-(m:ℤ)) then ‖fourier (f:C3) b‖ else 0) atTop (nhds 0):=by
  have v:(0:ℝ)=∫ _:R3,(0:ℝ):=by simp
  conv_rhs=>rw[v]
  refine bM (λ b=>‖(fourier f:SW R3 CC) b‖) ?_ (fourier f).integrable.norm ?_ ?_
  ·intro m
   exact ((fourier f).cn.norm.aM.indicator (aC cN.measurable (mC (a:=2*(2:RR)^(-(m:ℤ)))))).congr (aA _ λ b=>by rw[Set.indicator_apply,cj (bE f) b];change (if ‖b‖<=2*(2:ℝ)^(-(m:ℤ)) then ‖fourier (f:R3->ℂ) b‖ else 0)=_;rfl)
  ·intro m
   exact aA _ λ b=>by rw[cj (bE f) b];split_ifs <;> simp[nN]
  ·have s:∀ᵐ b:R3 ∂vl,b≠0:=by
    rw[ae_iff];simp
   filter_upwards [s] with b p;have c:0<‖b‖:=norm_pos_iff.mpr p;have d:Tendsto (λ m:ℕ=>2*(2:RR)^(-(m:ℤ))) atTop (nhds 0):=by
    have u:(λ m:ℕ=>2*(2:RR)^(-(m:ℤ)))=λ m:ℕ=>2*((1/2:RR)^m):=by ext m;rw[zpow_neg,zpow_natCast,co,inv_pow]
    rw[u];simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity:(0:ℝ)<=1/2) (by norm_num:(1/2:RR)<1)).const_mul 2
   have r:∀ᶠ m:ℕ in atTop,¬ ‖b‖<=2*(2:RR)^(-(m:ℤ)):=by filter_upwards [d.eventually (gt_mem_nhds c)] with m q;exact not_le.mpr q
   exact c7.congr' (r.mono λ m q=>(if_neg q).symm)
 exact squeeze_zero_norm g e
lemma wu (f:SW R3 CC):∫ x,‖(f:C3) x‖^2=∫ ξ:R3,‖fourier (f:C3) ξ‖^2:=by simpa [bE] using (SchwartzMap.integral_norm_sq_fourier f).symm
lemma wb (f:SW R3 CC):Integrable (λ e:R3=>‖e‖^2*‖fourier (f:C3) e‖^2) vl:=by
 set g:SW R3 CC:=fourier f;have a:∀ e:R3,fourier (f:C3) e=g e:=λ e=>(cj (bE f) e).symm;simp_rw [a];obtain ⟨C,b⟩:=g.decay' 2 0;refine (g.integrable.norm.const_mul (max C 0)).mono' (by fun_prop) (aA _ λ e=>?_);rw[rN (by positivity)];have c:‖e‖^2*‖g e‖<=max C 0:=by
  have d:‖e‖^2*‖g e‖<=C:=by change ‖e‖^2*‖g.toFun e‖<=C;simpa [bK] using b e
  exact d.trans (bd _ _)
 calc
  ‖e‖^2*‖g e‖^2=(‖e‖^2*‖g e‖)*‖g e‖:=r0
  _<=max C 0*‖g e‖:=mR c (nN _)
lemma wK (f:SW R3 CC):∫ x,(∑ j,‖fderiv RR (f:C3) x (e3 j)‖^2) = (4*Real.pi^2)*∫ ξ:R3,‖ξ‖^2*‖fourier (f:C3) ξ‖^2:=by
 have a:=wb f;have c:∀ j:F3,Integrable (λ ξ:R3=>(ξ j)^2*‖fourier (f:C3) ξ‖^2) vl:=λ j=>by
  refine a.mono' ?_ (aA _ λ ξ=>?_)
  ·rw[<- bE f]
   exact (((PiLp.continuous_apply 2 _ j).pow 2).mul ((fourier f).cn.norm.pow 2)).aM
  ·rw[rN (by positivity)]
   have h1:|ξ j|<=‖ξ‖:=by simpa only [bb] using PiLp.norm_apply_le ξ j
   have h:(ξ j)^2<=‖ξ‖^2:=by nlinarith [cs (ξ j),aN (ξ j),nN ξ]
   exact mR h (sN _)
 have b:∀ j:F3,Integrable (λ x:R3=>‖fderiv RR (f:C3) x (e3 j)‖^2) vl:=λ j=>by
  have k:=(sP j f).memLp 2 vl;simpa [zA,ay] using k.integrable_norm_rpow (by norm_num) (by norm_num)
 have d:∀ j:F3,∫ x,‖fderiv RR (f:C3) x (e3 j)‖^2 = (4*Real.pi^2)*∫ ξ:R3,(ξ j)^2*‖fourier (f:C3) ξ‖^2:=λ j=>by
  change ∫ x,‖(sP j f:R3->ℂ) x‖^2=_;rw[wu (sP j f)];have e:(λ ξ:R3=>‖fourier (sP j f:C3) ξ‖^2) = λ ξ:R3=>(4*Real.pi^2)*((ξ j)^2*‖fourier (f:C3) ξ‖^2):=by
   ext ξ;rw[zT,nM,cm,nM,nM,nM];simp only[Complex.norm_ofNat,a9,c0,bb,bF Real.pi_pos,cv];have g:|ξ j|^2=(ξ j)^2:=cs _
   calc
    (2*Real.pi*|ξ j|)^2*‖fourier (f:C3) ξ‖^2
     = (4*Real.pi^2)*(|ξ j|^2*‖fourier (f:C3) ξ‖^2):=r0
    _=(4*Real.pi^2)*((ξ j)^2*‖fourier (f:R3->ℂ) ξ‖^2):=by rw[g]
  rw[e,b1]
 rw[iFg fU λ j _=>b j];simp_rw [d];rw[<- cP];congr 1;rw[<- iFg fU λ j _=>c j];congr 1;ext ξ;rw[<- bR,EuclideanSpace.norm_sq_eq];congr 1;refine bf rfl λ j _=>by rw[bb,cs]
lemma qi (f:SW R3 CC) {p:RR} (hp:1<=p):Integrable (λ x:R3=>‖(f:C3) x‖^p) vl:=by
 have a:0<p:=l0;have b:MemLp (f:C3) (eR p) vl:=f.memLp (eR p) vl;have c:=b.integrable_norm_rpow (by positivity) (by simp);simpa only [ap a.le] using c
def vI:RR:=∫ z,‖fourierInv (qV:C3) z‖
def qX (r:RR):RR:=(∫ z,‖fourierInv (wH:C3) z‖^r)^(1/r)
def w7:RR:=∑ j,∫ z,‖fourierInv (zI j:C3) z‖
lemma zw:0<=vI:=iN λ _=>nN _
lemma qT (r:RR):0<=qX r:=aw (iN λ _=>by positivity) _
lemma wg:0<=w7:=bi λ _ _=>iN λ _=>nN _
lemma kX {M p:RR} (k:0<M) (m:1<=p) (f:SW R3 CC):∫ x,‖(qk M k f:C3) x‖^p<=vI^p*∫ x,‖(f:C3) x‖^p:=by
 have a:∀ x:R3,(qk M k f:C3) x = ∫ y,fourierInv (qj M k:C3) (x-y)*(f:C3) y:=qY (qj M k) f;simp_rw [a];have g:Integrable (fourierInv (qj M k:C3)) vl:=by rw[<- c8];exact (fourierInv (qj M k)).integrable
 have e:a5 (fourierInv (qj M k:C3)):=by rw[<- c8];exact (fourierInv (qj M k)).continuous.measurable
 have d:a4 (λ x:R3=>∫ y,fourierInv (qj M k:C3) (x-y)*(f:C3) y) vl:=by simp_rw [<- a];exact (qk M k f).cn.aM
 have h:=(j4 m g e (qi f m) f.cn.measurable d).2;have c:∫ z,‖fourierInv (qj M k:C3) z‖=vI:=by
  have b:∀ z:R3,fourierInv (qj M k:C3) z = ((M^3:RR):CC)*fourierInv (qV:C3) (M • z):=λ z=>ws qV k z;simp_rw [b];have j:=qW (K:=fourierInv (qV:C3)) (p:=1) k;simpa [vI] using j
 rwa [c] at h
lemma zq {p q r:RR} (L:1<=p) (J:p<=q) (K:1/r=1+1/q-1/p) (k:ℤ) (f:SW R3 CC):(∫ x,‖(qc k f:C3) x‖^q)^(1/q) <= qX r*((2:RR)^k)^(3/p-3/q)*(∫ x,‖(qc k f:C3) x‖^p)^(1/p):=by
 have u:0<p:=l0;have t:0<q:=l0;have b:0<1/r:=by
  have:1/p<=1:=by rw[div_le_one u];exact L
  have:0<1/q:=P0;linarith
 have m:0<r:=by simpa [co] using iPs.mpr b
 have D:1<=r:=by
  have:1/r<=1:=by
   have:1/q<=1/p:=(one_div_le_one_div t u).mpr J;linarith
  exact (div_le_one m).mp this
 set M:RR:=(2:RR)^k;have E:0<M:=P0;have n:∀ x:R3,(qc k f:C3) x = ∫ y,fourierInv (qB k:C3) (x-y)*(qc k f:C3) y:=λ x=>by
  conv_lhs=>rw[kr k f]
  exact qY (qB k) (qc k f) x
 have F:a5 (fourierInv (qB k:C3)):=by rw[<- c8];exact (fourierInv (qB k)).continuous.measurable
 have H:=vW L J K F.enorm (qc k f).cn.measurable.enorm;have e:∀ z:R3,fourierInv (qB k:C3) z = ((M^3:RR):CC)*fourierInv (wH:C3) (M • z):=λ z=>by
  have w:(qB k:C3)=λ G:R3=>(wH:C3) (M⁻¹ • G):=funext (zg k);rw[w];exact ws wH E z
 have d:Integrable (λ z:R3=>‖fourierInv (qB k:C3) z‖^r) vl:=by rw[<- c8];exact qi (fourierInv (qB k)) D
 have c:(∫ z,‖fourierInv (qB k:C3) z‖^r)^(1/r) = qX r*M^(3/p-3/q):=by
  simp_rw [e];rw[qW E,rM (by positivity) (iN λ _=>by positivity),<- bw E.le,ce];congr 2;have B:(3*r-3)*(1/r)=3*(1-1/r):=by field_simp [m.ne']
  rw[B,K];ring
 have a:∀ (g:SW R3 CC) (s:RR),1<=s -> (∫⁻ x:R3,‖(g:C3) x‖ₑ^s)^(1/s) = eR ((∫ x,‖(g:C3) x‖^s)^(1/s)):=λ g s hs=>by
  have C:0 < s:=l0;have v:=qi g hs;rw[<- am (iN λ _=>by positivity) (by positivity)];congr 1;rw[aX v (aA _ λ _=>by positivity)];refine lC λ x=>?_;rw[<- cJ,<- am (nN _) C.le]
 have h:(∫⁻ z:R3,‖fourierInv (qB k:C3) z‖ₑ^r)^(1/r) = eR (qX r*M^(3/p-3/q)):=by rw[<- c,<- am (iN λ _=>by positivity) (by positivity)];congr 1;rw[aX d (aA _ λ _=>by positivity)];refine lC λ z=>?_;rw[<- cJ,<- am (nN _) m.le]
 have j:0<=qX r*M^(3/p-3/q):=mN (qT r) P0;have A:0<=(∫ x,‖(qc k f:C3) x‖^p)^(1/p):=aw (iN λ _=>by positivity) _;rw[<- c3 (mN j A)];rw[aj j,<- a (qc k f) q (L.trans J),<- a (qc k f) p L,<- h];refine (eL ?_ P0).trans H;refine lM λ x=>eL ?_ t.le;rw[n x];refine (eIL _).trans_eq ?_;refine lC λ y=>enorm_mul _ _
lemma zW {p:RR} (F:1<p) (k:ℤ) (f:SW R3 CC) (x:R3):‖(qc k f:C3) x‖ <= qX (p/(p-1))*((2:RR)^k)^(3/p)*(∫ y,‖(qc k f:C3) y‖^p)^(1/p):=by
 have r:0<p:=l0;set q:RR:=p/(p-1);have a:p.HolderConjugate q:=by rw[rHC];refine ⟨F,?_⟩;dsimp only [q];field_simp [r.ne',show p-1≠0 by linarith];ring
 have n:0<q:=a.symm.pos;have w:1<=q:=a.symm.lt.le;set M:RR:=(2:RR)^k;have A:0<M:=P0;have m:(qc k f:C3) x = ∫ y,fourierInv (qB k:C3) (x-y)*(qc k f:C3) y:=by
  conv_lhs=>rw[kr k f]
  exact qY (qB k) (qc k f) x
 rw[m];have e:∀ z:R3,fourierInv (qB k:C3) z = ((M^3:RR):CC)*fourierInv (wH:C3) (M • z):=λ z=>by
  have s:(qB k:C3)=λ E:R3=>(wH:C3) (M⁻¹ • E):=funext (zg k);rw[s];exact ws wH A z
 have B:a5 (fourierInv (qB k:C3)):=by rw[<- c8];exact (fourierInv (qB k)).continuous.measurable
 have c:Integrable (λ z:R3=>‖fourierInv (qB k:C3) z‖^q) vl:=by rw[<- c8];exact qi (fourierInv (qB k)) w
 have b:(∫ z,‖fourierInv (qB k:C3) z‖^q)^(1/q) = qX q*M^(3/p):=by
  simp_rw [e];rw[qW A,rM (by positivity) (iN λ _=>by positivity),<- bw A.le,ce];congr 2;have u:(3*q-3)*(1/q)=3*(1-1/q):=by field_simp [n.ne']
  have C:1-1/q=1/p:=by
   have:=a.inv_add_inv_eq_one;simp only[co];linarith
  rw[u,C];ring
 have j:0<=qX q*M^(3/p):=mN (qT q) P0;have t:0<=(∫ y,‖(qc k f:C3) y‖^p)^(1/p):=aw (iN λ _=>by positivity) _;rw[<- c3 (mN j t)];rw[cJ,aj j];have v:a5 (λ y:R3=>‖fourierInv (qB k:C3) (x-y)‖ₑ):=(B.comp (mC.sub aK)).enorm;have D:=c2 vl a.symm v.aE (qc k f).cn.measurable.enorm.aE;have d:∫⁻ y:R3,‖fourierInv (qB k:C3) (x-y)‖ₑ^q = ∫⁻ z:R3,‖fourierInv (qB k:C3) z‖ₑ^q:=lintegral_sub_left_eq_self (λ z=>‖fourierInv (qB k:C3) z‖ₑ^q) x;rw[d] at D;have h:(∫⁻ z:R3,‖fourierInv (qB k:C3) z‖ₑ^q)^(1/q) = eR (qX q*M^(3/p)):=by rw[<- b,<- am (iN λ _=>by positivity) (by positivity)];congr 1;rw[aX c (aA _ λ _=>by positivity)];refine lC λ z=>?_;rw[<- cJ,<- am (nN _) n.le]
 have g:(∫⁻ y:R3,‖(qc k f:C3) y‖ₑ^p)^(1/p) = eR ((∫ y,‖(qc k f:C3) y‖^p)^(1/p)):=by rw[<- am (iN λ _=>by positivity) (by positivity)];congr 1;rw[aX (qi (qc k f) F.le) (aA _ λ _=>by positivity)];refine lC λ y=>?_;rw[<- cJ,<- am (nN _) r.le]
 rw[<- h,<- g];refine ((eIL _).trans_eq (lC λ y=>enorm_mul _ _)).trans D
lemma wR {p:RR} (hp:1<=p) (k:ℤ) (f:SW R3 CC):(∫ x,‖(qc k f:C3) x‖^p)^(1/p) <= w7*((2:RR)^k)⁻¹ *∑ j,(∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^p)^(1/p):=by
 have v:0<p:=l0;set M:RR:=(2:RR)^k;have w:0<M:=P0;let a (j:F3):SW R3 CC:=zM ((zu j).comp_homeomorph (Homeomorph.smulOfNeZero M⁻¹ (inv_ne_zero w.ne'))) ((ka j).comp (contDiff_const_smul M⁻¹));have e:∀ x:R3,(qc k f:C3) x = ((M⁻¹:RR):CC)*∑ j,(qC (a j) (sP j (qc k f)):C3) x:=λ x=>by
  have u:∀ b:R3,fourier (qc k f:C3) b = ((M⁻¹:RR):CC)*∑ j,(a j:C3) b*fourier (sP j (qc k f):C3) b:=λ b=>by
   have V:fourier (qc k f:C3) b=(qB k:C3) b*fourier (qc k f:C3) b:=by rw[qc,wM,<- ca,zP]
   rw[V,zg,vL,<- kW (M⁻¹ • b),bR,cP];refine bf rfl λ j _=>?_;rw[zT];have m:(M⁻¹ • b) j=M⁻¹*b j:=rfl;change (wA j (M⁻¹ • b)*(2*Real.pi*Complex.I*((M⁻¹ • b) j:ℂ)))*fourier (qc k f:R3->ℂ) b = ((M⁻¹:RR):CC)*(wA j (M⁻¹ • b)*((2*Real.pi*Complex.I*(b j:CC))*fourier (qc k f:C3) b));rw[m];push_cast;ring
  have X:qc k f=((M⁻¹:RR):CC) • ∑ j,qC (a j) (sP j (qc k f)):=by
   refine SchwartzMap.ext λ y=>?_;have hF:∀ b:R3,fourier (qc k f:C3) b = fourier ((((M⁻¹:RR):CC) • ∑ j,qC (a j) (sP j (qc k f)):SW R3 CC):C3) b:=λ b=>by
    rw[u b];have A:(fourier (((M⁻¹:RR):CC) • ∑ j,qC (a j) (sP j (qc k f))):SW R3 CC) b = ((M⁻¹:RR):CC)*∑ j,(fourier (qC (a j) (sP j (qc k f))):SW R3 CC) b:=by change (SchwartzMap.fourierTransformCLM ℂ (((M⁻¹:ℝ):ℂ) • ∑ j:Fin 3,qC (a j) (sP j (qc k f)))) b=_;rw[map_smul,map_sum,SchwartzMap.smul_apply,SchwartzMap.sum_apply,aG];rfl
    rw[<- cj (bE _) b,A];congr 1;refine bf rfl λ j _=>?_;rw[cj (bE _) b,wM]
   have C:Integrable (fourier (qc k f:C3)) vl:=by rw[<- bE];exact (fourier (qc k f)).integrable
   have B:Integrable (fourier ((((M⁻¹:RR):CC) • ∑ j,qC (a j) (sP j (qc k f)):SW R3 CC):C3)) vl:=by rw[<- bE];exact (FourierTransform.fourier (((M⁻¹:RR):CC) • ∑ j,qC (a j) (sP j (qc k f)))).integrable
   have Z:=cj ((qc k f).cn.fourierInv_fourier_eq (qc k f).integrable C) y;have Y:=cj ((((M⁻¹:RR):CC) • ∑ j,qC (a j) (sP j (qc k f))).cn.fourierInv_fourier_eq (((M⁻¹:RR):CC) • ∑ j,qC (a j) (sP j (qc k f))).integrable B) y;change (qc k f:R3->ℂ) y=((((M⁻¹:ℝ):ℂ) • ∑ j:Fin 3,qC (a j) (sP j (qc k f)):SW R3 ℂ):R3->ℂ) y;rw[<- Z,<- Y];exact congr_arg (λ g:C3=>fourierInv g y) (funext hF)
  have W:=congr_arg (λ g:SW R3 CC=>g x) X;simpa only [SchwartzMap.smul_apply,SchwartzMap.sum_apply,aG] using W
 have t:∀ j:F3,(∫ x,‖(qC (a j) (sP j (qc k f)):C3) x‖^p)^(1/p) <= (∫ z,‖fourierInv (zI j:C3) z‖) *(∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^p)^(1/p):=λ j=>by
  have h:∀ x:R3,(qC (a j) (sP j (qc k f)):C3) x = ∫ y,fourierInv (a j:C3) (x-y)*(sP j (qc k f):C3) y:=qY (a j) (sP j (qc k f));have R:Integrable (fourierInv (a j:C3)) vl:=by rw[<- c8];exact (fourierInv (a j)).integrable
  have Q:a5 (fourierInv (a j:C3)):=by rw[<- c8];exact (fourierInv (a j)).continuous.measurable
  have L:a4 (λ x:R3=>∫ y,fourierInv (a j:C3) (x-y)*(sP j (qc k f):C3) y) vl:=by simp_rw [<- h];exact (qC (a j) (sP j (qc k f))).cn.aM
  have D:=(j4 hp R Q (qi (sP j (qc k f)) hp) (sP j (qc k f)).cn.measurable L).2;have n:∫ z,‖fourierInv (a j:C3) z‖=∫ z,‖fourierInv (zI j:C3) z‖:=by
   have H:∀ z:R3,fourierInv (a j:C3) z = ((M^3:RR):CC)*fourierInv (zI j:C3) (M • z):=λ z=>ws (zI j) w z;simp_rw [H];simpa using qW (K:=fourierInv (zI j:R3->ℂ)) (p:=1) w
  rw[n] at D;simp_rw [<- h] at D;have s:=ax (iN λ _=>by positivity) D (by positivity:0<=1/p);rw[rM (by positivity) (iN λ _=>by positivity),<- bw (iN λ _=>nN _),mul_one_div_cancel v.ne',r1] at s;simpa only [zA] using s
 haveI:Fact (1<=eR p):=⟨by rw[<- eR1];exact ao hp⟩
 have c:∀ g:SW R3 CC,‖g.toLp (eR p) vl‖=(∫ x,‖(g:C3) x‖^p)^(1/p):=λ g=>by rw[Lp.norm_def,eLpNorm_congr_ae (g.coeFn_toLp (eR p) vl),eLR (by positivity) (by simp)];simp only[ap v.le];rw[<- eTR,<- ap (iN λ _=>by positivity)];congr 2;rw[aX (qi g hp) (aA _ λ _=>by positivity)];refine lC λ x=>?_;rw[<- cJ,<- am (nN _) v.le]
 have d:(∫ x,‖(qc k f:C3) x‖^p)^(1/p) <= M⁻¹*∑ j,(∫ x,‖(qC (a j) (sP j (qc k f)):C3) x‖^p)^(1/p):=by
  rw[<- c (qc k f)];have J:(qc k f).toLp (eR p) vl = ((M⁻¹:RR):CC) • ∑ j,(qC (a j) (sP j (qc k f))).toLp (eR p) vl:=by
   apply Lp.ext;have V:=(qc k f).coeFn_toLp (eR p) vl;have h2:=cy ((M⁻¹:RR):CC) (∑ j,(qC (a j) (sP j (qc k f))).toLp (eR p) vl);have h3:(↑(∑ j,(qC (a j) (sP j (qc k f))).toLp (eR p) vl):C3) =ᵐ[vl] λ x=>∑ j,(qC (a j) (sP j (qc k f)):C3) x:=by simp only[Fin.sum_univ_three];have P:=lCA' ((qC (a 0) (sP 0 (qc k f))).toLp (eR p) vl +(qC (a 1) (sP 1 (qc k f))).toLp (eR p) vl) ((qC (a 2) (sP 2 (qc k f))).toLp (eR p) vl);have N:=lCA' ((qC (a 0) (sP 0 (qc k f))).toLp (eR p) vl) ((qC (a 1) (sP 1 (qc k f))).toLp (eR p) vl);have S:∀ j:F3,((qC (a j) (sP j (qc k f))).toLp (eR p) vl:C3) =ᵐ[vl] (qC (a j) (sP j (qc k f)):C3):=λ j=>(qC (a j) (sP j (qc k f))).coeFn_toLp (eR p) vl;filter_upwards [P,N,S 0,S 1,S 2] with x r q h0 U T;simp only[cg] at r q;rw[r,q,h0,U,T]
   filter_upwards [V,h2,h3] with x G F E;rw[G,F,pSm,E,e x,aG]
  rw[J,cd,a9,rN (iV w.le)];refine mL ?_ (iV w.le);refine (norm_sum_le _ _).trans_eq ?_;refine bf rfl λ j _=>c _
 refine d.trans ?_
 calc
  M⁻¹*∑ j,(∫ x,‖(qC (a j) (sP j (qc k f)):C3) x‖^p)^(1/p)
   <= M⁻¹*∑ j,(∫ z,‖fourierInv (zI j:C3) z‖) *
     (∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^p)^(1/p):=
    mL (ck λ j _=>t j) (iV w.le)
  _<=M⁻¹*∑ j,w7*(∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^p)^(1/p):=by
    refine mL (ck λ j _=>?_) (iV w.le)
    refine mR ?_ (aw (iN λ _=>by positivity) _)
    exact fK (f:=λ i:F3=>∫ z,‖fourierInv (zI i:C3) z‖)
     (λ i _=>iN λ _=>nN _) (f1 j)
  _=w7*M⁻¹*∑ j,(∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^p)^(1/p):=by rw[<- cP];ring
lemma kq (S:Finset ℤ) {α:RR} (h6:0<α) (a b:ℤ->RR) (ha:∀ k∈S,0<=a k) (hb:∀ m∈S,0<=b m):∑ k∈S,∑ m∈S,(2:RR)^(-(α*|(k-m:RR)|))*a k*b m <= (2/(1-(2:RR)^(-α))) *(∑ k∈S,(a k)^2)^(1/2:RR)*(∑ m∈S,(b m)^2)^(1/2:RR):=by
 set r:RR:=(2:RR)^(-α);have p:0<r:=P0;have c:r<1:=rLO n0 l0;have q:0<1-r:=l0;have D:∀ k:ℤ,∑ m∈S,(2:RR)^(-(α*|(k-m:RR)|))<=2/(1-r):=λ k=>by
  have C:∑ m∈S,(2:RR)^(-(α*|(k-m:RR)|)) = (∑ m∈S.filter (λ m=>k<=m),(2:RR)^(-(α*|(k-m:RR)|))) +(∑ m∈S.filter (λ m=>¬ k<=m),(2:RR)^(-(α*|(k-m:RR)|))):=(Finset.sum_filter_add_sum_filter_not S (λ m=>k<=m) _).symm;rw[C];have h4:∑ m∈S.filter (λ m=>k<=m),(2:RR)^(-(α*|(k-m:RR)|))<=1/(1-r):=by
   let f:ℤ->ℕ:=λ m=>(m-k).toNat;have w:Set.InjOn f (S.filter (λ m=>k<=m):Set ℤ):=by intro g j e h H;simp only[Finset.mem_coe,bO] at j h;have s:((g-k).toNat:ℤ)=g-k:=iTN' l0;have Y:((e-k).toNat:ℤ)=e-k:=iTN' l0;dsimp only [f] at H;omega
   have d:∑ m∈S.filter (λ m=>k<=m),(2:RR)^(-(α*|(k-m:RR)|)) = ∑ n∈(S.filter (λ m=>k<=m)).image f,r^n:=by
    rw[Finset.sum_image w];refine bf rfl λ m hm=>?_;rw[bO] at hm;have v:((f m:ℕ):RR)=(m-k:RR):=by
     dsimp only [f];have s:((m-k).toNat:ℤ)=m-k:=iTN' l0
     exact_mod_cast s
    have x:|(k-m:RR)|=(m-k:RR):=by rw[abs_of_nonpos (by linarith)];ring
    rw[x,<- v,<- bv r (f m)];dsimp only [r];rw[<- bw (by positivity:(0:ℝ)<=2)];congr 1;ring
   rw[d];set T:=(S.filter (λ m=>k<=m)).image f;set N:=T.sup id+1;have t:T ⊆ Finset.range N:=λ n hn=>by rw[Finset.mem_range];exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn)
   calc
    ∑ n∈T,r^n<=∑ n∈Finset.range N,r^n:=
      bL t λ _ _ _=>by positivity
    _=(1-r^N)/(1-r):=by rw[geom_sum_eq c.ne];field_simp [q.ne',(sub_ne_zero.mpr c.ne)];ring
    _<=1/(1-r):=bB (by linarith [bs p.le N]) q.le
  have h0:∑ m∈S.filter (λ m=>¬ k<=m),(2:RR)^(-(α*|(k-m:RR)|))<=1/(1-r):=by
   let f:ℤ->ℕ:=λ m=>(k-m).toNat;have w:Set.InjOn f (S.filter (λ m=>¬ k<=m):Set ℤ):=by intro g j e h H;simp only[Finset.mem_coe,bO] at j h;have s:((k-g).toNat:ℤ)=k-g:=iTN' l0;have Y:((k-e).toNat:ℤ)=k-e:=iTN' l0;dsimp only [f] at H;omega
   have d:∑ m∈S.filter (λ m=>¬ k<=m),(2:RR)^(-(α*|(k-m:RR)|)) = ∑ n∈(S.filter (λ m=>¬ k<=m)).image f,r^n:=by
    rw[Finset.sum_image w];refine bf rfl λ m hm=>?_;rw[bO] at hm;have v:((f m:ℕ):RR)=(k-m:RR):=by
     dsimp only [f];have s:((k-m).toNat:ℤ)=k-m:=iTN' l0
     exact_mod_cast s
    have x:|(k-m:RR)|=(k-m:RR):=aO l0;rw[x,<- v,<- bv r (f m)];dsimp only [r];rw[<- bw (by positivity:(0:ℝ)<=2)];congr 1;ring
   rw[d];set T:=(S.filter (λ m=>¬ k<=m)).image f;set N:=T.sup id+1;have t:T ⊆ Finset.range N:=λ n hn=>by rw[Finset.mem_range];exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn)
   calc
    ∑ n∈T,r^n<=∑ n∈Finset.range N,r^n:=
      bL t λ _ _ _=>by positivity
    _=(1-r^N)/(1-r):=by rw[geom_sum_eq c.ne];field_simp [q.ne',(sub_ne_zero.mpr c.ne)];ring
    _<=1/(1-r):=bB (by linarith [bs p.le N]) q.le
  have h5:1/(1-r)+1/(1-r)=2/(1-r):=r0;linarith
 set A:=(∑ k∈S,(a k)^2)^(1/2:RR);set B:=(∑ m∈S,(b m)^2)^(1/2:RR);have X:0<=A:=aw (bi λ _ _=>sN _) _;have V:0<=B:=aw (bi λ _ _=>sN _) _
 by_cases hAzero:A=0
 ·have R:∀ k∈S,a k=0:=λ k hk=>by
   have u:∑ i∈S,(a i)^2=0:=by
    have s:A^2=∑ i∈S,(a i)^2:=by dsimp only [A];rw[<- bv _ 2,<- bw (bi λ _ _=>sN _)];norm_num
    rw[<- s,hAzero];norm_num
   have M:=(Finset.sum_eq_zero_iff_of_nonneg (λ i _=>sN (a i))).mp u k hk;exact sq_eq_zero_iff.mp M
  have I:∑ k∈S,∑ m∈S,(2:RR)^(-(α*|(k-m:RR)|))*a k*b m=0:=bj λ k hk=>bj λ m _=>by rw[R k hk,ci,cK]
  rw[I,hAzero];simp
 ·by_cases hBzero:B=0
  ·have P:∀ m∈S,b m=0:=λ m hm=>by
    have u:∑ i∈S,(b i)^2=0:=by
     have s:B^2=∑ i∈S,(b i)^2:=by dsimp only [B];rw[<- bv _ 2,<- bw (bi λ _ _=>sN _)];norm_num
     rw[<- s,hBzero];norm_num
    have L:=(Finset.sum_eq_zero_iff_of_nonneg (λ i _=>sN (b i))).mp u m hm;exact sq_eq_zero_iff.mp L
   have I:∑ k∈S,∑ m∈S,(2:RR)^(-(α*|(k-m:RR)|))*a k*b m=0:=bj λ k _=>bj λ m hm=>by rw[P m hm,ci]
   rw[I,hBzero];simp
  ·have z:0<A:=cf X (Ne.symm hAzero)
   have y:0<B:=cf V (Ne.symm hBzero);have K:∀ k∈S,∀ m∈S,(2:RR)^(-(α*|(k-m:RR)|))*a k*b m <= (1/2)*(2:RR)^(-(α*|(k-m:RR)|))*((B/A)*(a k)^2+(A/B)*(b m)^2):=λ k _ m _=>by
    have Z:0<=(2:RR)^(-(α*|(k-m:RR)|)):=P0;have u:0<=(Real.sqrt (B/A)*a k-Real.sqrt (A/B)*b m)^2:=sN _;have Q:a k*b m<=(1/2)*((B/A)*(a k)^2+(A/B)*(b m)^2):=by
     have s:Real.sqrt (B/A)*Real.sqrt (A/B)=1:=by rw[<- b9 (by positivity),div_mul_div_cancel₀ z.ne',div_self y.ne',Real.sqrt_one]
     have Y:(Real.sqrt (B/A))^2=B/A:=bT P0;have h3:(Real.sqrt (A/B))^2=A/B:=bT P0;have J:(Real.sqrt (B/A)*a k-Real.sqrt (A/B)*b m)^2 = (B/A)*(a k)^2-2*(a k*b m)+(A/B)*(b m)^2:=by linear_combination (a k)^2*Y+(b m)^2*h3-2*a k*b m*s
     linarith only [u,J]
    nlinarith [mL Q Z]
   have G:∑ k∈S,∑ m∈S,(2:RR)^(-(α*|(k-m:RR)|))*((B/A)*(a k)^2) <= (2/(1-r))*(A*B):=by
    have W:∑ k∈S,(a k)^2=A^2:=by dsimp only [A];rw[<- bv _ 2,<- bw (bi λ _ _=>sN _)];norm_num
    calc
     ∑ k∈S,∑ m∈S,(2:RR)^(-(α*|(k-m:RR)|))*((B/A)*(a k)^2)
      = ∑ k∈S,(∑ m∈S,(2:RR)^(-(α*|(k-m:RR)|)))*((B/A)*(a k)^2):=by refine bf rfl λ k _=>(bR _ _ _).symm
     _<=∑ k∈S,(2/(1-r))*((B/A)*(a k)^2):=
       ck λ k _=>mR (D k) P0
     _=(2/(1-r))*(B/A)*∑ k∈S,(a k)^2:=by rw[cP];refine bf rfl λ k _=>by ring
     _=(2/(1-r))*(A*B):=by rw[W];field_simp [z.ne']
   have F:∑ k∈S,∑ m∈S,(2:RR)^(-(α*|(k-m:RR)|))*((A/B)*(b m)^2) <= (2/(1-r))*(A*B):=by
    have U:∑ m∈S,(b m)^2=B^2:=by dsimp only [B];rw[<- bv _ 2,<- bw (bi λ _ _=>sN _)];norm_num
    rw[bQ];have E:∀ m k:ℤ,|(k-m:ℝ)|=|(m-k:ℝ)|:=λ m k=>by rw[abs_sub_comm]
    simp_rw [E]
    calc
     ∑ m∈S,∑ k∈S,(2:RR)^(-(α*|(m-k:RR)|))*((A/B)*(b m)^2)
      = ∑ m∈S,(∑ k∈S,(2:RR)^(-(α*|(m-k:RR)|)))*((A/B)*(b m)^2):=by refine bf rfl λ m _=>(bR _ _ _).symm
     _<=∑ m∈S,(2/(1-r))*((A/B)*(b m)^2):=
       ck λ m _=>mR (D m) P0
     _=(2/(1-r))*(A/B)*∑ m∈S,(b m)^2:=by rw[cP];refine bf rfl λ m _=>by ring
     _=(2/(1-r))*(A*B):=by rw[U];field_simp [y.ne']
   calc
    ∑ k∈S,∑ m∈S,(2:RR)^(-(α*|(k-m:RR)|))*a k*b m
     <= ∑ k∈S,∑ m∈S,(1/2)*(2:RR)^(-(α*|(k-m:RR)|)) *
       ((B/A)*(a k)^2+(A/B)*(b m)^2):=
      ck λ k hk=>ck λ m hm=>K k hk m hm
    _=(1/2)*((∑ k∈S,∑ m∈S,(2:RR)^(-(α*|(k-m:RR)|))*((B/A)*(a k)^2)) +
       (∑ k∈S,∑ m∈S,(2:RR)^(-(α*|(k-m:RR)|))*((A/B)*(b m)^2))):=by
      have s:∀ k m:ℤ,(1/2:RR)*(2:RR)^(-(α*|(k-m:RR)|)) *
        ((B/A)*(a k)^2+(A/B)*(b m)^2) =
        (1/2:RR)*((2:RR)^(-(α*|(k-m:RR)|))*((B/A)*(a k)^2)) +
        (1/2:RR)*((2:RR)^(-(α*|(k-m:RR)|))*((A/B)*(b m)^2)):=λ k m=>by ring
      simp_rw [s,fSA,<- cP];ring
    _<=(1/2)*((2/(1-r))*(A*B)+(2/(1-r))*(A*B)):=by linarith [G,F]
    _=(2/(1-r))*A*B:=r0
lemma k3 (k:ℤ) (f:SW R3 CC) (x:R3):‖(qc k f:C3) x‖ <= (qX 2*w7*Real.sqrt 3)*((2:RR)^k)^(1/2:RR) *(∑ j,∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^2)^(1/2:RR):=by
 have h:=zW (p:=2) n0 k f x;have n:=wR (p:=2) n0 k f;have c:(2:RR)/(2-1)=2:=n0;rw[c] at h;set M:RR:=(2:RR)^k;have m:0<M:=P0;have b:∑ j,(∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^(2:RR))^(1/2:RR) <= Real.sqrt 3*(∑ j,∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^2)^(1/2:RR):=by
  have d:=Real.sum_mul_le_sqrt_mul_sqrt fU (λ _:F3=>(1:RR)) (λ j:F3=>(∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^(2:RR))^(1/2:RR));have g:∑ _j:F3,(1:RR)^2=3:=n0;have e:∑ j,((∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^(2:RR))^(1/2:RR))^2 = ∑ j,∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^2:=by refine bf rfl λ j _=>?_;rw[<- bv _ 2,<- bw (iN λ _=>by positivity)];norm_num
  rw[g,e] at d;simpa [bS] using d
 have a:M^(3/2:RR)*M⁻¹=M^(1/2:RR):=by rw[<- rN1 M,<- bU m];congr 1;norm_num
 calc
  ‖(qc k f:C3) x‖
   <= qX 2*M^(3/2:RR)*(∫ y,‖(qc k f:C3) y‖^(2:RR))^(1/2:RR):=h
  _<=qX 2*M^(3/2:RR)*(w7*M⁻¹ *
     ∑ j,(∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^(2:RR))^(1/2:RR)):=
    mL n (mN (qT 2) P0)
  _<=qX 2*M^(3/2:RR)*(w7*M⁻¹ *
     (Real.sqrt 3*(∑ j,∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^2)^(1/2:RR))):=
    mL (mL b (mN wg P0))
     (mN (qT 2) P0)
  _=(qX 2*w7*Real.sqrt 3)*(M^(3/2:RR)*M⁻¹) *
     (∑ j,∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^2)^(1/2:RR):=r0
  _=(qX 2*w7*Real.sqrt 3)*M^(1/2:RR) *
     (∑ j:Fin 3,∫ y,‖fderiv ℝ (qc k f:R3->ℂ) y (e3 j)‖^2)^(1/2:ℝ):=by rw[a]
lemma vZ (k:ℤ) (f:SW R3 CC) (x:R3):‖(qc k f:C3) x‖ <= (qX (6/5)*w7)*((2:RR)^k)^(-1/2:RR) *∑ j,(∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^6)^(1/6:RR):=by
 have g:=zW (p:=6) n0 k f x;have e:=wR (p:=6) n0 k f;have b:(6:RR)/(6-1)=6/5:=n0;have d:(3:RR)/6=1/2:=n0;rw[b,d] at g;set M:RR:=(2:RR)^k;have h:0<M:=P0;have a:M^(1/2:RR)*M⁻¹=M^(-1/2:RR):=by rw[<- rN1 M,<- bU h];congr 1;norm_num
 have c:∀ j:F3,(∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^(6:RR)) = ∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^6:=λ j=>by congr 1;ext y;exact bv _ 6
 simp_rw [c] at e
 calc
  ‖(qc k f:C3) x‖
   <= qX (6/5)*M^(1/2:RR)*(∫ y,‖(qc k f:C3) y‖^(6:RR))^(1/6:RR):=g
  _<=qX (6/5)*M^(1/2:RR)*(w7*M⁻¹ *
     ∑ j,(∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^6)^(1/6:RR)):=
    mL e (mN (qT _) P0)
  _=(qX (6/5)*w7)*(M^(1/2:RR)*M⁻¹) *
     ∑ j,(∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^6)^(1/6:RR):=r0
  _=(qX (6/5)*w7)*M^(-1/2:RR) *
     ∑ j:Fin 3,(∫ y,‖fderiv ℝ (qc k f:R3->ℂ) y (e3 j)‖^6)^(1/6:ℝ):=by rw[a]
lemma kK {k n:ℤ} (m:k<=n) (f:SW R3 CC):(∑ j,∫ y,‖fderiv RR (qc k f:C3) y (e3 j)‖^2) <= ∑ j,∫ y,‖fderiv RR (qk ((2:RR)^n) P0 f:C3) y (e3 j)‖^2:=by
 have e:∀ j:F3,Integrable (λ y:R3=>‖fderiv RR (qc k f:C3) y (e3 j)‖^2) vl:=λ j=>by simpa [zA,ay] using ((sP j (qc k f)).memLp 2 vl).integrable_norm_rpow n0 n0
 have d:∀ j:F3,Integrable (λ y:R3=>‖fderiv RR (qk ((2:RR)^n) P0 f:C3) y (e3 j)‖^2) vl:=λ j=>by simpa [zA,ay] using ((sP j (qk ((2:RR)^n) P0 f)).memLp 2 vl).integrable_norm_rpow n0 n0
 rw[<- bl fU λ j _=>e j,<- bl fU λ j _=>d j,wK,wK];refine mL ?_ P0;refine bn (wb _) (wb _) λ h=>?_;rw[kP,w5,nM,nM,cm,cm];refine mL (mR ?_ (sN _)) (sN _);have g:(2:RR)^k<=(2:RR)^n:=zpow_le_zpow_right₀ (by norm_num:(1:RR)<=2) m;have c:(2:RR)^(k-1)<=(2:RR)^k:=zpow_le_zpow_right₀ (by norm_num:(1:RR)<=2) (by omega);have a:0<=qo (((2:RR)^k)⁻¹ • h)-qo (((2:RR)^(k-1))⁻¹ • h):=by linarith [k4 (by positivity:(0:RR)<(2:RR)^(k-1)) c h]
 have b:qo (((2:RR)^k)⁻¹ • h)-qo (((2:RR)^(k-1))⁻¹ • h)<=qo (((2:RR)^n)⁻¹ • h):=by
  have h1:=k4 (by positivity:(0:RR)<(2:RR)^k) g h;linarith [qE (((2:RR)^(k-1))⁻¹ • h)]
 simp only[a9,rN a,rN (qE _)];exact aS a b 2
def zK:RR:=qX 2*w7*Real.sqrt 3
def vX:RR:=qX (6/5)*w7
lemma k8:0<=zK:=
 mN (mN (qT 2) wg) (b6 3)
lemma kQ:0<=vX:=
 mN (qT (6/5)) wg
lemma kA (S:Finset ℤ) (c:ℤ->RR) (hc:∀ k∈S,0<=c k):(∑ k∈S,c k)^4 <= 12*∑ k₄∈S,∑ k₃∈S.filter (·<=k₄),(∑ j∈S.filter (·<=k₃),c j)^2*c k₃*c k₄:=by
 let I:ℤ->ℤ->ℤ->ℤ->RR:=λ a b d e=>if (a<=d/\b<=d/\d<=e) then 1 else 0;let Q:RR:=∑ k₄∈S,∑ k₃∈S.filter (·<=k₄),(∑ j∈S.filter (·<=k₃),c j)^2*c k₃*c k₄;have Y:∑ a∈S,∑ b∈S,∑ d∈S,∑ e∈S,I a b d e*(c a*c b*c d*c e)=Q:=by
  have C:∀ d e:ℤ,∑ a∈S,∑ b∈S,I a b d e*(c a*c b*c d*c e) = (if d<=e then 1 else 0)*((∑ j∈S.filter (·<=d),c j)^2*c d*c e):=λ d e=>by
   by_cases hde:d<=e
   ·rw[if_pos hde,cw]
    have T:∀ a:ℤ,∑ b∈S,I a b d e*(c a*c b*c d*c e) = (if a<=d then 1 else 0)*(c a*(∑ j∈S.filter (·<=d),c j)*c d*c e):=λ a=>by
     by_cases had:a<=d
     ·rw[if_pos had,cw]
      have G:∀ b∈S,I a b d e*(c a*c b*c d*c e) = if b<=d then c a*c b*c d*c e else 0:=λ b _=>by
       dsimp only [I]
       by_cases hbd:b<=d
       ·rw[if_pos ⟨had,hbd,hde⟩,if_pos hbd,cw]
       ·rw[if_neg (λ h=>hbd h.2.1),if_neg hbd,cK]
      rw[bf rfl G,<- Finset.sum_filter];have h0:∀ j∈S.filter (·<=d),c a*c j*c d*c e=(c a*c d*c e)*c j:=λ j _=>by ring
      rw[bf rfl h0,<- cP];ring
     ·rw[if_neg had,cK]
      refine bj λ b _=>?_;dsimp only [I];rw[if_neg (λ h=>had h.1),cK]
    simp_rw [T];have W:∀ a∈S,(if a<=d then (1:RR) else 0)*(c a*(∑ j∈S.filter (·<=d),c j)*c d*c e) = if a<=d then c a*(∑ j∈S.filter (·<=d),c j)*c d*c e else 0:=λ a _=>by split_ifs <;> ring
    rw[bf rfl W,<- Finset.sum_filter];have X:∀ j∈S.filter (·<=d),c j*(∑ i∈S.filter (·<=d),c i)*c d*c e = ((∑ i∈S.filter (·<=d),c i)*c d*c e)*c j:=λ j _=>by ring
    rw[bf rfl X,<- cP];ring
   ·rw[if_neg hde,cK]
    refine bj λ a _=>bj λ b _=>?_;dsimp only [I];rw[if_neg (λ h=>hde h.2.2),cK]
  have N:∀ a:ℤ,∑ b∈S,∑ d∈S,∑ e∈S,I a b d e*(c a*c b*c d*c e) = ∑ d∈S,∑ e∈S,∑ b∈S,I a b d e*(c a*c b*c d*c e):=λ a=>by rw[bQ];refine bf rfl λ d _=>bQ
  have M:∑ a∈S,∑ d∈S,∑ e∈S,∑ b∈S,I a b d e*(c a*c b*c d*c e) = ∑ d∈S,∑ e∈S,∑ a∈S,∑ b∈S,I a b d e*(c a*c b*c d*c e):=by rw[bQ];refine bf rfl λ d _=>bQ
  calc
   ∑ a∈S,∑ b∈S,∑ d∈S,∑ e∈S,I a b d e*(c a*c b*c d*c e)
    = ∑ a∈S,∑ d∈S,∑ e∈S,∑ b∈S,I a b d e*(c a*c b*c d*c e):=
      bf rfl λ a _=>N a
   _=∑ d∈S,∑ e∈S,∑ a∈S,∑ b∈S,I a b d e*(c a*c b*c d*c e):=M
   _=∑ d∈S,∑ e∈S,(if d<=e then (1:RR) else 0)*((∑ j∈S.filter (·<=d),c j)^2*c d*c e):=
      bf rfl λ d _=>bf rfl λ e _=>C d e
   _=∑ e∈S,∑ d∈S,(if d<=e then (1:RR) else 0)*((∑ j∈S.filter (·<=d),c j)^2*c d*c e):=
      bQ
   _=Q:=by
      dsimp only [Q]
      refine bf rfl λ e _=>?_
      have G:∀ d∈S,(if d<=e then (1:RR) else 0)*((∑ j∈S.filter (·<=d),c j)^2*c d*c e) =
        if d<=e then (∑ j∈S.filter (·<=d),c j)^2*c d*c e else 0:=λ d _=>by
       split_ifs <;> ring
      rw[bf rfl G,<- Finset.sum_filter]
 have he:∀ q n m g:ℤ,(1:RR)<=I m g n q+I n g m q+I n m g q +I m g q n+I q g m n+I q m g n +I n g q m+I q g n m+I q n g m +I n m q g+I q m n g+I q n m g:=λ q n m g=>by
  have r:∀ a b d e,(0:ℝ)<=I a b d e:=λ a b d e=>by dsimp only [I];split_ifs <;> norm_num
  have s:∀ a b d e,a<=d->b<=d->d<=e->I a b d e=1:=λ a b d e C L U=>by dsimp only [I];rw[if_pos ⟨C,L,U⟩]
  have Z:(n<=q/\m<=q/\g<=q)\/(q<=n/\m<=n/\g<=n) \/ (q<=m/\n<=m/\g<=m)\/(q<=g/\n<=g/\m<=g):=(by omega);rcases Z with ⟨C,L,U⟩ | ⟨C,L,U⟩ | ⟨C,L,U⟩ | ⟨C,L,U⟩
  ·have x:(m<=n/\g<=n)\/(n<=m/\g<=m)\/(n<=g/\m<=g):=by omega
   rcases x with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
   ·linarith [s m g n q a b C,r n g m q,r n m g q,r m g q n,r q g m n,r q m g n,r n g q m,r q g n m,r q n g m,r n m q g,r q m n g,r q n m g]
   ·linarith [s n g m q a b L,r m g n q,r n m g q,r m g q n,r q g m n,r q m g n,r n g q m,r q g n m,r q n g m,r n m q g,r q m n g,r q n m g]
   ·linarith [s n m g q a b U,r m g n q,r n g m q,r m g q n,r q g m n,r q m g n,r n g q m,r q g n m,r q n g m,r n m q g,r q m n g,r q n m g]
  ·have x:(m<=q/\g<=q)\/(q<=m/\g<=m)\/(q<=g/\m<=g):=by omega
   rcases x with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
   ·linarith [s m g q n a b C,r m g n q,r n g m q,r n m g q,r q g m n,r q m g n,r n g q m,r q g n m,r q n g m,r n m q g,r q m n g,r q n m g]
   ·linarith [s q g m n a b L,r m g n q,r n g m q,r n m g q,r m g q n,r q m g n,r n g q m,r q g n m,r q n g m,r n m q g,r q m n g,r q n m g]
   ·linarith [s q m g n a b U,r m g n q,r n g m q,r n m g q,r m g q n,r q g m n,r n g q m,r q g n m,r q n g m,r n m q g,r q m n g,r q n m g]
  ·have x:(n<=q/\g<=q)\/(q<=n/\g<=n)\/(q<=g/\n<=g):=by omega
   rcases x with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
   ·linarith [s n g q m a b C,r m g n q,r n g m q,r n m g q,r m g q n,r q g m n,r q m g n,r q g n m,r q n g m,r n m q g,r q m n g,r q n m g]
   ·linarith [s q g n m a b L,r m g n q,r n g m q,r n m g q,r m g q n,r q g m n,r q m g n,r n g q m,r q n g m,r n m q g,r q m n g,r q n m g]
   ·linarith [s q n g m a b U,r m g n q,r n g m q,r n m g q,r m g q n,r q g m n,r q m g n,r n g q m,r q g n m,r n m q g,r q m n g,r q n m g]
  ·have x:(n<=q/\m<=q)\/(q<=n/\m<=n)\/(q<=m/\n<=m):=by omega
   rcases x with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
   ·linarith [s n m q g a b C,r m g n q,r n g m q,r n m g q,r m g q n,r q g m n,r q m g n,r n g q m,r q g n m,r q n g m,r q m n g,r q n m g]
   ·linarith [s q m n g a b L,r m g n q,r n g m q,r n m g q,r m g q n,r q g m n,r q m g n,r n g q m,r q g n m,r q n g m,r n m q g,r q n m g]
   ·linarith [s q n m g a b U,r m g n q,r n g m q,r n m g q,r m g q n,r q g m n,r q m g n,r n g q m,r q g n m,r q n g m,r n m q g,r q m n g]
 have H:(∑ k∈S,c k)^4 = ∑ q∈S,∑ n∈S,∑ m∈S,∑ g∈S,c q*c n*c m*c g:=by
  have h4:∀ a:RR,a^4=a*(a*(a*a)):=λ a=>by ring
  rw[h4];simp_rw [bR,cP];refine bf rfl λ _ _=>bf rfl λ _ _=>bf rfl λ _ _=>bf rfl λ _ _=>by ring
 rw[H];have B:∑ q∈S,∑ n∈S,∑ m∈S,∑ g∈S,c q*c n*c m*c g <= ∑ q∈S,∑ n∈S,∑ m∈S,∑ g∈S,(I m g n q+I n g m q+I n m g q +I m g q n+I q g m n+I q m g n +I n g q m+I q g n m+I q n g m +I n m q g+I q m n g+I q n m g)*(c q*c n*c m*c g):=by refine ck λ q h₀=>ck λ n h₁=>ck λ m h₂=>ck λ g h₃=>?_;have h9:0<=c q*c n*c m*c g:=mN (mN (mN (hc q h₀) (hc n h₁)) (hc m h₂)) (hc g h₃);simpa only [cw] using mR (he q n m g) h9
 have K:∀ t:Equiv.Perm (Fin 4),∑ q∈S,∑ n∈S,∑ m∈S,∑ g∈S,I (![q,n,m,g] (t 0)) (![q,n,m,g] (t 1)) (![q,n,m,g] (t 2)) (![q,n,m,g] (t 3)) *(c q*c n*c m*c g)=Q:=λ t=>by
  let P:Finset (Fin 4->ℤ):=Fintype.piFinset λ _=>S;have E:∀ F:(Fin 4->ℤ)->RR,∑ q∈S,∑ n∈S,∑ m∈S,∑ g∈S,F ![q,n,m,g]=∑ v∈P,F v:=λ F=>by
   let e:(((ℤ × ℤ) × ℤ) × ℤ) ≃ (Fin 4->ℤ):=
    {
     toFun:=λ p=>![p.1.1.1,p.1.1.2,p.1.2,p.2]
     invFun:=λ v=>(((v 0,v 1),v 2),v 3)
     left_inv:=λ ⟨⟨⟨_,_⟩,_⟩,_⟩=>rfl,right_inv:=λ v=>by ext i;fin_cases i <;> rfl }
   rw[<- Finset.sum_product',<- Finset.sum_product',<- Finset.sum_product'];have J:∀ p:((ℤ × ℤ) × ℤ) × ℤ,p∈((S ×ˢ S) ×ˢ S) ×ˢ S↔e p∈P:=λ ⟨⟨⟨a,b⟩,d⟩,f⟩=>by
    simp only[Finset.mem_product,P,Fintype.mem_piFinset,e];constructor
    ·rintro ⟨⟨⟨ha,hb⟩,hd⟩,hf⟩ i
     fin_cases i <;> assumption
    ·intro h
     exact ⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩
   refine Finset.sum_nbij e (λ p hp=>(J p).mp hp) (λ _ _ _ _ h=>e.injective h) (λ v hv=>⟨e.symm v,(J _).mpr (by rw[e.apply_symm_apply];exact hv),e.apply_symm_apply v⟩) (λ _ _=>rfl)
  have A:∀ v:Fin 4->ℤ,c (v 0)*c (v 1)*c (v 2)*c (v 3) = c (v (t 0))*c (v (t 1))*c (v (t 2))*c (v (t 3)):=λ v=>by
   have C:c (v 0)*c (v 1)*c (v 2)*c (v 3)=∏ i:Fin 4,c (v i):=(by simp[Fin.prod_univ_four,ca]);have L:c (v (t 0))*c (v (t 1))*c (v (t 2))*c (v (t 3))=∏ i:Fin 4,c (v (t i)):=by simp[Fin.prod_univ_four,ca]
   rw[C,L];exact (Equiv.prod_comp t λ i=>c (v i)).symm
  have R:(∑ q∈S,∑ n∈S,∑ m∈S,∑ g∈S,I (![q,n,m,g] (t 0)) (![q,n,m,g] (t 1)) (![q,n,m,g] (t 2)) (![q,n,m,g] (t 3)) *(c q*c n*c m*c g)) = ∑ v∈P,I (v (t 0)) (v (t 1)) (v (t 2)) (v (t 3))*(c (v 0)*c (v 1)*c (v 2)*c (v 3)):=E (λ v=>I (v (t 0)) (v (t 1)) (v (t 2)) (v (t 3))*(c (v 0)*c (v 1)*c (v 2)*c (v 3)));rw[R];have h5:∑ v∈P,I (v (t 0)) (v (t 1)) (v (t 2)) (v (t 3))*(c (v 0)*c (v 1)*c (v 2)*c (v 3)) = ∑ v∈P,I (v 0) (v 1) (v 2) (v 3)*(c (v 0)*c (v 1)*c (v 2)*c (v 3)):=by
   refine Finset.sum_nbij (λ v i=>v (t i)) (λ v hv=>Fintype.mem_piFinset.mpr λ i=>Fintype.mem_piFinset.mp hv (t i)) (λ u _ v _ huv=>funext λ i=>by
     have:=cj huv (t.symm i);simpa using this)
    (λ w hw=>⟨λ i=>w (t.symm i),Fintype.mem_piFinset.mpr λ i=>Fintype.mem_piFinset.mp hw (t.symm i),funext λ i=>by simp⟩)
    (λ v _=>by rw[A v])
  rw[h5,<- E (λ v=>I (v 0) (v 1) (v 2) (v 3)*(c (v 0)*c (v 1)*c (v 2)*c (v 3)))];exact Y
 refine B.trans_eq ?_;simp only[add_mul,fSA];have D:∀ (z i₁ i₂ i₃:Fin 4),({z,i₁,i₂,i₃}:Finset (Fin 4))=fU -> (∑ q∈S,∑ n∈S,∑ m∈S,∑ g∈S,I (![q,n,m,g] z) (![q,n,m,g] i₁) (![q,n,m,g] i₂) (![q,n,m,g] i₃) *(c q*c n*c m*c g))=Q:=λ z i₁ i₂ i₃ hsurj=>by
  let f:Fin 4->Fin 4:=![z,i₁,i₂,i₃];have V:Function.Surjective f:=λ y=>by
   have hy:y∈({z,i₁,i₂,i₃}:Finset (Fin 4)):=by rw[hsurj];exact f1 y
   simp only[Finset.mem_insert,Finset.mem_singleton] at hy;rcases hy with rfl | rfl | rfl | rfl
   ·exact ⟨0,rfl⟩
   ·exact ⟨1,rfl⟩
   ·exact ⟨2,rfl⟩
   ·exact ⟨3,rfl⟩
  exact K (Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr V,V⟩)
 have e1:=D 2 3 1 0 (by decide);have e2:=D 1 3 2 0 (by decide);have e3:=D 1 2 3 0 (by decide);have e4:=D 2 3 0 1 (by decide);have e5:=D 0 3 2 1 (by decide);have e6:=D 0 2 3 1 (by decide);have e7:=D 1 3 0 2 (by decide);have e8:=D 0 3 1 2 (by decide);have e9:=D 0 1 3 2 (by decide);have h8:=D 1 2 0 3 (by decide);have h7:=D 0 2 1 3 (by decide);have h6:=D 0 1 2 3 (by decide);simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at e1 e2 e3 e4 e5 e6 e7 e8 e9 h8 h7 h6;rw[e1,e2,e3,e4,e5,e6,e7,e8,e9,h8,h7,h6];ring
lemma kF (m q:ℤ):∑ j∈Finset.Ioc m q,(2:RR)^((j:RR)/2)<=4*(2:RR)^((q:RR)/2):=by
 by_cases hmk:q<=m
 ·have h:Finset.Ioc m q=∅:=Finset.Ioc_eq_empty (not_lt.mpr hmk)
  rw[h,Finset.sum_empty];positivity
 ·push_neg at hmk
  have n:(2:RR)^(-(1/2:RR))<=3/4:=by
   have p:(4/3:RR)<=(2:RR)^(1/2:RR):=by rw[<- bS,Real.le_sqrt (by norm_num) (by norm_num)];norm_num
   rw[rNg (by norm_num:(0:ℝ)<=2)]
   calc
    ((2:RR)^(1/2:RR))⁻¹<=(4/3:RR)⁻¹:=inv_anti₀ n0 p
    _=3/4:=n0
  have c:∀ d:ℕ,∑ r∈Finset.range d,((2:RR)^(-(1/2:RR)))^r<=4:=λ d=>by
   induction d with
   | zero=>simp
   | succ d ih=>
    rw[Finset.sum_range_succ'];simp only[pow_zero,pow_succ',<- cP];have g:0<=∑ r∈Finset.range d,((2:RR)^(-(1/2:RR)))^r:=bi λ _ _=>by positivity
    nlinarith [aw (by norm_num:(0:RR)<=2) (-(1/2:RR))]
  have k:∑ j∈Finset.Ioc m q,(2:RR)^((j:RR)/2) = (2:RR)^((q:RR)/2)*∑ r∈Finset.range (q-m).toNat,((2:RR)^(-(1/2:RR)))^r:=by
   rw[cP];refine Finset.sum_nbij (λ j=>(q-j).toNat) (λ j hj=>by simp only[bP] at hj;simp only[Finset.mem_range];omega) (λ a ha b hb hab=>by simp only[Finset.mem_coe,bP] at ha hb;dsimp only at hab;omega) (λ r hr=>⟨q-(r:ℤ),by simp only[Finset.mem_coe,Finset.mem_range] at hr;simp only[Finset.mem_coe,bP];omega,
     by simp only[Finset.mem_coe,Finset.mem_range] at hr;dsimp only;omega⟩)
    (λ j hj=>by
     simp only[bP] at hj;rw[<- bv ((2:ℝ)^(-(1/2:ℝ))),<- bw (by norm_num:(0:ℝ)<=2),<- bU (by norm_num:(0:RR)<2)];congr 1;have e:(((q-j).toNat:ℕ):RR)=(q:RR)-(j:RR):=by exact_mod_cast (iTN' (by omega:0<=q-j))
     rw[e];ring)
  rw[k,ce];exact mR (c _) P0
def wS:RR:=
 12*(24*zK)^2*(3*vX^2)*(2/(1-(2:RR)^(-(1/2:RR))))
lemma wD:0<=wS:=by
 unfold wS;have b:(2:RR)^(-(1/2:RR))<1:=by rw[rNg (by norm_num:(0:ℝ)<=2)];exact inv_lt_one_of_one_lt₀ (by rw[<- bS];exact Real.lt_sqrt_of_sq_lt (by norm_num:(1:ℝ)^2<2))
 have a:0<1-(2:RR)^(-(1/2:RR)):=sPs.mpr b;exact mN (mN (mN P0 P0) P0) (dN n0 a.le)
lemma zR {a b:RR} (hab:a<=b) (n:ℤ) (u:RR->SW R3 CC) {η A2:RR} (hη:0<=η) (hA2:0<=A2) (hgrad:∀ t∈Icc a b,∀ j:F3,∫ x,‖fderiv RR (qk ((2:RR)^n) P0 (u t):C3) x (e3 j)‖^2<=η^2) (hcont:∀ k≤n,∀ j:F3,ContinuousOn (λ t:RR=>(∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/6:RR)) (Icc a b)) (hLTS:∀ m:ℤ,m<=n -> ∑ k∈Finset.Ioc m n,∑ j,∫ t in Icc a b,(∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/3:RR)<=A2):∫⁻ t in Icc a b,(⨆ x:R3,‖(qk ((2:RR)^n) P0 (u t):C3) x‖ₑ)^(4:RR) <= eR (wS*η^2*A2):=by
 let g:ℤ->RR->RR:=λ k t=>∑ j,(∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/6:RR);let c:ℤ->RR->RR:=λ k t=>min (zK*(2:RR)^((k:RR)/2)*(6*η)) (vX*(2:RR)^(-(k:RR)/2)*g k t);have h4:∀ k t,0<=g k t:=λ k t=>bi λ _ _=>aw (iN λ _=>by positivity) _;have s:∀ k t,0<=c k t:=λ k t=>le_min (mN (mN k8 P0) P0) (mN (mN kQ P0) (h4 k t));have E:∀ k≤n,ContinuousOn (c k) (Icc a b):=λ k hkn=>(aL.min aP).cC (continuousOn_const.prodMk (continuousOn_const.mul (cFS _ λ j _=>hcont k hkn j)));have L:∀ t∈Icc a b,∀ k≤n,∀ x:R3,‖(qc k (u t):C3) x‖<=c k t:=λ t ht k hkn x=>by
  have pn:((2:RR)^k)^(1/2:RR)=(2:RR)^((k:RR)/2):=by rw[<- rRI (2:ℝ) k,<- bw (by norm_num:(0:ℝ)<=2)];ring_nf
  have po:((2:RR)^k)^(-1/2:RR)=(2:RR)^(-(k:RR)/2):=by rw[<- rRI (2:ℝ) k,<- bw (by norm_num:(0:ℝ)<=2)];ring_nf
  refine le_min ?_ ?_
  ·have pb:=k3 k (u t) x
   rw[pn] at pb;refine pb.trans ?_;change zK*(2:ℝ)^((k:ℝ)/2) *(∑ j,∫ y,‖fderiv RR (qc k (u t):C3) y (e3 j)‖^2)^(1/2:RR)<=_;refine mL ?_ (mN k8 P0);have hn:∑ j,∫ y,‖fderiv RR (qc k (u t):C3) y (e3 j)‖^2<=(6*η)^2:=by
    have h1:∑ j,∫ y,‖fderiv RR (qc k (u t):C3) y (e3 j)‖^2 <= ∑ _j:F3,η^2:=(kK hkn (u t)).trans (ck λ j _=>hgrad t ht j);have h2:∑ _j:Fin 3,η^2=3*η^2:=(by simp);nlinarith [sN η]
   have C:=ax (bi λ _ _=>iN λ _=>by positivity) hn (by positivity:(0:RR)<=1/2);rw[<- bv (6*η) 2,<- bw (by positivity)] at C;norm_num at C;exact C
  ·have pa:=vZ k (u t) x
   rw[po] at pa;exact pa
 let F:ℕ->RR->EE:=λ N t=>eR ((∑ k∈Finset.Ioc (n-(N:ℤ)) n,c k t)^4);have h6:Monotone F:=λ pf N₂ hN t=>by refine ao (aS (bi λ k _=>s k t) ?_ 4);refine bL (λ k hk=>?_) (λ k _ _=>s k t);simp only[bP] at hk ⊢;omega
 have hg:∀ N:ℕ,AEMeasurable (F N) (vl.restrict (Icc a b)):=λ N=>by
  have hs:ContinuousOn (λ t:RR=>(∑ k∈Finset.Ioc (n-(N:ℤ)) n,c k t)^4) (Icc a b):=(cFS _ λ k hk=>E k (bP.mp hk).2).pow 4;exact (ab.cC hs).aE az
 have ph:∀ t∈Icc a b,(⨆ x:R3,‖(qk ((2:RR)^n) P0 (u t):C3) x‖ₑ)^(4:RR)<=⨆ N:ℕ,F N t:=λ t ht=>by
  have p0:(⨆ x:R3,‖(qk ((2:RR)^n) P0 (u t):C3) x‖ₑ) <= ⨆ N:ℕ,eR (∑ k∈Finset.Ioc (n-(N:ℤ)) n,c k t):=by
   refine iSup_le λ x=>?_;have Y:=vU (u t) x;have z:Filter.Tendsto (λ N:ℕ=>(qk ((2:RR)^(n-(N:ℤ))) P0 (u t):C3) x) Filter.atTop (nhds 0):=by rw[Metric.tendsto_atTop] at Y ⊢;intro ε pg;obtain ⟨hl,hv⟩:=Y ε pg;refine ⟨(hl+n.natAbs+1),λ N hN=>?_⟩;have hm:∃ M:ℕ,n-(N:ℤ)=-(M:ℤ)/\hl<=M:=⟨(N-n).toNat,by omega,by omega⟩;obtain ⟨M,pe,pd⟩:=hm;have h1:=hv M pd;simpa only [<- pe] using h1
   have hq:∀ N:ℕ,‖(qk ((2:RR)^n) P0 (u t):C3) x - (qk ((2:RR)^(n-(N:ℤ))) P0 (u t):C3) x‖ <= ∑ k∈Finset.Ioc (n-(N:ℤ)) n,c k t:=λ N=>by rw[zv (by omega:n-(N:ℤ)<=n) (u t) x];exact (norm_sum_le _ _).trans (ck λ k hk=>L t ht k (bP.mp hk).2 x)
   have hp:∀ N:ℕ,‖(qk ((2:RR)^n) P0 (u t):C3) x‖ₑ <= ‖(qk ((2:RR)^(n-(N:ℤ))) P0 (u t):C3) x‖ₑ +⨆ M:ℕ,eR (∑ k∈Finset.Ioc (n-(M:ℤ)) n,c k t):=λ N=>by
    have hy:‖(qk ((2:RR)^n) P0 (u t):C3) x‖ₑ <= ‖(qk ((2:RR)^(n-(N:ℤ))) P0 (u t):C3) x‖ₑ +‖(qk ((2:RR)^n) P0 (u t):C3) x - (qk ((2:RR)^(n-(N:ℤ))) P0 (u t):C3) x‖ₑ:=by
     have hr:(qk ((2:RR)^n) P0 (u t):C3) x = (qk ((2:RR)^(n-(N:ℤ))) P0 (u t):C3) x +((qk ((2:RR)^n) P0 (u t):C3) x - (qk ((2:RR)^(n-(N:ℤ))) P0 (u t):C3) x):=r0
     conv_lhs=>rw[hr]
     exact enorm_add_le _ _
    refine hy.trans (c9 le_rfl ?_);rw[<- cJ];exact (ao (hq N)).trans (le_iSup (λ M:ℕ=>eR (∑ k∈Finset.Ioc (n-(M:ℤ)) n,c k t)) N)
   have R:Filter.Tendsto (λ N:ℕ=>‖(qk ((2:RR)^(n-(N:ℤ))) P0 (u t):C3) x‖ₑ) Filter.atTop (nhds 0):=by simpa only [enorm_zero] using z.enorm
   have X:Filter.Tendsto (λ N:ℕ=>‖(qk ((2:RR)^(n-(N:ℤ))) P0 (u t):C3) x‖ₑ +⨆ M:ℕ,eR (∑ k∈Finset.Ioc (n-(M:ℤ)) n,c k t)) Filter.atTop (nhds (0+⨆ M:ℕ,eR (∑ k∈Finset.Ioc (n-(M:ℤ)) n,c k t))):=R.add c7;have p6:=ge_of_tendsto X (fOF hp);simpa only [zAd] using p6
  have C:=eL p0 (by norm_num:(0:RR)<=4);refine C.trans ?_;have D:Monotone (λ y:EE=>y^(4:RR)):=λ _ _ h=>eL h n0;have K:(⨆ N:ℕ,eR (∑ k∈Finset.Ioc (n-(N:ℤ)) n,c k t))^(4:RR) = ⨆ N:ℕ,(eR (∑ k∈Finset.Ioc (n-(N:ℤ)) n,c k t))^(4:RR):=by
   refine le_antisymm ?_ (iSup_le λ N=>D (le_iSup (λ M:ℕ=>eR (∑ k∈Finset.Ioc (n-(M:ℤ)) n,c k t)) N));have p7:⨆ N:ℕ,eR (∑ k∈Finset.Ioc (n-(N:ℤ)) n,c k t) <= (⨆ N:ℕ,(eR (∑ k∈Finset.Ioc (n-(N:ℤ)) n,c k t))^(4:RR))^(1/4:RR):=by
    refine iSup_le λ N=>?_;have h1:(eR (∑ k∈Finset.Ioc (n-(N:ℤ)) n,c k t))^(4:RR) <= ⨆ M:ℕ,(eR (∑ k∈Finset.Ioc (n-(M:ℤ)) n,c k t))^(4:RR):=le_iSup (λ M:ℕ=>(eR (∑ k∈Finset.Ioc (n-(M:ℤ)) n,c k t))^(4:RR)) N;have h2:=eL h1 (by norm_num:(0:RR)<=1/4);rw[<- eRM',show (4:ℝ)*(1/4:ℝ)=1 by norm_num,eR1'] at h2
    exact h2
   have h3:=eL p7 (by norm_num:(0:RR)<=4);rw[<- eRM',show (1/4:ℝ)*(4:ℝ)=1 by norm_num,eR1'] at h3
   exact h3
  rw[K];refine iSup_mono λ N=>cL ?_;dsimp only [F];rw[aq (bi λ k _=>s k t),
   show (4:RR)=((4:ℕ):RR) by norm_num,bu]
 calc
  ∫⁻ t in Icc a b,(⨆ x:R3,‖(qk ((2:RR)^n) P0 (u t):C3) x‖ₑ)^(4:RR)
   <= ∫⁻ t in Icc a b,⨆ N:ℕ,F N t:=
    setLIntegral_mono_ae' az (aA _ λ t ht=>ph t ht)
  _=⨆ N:ℕ,∫⁻ t in Icc a b,F N t:=
    lIS hg (aA _ λ t pf N₂ hN=>h6 hN t)
  _<=eR (wS*η^2*A2):=by
    refine iSup_le λ N=>?_
    set m:ℤ:=n-(N:ℤ)
    set S:Finset ℤ:=Finset.Ioc m n
    have h5:ContinuousOn (λ t:RR=>(∑ k∈S,c k t)^4) (Icc a b):=
     (cFS S λ k hk=>E k (bP.mp hk).2).pow 4
    have Q:a3 (λ t:RR=>(∑ k∈S,c k t)^4) (Icc a b) vl:=
     h5.integrableOn_Icc
    rw[<- aX Q (aA _ λ t=>by positivity)]
    refine ao ?_
    have hc:∀ t∈Icc a b,(∑ k∈S,c k t)^4 <=
      12*(24*zK*η)^2*vX^2 *
       ∑ e∈S,∑ d∈S.filter (·<=e),(2:RR)^(((d-e:ℤ):RR)/2)*(g d t*g e t):=λ t _=>by
     refine (kA S (λ k=>c k t) λ k _=>s k t).trans ?_
     have he:∀ e∈S,∀ d∈S.filter (·<=e),
       (∑ j∈S.filter (·<=d),c j t)^2*c d t*c e t <=
        (24*zK*η)^2*vX^2 *
         ((2:RR)^(((d-e:ℤ):RR)/2)*(g d t*g e t)):=λ e _ d _=>by
      have h9:∑ j∈S.filter (·<=d),c j t<=(24*zK*η)*(2:RR)^((d:RR)/2):=by
       have p1:S.filter (·<=d) ⊆ Finset.Ioc m d:=λ j hj=>by simp only[bO,bP,S] at hj ⊢;omega
       calc
        ∑ j∈S.filter (·<=d),c j t
         <= ∑ j∈S.filter (·<=d),zK*(2:RR)^((j:RR)/2)*(6*η):=
          ck λ j _=>min_le_left _ _
        _<=∑ j∈Finset.Ioc m d,zK*(2:RR)^((j:RR)/2)*(6*η):=
          bL p1 λ _ _ _=>
           mN (mN k8 P0) P0
        _=(6*zK*η)*∑ j∈Finset.Ioc m d,(2:RR)^((j:RR)/2):=by rw[cP];refine bf rfl λ j _=>by ring
        _<=(6*zK*η)*(4*(2:RR)^((d:RR)/2)):=
          mL (kF m d) (mN (mN n0 k8) hη)
        _=(24*zK*η)*(2:RR)^((d:RR)/2):=r0
      have B:(∑ j∈S.filter (·<=d),c j t)^2<=(24*zK*η)^2*(2:RR)^(d:RR):=by
       have h1:=aS (bi λ _ _=>s _ _) h9 2;rw[cm,<- bv ((2:ℝ)^((d:ℝ)/2)) 2,<- bw (by norm_num:(0:RR)<=2)] at h1;have h2:((d:RR)/2)*((2:ℕ):RR)=(d:RR):=n0;rwa [h2] at h1
      have pl:c d t<=vX*(2:RR)^(-(d:RR)/2)*g d t:=min_le_right _ _;have pk:c e t<=vX*(2:RR)^(-(e:RR)/2)*g e t:=min_le_right _ _;have ho:(∑ j∈S.filter (·<=d),c j t)^2*c d t*c e t <= ((24*zK*η)^2*(2:RR)^(d:RR)) *(vX*(2:RR)^(-(d:RR)/2)*g d t) *(vX*(2:RR)^(-(e:RR)/2)*g e t):=cl (cl B pl (s d t) P0) pk (s e t) (mN P0 (mN (mN kQ P0) (h4 d t)));refine ho.trans_eq ?_;have p8:(2:RR)^(d:RR)*(2:RR)^(-(d:RR)/2)*(2:RR)^(-(e:RR)/2) = (2:RR)^(((d-e:ℤ):RR)/2):=by rw[<- bU (by norm_num:(0:ℝ)<2),<- bU (by norm_num:(0:ℝ)<2)];congr 1;push_cast;ring
      calc
       ((24*zK*η)^2*(2:RR)^(d:RR)) *
         (vX*(2:RR)^(-(d:RR)/2)*g d t) *
         (vX*(2:RR)^(-(e:RR)/2)*g e t)
        = (24*zK*η)^2*vX^2 *
         (((2:RR)^(d:RR)*(2:RR)^(-(d:RR)/2)*(2:RR)^(-(e:RR)/2))*(g d t*g e t)):=r0
       _=(24*zK*η)^2*vX^2*((2:RR)^(((d-e:ℤ):RR)/2)*(g d t*g e t)):=by rw[p8]
     have A:=ck λ e hk₄=>ck λ d hk₃=>he e hk₄ d hk₃;simp_rw [<- cP] at A;have pp:=mL A (by norm_num:(0:RR)<=12);linarith
    have v:∀ d∈S,∀ e∈S,a3 (λ t:RR=>g d t*g e t) (Icc a b) vl:=λ d hk₃ e hk₄=>((cFS _ λ j _=>hcont d (bP.mp hk₃).2 j).mul (cFS _ λ j _=>hcont e (bP.mp hk₄).2 j)).integrableOn_Icc;have W:a3 (λ t:RR=>12*(24*zK*η)^2*vX^2 *∑ e∈S,∑ d∈S.filter (·<=e),(2:RR)^(((d-e:ℤ):RR)/2)*(g d t*g e t)) (Icc a b) vl:=(bk S λ e hk₄=>bk (S.filter (·<=e)) λ d hk₃=>(v d (bO.mp hk₃).1 e hk₄).const_mul _).const_mul _;have r:=sIM Q W az hc;rw[b1,bl S λ e hk₄=>bk (S.filter (·<=e)) λ d hk₃=>(v d (bO.mp hk₃).1 e hk₄).const_mul _] at r;have I:∑ e∈S,∫ t in Icc a b,∑ d∈S.filter (·<=e),(2:RR)^(((d-e:ℤ):RR)/2)*(g d t*g e t) = ∑ e∈S,∑ d∈S.filter (·<=e),(2:RR)^(((d-e:ℤ):RR)/2)*∫ t in Icc a b,g d t*g e t:=by refine bf rfl λ e hk₄=>?_;rw[bl (S.filter (·<=e)) λ d hk₃=>(v d (bO.mp hk₃).1 e hk₄).const_mul _];refine bf rfl λ d _=>b1 _ _
    rw[I] at r;let p:ℤ->RR:=λ k=>(∫ t in Icc a b,(g k t)^2)^(1/2:RR);have q:∀ k,0<=p k:=λ k=>aw (iN λ _=>sN _) _;have pm:∀ d∈S,∀ e∈S,∫ t in Icc a b,g d t*g e t<=p d*p e:=λ d hk₃ e hk₄=>by
     have h8:a3 (λ t:RR=>(g d t)^2) (Icc a b) vl:=((cFS _ λ j _=>hcont d (bP.mp hk₃).2 j).pow 2).integrableOn_Icc;have h7:a3 (λ t:RR=>(g e t)^2) (Icc a b) vl:=((cFS _ λ j _=>hcont e (bP.mp hk₄).2 j).pow 2).integrableOn_Icc
     by_cases h3z:p d=0
     ·have hx:∫ t in Icc a b,(g d t)^2=0:=by
       have B:p d^2=∫ t in Icc a b,(g d t)^2:=by dsimp only [p];rw[<- bv _ 2,<- bw (iN λ _=>sN _)];norm_num
       rw[<- B,h3z];norm_num
      have hu:=(integral_eq_zero_iff_of_nonneg (λ _=>sN _) h8).mp hx;have H:∫ t in Icc a b,g d t*g e t=0:=by refine integral_eq_zero_of_ae ?_;filter_upwards [hu] with t ht;have:g d t=0:=eq_zero_of_pow_eq_zero ht;simp[this]
      rw[H,h3z,cK]
     ·by_cases h4z:p e=0
      ·have hw:∫ t in Icc a b,(g e t)^2=0:=by
        have B:p e^2=∫ t in Icc a b,(g e t)^2:=by dsimp only [p];rw[<- bv _ 2,<- bw (iN λ _=>sN _)];norm_num
        rw[<- B,h4z];norm_num
       have hu:=(integral_eq_zero_iff_of_nonneg (λ _=>sN _) h7).mp hw;have H:∫ t in Icc a b,g d t*g e t=0:=by refine integral_eq_zero_of_ae ?_;filter_upwards [hu] with t ht;have:g e t=0:=eq_zero_of_pow_eq_zero ht;simp[this]
       rw[H,h4z,ci]
      ·have hi:0<p d:=cf (q d) (Ne.symm h3z)
       have hh:0<p e:=cf (q e) (Ne.symm h4z);have U:∀ t∈Icc a b,g d t*g e t <= (1/2)*(p e/p d)*(g d t)^2+(1/2)*(p d/p e)*(g e t)^2:=λ t _=>by
        have B:0<=(p e*g d t-p d*g e t)^2:=sN _;have p5:2*(p d*p e)*(g d t*g e t) <= p e^2*(g d t)^2+p d^2*(g e t)^2:=l0;have p9:=bB p5 (mPs (by norm_num:(0:RR)<2) (mPs hi hh)).le;have hL:2*(p d*p e)*(g d t*g e t)/(2*(p d*p e))=g d t*g e t:=by field_simp [hi.ne',hh.ne']
        have hR:(p e^2*(g d t)^2+p d^2*(g e t)^2)/(2*(p d*p e)) = (1/2)*(p e/p d)*(g d t)^2+(1/2)*(p d/p e)*(g e t)^2:=by field_simp [hi.ne',hh.ne']
        rwa [hL,hR] at p9
       have J:a3 (λ t:RR=>(1/2)*(p e/p d)*(g d t)^2 +(1/2)*(p d/p e)*(g e t)^2) (Icc a b) vl:=(h8.const_mul _).add (h7.const_mul _)
       calc
        ∫ t in Icc a b,g d t*g e t
         <= ∫ t in Icc a b,(1/2)*(p e/p d)*(g d t)^2+(1/2)*(p d/p e)*(g e t)^2:=
          sIM (v d hk₃ e hk₄) J az U
        _=(1/2)*(p e/p d)*(∫ t in Icc a b,(g d t)^2) +
          (1/2)*(p d/p e)*(∫ t in Icc a b,(g e t)^2):=by
          have pc:=iA (h8.const_mul ((1/2)*(p e/p d))) (h7.const_mul ((1/2)*(p d/p e)))
          rw[pc,b1,b1]
        _=p d*p e:=by
          have hx:∫ t in Icc a b,(g d t)^2=p d^2:=by dsimp only [p];rw[<- bv _ 2,<- bw (iN λ _=>sN _)];norm_num
          have hw:∫ t in Icc a b,(g e t)^2=p e^2:=by dsimp only [p];rw[<- bv _ 2,<- bw (iN λ _=>sN _)];norm_num
          rw[hx,hw];field_simp [hi.ne',hh.ne'];ring
    have hb:∑ e∈S,∑ d∈S.filter (·<=e),(2:RR)^(((d-e:ℤ):RR)/2)*(p d*p e) <= (2/(1-(2:RR)^(-(1/2:RR))))*∑ k∈S,(p k)^2:=by
     have w:=kq S (α:=1/2) n0 p p (λ k _=>q k) (λ k _=>q k);have T:(∑ k∈S,(p k)^2)^(1/2:RR)*(∑ k∈S,(p k)^2)^(1/2:RR) = ∑ k∈S,(p k)^2:=by
      by_cases hz:∑ k∈S,(p k)^2=0
      ·rw[hz,ba (by norm_num),ci]
      ·have p4:0<∑ k∈S,(p k)^2:=cf (bi λ _ _=>sN _) (Ne.symm hz)
       rw[<- bU p4];norm_num
     rw[ca,T] at w;have p2:∀ e∈S,∑ d∈S.filter (·<=e),(2:RR)^(((d-e:ℤ):RR)/2)*(p d*p e) <= ∑ d∈S,(2:RR)^(-(1/2*|(d-e:RR)|))*p d*p e:=λ e _=>by
      calc
       ∑ d∈S.filter (·<=e),(2:RR)^(((d-e:ℤ):RR)/2)*(p d*p e)
        = ∑ d∈S.filter (·<=e),(2:RR)^(-(1/2*|(d-e:RR)|))*p d*p e:=by
         refine bf rfl λ d hk₃=>?_
         have pj:(d:RR)<=(e:RR):=by exact_mod_cast (bO.mp hk₃).2
         rw[abs_of_nonpos (sub_nonpos.mpr pj),ca]
         congr 2;push_cast;ring
       _<=∑ d∈S,(2:RR)^(-(1/2*|(d-e:RR)|))*p d*p e:=
         bL (Finset.filter_subset _ _)
          λ _ _ _=>mN (mN P0 (q _)) (q _)
     exact ((ck p2).trans_eq bQ).trans w
    have G:∑ k∈S,(p k)^2<=3*A2:=by
     have V:∀ k∈S,(p k)^2 <= 3*∑ j,∫ t in Icc a b,(∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/3:RR):=λ k hk=>by
      have B:(p k)^2=∫ t in Icc a b,(g k t)^2:=by dsimp only [p];rw[<- bv _ 2,<- bw (iN λ _=>sN _)];norm_num
      rw[B];have p3:∀ t∈Icc a b,(g k t)^2 <= 3*∑ j,(∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/3:RR):=λ t _=>by
       dsimp only [g];simp only[Fin.sum_univ_three];have Z:∀ j:F3,((∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/6:RR))^2 = (∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/3:RR):=λ j=>by rw[<- bv _ 2,<- bw (iN λ _=>by positivity)];norm_num
       rw[<- Z 0,<- Z 1,<- Z 2];nlinarith [sN ((∫ x,‖fderiv RR (qc k (u t):C3) x (e3 0)‖^6)^(1/6:RR) - (∫ x,‖fderiv RR (qc k (u t):C3) x (e3 1)‖^6)^(1/6:RR)),sN ((∫ x,‖fderiv RR (qc k (u t):C3) x (e3 1)‖^6)^(1/6:RR) - (∫ x,‖fderiv RR (qc k (u t):C3) x (e3 2)‖^6)^(1/6:RR)),sN ((∫ x,‖fderiv RR (qc k (u t):C3) x (e3 2)‖^6)^(1/6:RR) - (∫ x,‖fderiv RR (qc k (u t):C3) x (e3 0)‖^6)^(1/6:RR))]
      have P:∀ j:F3,a3 (λ t:RR=>(∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/3:RR)) (Icc a b) vl:=λ j=>by
       have hf:=(hcont k (bP.mp hk).2 j).pow 2;have hr:(λ t:RR=>((∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/6:RR))^2) = λ t:RR=>(∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/3:RR):=by ext t;rw[<- bv _ 2,<- bw (iN λ _=>by positivity)];norm_num
       rw[<- hr];exact hf.integrableOn_Icc
      have h0:a3 (λ t:RR=>(g k t)^2) (Icc a b) vl:=((cFS _ λ j _=>hcont k (bP.mp hk).2 j).pow 2).integrableOn_Icc
      calc
       ∫ t in Icc a b,(g k t)^2
        <= ∫ t in Icc a b,3*∑ j,(∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/3:RR):=
         sIM h0 ((bk fU λ j _=>P j).const_mul 3) az p3
       _=3*∑ j,∫ t in Icc a b,(∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/3:RR):=by rw[b1,bl fU λ j _=>P j]
     calc
      ∑ k∈S,(p k)^2
       <= ∑ k∈S,3*∑ j,∫ t in Icc a b,(∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/3:RR):=
        ck V
      _=3*∑ k∈S,∑ j,∫ t in Icc a b,(∫ x,‖fderiv RR (qc k (u t):C3) x (e3 j)‖^6)^(1/3:RR):=by rw[<- cP]
      _<=3*A2:=mL (hLTS m (by omega)) n0
    have ha:∑ e∈S,∑ d∈S.filter (·<=e),(2:RR)^(((d-e:ℤ):RR)/2)*∫ t in Icc a b,g d t*g e t <= (2/(1-(2:RR)^(-(1/2:RR))))*(3*A2):=by
     have h1:∑ e∈S,∑ d∈S.filter (·<=e),(2:RR)^(((d-e:ℤ):RR)/2)*∫ t in Icc a b,g d t*g e t <= ∑ e∈S,∑ d∈S.filter (·<=e),(2:RR)^(((d-e:ℤ):RR)/2)*(p d*p e):=ck λ e hk₄=>ck λ d hk₃=>mL (pm d (bO.mp hk₃).1 e hk₄) (aw (by norm_num:(0:RR)<=2) _);have hd:0<=2/(1-(2:RR)^(-(1/2:RR))):=by
      have pi:(2:RR)^(-(1/2:RR))<1:=by rw[rNg (by norm_num:(0:ℝ)<=2)];exact inv_lt_one_of_one_lt₀ (by rw[<- bS];exact Real.lt_sqrt_of_sq_lt (by norm_num:(1:ℝ)^2<2))
      exact dN n0 (sPs.mpr pi).le
     exact (h1.trans hb).trans (mL G hd)
    refine r.trans ((mL ha (mN (mN n0 (sN _)) (sN _))).trans_eq ?_);unfold wS;ring
def jh:RR:=qX (3/2)
lemma kC:0<=jh:=qT (3/2)
lemma kN (k:ℤ) (j:F3) (f g:SW R3 CC):|(∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^6)^(1/6:RR) - (∫ x,‖fderiv RR (qc k g:C3) x (e3 j)‖^6)^(1/6:RR)| <= jh*(2:RR)^k*(∫ x,‖fderiv RR ((f-g:SW R3 CC):C3) x (e3 j)‖^2)^(1/2:RR):=by
 have b:∀ h:SW R3 CC,(∫ x,‖(h:C3) x‖^6)^(1/6:RR)=(eLpNorm (h:C3) 6 vl).toReal:=λ h=>by
  rw[eLR (by norm_num) (by norm_num)];simp only[c1];rw[<- eTR,<- ap (iN λ _=>by positivity)];congr 2;have G:Integrable (λ x:R3=>‖(h:C3) x‖^6) vl:=by simpa [Real.rpow_ofNat] using qi h (p:=6) (by norm_num)
  rw[aX G (aA _ λ _=>by positivity)];refine lC λ x=>by rw[<- cJ,aq (nN _),show (6:ℝ)=((6:ℕ):ℝ) by norm_num,bu]
 have a:sP j (qc k f)-sP j (qc k g)=qc k (sP j (f-g)):=by
  unfold qc;rw[ja,ja];refine SchwartzMap.ext λ x=>?_;change (qC (qN k) (sP j f):R3->ℂ) x-(qC (qN k) (sP j g):R3->ℂ) x = (qC (qN k) (sP j (f-g)):C3) x;have E:sP j (f-g)=sP j f-sP j g:=by refine SchwartzMap.ext λ y=>?_;change fderiv ℝ ((f-g:SW R3 ℂ):R3->ℂ) y (e3 j) = fderiv RR (f:C3) y (e3 j)-fderiv RR (g:C3) y (e3 j);have P:=(f.smooth 2).df n0 y;have N:=(g.smooth 2).df n0 y;have e:((f-g:SW R3 CC):C3)=(f:C3)-(g:C3):=rfl;rw[e,fderiv_sub P N];rfl
  rw[E,qY,qY,qY];have L:Integrable (fourierInv (qN k:C3)) vl:=by rw[<- c8];exact (fourierInv (qN k)).integrable
  have c:∀ h:SW R3 CC,Integrable (λ y:R3=>fourierInv (qN k:C3) (x-y)*(h:C3) y) vl:=λ h=>by
   obtain ⟨C,Q⟩:=h.decay' 0 0;have D:Integrable (λ y:R3=>‖fourierInv (qN k:C3) (x-y)‖) vl:=(Measure.measurePreserving_sub_left vl x).integrable_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr L.norm;refine (D.const_mul (max C 0)).mono' ?_ (aA _ λ y=>?_)
   ·have K:Continuous (fourierInv (qN k:C3)):=by
     rw[<- c8];exact (fourierInv (qN k)).continuous
    exact ((K.comp (cC.sub aQ)).mul h.cn).aM
   ·rw[nM,ce]
    have H:‖(h:C3) y‖<=max C 0:=(by change ‖h.toFun y‖<=C;simpa [bK] using Q y:‖(h:R3->ℂ) y‖<=C).trans (bd _ _);exact mR H (nN _)
  have A:(λ y:R3=>fourierInv (qN k:C3) (x-y)*((sP j f-sP j g:SW R3 CC):C3) y) = λ y:R3=>fourierInv (qN k:C3) (x-y)*(sP j f:C3) y - fourierInv (qN k:C3) (x-y)*(sP j g:C3) y:=by ext y;change _*((sP j f:R3->ℂ) y-(sP j g:R3->ℂ) y)=_;ring
  rw[A,iS (c _) (c _)]
 have z:|(∫ x,‖(sP j (qc k f):C3) x‖^6)^(1/6:RR) - (∫ x,‖(sP j (qc k g):C3) x‖^6)^(1/6:RR)| <= (∫ x,‖(qc k (sP j (f-g)):C3) x‖^6)^(1/6:RR):=by
  rw[b,b,b,abs_sub_le_iff];have d:∀ u v:SW R3 CC,(eLpNorm (u:C3) 6 vl).toReal-(eLpNorm (v:C3) 6 vl).toReal <= (eLpNorm ((u-v:SW R3 CC):C3) 6 vl).toReal:=λ u v=>by
   have M:eLpNorm (u:C3) 6 vl<=eLpNorm (v:C3) 6 vl+eLpNorm ((u-v:SW R3 CC):C3) 6 vl:=by
    have e:(u:C3)=(v:C3)+((u-v:SW R3 CC):C3):=by ext x;change (u:R3->ℂ) x=(v:R3->ℂ) x+((u:R3->ℂ) x-(v:R3->ℂ) x);ring
    conv_lhs=>rw[e]
    exact eLpNorm_add_le (v.memLp 6 vl).aM ((u-v).memLp 6 vl).aM n0
   have J:=eTm (ENNReal.add_ne_top.mpr ⟨(v.memLp 6 vl).eLpNorm_ne_top,((u-v).memLp 6 vl).eLpNorm_ne_top⟩) M;rw[eTA (v.memLp 6 vl).eLpNorm_ne_top ((u-v).memLp 6 vl).eLpNorm_ne_top] at J;linarith
  constructor
  ·rw[<- a];exact d _ _
  ·have B:eLpNorm ((sP j (qc k g)-sP j (qc k f):SW R3 CC):C3) 6 vl = eLpNorm ((sP j (qc k f)-sP j (qc k g):SW R3 CC):C3) 6 vl:=by
    have e:((sP j (qc k g)-sP j (qc k f):SW R3 CC):C3) = -(((sP j (qc k f)-sP j (qc k g):SW R3 CC):C3)):=by ext x;change (sP j (qc k g):R3->ℂ) x-(sP j (qc k f):R3->ℂ) x = -((sP j (qc k f):C3) x-(sP j (qc k g):C3) x);ring
    rw[e,eLpNorm_neg]
   rw[<- a,<- B];exact d _ _
 refine z.trans ?_;have H:=zq (p:=2) (q:=6) (r:=3/2) n0 n0 n0 k (sP j (f-g));have R:(3:RR)/2-3/6=1:=n0;rw[R,r1] at H;have w:(∫ x,‖(qc k (sP j (f-g)):C3) x‖^(6:RR)) = ∫ x,‖(qc k (sP j (f-g)):C3) x‖^6:=by congr 1;ext x;exact bv _ 6
 have s:(∫ x,‖(qc k (sP j (f-g)):C3) x‖^(2:RR))^(1/2:RR) <= (∫ x,‖fderiv RR ((f-g:SW R3 CC):C3) x (e3 j)‖^2)^(1/2:RR):=by
  refine ax (iN λ _=>by positivity) ?_ P0;have I:∀ h:SW R3 CC,∫ x,‖(h:C3) x‖^(2:RR)=∫ x,‖(h:C3) x‖^2:=λ h=>by congr 1;ext x;exact bv _ 2
  rw[I,wu];change _<=∫ x,‖(sP j (f-g):R3->ℂ) x‖^2;rw[wu (sP j (f-g))];have n:Integrable (λ t:R3=>‖fourier (qc k (sP j (f-g)):C3) t‖^2) vl:=by
   have:=((fourier (qc k (sP j (f-g)))).memLp 2 vl).integrable_norm_rpow n0 n0;simpa [bE,ay] using this
  have m:Integrable (λ t:R3=>‖fourier (sP j (f-g):C3) t‖^2) vl:=by
   have:=((fourier (sP j (f-g))).memLp 2 vl).integrable_norm_rpow n0 n0;simpa [bE,ay] using this
  refine bn n m λ t=>?_;rw[qc,wM,kp,k6,nM,a9,rN (kO _),cm];have F:vV (((2:RR)^k)⁻¹ • t)^2<=1:=by
   have h0:=kO (((2:RR)^k)⁻¹ • t);have M:=j8 (((2:RR)^k)⁻¹ • t);nlinarith
  exact br (sN _) F
 rw[w] at H;exact H.trans (mL s (mN kC P0))
end
end OMA.LPToolkit
namespace OMA.LTS_H4
noncomputable section
open OMA.CA
open MeasureTheory Set FourierTransform NLSCritical OMA.LPToolkit Filter
open scoped ENNReal Topology
lemma kx (f:SW R3 CC) (x:R3):Tendsto (λ N:ℕ=>(qk ((2:RR)^(N:ℤ)) P0 f:C3) x) atTop (nhds ((f:C3) x)):=by
 have d:(f:C3) x=∫ a:R3,(fC (inner RR a x):CC)*fourier (f:C3) a:=by
  have c:Integrable (fourier (f:R3->ℂ)) vl:=by rw[<- bE];exact (fourier f).integrable
  have m:fourierInv (fourier (f:C3)) x=(f:C3) x:=cj (f.cn.fourierInv_fourier_eq f.integrable c) x;rw[<- m,bW];simp only[cc,aG]
 have e:∀ N:ℕ,(qk ((2:RR)^(N:ℤ)) P0 f:C3) x = ∫ a:R3,(fC (inner RR a x):CC) *(((qo (((2:RR)^(N:ℤ))⁻¹ • a):RR):CC)*fourier (f:C3) a):=λ N=>by rw[qk,wI,bW];simp only[cc,aG,zy]
 simp_rw [e];rw[d];have c:Integrable (fourier (f:C3)) vl:=by rw[<- bE];exact (fourier f).integrable
 have h:Continuous (fourier (f:C3)):=by rw[<- bE];exact (fourier f).continuous
 refine MeasureTheory.tendsto_integral_of_dominated_convergence (λ a:R3=>‖fourier (f:C3) a‖) ?_ c.norm ?_ ?_
 ·intro N
  have j:Continuous (λ a:R3=>((qo (((2:RR)^(N:ℤ))⁻¹ • a):RR):CC)):=aa.comp ((Real.smoothTransition.continuous.comp ((cC.sub (cN.pow 2)).div_const 3)).comp (aQ.const_smul (((2:RR)^(N:ℤ))⁻¹)));exact (((continuous_subtype_val.comp ag).comp (aQ.inner cC)).mul (j.mul h)).aM
 ·intro N
  refine aA _ λ a=>?_;rw[nM,Circle.norm_coe,cw,nM,a9,rN (qE _)];exact br (nN _) (qL _)
 ·refine aA _ λ a=>?_
  have m:∀ᶠ N:ℕ in atTop,qo (((2:RR)^(N:ℤ))⁻¹ • a)=1:=by
   obtain ⟨b,k⟩:=exists_nat_gt ‖a‖;filter_upwards [Filter.eventually_ge_atTop b] with N q;refine wd ?_;rw[cd,rN (by positivity),inv_mul_le_iff₀ (by positivity),cv];have r:(N:RR)<=(2:RR)^(N:ℤ):=by rw[zpow_natCast];exact_mod_cast (Nat.lt_two_pow_self (n:=N)).le
   have p:(b:RR)<=(N:RR):=by exact_mod_cast q
   linarith
  refine c7.congr' ?_;filter_upwards [m] with N g;rw[g];simp
lemma ke (k:ℤ) (f:SW R3 CC):(qc k f:C3) = fourierInv (λ a:R3=>((Real.smoothTransition ((4-‖((2:RR)^k)⁻¹ • a‖^2)/3) - Real.smoothTransition ((4-‖((2:RR)^(k-1))⁻¹ • a‖^2)/3):RR):CC) *fourier (f:C3) a):=by ext x;rw[qc,wI];refine congrArg (λ g:C3=>fourierInv g x) ?_;ext a;rw[vO];rfl
lemma jc {M:RR} (d:0<M) (j:F3) (f:SW R3 CC):sP j (qk M d f)=qk M d (sP j f):=by
 have b:fourier (sP j (qk M d f))=fourier (qk M d (sP j f)):=by refine SchwartzMap.ext λ a=>?_;change fourier (sP j (qk M d f):R3->ℂ) a=fourier (qk M d (sP j f):R3->ℂ) a;rw[zT,w5,w5,zT];ring
 have c:=congrArg (fourierInv:SW R3 CC->SW R3 CC) b;simpa only [FourierTransform.fourierInv_fourier_eq] using c
lemma k7 {M:RR} (d:0<M) (j:F3) (f:SW R3 CC):∫ x,‖fderiv RR (qk M d f:C3) x (e3 j)‖^2 <= ∫ x,‖fderiv RR (f:C3) x (e3 j)‖^2:=by
 have c:(λ x:R3=>‖fderiv RR (qk M d f:C3) x (e3 j)‖^2) = λ x:R3=>‖(qk M d (sP j f):C3) x‖^2:=by ext x;rw[<- zA,jc]
 have b:(λ x:R3=>‖fderiv RR (f:C3) x (e3 j)‖^2) = λ x:R3=>‖(sP j f:R3->ℂ) x‖^2:=by ext x;rw[zA]
 rw[c,b,wu (qk M d (sP j f)),wu (sP j f)];refine bn (by simpa [ay,bE] using qi (fourier (qk M d (sP j f))) (p:=2) (by norm_num)) (by simpa [ay,bE] using qi (fourier (sP j f)) (p:=2) (by norm_num)) λ a=>?_;rw[w5,nM,a9,rN (qE _),cm];exact br (sN _) (by nlinarith [qE (M⁻¹ • a),qL (M⁻¹ • a)])
lemma j3 {M:RR} (n:0<M) (j:F3) (f:SW R3 CC):∫ x,‖fderiv RR (zl M n f:C3) x (e3 j)‖^2 <= ∫ x,‖fderiv RR (f:C3) x (e3 j)‖^2:=by
 have m:(λ x:R3=>‖fderiv RR (zl M n f:C3) x (e3 j)‖^2) = λ x:R3=>‖(zl M n (sP j f):C3) x‖^2:=by
  ext x;have d:sP j (zl M n f)=zl M n (sP j f):=by refine SchwartzMap.ext λ y=>?_;have e:(zl M n f:C3)=(f:C3)-(qk M n f:C3):=rfl;rw[zA,e,fderiv_sub ((f.smooth 2).differentiable (by norm_num) y) (((qk M n f).smooth 2).df n0 y)];simp only[ContinuousLinearMap.sub_apply];change _-(sP j (qk M n f):R3->ℂ) y=(sP j f:R3->ℂ) y-(qk M n (sP j f):R3->ℂ) y;rw[jc,zA]
  rw[<- zA,d]
 have k:(λ x:R3=>‖fderiv RR (f:C3) x (e3 j)‖^2) = λ x:R3=>‖(sP j f:R3->ℂ) x‖^2:=by ext x;rw[zA]
 rw[m,k,wu (zl M n (sP j f)),wu (sP j f)];refine bn (by simpa [ay,bE] using qi (fourier (zl M n (sP j f))) (p:=2) (by norm_num)) (by simpa [ay,bE] using qi (fourier (sP j f)) (p:=2) (by norm_num)) λ b=>?_;have h:fourier (zl M n (sP j f):C3) b = ((1-qo (M⁻¹ • b):RR):CC)*fourier (sP j f:C3) b:=by
  have c:fourier (zl M n (sP j f))=fourier (sP j f)-fourier (qk M n (sP j f)):=by dsimp only [zl];exact map_sub _ _ _
  have a:=congrArg (λ g:SW R3 CC=>(g:C3) b) c;simp only[bE,sSA] at a;rw[a,w5];push_cast;ring
 rw[h,nM,a9,rN (sNN.mpr (qL _)),cm];exact br (sN _) (by nlinarith [qE (M⁻¹ • b),qL (M⁻¹ • b)])
lemma kE {l:RR} (s:a0 l) {v:C(RR,R3 →₂[vl] (R3 →L[RR] CC))} (p:∀ t∈Icc (-l) l,∀ᵐ x,fderiv RR (s.u t) x=v t x) {g e:RR} (k:g∈Icc (-l) l) (h:e∈Icc (-l) l) {d c:SW R3 CC} (n:s.u g=(d:C3)) (m:s.u e=(c:C3)) (j:F3):∫ x,‖fderiv RR ((d-c:SW R3 CC):C3) x (e3 j)‖^2<=dist (v g) (v e)^2:=by
 have b:=OMA.Energy3D.c0h1_grad_L2_le s p k h j;rw[dist_eq_norm];refine cr (cL ?_) b;congr 1;ext x;have a:((d-c:SW R3 CC):C3)=(d:C3)-(c:C3):=rfl;rw[a,fderiv_sub ((d.smooth 2).differentiable (by norm_num) x) ((c.smooth 2).differentiable (by norm_num) x)];simp only[ContinuousLinearMap.sub_apply,OMA.Energy3D.pdc,n,m];rfl
lemma vF {l a b:RR} (ha:-l<=a) (hb:b<=l) (s:a0 l) (D:RR->SW R3 CC) (C:∀ t∈Icc a b,s.u t=(D t:C3)) (k:ℤ) (j:F3):ContinuousOn (λ t:RR=>(∫ x,‖fderiv RR (qc k (D t):C3) x (e3 j)‖^6)^(1/6:RR)) (Icc a b):=by
 rw[Metric.continuousOn_iff];intro c d n p;obtain ⟨v,A⟩:=s.C0H1;have r:=Metric.continuousAt_iff.mp (v.cn.continuousAt (x:=c));set e:RR:=jh*(2:RR)^k+1;have m:0<e:=by have:=kC;positivity
 obtain ⟨z,q,g⟩:=r (n/e) (dPs p m);refine ⟨z,q,λ t ht hdist=>?_⟩;rw[Real.dist_eq];have w:=kE s A ⟨by linarith [ht.1],by linarith [ht.2]⟩ ⟨by linarith [d.1],by linarith [d.2]⟩ (C t ht) (C c d) j;have B:=kN k j (D t) (D c);have h:(∫ x,‖fderiv RR ((D t-D c:SW R3 CC):C3) x (e3 j)‖^2)^(1/2:RR)<=dist (v t) (v c):=by
  have y:=ax (iN λ _=>sN _) w (by norm_num:(0:RR)<=1/2);rw[<- bv (dist (v t) (v c)) 2,<- bw dist_nonneg,
   show ((2:ℕ):RR)*(1/2:RR)=1 by norm_num,r1] at y
  exact y
 calc
  _<=jh*(2:RR)^k*dist (v t) (v c):=
    B.trans (mL h (mN kC P0))
  _<=e*dist (v t) (v c):=mR (by dsimp only [e];linarith) dist_nonneg
  _<e*(n/e):=mul_lt_mul_of_pos_left (g hdist) m
  _=n:=by field_simp [m.ne']
def wX:RR:=
 6*4*(2/(1-(2:RR)^(-3/8:RR)))*qX (24/13)*w7^2*3
lemma vN:0<=wX:=by
 unfold wX;have c:0<1-(2:RR)^(-3/8:RR):=by
  have a:(2:RR)^(-3/8:RR)<1:=rLO n0 n0;linarith
 have hK:=qT (24/13);have b:=wg;positivity
lemma kb (m M:ℤ) (G:m<=M) (f:SW R3 CC):∑ k∈a8 m M,∑ j,∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^2 <= ∑ j,∫ x,‖fderiv RR (f:C3) x (e3 j)‖^2:=by
 rw[bQ];refine ck λ j _=>?_;have u:∀ k:ℤ,∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^2 = ∫ a:R3,(qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a))^2 *‖fourier (sP j f:C3) a‖^2:=λ k=>by
  have C:(λ x:R3=>‖fderiv RR (qc k f:C3) x (e3 j)‖^2) = λ x:R3=>‖(sP j (qc k f):R3->ℂ) x‖^2:=by ext x;rw[zA]
  rw[C,wu (sP j (qc k f))];congr 1;ext a;rw[zT,kP,mul_left_comm,<- zT,nM,a9,bb,cm,cs]
 have n:∫ x,‖fderiv RR (f:C3) x (e3 j)‖^2 = ∫ a:R3,‖fourier (sP j f:C3) a‖^2:=by
  have C:(λ x:R3=>‖fderiv RR (f:C3) x (e3 j)‖^2) = λ x:R3=>‖(sP j f:R3->ℂ) x‖^2:=by ext x;rw[zA]
  rw[C,wu (sP j f)]
 simp_rw [u];rw[n];have c:Integrable (λ a:R3=>‖fourier (sP j f:C3) a‖^2) vl:=by simpa [ay,bE] using qi (fourier (sP j f)) (p:=2) (by norm_num)
 have b:∀ k:ℤ,Integrable (λ a:R3=>(qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a))^2 *‖fourier (sP j f:C3) a‖^2) vl:=λ k=>by
  refine (c.const_mul 4).mono' ?_ (aA _ λ a=>?_)
  ·have B:Continuous (λ a:R3=>qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a)):=(qI _).cn.sub (qI _).cn
   have A:Continuous (fourier (sP j f:C3)):=by rw[<- bE];exact (fourier (sP j f)).continuous
   exact ((B.pow 2).mul (A.norm.pow 2)).aM
  ·rw[rN (by positivity)]
   have E:|qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a)|<=2:=by rw[abs_le];constructor <;> linarith [qE (((2:ℝ)^k)⁻¹ • a),qL (((2:ℝ)^k)⁻¹ • a),qE (((2:RR)^(k-1))⁻¹ • a),qL (((2:RR)^(k-1))⁻¹ • a)]
   have t:(qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a))^2<=4:=by nlinarith [cs (qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a)),aN (qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a))]
   exact mR t (sN _)
 rw[<- iFg _ λ k _=>b k];refine bn (iFb _ λ k _=>b k) c λ a=>?_;rw[<- bR];refine br (sN _) ?_;have e:∀ k:ℤ,0<=qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a):=λ k=>by
  unfold qo;have v:(2:RR)^(k-1)<=(2:RR)^k:=zpow_le_zpow_right₀ n0 (by omega);have y:((2:RR)^k)⁻¹<=((2:RR)^(k-1))⁻¹:=inv_anti₀ P0 v;have r:‖((2:RR)^k)⁻¹ • a‖<=‖((2:RR)^(k-1))⁻¹ • a‖:=by rw[cd,cd,rN (by positivity),rN (by positivity)];exact mR y (nN a)
  have t:‖((2:RR)^k)⁻¹ • a‖^2<=‖((2:RR)^(k-1))⁻¹ • a‖^2:=aS (nN _) r 2;have z:=Real.smoothTransition.monotone (show (4-‖((2:RR)^(k-1))⁻¹ • a‖^2)/3<=(4-‖((2:RR)^k)⁻¹ • a‖^2)/3 by linarith)
  linarith
 have w:∀ k:ℤ,qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a)<=1:=λ k=>by linarith [qE (((2:RR)^(k-1))⁻¹ • a),qL (((2:RR)^k)⁻¹ • a)]
 have g:∑ k∈a8 m M,(qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a))^2 <= ∑ k∈a8 m M,(qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a)):=ck λ k _=>by nlinarith [e k,w k]
 have q:∑ k∈a8 m M,(qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a)) = qo (((2:RR)^M)⁻¹ • a)-qo (((2:RR)^(m-1))⁻¹ • a):=by
  have F:∀ d:ℕ,∑ k∈a8 m (m+(d:ℤ)),(qo (((2:RR)^k)⁻¹ • a)-qo (((2:RR)^(k-1))⁻¹ • a)) = qo (((2:RR)^(m+(d:ℤ)))⁻¹ • a)-qo (((2:RR)^(m-1))⁻¹ • a):=by
   intro d;induction d with
   | zero=>simp
   | succ d ih=>
    have h:a8 m (m+((d+1:ℕ):ℤ))=insert (m+((d+1:ℕ):ℤ)) (a8 m (m+(d:ℤ))):=by ext k;simp only[bN,Finset.mem_insert];omega
    rw[h,Finset.sum_insert (by simp only[bN];omega),ih];have s:m+((d+1:ℕ):ℤ)-1=m+(d:ℤ):=(by omega);rw[s];ring
  have D:=F (M-m).toNat;have s:m+((M-m).toNat:ℤ)=M:=(by omega);rwa [s] at D
 linarith [g,q,qE (((2:RR)^(m-1))⁻¹ • a),qL (((2:RR)^M)⁻¹ • a)]
lemma z8 (k:ℤ) (f:SW R3 CC):(∫ x,‖(qc k f:C3) x‖^2)^(1/2:RR) <= w7*Real.sqrt 3*((2:RR)^k)⁻¹ *(∑ j,∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^2)^(1/2:RR):=by
 have n:=wR (p:=2) n0 k f;have h:∑ j,(∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^2)^(1/2:RR) <= Real.sqrt 3*(∑ j,∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^2)^(1/2:RR):=by
  have e:(∑ j,(∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^2)^(1/2:RR))^2 <= 3*∑ j,∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^2:=by
   rw[Fin.sum_univ_three,Fin.sum_univ_three];set d:=(∫ x,‖fderiv RR (qc k f:C3) x (e3 0)‖^2)^(1/2:RR);set c:=(∫ x,‖fderiv RR (qc k f:C3) x (e3 1)‖^2)^(1/2:RR);set b:=(∫ x,‖fderiv RR (qc k f:C3) x (e3 2)‖^2)^(1/2:RR);have s:d^2=∫ x,‖fderiv RR (qc k f:C3) x (e3 0)‖^2:=by dsimp only [d];rw[<- bv _ 2,<- bw (iN λ _=>sN _)];norm_num
   have r:c^2=∫ x,‖fderiv RR (qc k f:C3) x (e3 1)‖^2:=by dsimp only [c];rw[<- bv _ 2,<- bw (iN λ _=>sN _)];norm_num
   have q:b^2=∫ x,‖fderiv RR (qc k f:C3) x (e3 2)‖^2:=by dsimp only [b];rw[<- bv _ 2,<- bw (iN λ _=>sN _)];norm_num
   rw[<- s,<- r,<- q];nlinarith [sN (d-c),sN (c-b),sN (b-d)]
  have m:=ax (sN _) e (by norm_num:(0:RR)<=1/2);rw[<- bv _ 2,<- bw (bi λ _ _=>aw (iN λ _=>sN _) _),
   show ((2:ℕ):RR)*(1/2:RR)=1 by norm_num,r1,
   rM n0 (bi λ _ _=>iN λ _=>sN _),
   <- bS] at m
  exact m
 have a:∀ g:C3,∫ x,‖g x‖^(2:RR)=∫ x,‖g x‖^2:=λ g=>by congr 1;ext x;exact ay _
 simp_rw [a] at n
 calc
  (∫ x,‖(qc k f:C3) x‖^2)^(1/2:RR)
   <= w7*((2:RR)^k)⁻¹*∑ j,(∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^2)^(1/2:RR):=n
  _<=w7*((2:RR)^k)⁻¹*(Real.sqrt 3*(∑ j,∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^2)^(1/2:RR)):=
    mL h (mN wg P0)
  _=w7*Real.sqrt 3*((2:RR)^k)⁻¹*(∑ j,∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^2)^(1/2:RR):=r0
lemma kg (k:ℤ) (f:SW R3 CC):(∫ x,‖(qc k f:C3) x‖^24)^(1/24:RR) <= qX (24/13)*w7*Real.sqrt 3*((2:RR)^k)^(3/8:RR) *(∑ j,∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^2)^(1/2:RR):=by
 have b:=zq (p:=2) (q:=24) (r:=24/13) n0 n0 n0 k f;have d:∫ x,‖(qc k f:C3) x‖^(24:RR)=∫ x,‖(qc k f:C3) x‖^24:=by congr 1;ext x;exact Real.rpow_ofNat _ 24
 have e:∫ x,‖(qc k f:C3) x‖^(2:RR)=∫ x,‖(qc k f:C3) x‖^2:=by congr 1;ext x;exact ay _
 rw[d,e,show (3:ℝ)/2-3/24=11/8 by norm_num] at b
 have c:=z8 k f;refine (b.trans (mL c (mN (qT _) P0))).trans_eq ?_;have a:((2:RR)^k)^(11/8:RR)*((2:RR)^k)⁻¹=((2:RR)^k)^(3/8:RR):=by rw[<- rN1 ((2:ℝ)^k),<- bU (by positivity)];norm_num
 calc
  qX (24/13)*((2:RR)^k)^(11/8:RR) *
    (w7*Real.sqrt 3*((2:RR)^k)⁻¹*(∑ j,∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^2)^(1/2:RR))
   = qX (24/13)*w7*Real.sqrt 3*(((2:RR)^k)^(11/8:RR)*((2:RR)^k)⁻¹) *
    (∑ j,∫ x,‖fderiv RR (qc k f:C3) x (e3 j)‖^2)^(1/2:RR):=r0
  _=_:=by rw[a]
lemma kV (f g h:SW R3 CC):(∫⁻ x:R3,(‖(f:C3) x‖ₑ*‖(g:C3) x‖ₑ*‖(h:C3) x‖ₑ)^(3/2:RR))^(2/3:RR) <= eR ((∫ x,‖(f:C3) x‖^2)^(1/2:RR) *(∫ x,‖(g:C3) x‖^8)^(1/8:RR) *(∫ x,‖(h:C3) x‖^24)^(1/24:RR)):=by
 have r:(4/3:ℝ).HolderConjugate 4:=by rw[rHC];norm_num
 have n:=c2 vl r (f.cn.enorm.aE.pC (3/2:RR)) ((g.cn.enorm.aE.pC (3/2:RR)).mul (h.cn.enorm.aE.pC (3/2:RR)));have q:∫⁻ x:R3,‖(f:C3) x‖ₑ^(3/2:RR)*(‖(g:C3) x‖ₑ^(3/2:RR)*‖(h:C3) x‖ₑ^(3/2:RR)) <= (∫⁻ x:R3,(‖(f:C3) x‖ₑ^(3/2:RR))^(4/3:RR))^(1/(4/3:RR)) *(∫⁻ x:R3,(‖(g:C3) x‖ₑ^(3/2:RR)*‖(h:C3) x‖ₑ^(3/2:RR))^(4:RR))^(1/4:RR):=n;have k:=c2 vl r (g.cn.enorm.aE.pC (6:RR)) (h.cn.enorm.aE.pC (6:RR));have m:∫⁻ x:R3,‖(g:C3) x‖ₑ^(6:RR)*‖(h:C3) x‖ₑ^(6:RR) <= (∫⁻ x:R3,(‖(g:C3) x‖ₑ^(6:RR))^(4/3:RR))^(1/(4/3:RR)) *(∫⁻ x:R3,(‖(h:C3) x‖ₑ^(6:RR))^(4:RR))^(1/4:RR):=k;have a:∫⁻ x:R3,(‖(f:C3) x‖ₑ*‖(g:C3) x‖ₑ*‖(h:C3) x‖ₑ)^(3/2:RR) = ∫⁻ x:R3,‖(f:C3) x‖ₑ^(3/2:RR)*(‖(g:C3) x‖ₑ^(3/2:RR)*‖(h:C3) x‖ₑ^(3/2:RR)):=lC λ x=>by rw[eM _ _ (by norm_num),eM _ _ (by norm_num),ca]
 have t:∫⁻ x:R3,(‖(f:C3) x‖ₑ^(3/2:RR))^(4/3:RR)=eR (∫ x,‖(f:C3) x‖^2):=by
  have d:Integrable (λ x:R3=>‖(f:C3) x‖^2) vl:=by simpa [ay] using qi f (p:=2) (by norm_num)
  rw[aX d (aA _ λ _=>sN _)];exact lC λ x=>by rw[<- eRM',show (3/2:ℝ)*(4/3:ℝ)=((2:ℕ):ℝ) by norm_num,bu,aq (nN _),cJ]
 have j:∫⁻ x:R3,(‖(g:C3) x‖ₑ^(3/2:RR)*‖(h:C3) x‖ₑ^(3/2:RR))^(4:RR) = ∫⁻ x:R3,‖(g:C3) x‖ₑ^(6:RR)*‖(h:C3) x‖ₑ^(6:RR):=lC λ x=>by rw[eM _ _ (by norm_num),<- eRM',<- eRM'];norm_num
 have s:∫⁻ x:R3,(‖(g:C3) x‖ₑ^(6:RR))^(4/3:RR)=eR (∫ x,‖(g:C3) x‖^8):=by
  have d:Integrable (λ x:R3=>‖(g:C3) x‖^8) vl:=by simpa [Real.rpow_ofNat] using qi g (p:=8) (by norm_num)
  rw[aX d (aA _ λ _=>by positivity)];exact lC λ x=>by rw[<- eRM',show (6:ℝ)*(4/3:ℝ)=((8:ℕ):ℝ) by norm_num,bu,aq (nN _),cJ]
 have e:∫⁻ x:R3,(‖(h:C3) x‖ₑ^(6:RR))^(4:RR)=eR (∫ x,‖(h:C3) x‖^24):=by
  have d:Integrable (λ x:R3=>‖(h:C3) x‖^24) vl:=by simpa [Real.rpow_ofNat] using qi h (p:=24) (by norm_num)
  rw[aX d (aA _ λ _=>by positivity)];exact lC λ x=>by rw[<- eRM',show (6:ℝ)*(4:ℝ)=((24:ℕ):ℝ) by norm_num,bu,aq (nN _),cJ]
 rw[a];have c:∫⁻ x:R3,‖(f:C3) x‖ₑ^(3/2:RR)*(‖(g:C3) x‖ₑ^(3/2:RR)*‖(h:C3) x‖ₑ^(3/2:RR)) <= eR (∫ x,‖(f:C3) x‖^2)^(3/4:RR) *(eR (∫ x,‖(g:C3) x‖^8)^(3/16:RR) *eR (∫ x,‖(h:C3) x‖^24)^(1/16:RR)):=by
  rw[t,j,show (1:ℝ)/(4/3:ℝ)=3/4 by norm_num] at q
  rw[s,e,show (1:ℝ)/(4/3:ℝ)=3/4 by norm_num] at m
  have b:=eL m (by norm_num:(0:RR)<=1/4);rw[eM _ _ (by norm_num),<- eRM',<- eRM',
   show (3/4:RR)*(1/4:RR)=3/16 by norm_num,
   show (1/4:RR)*(1/4:RR)=1/16 by norm_num] at b
  exact q.trans (mM' le_rfl b)
 have u:=eL c (by norm_num:(0:RR)<=2/3);refine u.trans_eq ?_;rw[eM _ _ (by norm_num),eM _ _ (by norm_num),<- eRM',<- eRM',<- eRM',
  show (3/4:RR)*(2/3:RR)=1/2 by norm_num,
  show (3/16:RR)*(2/3:RR)=1/8 by norm_num,
  show (1/16:RR)*(2/3:RR)=1/24 by norm_num,
  am (iN λ _=>sN _) n0,
  am (iN λ _=>by positivity) n0,
  am (iN λ _=>by positivity) n0,
  <- ca,
  <- aj (aw (iN λ _=>sN _) _),
  <- aj (mN (aw (iN λ _=>sN _) _) (aw (iN λ _=>by positivity) _))]
lemma j7 (A B:ℤ) (C:Finset ℤ):∑ z∈C.filter (λ k=>B<=k/\k<=A),(2:RR)^((5/8:RR)*((z:RR)-(A:RR)))<=4:=by
 set T:=C.filter (λ k=>B<=k/\k<=A);let f:ℤ->ℕ:=λ k=>(A-k).toNat;have q:Set.InjOn f (T:Set ℤ):=by intro v h u g s;simp only[Finset.mem_coe,T,bO] at h g;dsimp only [f] at s;omega
 set r:RR:=(2:RR)^(-5/8:RR);have e:r<=3/4:=by
  have n:(2:RR)^(-5:RR)<=(3/4:RR)^(8:RR):=n0;have w:=ax P0 n (by norm_num:(0:RR)<=1/8);rw[<- bw (by norm_num),<- bw (by norm_num),
   show (-5:RR)*(1/8:RR)=-5/8 by norm_num,show (8:RR)*(1/8:RR)=1 by norm_num,r1] at w
  exact w
 have b:∑ z∈T,(2:RR)^((5/8:RR)*((z:RR)-(A:RR)))=∑ d∈T.image f,r^d:=by
  rw[Finset.sum_image q];refine bf rfl λ z hm₂=>?_;simp only[T,bO] at hm₂;have p:((f z:ℕ):RR)=(A:RR)-(z:RR):=by dsimp only [f];exact_mod_cast iTN' (by omega:0<=A-z)
  dsimp only [r];rw[<- bv,<- bw (by norm_num),p];congr 1;ring
 rw[b];have c:∑ d∈T.image f,r^d<=∑ d∈T.image f,(3/4:RR)^d:=ck λ d _=>aS P0 e d;let K:ℕ:=(T.image f).sup id+1;have m:T.image f ⊆ Finset.range K:=λ d hd=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hd));have a:∑ d∈T.image f,(3/4:RR)^d<=∑ d∈Finset.range K,(3/4:RR)^d:=bL m λ _ _ _=>by positivity
 have j:∑ d∈Finset.range K,(3/4:RR)^d=(1-(3/4:RR)^K)/(1-3/4):=by rw[geom_sum_eq (by norm_num:(3/4:ℝ)≠1)];have y:((3/4:RR)^K-1)/(3/4-1)=(1-(3/4:RR)^K)/(1-3/4):=r0;exact y
 have t:(1-(3/4:RR)^K)/(1-3/4)<=4:=by
  have x:0<=(3/4:RR)^K:=P0;rw[cp (by norm_num:(0:ℝ)<1-3/4)];linarith
 calc
  ∑ d∈T.image f,r^d<=∑ d∈T.image f,(3/4:RR)^d:=c
  _<=∑ d∈Finset.range K,(3/4:RR)^d:=a
  _=(1-(3/4:RR)^K)/(1-3/4):=j
  _<=4:=t
lemma kn {k:Type*} [DecidableEq k] (T:Finset k) (f:k->R3->EE) (m:∀ i∈T,AEMeasurable (f i) vl) {p:RR} (n:1<=p):(∫⁻ x:R3,(∑ i∈T,f i x)^p)^(1/p)<=∑ i∈T,(∫⁻ x:R3,(f i x)^p)^(1/p):=by
 induction T using Finset.induction_on with
 | empty=>
  have c:0<p:=l0;have j:0<1/p:=one_div_pos.mpr c;simp[c,j]
 | insert a s ha ih=>
  have g:AEMeasurable (f a) vl:=m a (Finset.mem_insert_self a s);have e:AEMeasurable (λ x:R3=>∑ i∈s,f i x) vl:=by
   have h:(λ x:R3=>∑ i∈s,f i x)=∑ i∈s,f i:=by ext x;simp only[Finset.sum_apply]
   rw[h];exact Finset.aemeasurable_sum s λ i hi=>m i (Finset.mem_insert_of_mem hi)
  have d:=ENNReal.lintegral_Lp_add_le g e n;have b:(λ x:R3=>(∑ i∈insert a s,f i x)^p) = λ x:R3=>(f a x+∑ i∈s,f i x)^p:=by ext x;rw[Finset.sum_insert ha]
  rw[b,Finset.sum_insert ha];exact d.trans (c9 le_rfl (ih λ i hi=>m i (Finset.mem_insert_of_mem hi)))
lemma kS {E:RR} (hE:0<E) (n:ℤ) (u:SW R3 CC) (hgrad_u:∑ j,∫ x,‖fderiv RR (u:C3) x (e3 j)‖^2<=3*E):(∫⁻ x:R3,(‖(zl ((2:RR)^n) P0 u:C3) x‖ₑ^(3:RR))^(3/2:RR))^(2/3:RR) <= eR (wX*(3*E)) *(⨆ N:ℕ,eR ((a8 (n+1) (n+1+(N:ℤ))).sup' ⟨n+1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ k=>((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR)))):=by
 set P:EE:=⨆ N:ℕ,eR ((a8 (n+1) (n+1+(N:ℤ))).sup' ⟨n+1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ k=>((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR)));let D:ℕ->Finset ℤ:=λ N=>a8 (n+1) (n+1+(N:ℤ));let s:ℕ->Finset ℤ:=λ N=>a8 (n-(N:ℤ)) (n+1+(N:ℤ));let gN:ℕ->R3->EE:=λ N x=>((∑ k∈D N,‖(qc k u:C3) x‖ₑ)^(2:RR)*(∑ k∈s N,‖(qc k u:C3) x‖ₑ))^(3/2:RR);have h8:∀ x:R3,(‖(zl ((2:RR)^n) P0 u:C3) x‖ₑ^(3:RR))^(3/2:RR) <= liminf (λ N:ℕ=>gN N x) atTop:=λ x=>by
  have p6:Tendsto (λ N:ℕ=>(qk ((2:RR)^(n+1+(N:ℤ))) P0 u:C3) x) atTop (nhds ((u:C3) x)):=by
   have hq:∀ᶠ N:ℕ in atTop,(qk ((2:RR)^(n+1+(N:ℤ))) P0 u:C3) x = (qk ((2:RR)^((Int.toNat (n+1+(N:ℤ)):ℕ):ℤ)) P0 u:C3) x:=by
    obtain ⟨ha,hu⟩:=exists_nat_ge (-n);filter_upwards [Filter.eventually_ge_atTop ha] with N hN;have U:((Int.toNat (n+1+(N:ℤ)):ℕ):ℤ)=n+1+(N:ℤ):=iTN' (by omega);simp_rw [U]
   refine ((kx u x).comp ?_).congr' (hq.mono λ _ h=>h.symm);rw[Filter.tendsto_atTop_atTop];intro b;refine ⟨b+Int.toNat (-n),λ N hN=>by omega⟩
  have ph:Tendsto (λ N:ℕ=>(qk ((2:RR)^(n-(N:ℤ)-1)) P0 u:C3) x) atTop (nhds (0:CC)):=by
   have hq:∀ᶠ N:ℕ in atTop,(qk ((2:RR)^(n-(N:ℤ)-1)) P0 u:C3) x = (qk ((2:RR)^(-((Int.toNat (-(n-(N:ℤ)-1)):ℕ):ℤ))) P0 u:C3) x:=by
    obtain ⟨ha,hu⟩:=exists_nat_ge n;filter_upwards [Filter.eventually_ge_atTop ha] with N hN;have U:-((Int.toNat (-(n-(N:ℤ)-1)):ℕ):ℤ)=n-(N:ℤ)-1:=(by omega);simp_rw [U]
   refine ((vU u x).comp ?_).congr' (hq.mono λ _ h=>h.symm);rw[Filter.tendsto_atTop_atTop];intro b;refine ⟨b+Int.toNat n,λ N hN=>by omega⟩
  have hz:Tendsto (λ N:ℕ=>∑ k∈D N,(qc k u:C3) x) atTop (nhds ((zl ((2:RR)^n) P0 u:C3) x)):=by
   have U:∀ N:ℕ,∑ k∈D N,(qc k u:C3) x = (qk ((2:RR)^(n+1+(N:ℤ))) P0 u:C3) x - (qk ((2:RR)^n) P0 u:C3) x:=λ N=>by
    have hI:D N=Finset.Ioc n (n+1+(N:ℤ)):=by ext k;simp only[D,bN,bP];omega
    rw[hI,<- zv (by omega) u x]
   simp_rw [U];exact p6.sub c7
  have pc:Tendsto (λ N:ℕ=>∑ k∈s N,(qc k u:C3) x) atTop (nhds ((u:C3) x)):=by
   have U:∀ N:ℕ,∑ k∈s N,(qc k u:C3) x = (qk ((2:RR)^(n+1+(N:ℤ))) P0 u:C3) x - (qk ((2:RR)^(n-(N:ℤ)-1)) P0 u:C3) x:=λ N=>by
    have hI:s N=Finset.Ioc (n-(N:ℤ)-1) (n+1+(N:ℤ)):=by ext k;simp only[s,bN,bP];omega
    rw[hI,<- zv (by omega) u x]
   simp_rw [U];simpa only [sub_zero] using p6.sub ph
  have Z:Tendsto (λ N:ℕ=>(‖∑ k∈D N,(qc k u:C3) x‖ₑ^(3:RR))^(3/2:RR)) atTop (nhds ((‖(zl ((2:RR)^n) P0 u:C3) x‖ₑ^(3:RR))^(3/2:RR))):=(ENNReal.continuous_rpow_const (y:=(3/2:RR))).continuousAt.tendsto.comp ((ENNReal.continuous_rpow_const (y:=(3:RR))).continuousAt.tendsto.comp (continuous_enorm.continuousAt.tendsto.comp hz));rw[<- Z.liminf_eq];refine liminf_le_liminf (fOF λ N=>?_);have h3:D N ⊆ s N:=λ k hk=>bN.mpr ⟨by have:=(bN.mp hk).1;omega,(bN.mp hk).2⟩;have W:‖∑ k∈D N,(qc k u:C3) x‖ₑ<=∑ k∈D N,‖(qc k u:C3) x‖ₑ:=enorm_sum_le _ _;have p5:∑ k∈D N,‖(qc k u:C3) x‖ₑ<=∑ k∈s N,‖(qc k u:C3) x‖ₑ:=fSS h3;have p9:‖∑ k∈D N,(qc k u:C3) x‖ₑ^(3:RR) = ‖∑ k∈D N,(qc k u:C3) x‖ₑ^(2:RR)*‖∑ k∈D N,(qc k u:C3) x‖ₑ:=by
   have pk:(3:RR)=((3:ℕ):RR):=n0;have pl:(2:RR)=((2:ℕ):RR):=n0;rw[pk,pl,bu,bu,pSc]
  rw[p9];refine eL (mM' (eL W n0) (W.trans p5)) n0
 have X:∀ N:ℕ,a5 (gN N):=λ N=>by
  have h1:a5 (λ x:R3=>∑ k∈D N,‖(qc k u:C3) x‖ₑ):=Finset.measurable_sum _ λ k _=>(qc k u).cn.enorm.measurable;have h2:a5 (λ x:R3=>∑ k∈s N,‖(qc k u:C3) x‖ₑ):=Finset.measurable_sum _ λ k _=>(qc k u).cn.enorm.measurable;exact ((h1.pC (2:RR)).mul h2).pC (3/2:RR)
 have Y:∀ N:ℕ,(∫⁻ x:R3,gN N x)^(2/3:RR)<=eR (wX*(3*E))*P:=λ N=>by
  set I:RR:=(D N).sup' ⟨n+1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ k=>((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR));have pd:0<=I:=cr (mN P0 (aw (iN λ _=>by positivity) _)) (fLS (f:=λ k=>((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR)) (bN.mpr ⟨le_rfl,by omega⟩:n+1∈D N));have hh:eR I<=P:=le_iSup (λ K:ℕ=>eR _) N;set T:=(D N) ×ˢ ((D N) ×ˢ (s N));have hc:∀ x:R3,gN N x = (∑ t∈T,‖(qc t.1 u:C3) x‖ₑ*‖(qc t.2.1 u:C3) x‖ₑ*‖(qc t.2.2 u:C3) x‖ₑ)^(3/2:RR):=λ x=>by
   dsimp only [gN,T];congr 1;rw[show (2:ℝ)=((2:ℕ):ℝ) by norm_num,bu,sq,Finset.sum_product]
   simp_rw [Finset.sum_product,bR,cP,bR,ca];refine bf rfl λ d _=>bQ
  simp_rw [hc];have hn:(∫⁻ x:R3,(∑ t∈T,‖(qc t.1 u:C3) x‖ₑ*‖(qc t.2.1 u:C3) x‖ₑ*‖(qc t.2.2 u:C3) x‖ₑ)^(3/2:RR))^(2/3:RR) <= ∑ t∈T,(∫⁻ x:R3,(‖(qc t.1 u:C3) x‖ₑ*‖(qc t.2.1 u:C3) x‖ₑ*‖(qc t.2.2 u:C3) x‖ₑ)^(3/2:RR))^(2/3:RR):=by
   have h:=kn T (λ t x=>‖(qc t.1 u:C3) x‖ₑ*‖(qc t.2.1 u:C3) x‖ₑ*‖(qc t.2.2 u:C3) x‖ₑ) (λ t _=>((qc t.1 u).cn.enorm.aE.mul (qc t.2.1 u).cn.enorm.aE).mul (qc t.2.2 u).cn.enorm.aE) (p:=3/2) n0;rwa [show (1:ℝ)/(3/2:ℝ)=2/3 by norm_num] at h
  let w:ℤ->ℤ->ℤ->EE:=λ d g e=>(∫⁻ x:R3,(‖(qc d u:C3) x‖ₑ*‖(qc g u:C3) x‖ₑ*‖(qc e u:C3) x‖ₑ)^(3/2:RR))^(2/3:RR);have H:∀ a b c,w a b c=w b a c:=λ a b c=>by dsimp only [w];congr 2;ext x;ring_nf
  have L:∀ a b c,w a b c=w a c b:=λ a b c=>by dsimp only [w];congr 2;ext x;ring_nf
  set v:EE:=∑ q∈s N,∑ r∈s N,∑ z∈(D N).filter (λ k=>r<=k/\k<=q),w q z r;have hi:∑ t∈T,w t.1 t.2.1 t.2.2<=6*v:=by
   have G:D N ⊆ s N:=λ k hk=>by simp only[D,s,bN] at hk ⊢;omega
   have hb:∑ t∈T,w t.1 t.2.1 t.2.2 = ∑ d∈D N,∑ g∈D N,∑ e∈s N,w d g e:=by dsimp only [T];rw[Finset.sum_product];refine bf rfl λ d _=>Finset.sum_product _ _ _
   rw[hb];have p2:∀ d g e:ℤ,w d g e <= (if e<=g/\g<=d then w d g e else 0) +(if g<=e/\e<=d then w d e g else 0) +(if e<=d/\d<=g then w g d e else 0) +(if d<=e/\e<=g then w g e d else 0) +(if g<=d/\d<=e then w e d g else 0) +(if d<=g/\g<=e then w e g d else 0):=λ d g e=>by
    rcases le_total d g with pb | pa
    ·rcases le_total g e with hx | hv
     ·have:(if d<=g/\g<=e then w e g d else 0)=w d g e:=by
       rw[if_pos ⟨pb,hx⟩,H e g d,L g e d,H g d e]
      rw[this];exact le_add_left le_rfl
     ·rcases le_total d e with hy | hw
      ·have:(if d<=e/\e<=g then w g e d else 0)=w d g e:=by
        rw[if_pos ⟨hy,hv⟩,L g e d,H g d e]
       calc
        w d g e=(if d<=e/\e<=g then w g e d else 0):=this.symm
        _<=_:=cE (cE (le_add_left le_rfl))
      ·have:(if e<=d/\d<=g then w g d e else 0)=w d g e:=by
        rw[if_pos ⟨hw,pb⟩,H g d e]
       calc
        w d g e=(if e<=d/\d<=g then w g d e else 0):=this.symm
        _<=_:=cE (cE (cE (le_add_left le_rfl)))
    ·rcases le_total d e with hy | hw
     ·have:(if g<=d/\d<=e then w e d g else 0)=w d g e:=by
       rw[if_pos ⟨pa,hy⟩,H e d g,L d e g]
      calc
       w d g e=(if g<=d/\d<=e then w e d g else 0):=this.symm
       _<=_:=cE (le_add_left le_rfl)
     ·rcases le_total g e with hx | hv
      ·have:(if g<=e/\e<=d then w d e g else 0)=w d g e:=by
        rw[if_pos ⟨hx,hw⟩,L d e g]
       calc
        w d g e=(if g<=e/\e<=d then w d e g else 0):=this.symm
        _<=_:=cE (cE (cE (cE (le_add_left le_rfl))))
      ·have:(if e<=g/\g<=d then w d g e else 0)=w d g e:=if_pos ⟨hv,pa⟩
       calc
        w d g e=(if e<=g/\g<=d then w d g e else 0):=this.symm
        _<=_:=cE (cE (cE (cE (cE le_rfl))))
   have ht:v=∑ q∈s N,∑ z∈D N,∑ r∈s N,if r<=z/\z<=q then w q z r else 0:=by dsimp only [v];refine bf rfl λ q _=>?_;rw[bQ];refine bf rfl λ r _=>?_;rw[Finset.sum_filter]
   have M:∀ {A B C:Finset ℤ},A ⊆ s N->B ⊆ D N -> C ⊆ s N -> (∑ q∈A,∑ z∈B,∑ r∈C,if r<=z/\z<=q then w q z r else 0)<=v:=λ hA hB hC=>by rw[ht];exact fSS hA |>.trans (ck λ q _=>(fSS hB).trans (ck λ z _=>fSS hC))
   have hs:(∑ d∈D N,∑ g∈D N,∑ e∈s N,if e<=g/\g<=d then w d g e else 0)<=v:=M G Subset.rfl Subset.rfl;have hf:(∑ d∈D N,∑ g∈D N,∑ e∈s N,if g<=e/\e<=d then w d e g else 0)<=v:=by
    calc
     _=∑ d∈D N,∑ e∈s N,∑ g∈D N,if g<=e/\e<=d then w d e g else 0:=
       bf rfl λ _ _=>bQ
     _<=∑ d∈D N,∑ e∈D N,∑ g∈D N,if g<=e/\e<=d then w d e g else 0:=by
       refine ck λ d hk₁=>?_
       rw[<- Finset.sum_subset G]
       intro e ho S
       refine bj λ g hk₂=>if_neg λ h=>S ?_
       simp only[D,s,bN] at hk₁ hk₂ ho ⊢;omega
     _<=v:=M G Subset.rfl G
   have hr:(∑ d∈D N,∑ g∈D N,∑ e∈s N,if e<=d/\d<=g then w g d e else 0)<=v:=by rw[bQ];exact M G Subset.rfl Subset.rfl
   have pj:(∑ d∈D N,∑ g∈D N,∑ e∈s N,if d<=e/\e<=g then w g e d else 0)<=v:=by rw[bQ];exact hf
   have p8:(∑ d∈D N,∑ g∈D N,∑ e∈s N,if g<=d/\d<=e then w e d g else 0)<=v:=by
    calc
     _=∑ d∈D N,∑ e∈s N,∑ g∈D N,if g<=d/\d<=e then w e d g else 0:=
       bf rfl λ _ _=>bQ
     _=∑ e∈s N,∑ d∈D N,∑ g∈D N,if g<=d/\d<=e then w e d g else 0:=bQ
     _<=v:=M Subset.rfl Subset.rfl G
   have pi:(∑ d∈D N,∑ g∈D N,∑ e∈s N,if d<=g/\g<=e then w e g d else 0)<=v:=by rw[bQ];exact p8
   calc
    ∑ d∈D N,∑ g∈D N,∑ e∈s N,w d g e
     <= ∑ d∈D N,∑ g∈D N,∑ e∈s N,
       ((if e<=g/\g<=d then w d g e else 0) +
       (if g<=e/\e<=d then w d e g else 0) +
       (if e<=d/\d<=g then w g d e else 0) +
       (if d<=e/\e<=g then w g e d else 0) +
       (if g<=d/\d<=e then w e d g else 0) +
       (if d<=g/\g<=e then w e g d else 0)):=
      ck λ d _=>ck λ g _=>ck λ e _=>p2 d g e
    _<=v+v+v+v+v+v:=by
      simp only[fSA]
      exact c9 (c9 (c9 (c9 (c9 hs hf) hr) pj) p8) pi
    _=6*v:=r0
  let J:ℤ->RR:=λ k=>(∑ j,∫ x,‖fderiv RR (qc k u:C3) x (e3 j)‖^2)^(1/2:RR);have F:∀ k:ℤ,0<=J k:=λ k=>aw (bi λ _ _=>iN λ _=>sN _) _;have Q:v<=eR (4*(2/(1-(2:RR)^(-3/8:RR)))*qX (24/13)*w7^2*3*(3*E)*I):=by
   have hl:∀ q∈s N,∀ r∈s N,∀ z∈(D N).filter (λ k=>r<=k/\k<=q),w q z r<=eR (qX (24/13)*w7^2*3*I *(2:RR)^((5/8:RR)*((z:RR)-(q:RR))) *(2:RR)^(-((3/8:RR)*|(q-r:RR)|))*J q*J r):=λ q _ r _ z hm₂=>by
    have R:z∈D N:=(bO.mp hm₂).1;have h7:r<=z/\z<=q:=(bO.mp hm₂).2;have h1:=kV (qc q u) (qc z u) (qc r u);refine h1.trans (ao ?_);have hs:=z8 q u;have hf:(∫ y,‖(qc z u:C3) y‖^8)^(1/8:RR)<=((2:RR)^z)^(5/8:RR)*I:=by
     have p0:=fLS (f:=λ k=>((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR)) R;have hj:=mL p0 (by positivity:(0:RR)<=((2:RR)^z)^(5/8:RR));rw[<- ca,<- bU (by positivity:(0:ℝ)<(2:ℝ)^z),
      show (5/8:RR)+(-5/8:RR)=0 by norm_num,rRZ,cw] at hj
     exact hj
    have hr:=kg r u;have hm:=cl (cl hs hf (aw (iN λ _=>by positivity) _) (by have:=wg;positivity)) hr (aw (iN λ _=>by positivity) _) (by have:=wg;positivity);refine hm.trans_eq ?_;have p1:Real.sqrt 3*Real.sqrt 3=3:=rMS n0;have h6:((2:RR)^q)⁻¹*((2:RR)^z)^(5/8:RR)*((2:RR)^r)^(3/8:RR) = (2:RR)^((5/8:RR)*((z:RR)-(q:RR)))*(2:RR)^(-((3/8:RR)*|(q-r:RR)|)):=by
     have p4:(r:RR)<=(q:RR):=by exact_mod_cast (h7.1.trans h7.2)
     rw[aO (sNN.mpr p4),<- rRI (2:ℝ) q,<- rRI (2:ℝ) z,<- rRI (2:RR) r,<- rNg (by norm_num:(0:RR)<=2),<- bw n0,<- bw n0,<- bU n0,<- bU n0,<- bU n0];congr 1;ring
    have pf:w7*Real.sqrt 3*((2:RR)^q)⁻¹*J q*(((2:RR)^z)^(5/8:RR)*I) *(qX (24/13)*w7*Real.sqrt 3*((2:RR)^r)^(3/8:RR)*J r) = qX (24/13)*w7^2*(Real.sqrt 3*Real.sqrt 3)*I *(((2:RR)^q)⁻¹*((2:RR)^z)^(5/8:RR)*((2:RR)^r)^(3/8:RR))*J q*J r:=r0;rw[pf,p1,h6];ring
   have W:v<=eR (∑ q∈s N,∑ r∈s N,∑ z∈(D N).filter (λ k=>r<=k/\k<=q),qX (24/13)*w7^2*3*I *(2:RR)^((5/8:RR)*((z:RR)-(q:RR))) *(2:RR)^(-((3/8:RR)*|(q-r:RR)|))*J q*J r):=by
    rw[eRSum λ q _=>bi λ r _=>bi λ z _=>by
     have:=qT (24/13);have:=wg;have:=F q;have:=F r;positivity]
    refine ck λ q hm₁=>?_;rw[eRSum λ r _=>bi λ z _=>by
     have:=qT (24/13);have:=wg;have:=F q;have:=F r;positivity]
    refine ck λ r hm₃=>?_;rw[eRSum λ z _=>by
     have:=qT (24/13);have:=wg;have:=F q;have:=F r;positivity]
    exact ck λ z hm₂=>hl q hm₁ r hm₃ z hm₂
   refine W.trans (ao ?_);have h0:∀ q∈s N,∀ r∈s N,∑ z∈(D N).filter (λ k=>r<=k/\k<=q),qX (24/13)*w7^2*3*I *(2:RR)^((5/8:RR)*((z:RR)-(q:RR))) *(2:RR)^(-((3/8:RR)*|(q-r:RR)|))*J q*J r <= 4*(qX (24/13)*w7^2*3*I) *((2:RR)^(-((3/8:RR)*|(q-r:RR)|))*J q*J r):=λ q _ r _=>by
    have p7:∀ z:ℤ,qX (24/13)*w7^2*3*I *(2:RR)^((5/8:RR)*((z:RR)-(q:RR))) *(2:RR)^(-((3/8:RR)*|(q-r:RR)|))*J q*J r = (qX (24/13)*w7^2*3*I*((2:RR)^(-((3/8:RR)*|(q-r:RR)|))*J q*J r)) *(2:RR)^((5/8:RR)*((z:RR)-(q:RR))):=λ z=>by ring
    simp_rw [p7,<- cP];have h4:=j7 q r (D N);have pg:0<=qX (24/13)*w7^2*3*I*((2:RR)^(-((3/8:RR)*|(q-r:RR)|))*J q*J r):=by
     have:=qT (24/13);have:=wg;have:=F q;have:=F r;positivity
    have:=mL h4 pg;linarith
   have V:=kq (s N) (α:=3/8) n0 J J (λ k _=>F k) (λ k _=>F k);have hg:∑ k∈s N,(J k)^2<=3*E:=by
    have he:∀ k:ℤ,(J k)^2=∑ j,∫ x,‖fderiv RR (qc k u:C3) x (e3 j)‖^2:=λ k=>by dsimp only [J];rw[<- bv _ 2,<- bw (bi λ _ _=>iN λ _=>sN _)];norm_num
    simp_rw [he];exact (kb (n-(N:ℤ)) (n+1+(N:ℤ)) (by omega) u).trans hgrad_u
   have h5:∑ q∈s N,∑ r∈s N,(2:RR)^(-((3/8:RR)*|(q-r:RR)|))*J q*J r <= (2/(1-(2:RR)^(-3/8:RR)))*(3*E):=by
    have pm:0<1-(2:RR)^(-3/8:RR):=by
     have:=rLO (by norm_num:(1:RR)<2) (by norm_num:(-3/8:RR)<0);linarith
    have pe:(∑ k∈s N,(J k)^2)^(1/2:RR)*(∑ m∈s N,(J m)^2)^(1/2:RR)=∑ k∈s N,(J k)^2:=by rw[<- Real.rpow_add' (bi λ _ _=>sN _) (by norm_num),show (1/2:ℝ)+1/2=1 by norm_num,r1]
    rw[ca,pe,show -(3/8:ℝ)=-3/8 by norm_num] at V
    exact V.trans (mL hg (by positivity:(0:RR)<=2/(1-(2:RR)^(-3/8:RR))))
   calc
    ∑ q∈s N,∑ r∈s N,∑ z∈(D N).filter (λ k=>r<=k/\k<=q),
       qX (24/13)*w7^2*3*I *
        (2:RR)^((5/8:RR)*((z:RR)-(q:RR))) *
        (2:RR)^(-((3/8:RR)*|(q-r:RR)|))*J q*J r
     <= ∑ q∈s N,∑ r∈s N,
       4*(qX (24/13)*w7^2*3*I) *
        ((2:RR)^(-((3/8:RR)*|(q-r:RR)|))*J q*J r):=
      ck λ q hm₁=>ck λ r hm₃=>h0 q hm₁ r hm₃
    _=4*(qX (24/13)*w7^2*3*I) *
       ∑ q∈s N,∑ r∈s N,(2:RR)^(-((3/8:RR)*|(q-r:RR)|))*J q*J r:=by
      rw[cP];refine bf rfl λ _ _=>(cP _ _ _).symm
    _<=4*(qX (24/13)*w7^2*3*I)*((2/(1-(2:RR)^(-3/8:RR)))*(3*E)):=
      mL h5 (by have:=qT (24/13);have:=wg;positivity)
    _=4*(2/(1-(2:RR)^(-3/8:RR)))*qX (24/13)*w7^2*3*(3*E)*I:=r0
  calc
   (∫⁻ x:R3,(∑ t∈T,‖(qc t.1 u:C3) x‖ₑ*‖(qc t.2.1 u:C3) x‖ₑ*‖(qc t.2.2 u:C3) x‖ₑ)^(3/2:RR))^(2/3:RR)
    <= ∑ t∈T,w t.1 t.2.1 t.2.2:=hn
   _<=6*v:=hi
   _<=6*eR (4*(2/(1-(2:RR)^(-3/8:RR)))*qX (24/13)*w7^2*3*(3*E)*I):=
     mM' le_rfl Q
   _=eR (wX*(3*E))*eR I:=by
     rw[show (6:ℝ≥0∞)=eR 6 by norm_num,<- aj (by norm_num),
      <- aj (mN vN P0)]
     congr 1;unfold wX;ring
   _<=eR (wX*(3*E))*P:=mM' le_rfl hh
 have hd:∫⁻ x:R3,(‖(zl ((2:RR)^n) P0 u:C3) x‖ₑ^(3:RR))^(3/2:RR) <= liminf (λ N:ℕ=>∫⁻ x:R3,gN N x) atTop:=(lM h8).trans (lintegral_liminf_le X);have h9:liminf (λ N:ℕ=>∫⁻ x:R3,gN N x) atTop<=(eR (wX*(3*E))*P)^(3/2:RR):=by refine liminf_le_of_frequently_le' (Filter.Frequently.of_forall λ N=>?_);have hp:=eL (Y N) (by norm_num:(0:RR)<=3/2);rwa [<- eRM',show (2/3:ℝ)*(3/2:ℝ)=1 by norm_num,eR1'] at hp
 have p3:=eL (hd.trans h9) (by norm_num:(0:RR)<=2/3);rwa [<- eRM',show (3/2:ℝ)*(2/3:ℝ)=1 by norm_num,eR1'] at p3
end
end OMA.LTS_H4
namespace OMA.CascadeH3H3
noncomputable section
open OMA.CA
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.LTS_H4
open OMA.EndpointStrichartz (zx zX qR qp qH wZ qG q0 q6 L2R3 qh w4 vk zN qm wt)
open scoped ENNReal NNReal BigOperators ContDiff
lemma qu {a b:EE} (h:a<=b) (c:EE):c*a<=c*b:=
 mM' le_rfl h
lemma zh {a b:EE} (h:a<=b) (c:EE):a*c<=b*c:=
 mM' h le_rfl
lemma w9 (f:SW R3 CC) (x:R3):fourierInv (fourier (f:C3)) x=(f:C3) x:=by
 have a:Integrable (fourier (f:C3)) vl:=by rw[<- bE f];exact (fourier f).integrable
 exact cj (f.cn.fourierInv_fourier_eq f.integrable a) x
lemma jb {M:RR} (e:0<M) (f g:SW R3 CC):qk M e (f+g)=qk M e f+qk M e g:=by
 ext x;change (qk M e (f+g):R3->ℂ) x=(qk M e f:R3->ℂ) x+(qk M e g:R3->ℂ) x;dsimp only [qk];rw[qY,qY,qY];have a:∀ h:SW R3 CC,Integrable (λ y:R3=>fourierInv (qj M e:C3) (x-y)*(h:C3) y) vl:=λ h=>by
  obtain ⟨C,d⟩:=(fourierInv (qj M e)).decay' 0 0;refine (h.integrable.norm.const_mul (max C 0)).mono' ?_ (aA _ λ y=>?_)
  ·have c:Continuous (fourierInv (qj M e:R3->ℂ)):=by rw[<- c8];exact (fourierInv (qj M e)).continuous
   exact ((c.comp (cC.sub aQ)).mul h.cn).aM
  ·rw[nM];have b:=d (x-y);simp only[pow_zero,cw,bK] at b
   have h1':‖fourierInv (qj M e:R3->ℂ) (x-y)‖<=C:=by rw[<- c8];exact b
   exact mR (h1'.trans (bd _ _)) (nN _)
 rw[<- iA (a f) (a g)];congr 1;ext y;change _*((f:R3->ℂ) y+(g:R3->ℂ) y)=_;ring
def wG (a r:RR) (b:R3):RR:=
 qo (r⁻¹ • b)-qo ((a/2)⁻¹ • b)
lemma vQ {a r:RR} (c:0<a) (d:a<r) (b:R3):|wG a r b|<=1:=by dsimp only [wG];have h1:=qE (r⁻¹ • b);have h2:=qL (r⁻¹ • b);have h3:=qE ((a/2)⁻¹ • b);have h4:=qL ((a/2)⁻¹ • b);exact abs_le.mpr ⟨l0,l0⟩
lemma vR {c r:RR} (e:0<c) (h:c<r) {d:R3} (g:‖d‖<=c/2):wG c r d=0:=by
 dsimp only [wG];have b:‖r⁻¹ • d‖<=1:=by rw[cd,rN (iV (by linarith)),cA,div_le_one (by linarith)];linarith
 have a:‖(c/2)⁻¹ • d‖<=1:=by rw[cd,rN (iV (by positivity)),cA,div_le_one (by positivity)];exact g
 rw[wd b,wd a,cx]
lemma kT {d r:RR} (e:0<d) (g:d<r) {h:R3} (j:2*r<=‖h‖):wG d r h=0:=by
 dsimp only [wG];have a:0<r:=lt_trans e g;have c:2<=‖r⁻¹ • h‖:=by rw[cd,rN (iV a.le),cA,cq a];linarith
 have b:2<=‖(d/2)⁻¹ • h‖:=by rw[cd,rN (iV (by positivity)),cA,cq (by positivity)];linarith
 rw[qM c,qM b,cx]
lemma jd {d r:RR} (e:0<d) (h:d<r) {g:R3} (k:d<=‖g‖) (j:‖g‖<=r):wG d r g=1:=by
 dsimp only [wG];have a:0<r:=lt_trans e h;have c:‖r⁻¹ • g‖<=1:=by rw[cd,rN (iV a.le),cA,div_le_one a];exact j
 have b:2<=‖(d/2)⁻¹ • g‖:=by rw[cd,rN (iV (by positivity)),cA,cq (by positivity)];linarith
 rw[wd c,qM b,sub_zero]
lemma zf (a r:RR):Continuous (wG a r):=
 (qI r⁻¹).cn.sub (qI (a/2)⁻¹).cn
def qA (a r:RR) (b:0<a) (c:0<r) (f:SW R3 CC):SW R3 CC:=
 qk r c f-qk (a/2) P0 f
lemma zs {b r:RR} (c:0<b) (e:0<r) (f:SW R3 CC) (d:R3):fourier (qA b r c e f:C3) d=((wG b r d:RR):CC)*fourier (f:C3) d:=by
 have a:fourier (qA b r c e f:C3) d = fourier (qk r e f:C3) d-fourier (qk (b/2) P0 f:C3) d:=by rw[<- bE,<- bE,<- bE];change (SchwartzMap.fourierTransformCLM ℂ (qk r e f-qk (b/2) (by positivity) f)) d=_;rw[map_sub];rfl
 rw[a,w5,w5];dsimp only [wG];push_cast;ring
def wa:RR:=
 (∫ z,‖fourierInv (qV:C3) z‖^(6/5:RR))^(5/6:RR)
lemma ww:0<=wa:=
 aw (iN λ _=>by positivity) _
lemma vE {M:RR} (E:0<M) (f:SW R3 CC):(∫ x,‖(qk M E f:C3) x‖^(6/5:RR))^(5/6:RR) <= wa*M^(1/2:RR)*(∫ y,‖(f:C3) y‖):=by
 have c:∀ x:R3,(qk M E f:C3) x = ∫ y,fourierInv (qj M E:C3) (x-y)*(f:C3) y:=qY (qj M E) f;have b:a5 (λ z:R3=>‖fourierInv (qj M E:C3) z‖ₑ):=by
  have D:Continuous (fourierInv (qj M E:C3)):=by rw[<- c8];exact (fourierInv (qj M E)).continuous
  exact D.enorm.measurable
 have A:=vW (K:=λ z:R3=>‖fourierInv (qj M E:C3) z‖ₑ) (g:=λ y:R3=>‖(f:C3) y‖ₑ) (p:=1) (q:=6/5) (r:=6/5) le_rfl n0 n0 b f.cn.enorm.measurable;have s:∀ x:R3,‖(qk M E f:C3) x‖ₑ <= ∫⁻ y:R3,‖fourierInv (qj M E:C3) (x-y)‖ₑ*‖(f:C3) y‖ₑ:=λ x=>by rw[c x];refine (eIL _).trans (lM λ y=>?_);rw[enorm_mul]
 have e:(∫⁻ x:R3,‖(qk M E f:C3) x‖ₑ^(6/5:RR))^(5/6:RR) <= (∫⁻ z:R3,‖fourierInv (qj M E:C3) z‖ₑ^(6/5:RR))^(5/6:RR) *(∫⁻ y:R3,‖(f:C3) y‖ₑ):=by
  have m:(∫⁻ x:R3,‖(qk M E f:C3) x‖ₑ^(6/5:RR))^(5/6:RR)<=(∫⁻ x:R3,(∫⁻ y:R3,‖fourierInv (qj M E:C3) (x-y)‖ₑ*‖(f:C3) y‖ₑ)^(6/5:RR))^(5/6:RR):=eL (lM λ x=>eL (s x) (by norm_num:(0:RR)<=6/5)) (by norm_num:(0:RR)<=5/6);simp only[show (1/(6/5:ℝ))=(5/6:ℝ) by norm_num,div_one,eR1'] at A
  exact m.trans A
 have v:Integrable (λ z:R3=>‖fourierInv (qj M E:C3) z‖^(6/5:RR)) vl:=by
  have m:=qi (fourierInv (qj M E)) (p:=6/5) n0;simpa only [c8] using m
 have B:Integrable (λ z:R3=>‖fourierInv (qV:C3) z‖^(6/5:RR)) vl:=by
  have m:=qi (fourierInv qV) (p:=6/5) n0;simpa only [c8] using m
 have t:Integrable (λ y:R3=>‖(f:C3) y‖) vl:=f.integrable.norm;have u:Integrable (λ x:R3=>‖(qk M E f:C3) x‖^(6/5:RR)) vl:=qi (qk M E f) (p:=6/5) n0;have a:∫ z,‖fourierInv (qj M E:C3) z‖^(6/5:RR) = M^(3/5:RR)*∫ w:R3,‖fourierInv (qV:C3) w‖^(6/5:RR):=by
  have n:∀ z:R3,fourierInv (qj M E:C3) z = ((M^3:RR):CC)*fourierInv (qV:C3) (M • z):=λ z=>ws qV E z;simp_rw [n];have C:=qW (K:=fourierInv (qV:C3)) (p:=6/5) E;rwa [show (3:ℝ)*(6/5)-3=3/5 by norm_num] at C
 have d:(∫ z,‖fourierInv (qj M E:C3) z‖^(6/5:RR))^(5/6:RR) = wa*M^(1/2:RR):=by
  rw[a,rM (by positivity) (iN λ _=>by positivity),<- bw E.le,show (3/5:RR)*(5/6)=1/2 by norm_num]
  dsimp only [wa];ring
 rw[<- c3 (by have:=ww;positivity)];rw[<- am (iN λ _=>by positivity) (by norm_num),aX u (aA _ λ _=>by positivity)];have k:(λ x:R3=>eR (‖(qk M E f:C3) x‖^(6/5:RR))) = λ x:R3=>‖(qk M E f:C3) x‖ₑ^(6/5:RR):=by ext x;rw[<- cJ,am (nN _) (by norm_num)]
 rw[k];refine e.trans (cL ?_);have j:(λ z:R3=>‖fourierInv (qj M E:C3) z‖ₑ^(6/5:RR)) = λ z:R3=>eR (‖fourierInv (qj M E:C3) z‖^(6/5:RR)):=by ext z;rw[<- cJ,am (nN _) (by norm_num)]
 have h:(λ y:R3=>‖(f:C3) y‖ₑ)=λ y:R3=>eR ‖(f:C3) y‖:=by ext y;rw[cJ]
 rw[j,h,<- aX v (aA _ λ _=>by positivity),<- aX t (aA _ λ _=>nN _),am (iN λ _=>by positivity) n0,d,<- aj (by have:=ww;positivity)]
lemma kU (f g:SW R3 CC):(∫ x,‖((f-g:SW R3 CC):C3) x‖^(6/5:RR))^(5/6:RR) <= (∫ x,‖(f:C3) x‖^(6/5:RR))^(5/6:RR) +(∫ x,‖(g:C3) x‖^(6/5:RR))^(5/6:RR):=by
 have e:∀ h:SW R3 CC,eR ((∫ x,‖(h:C3) x‖^(6/5:RR))^(5/6:RR)) = eLpNorm (h:C3) (eR (6/5:RR)) vl:=λ h=>by
  have d:(eR (6/5:RR))≠0:=(ar.mpr n0).ne';have c:(eR (6/5:RR))≠⊤:=au;rw[eLR d c,ap (by norm_num),
   show (1/(6/5:RR))=(5/6:RR) by norm_num,
   <- am (iN λ _=>by positivity) n0,
   aX (qi h n0) (aA _ λ _=>by positivity)]
  congr 1;refine lC λ x=>?_;rw[<- cJ,am (nN _) (by norm_num)]
 rw[<- c3 (by positivity),al (by positivity) (by positivity),e (f-g),e f,e g];have b:=eLpNorm_add_le (μ:=vl) (f.cn.aM) (g.cn.neg.aM) (show (1:ℝ≥0∞)<=eR (6/5:ℝ) by rw[<- eR1];exact ao (by norm_num))
 have a:((f-g:SW R3 CC):C3)=(f:C3)+(-(g:C3)):=by ext x;change (f:R3->ℂ) x-(g:R3->ℂ) x=(f:R3->ℂ) x+-(g:R3->ℂ) x;ring
 rw[a];rw[eLpNorm_neg] at b;exact b
lemma kj {d r:RR} (e:0<d) (g:0<r) (h:d<r) (f:SW R3 CC):(∫ x,‖(qA d r e g f:C3) x‖^(6/5:RR))^(5/6:RR) <= 2*wa*r^(1/2:RR)*(∫ y,‖(f:C3) y‖):=by
 have c:=kU (qk r g f) (qk (d/2) P0 f);have h1:=vE g f;have h2:=vE (show 0<d/2 by positivity) f;have b:(d/2)^(1/2:RR)<=r^(1/2:RR):=ax P0 l0 n0;have a:0<=∫ y,‖(f:C3) y‖:=iN λ _=>nN _;have h2':wa*(d/2)^(1/2:RR)*(∫ y,‖(f:C3) y‖) <= wa*r^(1/2:RR)*(∫ y,‖(f:C3) y‖):=mR (mL b ww) a;change (∫ x,‖((qk r g f-qk (d/2) (by positivity) f:SW R3 ℂ):R3->ℂ) x‖^(6/5:ℝ))^(5/6:ℝ)<=_;linarith
lemma zH {e r:RR} (g:0<e) (h:0<r) (f:SW R3 CC):(∫ x,‖(qA e r g h f:C3) x‖^(6/5:RR))^(5/6:RR) <= 2*vI*(∫ y,‖(f:C3) y‖^(6/5:RR))^(5/6:RR):=by
 have b:=kU (qk r h f) (qk (e/2) P0 f);have a:∀ {M:RR} (hM:0<M),(∫ x,‖(qk M hM f:C3) x‖^(6/5:RR))^(5/6:RR) <= vI*(∫ y,‖(f:C3) y‖^(6/5:RR))^(5/6:RR):=λ {M} hM=>by
  have d:=kX hM (p:=6/5) n0 f;have c:=ax (iN λ _=>by positivity) d (by norm_num:(0:RR)<=5/6);rw[rM (by have:=zw;positivity) (iN λ _=>by positivity),<- bw zw,show (6/5:RR)*(5/6)=1 by norm_num,r1] at c
  exact c
 change (∫ x,‖((qk r h f-qk (e/2) (by positivity) f:SW R3 ℂ):R3->ℂ) x‖^(6/5:ℝ))^(5/6:ℝ)<=_;linarith [b,a h,a (show 0<e/2 by positivity)]
def zp:RR:=
 (∫ z,‖fourierInv (qV:C3) z‖^2)^(1/2:RR)
lemma zc:0<=zp:=
 aw (iN λ _=>sN _) _
lemma ki {M:RR} (v:0<M) (f:SW R3 CC) (x:R3):‖(qk M v f:C3) x‖ <= zp*M^(3/2:RR)*(∫ y,‖(f:C3) y‖^2)^(1/2:RR):=by
 dsimp only [qk];rw[qY (qj M v) f x];have a:Continuous (fourierInv (qj M v:C3)):=by rw[<- c8];exact (fourierInv (qj M v)).continuous
 have s:Integrable (λ z:R3=>‖fourierInv (qj M v:C3) z‖^2) vl:=by
  have u:=qi (fourierInv (qj M v)) (p:=2) n0;simpa only [c8,ay] using u
 have n:Integrable (λ y:R3=>‖(f:C3) y‖^2) vl:=by simpa only [ay] using qi f (p:=2) (by norm_num)
 have r:=c2 vl Real.HolderConjugate.two_two (f:=λ y:R3=>‖fourierInv (qj M v:C3) (x-y)‖ₑ) (g:=λ y:R3=>‖(f:C3) y‖ₑ) (a.comp (cC.sub aQ)).enorm.measurable.aE f.cn.enorm.measurable.aE;have d:‖∫ y,fourierInv (qj M v:C3) (x-y)*(f:C3) y‖ₑ <= ∫⁻ y:R3,‖fourierInv (qj M v:C3) (x-y)‖ₑ*‖(f:C3) y‖ₑ:=(eIL _).trans (lM λ y=>by rw[enorm_mul]);have c:∫⁻ y:R3,‖fourierInv (qj M v:C3) (x-y)‖ₑ^(2:RR) = ∫⁻ z:R3,‖fourierInv (qj M v:C3) z‖ₑ^(2:RR):=by
  have m:MeasurePreserving (λ y:R3=>x+-y) vl vl:=(measurePreserving_add_left (vl:Measure R3) x).comp (mPN (vl:Measure R3));have e:=m.lintegral_comp ((a.enorm.measurable.pC (2:RR)));have q:(λ y:R3=>‖fourierInv (qj M v:C3) (x-y)‖ₑ^(2:RR)) = λ y:R3=>((λ z:R3=>‖fourierInv (qj M v:C3) z‖ₑ^(2:RR))) (x+-y):=by ext y;simp[sub_eq_add_neg]
  rw[q];exact e
 have b:∫ z,‖fourierInv (qj M v:C3) z‖^2 = M^(3:RR)*∫ w:R3,‖fourierInv (qV:C3) w‖^2:=by
  have k:∀ z:R3,fourierInv (qj M v:C3) z = ((M^3:RR):CC)*fourierInv (qV:C3) (M • z):=λ z=>ws qV v z;simp_rw [k];have t:=qW (K:=fourierInv (qV:C3)) (p:=2) v;simpa only [ay,show (3:ℝ)*2-3=3 by norm_num] using t
 rw[<- c3 (by have:=zc;positivity),cJ];refine (d.trans r).trans (cL ?_);rw[c];have j:∫⁻ z:R3,‖fourierInv (qj M v:C3) z‖ₑ^(2:RR) = eR (∫ z,‖fourierInv (qj M v:C3) z‖^2):=by rw[aX s (aA _ λ _=>sN _)];refine lC λ z=>?_;rw[<- cJ,am (nN _) (by norm_num),ay]
 have h:∫⁻ y:R3,‖(f:C3) y‖ₑ^(2:RR) = eR (∫ y,‖(f:C3) y‖^2):=by rw[aX n (aA _ λ _=>sN _)];refine lC λ y=>?_;rw[<- cJ,am (nN _) (by norm_num),ay]
 rw[j,h,am (iN λ _=>sN _) n0,am (iN λ _=>sN _) n0,<- aj P0];congr 1;rw[b,rM (by positivity) (iN λ _=>sN _),<- bw v.le,show (3:RR)*(1/2)=3/2 by norm_num]
 dsimp only [zp];ring
def zt (f g:SW R3 CC):SW R3 CC:=
 SchwartzMap.smulLeftCLM CC (f:C3) g
lemma zL (f g:SW R3 CC) (x:R3):(zt f g:C3) x=(f:C3) x*(g:C3) x:=by change SchwartzMap.smulLeftCLM ℂ (f:R3->ℂ) g x=_;rw[sSL f.hasTemperateGrowth,aG]
def vJ (f:SW R3 CC):SW R3 CC where
 toFun x:=sR ((f:C3) x)
 smooth':=Complex.conjCLE.contDiff.comp f.smooth'
 decay' k n:=by
  obtain ⟨C,b⟩:=f.decay' k n;refine ⟨C,λ x=>?_⟩;have a:ContDiffAt RR n (f:C3) x:=f.smooth'.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top);have g:iteratedFDeriv RR n (λ y=>sR ((f:C3) y)) x = Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv RR n (f:C3) x):=Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left a (by simp);rw[g];have e:‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv RR n (f:C3) x)‖ <= ‖Complex.conjCLE.toContinuousLinearMap‖*‖iteratedFDeriv RR n (f:C3) x‖:=ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _;have d:‖Complex.conjCLE.toContinuousLinearMap‖<=1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one λ z=>by simp
  have c:‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv RR n (f:C3) x)‖ <= ‖iteratedFDeriv RR n (f:C3) x‖:=e.trans (br (nN _) d);exact (mL c P0).trans (b x)
lemma km (f:SW R3 CC) (x:R3):(vJ f:C3) x=sR ((f:C3) x):=rfl
def q8 (b:SW R3 CC):SW R3 CC:=
 let a:=zt b (vJ b)
 zt (zt a a) b
lemma wi (b:SW R3 CC) (x:R3):(q8 b:C3) x=((‖(b:C3) x‖^4:RR):CC)*(b:C3) x:=by
 dsimp only [q8];rw[zL,zL,zL,km];have a:(b:C3) x*sR ((b:C3) x)=((‖(b:C3) x‖^2:RR):CC):=by rw[Complex.mul_conj,Complex.normSq_eq_norm_sq]
 rw[a];push_cast;ring
lemma kh {M:RR} (A:0<M) (f:SW R3 CC) (x:R3):‖(qk M A f:C3) x‖ <= wa*M^(1/2:RR)*(∫ y,‖(f:C3) y‖^6)^(1/6:RR):=by
 dsimp only [qk];rw[qY (qj M A) f x];have a:Continuous (fourierInv (qj M A:C3)):=by rw[<- c8];exact (fourierInv (qj M A)).continuous
 have j:Integrable (λ z:R3=>‖fourierInv (qj M A:C3) z‖^(6/5:RR)) vl:=by
  have v:=qi (fourierInv (qj M A)) (p:=6/5) n0;simpa only [c8] using v
 have r:Integrable (λ y:R3=>‖(f:C3) y‖^6) vl:=sIP f 6 n0;have e:(6/5:RR).HolderConjugate 6:=by constructor <;> norm_num
 have t:=c2 vl e (f:=λ y:R3=>‖fourierInv (qj M A:C3) (x-y)‖ₑ) (g:=λ y:R3=>‖(f:C3) y‖ₑ) (a.comp (cC.sub aQ)).enorm.measurable.aE f.cn.enorm.measurable.aE;have d:‖∫ y,fourierInv (qj M A:C3) (x-y)*(f:C3) y‖ₑ <= ∫⁻ y:R3,‖fourierInv (qj M A:C3) (x-y)‖ₑ*‖(f:C3) y‖ₑ:=(eIL _).trans (lM λ y=>by rw[enorm_mul]);have c:∫⁻ y:R3,‖fourierInv (qj M A:C3) (x-y)‖ₑ^(6/5:RR) = ∫⁻ z:R3,‖fourierInv (qj M A:C3) z‖ₑ^(6/5:RR):=by
  have q:MeasurePreserving (λ y:R3=>x+-y) vl vl:=(measurePreserving_add_left (vl:Measure R3) x).comp (mPN (vl:Measure R3));have h:=q.lintegral_comp (a.enorm.measurable.pC (6/5:RR));have s:(λ y:R3=>‖fourierInv (qj M A:C3) (x-y)‖ₑ^(6/5:RR)) = λ y:R3=>((λ z:R3=>‖fourierInv (qj M A:C3) z‖ₑ^(6/5:RR))) (x+-y):=by ext y;simp[sub_eq_add_neg]
  rw[s];exact h
 have b:∫ z,‖fourierInv (qj M A:C3) z‖^(6/5:RR) = M^(3/5:RR)*∫ w:R3,‖fourierInv (qV:C3) w‖^(6/5:RR):=by
  have n:∀ z:R3,fourierInv (qj M A:C3) z = ((M^3:RR):CC)*fourierInv (qV:C3) (M • z):=λ z=>ws qV A z;simp_rw [n];have u:=qW (K:=fourierInv (qV:C3)) (p:=6/5) A;rwa [show (3:ℝ)*(6/5)-3=3/5 by norm_num] at u
 rw[<- c3 (by have:=ww;positivity),cJ];refine (d.trans t).trans (cL ?_);rw[c,show (1/(6/5:ℝ))=(5/6:ℝ) by norm_num]
 have m:∫⁻ z:R3,‖fourierInv (qj M A:C3) z‖ₑ^(6/5:RR) = eR (∫ z,‖fourierInv (qj M A:C3) z‖^(6/5:RR)):=by rw[aX j (aA _ λ _=>by positivity)];refine lC λ z=>?_;rw[<- cJ,am (nN _) (by norm_num)]
 have k:∫⁻ y:R3,‖(f:C3) y‖ₑ^(6:RR) = eR (∫ y,‖(f:C3) y‖^6):=by
  rw[aX r (aA _ λ _=>by positivity)];refine lC λ y=>?_;rw[<- cJ,am (nN _) (by norm_num),
   show (6:RR)=((6:ℕ):RR) by norm_num,bv]
 rw[m,k,am (iN λ _=>by positivity) n0,am (iN λ _=>by positivity) n0,<- aj P0];congr 1;rw[b,rM (by positivity) (iN λ _=>by positivity),<- bw A.le,show (3/5:RR)*(5/6)=1/2 by norm_num]
 dsimp only [wa];ring
lemma kL (f g:SW R3 CC) (n:R3):fourier (zt f g:C3) n = ∫ ξ:R3,fourier (f:C3) ξ*fourier (g:C3) (n - ξ):=by
 have e:∀ x:R3,(f:C3) x = ∫ ξ:R3,(fC (inner RR ξ x):CC)*fourier (f:C3) ξ:=λ x=>by rw[<- w9 f x,bW];simp only[cc,aG]
 rw[bV];simp only[cc,aG,zL];have m:∀ x:R3,(fC (-inner RR x n):CC)*((f:C3) x*(g:C3) x) = ∫ ξ:R3,((fC (-inner RR x (n - ξ)):CC)*(g:C3) x)*fourier (f:C3) ξ:=λ x=>by
  rw[e x,<- integral_mul_const,<- b1];congr 1;ext ξ;have c:(fC (-inner RR x n):CC)*(fC (inner RR ξ x):CC) = (fC (-inner RR x (n - ξ)):CC):=by
   have h:-inner RR x n+inner RR ξ x=-inner RR x (n - ξ):=by rw[inner_sub_right,real_inner_comm ξ x];ring
   rw[<- h,AddChar.map_add_eq_mul,Circle.coe_mul]
  calc
   (fC (-inner RR x n):CC)*((fC (inner RR ξ x):CC)*fourier (f:C3) ξ*(g:C3) x)
    = ((fC (-inner RR x n):CC)*(fC (inner RR ξ x):CC))*(g:C3) x*fourier (f:C3) ξ:=r0
   _=((fC (-inner ℝ x (n - ξ)):ℂ)*(g:R3->ℂ) x)*fourier (f:R3->ℂ) ξ:=by rw[c]
 simp_rw [m];have a:Integrable (Function.uncurry λ x ξ:R3=>((fC (-inner RR x (n - ξ)):CC)*(g:C3) x)*fourier (f:C3) ξ) (vl.prod vl):=by
  have j:Integrable (λ ξ:R3=>‖fourier (f:C3) ξ‖) vl:=by rw[<- bE f];exact (fourier f).integrable.norm
  have d:Integrable (Function.uncurry λ x ξ:R3=>‖(g:C3) x‖*‖fourier (f:C3) ξ‖) (vl.prod vl):=g.integrable.norm.mul_prod j;refine d.mono' ?_ (aA _ λ ⟨x,ξ⟩=>?_)
  ·have k:Continuous (fourier (f:C3)):=by
    rw[<- bE f];exact (fourier f).continuous
   have b:Continuous (λ p:R3 × R3=>((fC (-inner RR p.1 (n-p.2)):CC)*(g:C3) p.1)*fourier (f:C3) p.2):=by fun_prop
   exact b.aM
  ·change ‖((fC (-inner ℝ x (n - ξ)):ℂ)*(g:R3->ℂ) x)*fourier (f:R3->ℂ) ξ‖ <= ‖(g:C3) x‖*‖fourier (f:C3) ξ‖
   rw[nM,nM,Circle.norm_coe,cw]
 rw[integral_integral_swap a];congr 1;ext ξ;rw[integral_mul_const,ce,bV];congr 1
lemma vS {f g:SW R3 CC} {e d:RR} (m:∀ ξ:R3,e<‖ξ‖->fourier (f:C3) ξ=0) (k:∀ ξ:R3,d<‖ξ‖->fourier (g:C3) ξ=0) {h:R3} (j:e+d<‖h‖):fourier (zt f g:C3) h=0:=by
 rw[kL f g h];have a:∀ ξ:R3,fourier (f:C3) ξ*fourier (g:C3) (h - ξ)=0:=λ ξ=>by
  by_cases h1:e<‖ξ‖
  ·rw[m ξ h1,cK]
  ·push Not at h1
   have c:d<‖h - ξ‖:=by
    have b:‖h‖<=‖ξ‖+‖h - ξ‖:=by simpa [add_sub_cancel] using nA ξ (h - ξ)
    linarith
   rw[k (h - ξ) c,ci]
 simp_rw [a,iZr]
lemma kM {f:SW R3 CC} {R:RR} (h:∀ e:R3,R<‖e‖->fourier (f:C3) e=0) {e:R3} (g:R<‖e‖):fourier (vJ f:C3) e=0:=by
 have b:fourier (vJ f:C3) e=sR (fourier (f:C3) (-e)):=by
  rw[bV,bV];simp only[cc,aG,km];have a:Integrable (λ x:R3=>(fC (-inner RR x (-e)):CC)*(f:C3) x) vl:=by
   refine f.integrable.norm.mono' ?_ (aA _ λ x=>?_)
   ·have c:Continuous (λ x:R3=>(fC (-inner RR x (-e)):CC)*(f:C3) x):=by fun_prop
    exact c.aM
   ·rw[nM,Circle.norm_coe,cw]
  have d:=Complex.conjCLE.toContinuousLinearMap.integral_comp_comm a;change ∫ x,(fC (-inner ℝ x e):ℂ)*starRingEnd ℂ ((f:R3->ℂ) x) = Complex.conjCLE.toContinuousLinearMap (∫ x,(fC (-inner RR x (-e)):CC)*(f:C3) x);rw[<- d];congr 1;ext x;change _=starRingEnd ℂ ((fC (-inner ℝ x (-e)):ℂ)*(f:R3->ℂ) x);rw[map_mul];congr 1;rw[inner_neg_right,neg_neg,<- Circle.coe_inv_eq_conj,<- AddChar.map_neg_eq_inv]
 rw[b,h (-e) (by rwa [norm_neg]),map_zero]
lemma kB {m r M:RR} (n:0 < m) (s:0<r) (q:m<r) (p:0<M) (t:20*M < m) (u:SW R3 CC):qA m r n s (q8 (qk M p u))=0:=by
 have b:∀ a:R3,2*M<‖a‖->fourier (qk M p u:C3) a=0:=λ a hξ=>by
  rw[w5];have k:2<=‖M⁻¹ • a‖:=by rw[cd,rN (iV p.le),cA,cq p];linarith
  rw[qM k];simp
 have d:∀ a:R3,2*M<‖a‖->fourier (vJ (qk M p u):C3) a=0:=λ a hξ=>kM b hξ;set g:=zt (qk M p u) (vJ (qk M p u));have c:∀ a:R3,4*M<‖a‖->fourier (g:C3) a=0:=λ a hξ=>vS b d l0;have j:∀ a:R3,8*M<‖a‖->fourier (zt g g:C3) a=0:=λ a hξ=>vS c c l0;have h:∀ a:R3,10*M<‖a‖->fourier (q8 (qk M p u):C3) a=0:=λ a hξ=>vS j b l0;have e:∀ a:R3,fourier (qA m r n s (q8 (qk M p u)):C3) a=0:=λ a=>by
  rw[zs]
  by_cases hξ:‖a‖<=m/2
  ·rw[vR n q hξ];simp
  ·push Not at hξ
   rw[h a (by linarith),ci]
 ext x;change (qA m r n s (q8 (qk M p u)):R3->ℂ) x=0;rw[<- w9 (qA m r n s (q8 (qk M p u))) x,
  show fourier (qA m r n s (q8 (qk M p u)):C3)=0 from funext e]
 simp[bW]
lemma kz (a b:CC):‖((‖a+b‖^4:RR):CC)*(a+b)-((‖b‖^4:RR):CC)*b-((‖a‖^4:RR):CC)*a‖ <= 240*‖a‖*‖b‖*(‖a‖^3+‖b‖^3):=by
 have k:∀ z:CC,((‖z‖^4:RR):CC)*z=z^3*(sR z)^2:=λ z=>by
  have q:((‖z‖^2:ℝ):ℂ)=z*starRingEnd ℂ z:=by rw[Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have p:((‖z‖^4:RR):CC)=(((‖z‖^2:RR):CC))^2:=by push_cast;ring
  rw[p,q];ring
 rw[k (a+b),k b,k a,map_add];set d:=sR a;set c:=sR b;have j:(a+b)^3*(d+c)^2-b^3*c^2-a^3*d^2 = 2*a^3*d*c+a^3*c^2+3*a^2*b*d^2 +6*a^2*b*d*c+3*a^2*b*c^2+3*a*b^2*d^2 +6*a*b^2*d*c+3*a*b^2*c^2+2*b^3*d*c+b^3*d^2:=r0;rw[j];have n:‖d‖=‖a‖:=ah a;have m:‖c‖=‖b‖:=ah b;have q:‖a‖^4*‖b‖<=‖a‖*‖b‖*(‖a‖^3+‖b‖^3):=by
  calc
   ‖a‖^4*‖b‖=‖a‖*‖b‖*‖a‖^3:=r0
   _<=‖a‖*‖b‖*(‖a‖^3+‖b‖^3):=mL (lAN P0) P0
 have p:‖a‖^3*‖b‖^2<=‖a‖*‖b‖*(‖a‖^3+‖b‖^3):=by
  have e:‖a‖^2*‖b‖<=‖a‖^3+‖b‖^3:=by
   rcases le_total ‖a‖ ‖b‖ with h | g
   ·have:‖a‖^2*‖b‖<=‖b‖^2*‖b‖:=mR (aS (nN _) h 2) (nN _)
    nlinarith [bs (nN a) 3]
   ·have:‖a‖^2*‖b‖<=‖a‖^2*‖a‖:=mL g (sN _)
    nlinarith [bs (nN b) 3]
  have s:=mL e (mN (nN a) (nN b));linarith [show ‖a‖*‖b‖*(‖a‖^2*‖b‖)=‖a‖^3*‖b‖^2 by ring]
 have v:‖a‖^2*‖b‖^3<=‖a‖*‖b‖*(‖a‖^3+‖b‖^3):=by
  have e:‖a‖*‖b‖^2<=‖a‖^3+‖b‖^3:=by
   rcases le_total ‖a‖ ‖b‖ with h | g
   ·have:‖a‖*‖b‖^2<=‖b‖*‖b‖^2:=mR h (sN _)
    nlinarith [bs (nN a) 3]
   ·have:‖a‖*‖b‖^2<=‖a‖*‖a‖^2:=mL (aS (nN _) g 2) (nN _)
    nlinarith [bs (nN b) 3]
  have s:=mL e (mN (nN a) (nN b));linarith [show ‖a‖*‖b‖*(‖a‖*‖b‖^2)=‖a‖^2*‖b‖^3 by ring]
 have u:‖a‖*‖b‖^4<=‖a‖*‖b‖*(‖a‖^3+‖b‖^3):=by
  calc
   ‖a‖*‖b‖^4=‖a‖*‖b‖*‖b‖^3:=r0
   _<=‖a‖*‖b‖*(‖a‖^3+‖b‖^3):=mL (lAL' P0) P0
 have r:‖2*a^3*d*c+a^3*c^2+3*a^2*b*d^2+6*a^2*b*d*c+3*a^2*b*c^2 +3*a*b^2*d^2+6*a*b^2*d*c+3*a*b^2*c^2+2*b^3*d*c+b^3*d^2‖ <= ‖2*a^3*d*c‖+‖a^3*c^2‖+‖3*a^2*b*d^2‖+‖6*a^2*b*d*c‖+‖3*a^2*b*c^2‖ +‖3*a*b^2*d^2‖+‖6*a*b^2*d*c‖+‖3*a*b^2*c^2‖+‖2*b^3*d*c‖+‖b^3*d^2‖:=by refine (nA _ _).trans (c9 ?_ le_rfl);refine (nA _ _).trans (c9 ?_ le_rfl);refine (nA _ _).trans (c9 ?_ le_rfl);refine (nA _ _).trans (c9 ?_ le_rfl);refine (nA _ _).trans (c9 ?_ le_rfl);refine (nA _ _).trans (c9 ?_ le_rfl);refine (nA _ _).trans (c9 ?_ le_rfl);refine (nA _ _).trans (c9 ?_ le_rfl);exact nA _ _
 simp only[nM,norm_pow,Complex.norm_ofNat,n,m] at r;have t:0<=‖a‖*‖b‖*(‖a‖^3+‖b‖^3):=P0
 linarith [r,q,p,v,u,t,
  show 2*‖a‖^3*‖a‖*‖b‖=2*(‖a‖^4*‖b‖) by ring,
  show ‖a‖^3*‖b‖^2=1*(‖a‖^3*‖b‖^2) by ring,
  show 3*‖a‖^2*‖b‖*‖a‖^2=3*(‖a‖^4*‖b‖) by ring,
  show 6*‖a‖^2*‖b‖*‖a‖*‖b‖=6*(‖a‖^3*‖b‖^2) by ring,
  show 3*‖a‖^2*‖b‖*‖b‖^2=3*(‖a‖^2*‖b‖^3) by ring,
  show 3*‖a‖*‖b‖^2*‖a‖^2=3*(‖a‖^3*‖b‖^2) by ring,
  show 6*‖a‖*‖b‖^2*‖a‖*‖b‖=6*(‖a‖^2*‖b‖^3) by ring,
  show 3*‖a‖*‖b‖^2*‖b‖^2=3*(‖a‖*‖b‖^4) by ring,
  show 2*‖b‖^3*‖a‖*‖b‖=2*(‖a‖*‖b‖^4) by ring,
  show ‖b‖^3*‖a‖^2=1*(‖a‖^2*‖b‖^3) by ring]
lemma vM {l a b:RR} (w:-l<=a) (r:b<=l) (s:a0 l) (p:RR->SW R3 CC) (q:∀ t∈Icc a b,s.u t=(p t:C3)):∃ B:RR,0<=B/\∀ t∈Icc a b,∑ j,∫ x,‖fderiv RR (p t:C3) x (e3 j)‖^2<=B:=by
 obtain ⟨v,k⟩:=s.C0H1;obtain ⟨C,m⟩:=isCompact_Icc.exists_bound_of_continuousOn (v.cn.cO (s:=Icc a b));set e:RR:=max C 0;refine ⟨3*e^2,P0,λ t ht=>?_⟩;have n:∀ j:F3,∫ x,‖fderiv RR (p t:C3) x (e3 j)‖^2<=e^2:=λ j=>by
  have d:Integrable (λ x:R3=>‖fderiv RR (p t:C3) x (e3 j)‖^2) vl:=sIP (sP0 j (p t)) 2 n0;have c:Integrable (λ x:R3=>‖(v t:R3->(R3 →L[RR] CC)) x‖^2) vl:=(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v t))).mp (Lp.memLp (v t));have g:∫ x,‖fderiv RR (p t:C3) x (e3 j)‖^2<=‖v t‖^2:=by rw[<- OMA.Energy3D.lp_norm_sq_eq_integral (v t)];refine iMA d c ?_;filter_upwards [k t ⟨w.trans ht.1,ht.2.trans r⟩] with x h;rw[<- q t ht,h];exact aS (nN _) ((cON _ _).trans_eq (by simp[e3])) 2
  exact g.trans (aS (nN _) ((m t ht).trans (bd _ _)) 2)
 calc
  ∑ j,∫ x,‖fderiv RR (p t:C3) x (e3 j)‖^2
   <= ∑ _j:F3,e^2:=ck λ j _=>n j
  _=3*e^2:=by simp[fCF]
lemma wV {a b:RR} (m:SW R3 CC) {g:RR -> C3} (v:ContinuousOn (Function.uncurry g) (Icc a b ×ˢ univ)) {f:RR->SW R3 CC} (w:∀ t∈Icc a b,(f t:C3)=g t):a5 (λ p:RR × R3=>if p.1∈Icc a b then (qC m (f p.1):C3) p.2 else 0):=by
 have n:Continuous (fourierInv (m:C3)):=by rw[<- c8];exact (fourierInv m).continuous
 let H:(RR × R3) × R3 -> CC:=λ q=>if q.1.1∈Icc a b then fourierInv (m:C3) (q.1.2-q.2)*g q.1.1 q.2 else 0;have r:a6 ((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)):=(az.prod MeasurableSet.univ).prod MeasurableSet.univ;have c:a5 H:=by
  refine measurable_of_restrict_of_restrict_compl r ?_ ?_
  ·change a5 (Set.restrict ((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)) H)
   have u:Set.restrict ((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)) H = Set.restrict ((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)) (λ q=>fourierInv (m:C3) (q.1.2-q.2)*Function.uncurry g (q.1.1,q.2)):=by ext ⟨q,hq⟩;exact if_pos hq.1.1
   rw[u];have k:ContinuousOn (λ q:(RR × R3) × R3=>fourierInv (m:C3) (q.1.2-q.2)) ((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)):=(n.comp ((aP.comp aL).sub aP)).cO;have j:ContinuousOn (λ q:(RR × R3) × R3=>Function.uncurry g (q.1.1,q.2)) ((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)):=v.comp ((aL.comp aL).prodMk aP).cO (λ q hq=>⟨hq.1.1,trivial⟩);exact (continuousOn_iff_continuous_restrict.mp (k.mul j)).measurable
  ·change a5 (Set.restrict (((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3))ᶜ) H)
   have s:Set.restrict (((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3))ᶜ) H=λ _=>0:=by ext ⟨q,hq⟩;exact if_neg (λ h=>hq ⟨⟨h,trivial⟩,trivial⟩)
   rw[s];exact mC
 have d:a5 (λ p:RR × R3=>∫ y,H (p,y)):=c.stronglyMeasurable.integral_prod_right.measurable;have e:(λ p:RR × R3=>∫ y,H (p,y)) = (λ p:RR × R3=>if p.1∈Icc a b then (qC m (f p.1):C3) p.2 else 0):=by
  ext p
  by_cases hp:p.1∈Icc a b
  ·simp only[H,if_pos hp,qY,w p.1 hp]
  ·simp only[H,if_neg hp,iZr]
 rwa [e] at d
lemma zO {l a b F r:RR} (M:-l<=a) (L:b<=l) (G:0<F) (J:0<r) (s:a0 l) (H:RR->SW R3 CC) (K:∀ t∈Icc a b,s.u t=(H t:C3)):a5 (λ p:RR × R3=>if p.1∈Icc a b then (qA F r G J (q8 (H p.1)):C3) p.2 else 0) /\ a3 (λ t:RR=>(∫ x,‖(qA F r G J (q8 (H t)):C3) x‖^(6/5:RR))^(5/3:RR)) (Icc a b) vl:=by
 have k:ContinuousOn (Function.uncurry s.u) (Icc a b ×ˢ univ):=s.smooth.cO.mono (Set.prod_mono (Icc_subset_Icc M L) Subset.rfl);let E:RR -> C3:=λ t x=>((‖s.u t x‖^4:RR):CC)*s.u t x;have m:ContinuousOn (Function.uncurry E) (Icc a b ×ˢ univ):=(aa.cC (k.norm.pow 4)).mul k;have n:∀ t∈Icc a b,(q8 (H t):C3)=E t:=λ t g=>by ext x;rw[wi,<- K t g]
 have y:=wV (qj r J) m n;have w:=wV (qj (F/2) P0) m n;have c:a5 (λ p:RR × R3=>if p.1∈Icc a b then (qA F r G J (q8 (H p.1)):C3) p.2 else 0):=by
  have z:(λ p:RR × R3=>(if p.1∈Icc a b then (qC (qj r J) (q8 (H p.1)):C3) p.2 else 0) - (if p.1∈Icc a b then (qC (qj (F/2) P0) (q8 (H p.1)):C3) p.2 else 0)) = (λ p:RR × R3=>if p.1∈Icc a b then (qA F r G J (q8 (H p.1)):C3) p.2 else 0):=by
   ext p;by_cases hp:p.1∈Icc a b
   ·simp only[if_pos hp,qA,qk];rfl
   ·simp only[if_neg hp,cx]
  rw[<- z];exact y.sub w
 refine ⟨c,?_⟩;obtain ⟨B,hB,d⟩:=vM M L s H K;have e:a4 (λ t:RR=>(∫ x,‖(qA F r G J (q8 (H t)):C3) x‖^(6/5:RR))^(5/3:RR)) (vl.restrict (Icc a b)):=by
  have j:a5 (λ t:RR=>(∫ x,‖if t∈Icc a b then (qA F r G J (q8 (H t)):C3) x else 0‖^(6/5:RR))^(5/3:RR)):=(c.norm.pC (6/5:RR)).stronglyMeasurable.integral_prod_right.measurable.pC (5/3:RR);refine j.aM.congr ?_;filter_upwards [b3 az] with t g;simp only[if_pos g]
 set v:RR:=(2*vI)^2*(4096*B^3)^(5/3:RR);refine (b4 (hs:=measure_Icc_lt_top.ne) (C:=v)).mono' e ?_;filter_upwards [b3 az] with t g;rw[rN (aw (iN λ _=>by positivity) _)];have q:=zH G J (q8 (H t));have D:(∫ x,‖(q8 (H t):C3) x‖^(6/5:RR)) = ∫ x,‖(H t:C3) x‖^6:=by congr 1;ext x;rw[wi,nM,a9,bb,aO (by positivity),<- pSc,<- bv,<- bw (nN _),show ((5:ℕ):RR)*(6/5:RR)=((6:ℕ):RR) by norm_num,bv]
 rw[D] at q;have A:(∫ x,‖(H t:C3) x‖^6)<=4096*B^3:=(OMA.Energy3D.sobolev_L6_le_H1 (H t)).trans (mL (aS (bi λ _ _=>iN λ _=>sN _) (d t g) 3) n0);have h:=aS (aw (iN λ _=>by positivity) _) (q.trans (mL (ax (iN λ _=>by positivity) A n0) (by have:=zw;positivity))) 2;rw[<- bv _ 2,<- bw (iN λ _=>by positivity),cm,<- bv ((4096*B^3)^(5/6:RR)) 2,<- bw P0] at h;simpa only [show (5/6:ℝ)*((2:ℕ):ℝ)=5/3 by norm_num] using h
lemma k5 {l a b:RR} (J:-l<=a) (H:b<=l) (s:a0 l) (F:RR->SW R3 CC) (G:∀ t∈Icc a b,s.u t=(F t:C3)) (k:ℤ):AEMeasurable (λ t:RR=>(∫ y,‖(qc k (F t):C3) y‖^8)^(1/4:RR)) (vl.restrict (Icc a b)) /\ a3 (λ t:RR=>(∫ y,‖(qc k (F t):C3) y‖^8)^(1/4:RR)) (Icc a b) vl:=by
 have v:ContinuousOn (Function.uncurry s.u) (Icc a b ×ˢ univ):=s.smooth.cO.mono (Set.prod_mono (Icc_subset_Icc J H) Subset.rfl);have A:=wV (qN k) v (λ t e=>(G t e).symm);have h:a5 (λ t:RR=>(∫ y,‖if t∈Icc a b then (qc k (F t):C3) y else 0‖^(8:ℕ))^(1/4:RR)):=(A.norm.pC (8:ℕ)).stronglyMeasurable.integral_prod_right.measurable.pC (1/4:RR);have c:a4 (λ t:RR=>(∫ y,‖(qc k (F t):C3) y‖^8)^(1/4:RR)) (vl.restrict (Icc a b)):=by refine h.aM.congr ?_;filter_upwards [b3 az] with t e;simp only[if_pos e]
 refine ⟨c.aE,?_⟩;obtain ⟨B,hB,d⟩:=vM J H s F G;set w:RR:=(qX (8/5)*((2:RR)^k)^(3/2-3/8:RR) *(w7*Real.sqrt 3*((2:RR)^k)⁻¹*B^(1/2:RR)))^2;refine (b4 (hs:=measure_Icc_lt_top.ne) (C:=w)).mono' c ?_;filter_upwards [b3 az] with t e;rw[rN (aw (iN λ _=>by positivity) _)];have z:=zq (p:=2) (q:=8) (r:=8/5) n0 n0 n0 k (F t);have E:=z8 k (F t);have D:∑ j,∫ x,‖fderiv RR (qc k (F t):C3) x (e3 j)‖^2<=B:=by
  have hs:=kb k k le_rfl (F t);simp only[Finset.Icc_self,fSS'] at hs;exact hs.trans (d t e)
 have h2':(∫ x,‖(qc k (F t):C3) x‖^(2:RR))^(1/2:RR) <= w7*Real.sqrt 3*((2:RR)^k)⁻¹*B^(1/2:RR):=by
  have n:(∫ x,‖(qc k (F t):C3) x‖^(2:RR)) = ∫ x,‖(qc k (F t):C3) x‖^2:=by congr 1;ext x;exact ay _
  rw[n];exact E.trans (mL (ax (bi λ _ _=>iN λ _=>sN _) D n0) (mN (mN wg (b6 _)) P0))
 have h1':(∫ y,‖(qc k (F t):C3) y‖^8)^(1/8:RR) <= qX (8/5)*((2:RR)^k)^(3/2-3/8:RR)*(w7*Real.sqrt 3*((2:RR)^k)⁻¹*B^(1/2:RR)):=by
  have m:(∫ y,‖(qc k (F t):C3) y‖^(8:RR)) = ∫ y,‖(qc k (F t):C3) y‖^8:=by congr 1;ext y;rw[show (8:ℝ)=((8:ℕ):ℝ) by norm_num,bv]
  rw[m] at z;exact z.trans (mL h2' (mN (qT (8/5)) P0))
 have g:=aS (aw (iN λ _=>by positivity) _) h1' 2;rw[<- bv _ 2,<- bw (iN λ _=>by positivity),
  show (1/8:RR)*((2:ℕ):RR)=1/4 by norm_num] at g
 exact g
lemma z3 {a b:RR} (S:Finset ℤ) (q:S.Nonempty) (f:ℤ->RR->RR) (r:∀ j∈S,a3 (f j) (Icc a b) vl) (p:∀ j∈S,∀ t∈Icc a b,0<=f j t):a3 (λ t:RR=>S.sup' q (λ j=>f j t)) (Icc a b) vl:=by
 have c:a4 (λ t:RR=>S.sup' q (λ j=>f j t)) (vl.restrict (Icc a b)):=by
  refine Finset.Nonempty.cons_induction (λ j=>?_) (λ j s hj hs ih=>?_) q r p
  ·intro g _
   simpa only [Finset.sup'_singleton] using (g j (fMS' j)).aM
  ·intro e d
   have n:=(e j (Finset.mem_cons_self j s)).aM;have m:=ih (λ i hi=>e i (Finset.mem_cons_of_mem hi)) (λ i hi=>d i (Finset.mem_cons_of_mem hi));have h:(λ t=>(Finset.cons j s hj).sup' (Finset.cons_nonempty hj) (λ i=>f i t)) = λ t=>f j t ⊔ s.sup' hs (λ i=>f i t):=by ext t;exact Finset.sup'_cons hs _
   rw[h];exact n.sup m
 refine (iFb S λ j hj=>r j hj).mono' c ?_;filter_upwards [b3 az] with t k;rw[rN (fLO _ q.choose_spec (p _ q.choose_spec t k))];exact fSL' q _ λ j hj=>fK (λ i hi=>p i hi t k) hj
lemma kk:∃ C_D > (0:RR),∀ {l a b h7 r:RR},-l<=a->a<=b->b<=l->∀ (h6:0<h7) (h8:h7<r),∀ (s:a0 l) (uS:RR->SW R3 CC),(∀ t∈Icc a b,s.u t=(uS t:C3)) -> (∫ ξ:R3,(wG h7 r ξ)^2*‖fourier (s.u a) ξ‖^2)^(1/2:RR) <= (∫ ξ:R3,(wG h7 r ξ)^2*‖fourier (s.u b) ξ‖^2)^(1/2:RR) +C_D^(1/2:RR) *(∫ t in Icc a b,(∫ x,‖(qA h7 r h6 (lt_trans h6 h8) (q8 (uS t)):C3) x‖^(6/5:RR))^(5/3:RR))^(1/2:RR):=by
 obtain ⟨C_D,X,Y⟩:=zx;refine ⟨C_D,X,λ {l a b h7 r} ha hab hb h6 h8 s uS huS=>?_⟩;have g:0<r:=lt_trans h6 h8;have e:a4 (λ ξ:R3=>((wG h7 r ξ:RR):CC)) vl:=(aa.comp (zf h7 r)).aM;have h:∀ ξ:R3,‖((wG h7 r ξ:RR):CC)‖<=1:=λ ξ=>by rw[a9,bb];exact vQ h6 h8 ξ
 let d:L2R3 →L[CC] L2R3:=qR (λ ξ=>((wG h7 r ξ:RR):CC)) e h;have I:a∈Icc (-l) l:=⟨ha,hab.trans hb⟩;have H:b∈Icc (-l) l:=⟨ha.trans hab,hb⟩;have W:=zX s H I;have v:=congr_arg d W;have h0:∀ (t:RR) (f:L2R3),d (q0 t f)=q0 t (d f):=λ t f=>qp _ e h t f;simp only[map_sub,map_smul,h0] at v;have B:a3 (λ c=>q0 (-c) (qG s c)) (Icc a b) vl:=(qh (w4 s)).mono_set (Icc_subset_Icc ha hb);have P:d (∫ c in b..a,q0 (-c) (qG s c))=-(∫ c in Icc a b,q0 (-c) (d (qG s c))):=by rw[iIS a b,map_neg,iIL hab,<- iII,<- d.integral_comp_comm B];congr 1;refine bm az λ c _=>?_;exact qp _ e h (-c) (qG s c)
 rw[P,map_neg,smul_neg,sub_neg_eq_add] at v;have n:‖d (wZ s a)‖<=‖d (wZ s b)‖+‖∫ c in Icc a b,q0 (-c) (d (qG s c))‖:=by
  rw[v];refine (nA _ _).trans (c9 (cL ?_) (cL ?_))
  ·exact (q0 (a-b)).norm_map _
  ·rw[cd,c0,cw];exact (q0 a).norm_map _
 have w:∀ t∈Icc a b,‖d (wZ s t)‖=(∫ ξ:R3,(wG h7 r ξ)^2*‖fourier (s.u t) ξ‖^2)^(1/2:RR):=λ t ht=>by
  have Z:wZ s t=(uS t).toLp 2 vl:=by apply Lp.ext;filter_upwards [vk s ⟨ha.trans ht.1,ht.2.trans hb⟩,(uS t).coeFn_toLp 2 vl] with x J T;rw[J,T,huS t ht]
  have Q:((d (wZ s t):L2R3):C3) =ᵐ[vl] (qA h7 r h6 g (uS t):C3):=by
   rw[Z];filter_upwards [qH _ e h (uS t)] with x hx;rw[hx];have E:(qA h7 r h6 g (uS t):C3) x = fourierInv (λ ξ=>((wG h7 r ξ:RR):CC)*fourier ((uS t:C3)) ξ) x:=by
    have J:(qA h7 r h6 g (uS t):C3) x = fourierInv (fourier (qA h7 r h6 g (uS t):C3)) x:=(w9 (qA h7 r h6 g (uS t)) x).symm;rw[J];exact cj (congrArg fourierInv (funext λ ξ=>zs h6 g (uS t) ξ)) x
   exact E.symm
  have j:‖d (wZ s t)‖^2=∫ x,‖(qA h7 r h6 g (uS t):C3) x‖^2:=by
   have J:=Lp.norm_def (d (wZ s t));have T:eLpNorm ((d (wZ s t):L2R3):C3) 2 vl=eLpNorm (qA h7 r h6 g (uS t):C3) 2 vl:=eLpNorm_congr_ae Q;rw[J,T,eLR (by norm_num) (by norm_num)];simp only[c1];have h5:=sIP (qA h7 r h6 g (uS t)) 2 n0;have hl:∫⁻ x:R3,‖(qA h7 r h6 g (uS t):C3) x‖ₑ^(2:RR) = eR (∫ x,‖(qA h7 r h6 g (uS t):C3) x‖^2):=by rw[aX h5 (aA _ λ _=>sN _)];refine lC λ x=>?_;rw[<- cJ,am (nN _) (by norm_num),ay]
   rw[hl,am (iN λ _=>sN _) (by norm_num),ap P0,<- bv _ 2,<- bw (iN λ _=>sN _)];norm_num
  have h4:∫ x,‖(qA h7 r h6 g (uS t):C3) x‖^2 = ∫ ξ:R3,(wG h7 r ξ)^2*‖fourier (s.u t) ξ‖^2:=by rw[wu (qA h7 r h6 g (uS t)),huS t ht];congr 1;ext ξ;rw[zs h6 g (uS t) ξ,nM,a9,bb,cm,cs]
  rw[h4] at j;have M:=congr_arg (λ y:RR=>y^(1/2:RR)) j;rw[<- bv ‖d (wZ s t)‖ 2,<- bw (nN _),
   show ((2:ℕ):RR)*(1/2)=1 by norm_num,r1] at M
  exact M
 let F:RR -> C3:=λ c=>if c∈Icc a b then (qA h7 r h6 g (q8 (uS c)):C3) else 0;have V:=zO ha hb h6 g s uS huS;have k:∀ c∈Icc a b,q6 (F c)=d (qG s c):=λ c hτ=>by
  have N:F c=(qA h7 r h6 g (q8 (uS c)):C3):=if_pos hτ;have U:qG s c=(q8 (uS c)).toLp 2 vl:=by apply Lp.ext;filter_upwards [zN s ⟨ha.trans hτ.1,hτ.2.trans hb⟩,(q8 (uS c)).coeFn_toLp 2 vl] with x J T;rw[J,T,wi,huS c hτ];push_cast;rfl
  apply Lp.ext;have h3:((d (qG s c):L2R3):C3) =ᵐ[vl] λ x=>fourierInv (λ ξ=>((wG h7 r ξ:RR):CC)*fourier (q8 (uS c):C3) ξ) x:=by rw[U];exact qH _ e h (q8 (uS c))
  filter_upwards [qm (f:=F c) (by rw[N];exact (qA h7 r h6 g (q8 (uS c))).memLp 2 vl),h3] with x J T;rw[J,N,T];have E:(qA h7 r h6 g (q8 (uS c)):C3) x = fourierInv (λ ξ=>((wG h7 r ξ:RR):CC)*fourier (q8 (uS c):C3) ξ) x:=by
   have h1':(qA h7 r h6 g (q8 (uS c)):C3) x = fourierInv (fourier (qA h7 r h6 g (q8 (uS c)):C3)) x:=(w9 (qA h7 r h6 g (q8 (uS c))) x).symm;rw[h1'];exact cj (congrArg fourierInv (funext λ ξ=>zs h6 g (q8 (uS c)) ξ)) x
  exact E
 have G:a5 (Function.uncurry F):=by
  have D:Function.uncurry F=λ p:RR × R3=>if p.1∈Icc a b then (qA h7 r h6 g (q8 (uS p.1)):C3) p.2 else 0:=by ext ⟨c,x⟩;dsimp only [Function.uncurry,F];split_ifs <;> rfl
  rw[D];exact V.1
 have R:∀ c,MemLp (F c) 2 vl:=λ c=>by
  by_cases hτ:c∈Icc a b
  ·simp only[F,if_pos hτ];exact (qA h7 r h6 g (q8 (uS c))).memLp 2 vl
  ·simp only[F,if_neg hτ];exact MemLp.zero
 have q:Integrable (λ c=>‖q6 (F c)‖) vl:=by
  have D:(λ c=>‖q6 (F c)‖)=(Icc a b).indicator (λ c=>‖d (qG s c)‖):=by
   ext c;by_cases hτ:c∈Icc a b
   ·rw[iM hτ,k c hτ]
   ·rw[aR hτ,show F c=0 from if_neg hτ,wt,nZ]
  rw[D,iIF az];refine (((w4 s).mono_set (Icc_subset_Icc ha hb)).norm.const_mul ‖d‖).mono' ?_ ?_
  ·exact (d.cn.comp_aestronglyMeasurable ((w4 s).mono_set (Icc_subset_Icc ha hb)).aM).norm
  ·filter_upwards with c
   rw[rN (nN _)];exact d.le_opNorm (qG s c)
 have S:∀ c,Integrable (λ x:R3=>‖F c x‖^(6/5:RR)) vl:=λ c=>by
  by_cases hτ:c∈Icc a b
  ·simp only[F,if_pos hτ];exact qi (qA h7 r h6 g (q8 (uS c))) (by norm_num)
  ·simp only[F,if_neg hτ,pZA,nZ,ba (by norm_num:(6/5:ℝ)≠0)];exact integrable_zero _ _ _
 have z:Integrable (λ c=>(∫ x,‖F c x‖^(6/5:RR))^(5/3:RR)) vl:=by
  have D:(λ c=>(∫ x,‖F c x‖^(6/5:RR))^(5/3:RR)) = (Icc a b).indicator (λ c=>(∫ x,‖(qA h7 r h6 g (q8 (uS c)):C3) x‖^(6/5:RR))^(5/3:RR)):=by
   ext c;by_cases hτ:c∈Icc a b
   ·rw[iM hτ];simp only[F,if_pos hτ]
   ·rw[aR hτ];simp only[F,if_neg hτ,pZA,nZ,ba (by norm_num:(6/5:RR)≠0),iZr,ba (by norm_num:(5/3:RR)≠0)]
  rw[D,iIF az];exact V.2
 have K:=Y a b hab F G (λ c hτ=>if_neg hτ) R q S z;have C:∫ c in Icc a b,q0 (-c) (d (qG s c))=∫ c in Icc a b,q0 (-c) (q6 (F c)):=bm az λ c hτ=>by rw[k c hτ]
 have A:∫ c in Icc a b,(∫ x,‖F c x‖^(6/5:RR))^(5/3:RR) = ∫ c in Icc a b,(∫ x,‖(qA h7 r h6 g (q8 (uS c)):C3) x‖^(6/5:RR))^(5/3:RR):=bm az λ c hτ=>by simp only[F,if_pos hτ]
 rw[<- C,A] at K;have m:=ax (sN _) K (by norm_num:(0:RR)<=1/2);rw[<- bv _ 2,<- bw (nN _),show ((2:ℕ):ℝ)*(1/2)=1 by norm_num,r1,rM X.le (iN λ _=>by positivity)] at m
 rw[w a (left_mem_Icc.mpr hab),w b (right_mem_Icc.mpr hab)] at n;exact n.trans (c9 le_rfl m)
lemma kv {M:RR} (hM:0<M) (f:SW R3 CC) (d:∀ ξ:R3,2*M<‖ξ‖->fourier (f:C3) ξ=0):qk (2*M) P0 f=f:=by
 ext x;have c:(qk (2*M) P0 f:C3) x = fourierInv (fourier (qk (2*M) P0 f:C3)) x:=(w9 (qk (2*M) P0 f) x).symm;have b:(f:C3) x=fourierInv (fourier (f:C3)) x:=(w9 f x).symm;change (qk (2*M) (by positivity) f:R3->ℂ) x=(f:R3->ℂ) x;rw[c,b];refine cj (congrArg fourierInv (funext λ ξ=>?_)) x;rw[w5]
 by_cases hξ:‖ξ‖<=2*M
 ·have a:‖(2*M)⁻¹ • ξ‖<=1:=by
   rw[cd,rN (iV (by positivity)),cA,div_le_one (by positivity)];exact hξ
  rw[wd a];simp
 ·push Not at hξ
  rw[d ξ hξ,ci]
lemma je {E M:RR} (hE:0<E) (d:0<M) (u:SW R3 CC) (c:∑ j,∫ x,‖fderiv RR (u:C3) x (e3 j)‖^2<=3*E):∫ x,‖(qk M d u:C3) x‖^6<=4096*(3*E)^3:=by
 have b:=OMA.Energy3D.sobolev_L6_le_H1 (qk M d u);have a:∑ j,∫ x,‖fderiv RR (qk M d u:C3) x (e3 j)‖^2<=3*E:=(ck λ j _=>k7 d j u).trans c;exact b.trans (mL (aS (bi λ _ _=>iN λ _=>sN _) a 3) n0)
lemma jf {E M:RR} (hE:0<E) (d:0<M) (u:SW R3 CC) (c:∑ j,∫ x,‖fderiv RR (u:C3) x (e3 j)‖^2<=3*E):∫ x,‖(zl M d u:C3) x‖^6<=4096*(3*E)^3:=by
 have b:=OMA.Energy3D.sobolev_L6_le_H1 (zl M d u);have a:∑ j,∫ x,‖fderiv RR (zl M d u:C3) x (e3 j)‖^2<=3*E:=(ck λ j _=>j3 d j u).trans c;exact b.trans (mL (aS (bi λ _ _=>iN λ _=>sN _) a 3) n0)
lemma j5 {E:RR} (hE:0<E) (u:SW R3 CC) (r:∑ j,∫ x,‖fderiv RR (u:C3) x (e3 j)‖^2<=3*E):∫ x,‖(zl 1 cM u:C3) x‖^2<=3*E:=by
 rw[wu (zl 1 cM u)];have h:=wK u;have p:∀ j:F3,Integrable (λ x:R3=>‖fderiv RR (u:C3) x (e3 j)‖^2) vl:=λ j=>sIP (sP j u) 2 n0;have b:∫ a:R3,‖a‖^2*‖fourier (u:C3) a‖^2<=3*E:=by
  have d:∫ x,∑ j,‖fderiv RR (u:C3) x (e3 j)‖^2<=3*E:=by rw[iFg fU λ j _=>p j];exact r
  have k:(1:RR)<=4*Real.pi^2:=by nlinarith [Real.pi_gt_three]
  have m:0<=∫ a:R3,‖a‖^2*‖fourier (u:C3) a‖^2:=iN λ _=>by positivity
  nlinarith [h,d,k,m]
 have c:Integrable (λ a:R3=>‖fourier (zl 1 cM u:C3) a‖^2) vl:=by
  have q:=sIP (SchwartzMap.fourierTransformCLM CC (zl 1 cM u)) 2 n0;exact q.congr (aA _ λ a=>by change ‖(fourier (zl 1 cM u):R3->ℂ) a‖^2=_;rw[bE])
 refine (bn c (wb u) λ a=>?_).trans b;rw[j9 1 cM u a,nM,a9,bb,cm,cs]
 by_cases hξ:‖a‖<=1
 ·have e:qo ((1:ℝ)⁻¹ • a)=1:=wd (by simpa using hξ)
  rw[e,cx,zPw (by norm_num),cK];positivity
 ·push Not at hξ
  have h0:=qE ((1:RR)⁻¹ • a);have q:=qL ((1:RR)⁻¹ • a);have g:(1-qo ((1:RR)⁻¹ • a))^2<=1:=(by nlinarith);have n:1<=‖a‖^2:=by nlinarith
  exact mR (g.trans n) (sN _)
set_option maxHeartbeats 2400000 in
lemma ks {E K₁ C_L C_M r ε₀ η_lo:RR} (hE:0<E) (hK₁:0<K₁) (hC_L:0<C_L) (hCM:0<C_M) (hr:0<r) (hr1:r<=1) (hε₀:0<ε₀) (hεr:ε₀<r) (hη_lo:0<η_lo) {n₀:ℤ} (hn₀_le:n₀<=0) (hn₀_small:20*(2:RR)^n₀<ε₀) {l a b:RR} (ha:-l<=a) (hab:a<=b) (hb:b<=l) (s:a0 l) (uS:RR->SW R3 CC) (huS:∀ t∈Icc a b,s.u t=(uS t:C3)) (hgrad_u:∀ t∈Icc a b,∑ j,∫ x,‖fderiv RR (uS t:C3) x (e3 j)‖^2<=3*E) (hgrad_lo:∀ t∈Icc a b,∀ j:F3,∫ x,‖fderiv RR (qk ((2:RR)^n₀) P0 (uS t):C3) x (e3 j)‖^2<=(4*Real.pi^2*η_lo)) (hmid_L2:∀ t∈Icc a b,∫ x,‖((qk 1 cM (uS t)-qk ((2:RR)^n₀) P0 (uS t):SW R3 CC):C3) x‖^2<=2*C_M) (hLTS_lo:∀ n:ℤ,∀ S:Finset ℤ,(∀ j∈S,j<=n) -> ∑ j∈S,∑ r_i:F3,∫ t in Icc a b,(∫ y,‖fderiv RR (qc j (uS t):C3) y (e3 r_i)‖^6)^(1/3:RR) <= C_L*(1+((2:RR)^n)^3*K₁)) (hLTS_hi:∀ S:Finset ℤ,∀ hS:S.Nonempty,(∀ j∈S,(0:ℤ)<=j) -> ∫ t in Icc a b,S.sup' hS (λ j=>((2:RR)^j)^(-5/4:RR)*(∫ y,‖(qc j (uS t):C3) y‖^8)^(1/4:RR)) <= C_L*(1+K₁)):∫ t in Icc a b,(∫ x,‖(qA ε₀ r hε₀ hr (q8 (uS t)):C3) x‖^(6/5:RR))^(5/3:RR) <= (8*wa^2*512 *(((zp*(2:RR)^(3/2:RR))^2*(2*C_M)^3)*(32*wS*(3*E)*(C_L*(1+K₁))) +(4096*(3*E)^3)^(2/3:RR)*((wX*(3*E))^2*(C_L*(1+K₁)))))*r +(8*vI^2*240^2*81 *((4096*(3*E)^3)^(2/3:RR)*(2*(2*C_M+3*E))*(wS*(4*Real.pi^2*η_lo)*(C_L*(1+K₁))) +64*(wa^2*(2:RR)^n₀*(4096*(3*E)^3)^(1/3:RR)) *((zp*(2:RR)^(3/2:RR)*(2*C_M)^(1/2:RR))^(2/3:RR)*(2*C_M)^(5/3:RR) *(32*wS*(3*E)*(C_L*(1+K₁))) +(4096*(3*E)^3)^(1/3:RR)*((wX*(3*E))^2*(C_L*(1+K₁)))))):=by
 have C:(0:RR)<(2:RR)^n₀:=P0;have hn:(2:RR)^n₀<=1:=by
  have V:=zpow_le_zpow_right₀ (by norm_num:(1:RR)<=2) hn₀_le;simpa using V
 set F:RR:=4096*(3*E)^3;have hi:0<F:=P0;set G:RR:=wa*((2:RR)^n₀)^(1/2:RR)*F^(1/6:RR);have h6:0<=G:=by have:=ww;positivity
 set v:RR:=zp*(2:RR)^(3/2:RR)*(2*C_M)^(1/2:RR);have hh:0<=v:=by have:=zc;positivity
 have hw:∀ {M:RR} (hM:0<M),AEMeasurable (λ t:RR=>(⨆ x:R3,‖(qk M hM (uS t):C3) x‖ₑ)^(4:RR)) (vl.restrict (Icc a b)):=λ {M} hM=>by
  have vi:ContinuousOn (Function.uncurry s.u) (Icc a b ×ˢ univ):=s.smooth.cO.mono (Set.prod_mono (Icc_subset_Icc ha hb) Subset.rfl);have hm:=wV (qj M hM) vi (λ t ht=>(huS t ht).symm);have pu:DenseRange (λ q:ℚ × ℚ × ℚ=>OMA.Energy3D.mkR3 q.1 q.2.1 q.2.2):=by
   rw[Metric.denseRange_iff];intro x ε vc;obtain ⟨q0,x6,x5⟩:=exists_rat_btwn (show x 0 - ε/3<x 0+ε/3 by linarith);obtain ⟨q1,x4,x3⟩:=exists_rat_btwn (show x 1 - ε/3<x 1+ε/3 by linarith);obtain ⟨q2,x2,x1⟩:=exists_rat_btwn (show x 2 - ε/3<x 2+ε/3 by linarith);refine ⟨(q0,q1,q2),?_⟩;rw[dist_eq_norm,EuclideanSpace.norm_eq];have hc:=OMA.Energy3D.mkR3_coord (q0:RR) (q1:RR) (q2:RR);have W:∑ i:F3,‖(x-OMA.Energy3D.mkR3 (q0:RR) q1 q2) i‖^2<ε^2:=by
    rw[Fin.sum_univ_three];simp only[PiLp.sub_apply,hc.1,hc.2.1,hc.2.2,bb,cs];have h0:(x 0-(q0:RR))^2<(ε/3)^2:=(by nlinarith);have V:(x 1-(q1:RR))^2<(ε/3)^2:=by nlinarith
    have h2:(x 2-(q2:RR))^2<(ε/3)^2:=(by nlinarith);nlinarith
   exact (Real.sqrt_lt' vc).mpr W
  have pk:∀ t:RR,(⨆ x:R3,‖(qk M hM (uS t):C3) x‖ₑ) = ⨆ q:ℚ × ℚ × ℚ,‖(qk M hM (uS t):C3) (OMA.Energy3D.mkR3 q.1 q.2.1 q.2.2)‖ₑ:=λ t=>by
   apply le_antisymm
   ·refine iSup_le λ x=>?_
    have ug:Continuous (λ y:R3=>‖(qk M hM (uS t):C3) y‖ₑ):=
     continuous_enorm.comp (qk M hM (uS t)).cn
    have u1:x∈closure (Set.range (λ q:ℚ × ℚ × ℚ=>OMA.Energy3D.mkR3 q.1 q.2.1 q.2.2)):=pu x;rw[mem_closure_iff_seq_limit] at u1;obtain ⟨y,hy,vd⟩:=u1;refine le_of_tendsto (ug.continuousAt.tendsto.comp vd) (fOF λ n=>?_);obtain ⟨q,hq⟩:=hy n;dsimp only [Function.comp_apply];rw[<- hq];exact le_iSup (λ q:ℚ × ℚ × ℚ=>‖(qk M hM (uS t):R3->ℂ) (OMA.Energy3D.mkR3 q.1 q.2.1 q.2.2)‖ₑ) q
   ·exact iSup_le λ q=>le_iSup (λ x:R3=>‖(qk M hM (uS t):C3) x‖ₑ) _
  have px:AEMeasurable (λ t:RR=>⨆ q:ℚ × ℚ × ℚ,‖(qk M hM (uS t):C3) (OMA.Energy3D.mkR3 q.1 q.2.1 q.2.2)‖ₑ) (vl.restrict (Icc a b)):=by
   refine AEMeasurable.iSup λ q=>?_;have vh:a5 (λ t:RR=>‖if t∈Icc a b then (qk M hM (uS t):C3) (OMA.Energy3D.mkR3 q.1 q.2.1 q.2.2) else 0‖ₑ):=
    continuous_enorm.measurable.comp (hm.comp (aK.prodMk mC))
   refine vh.aE.congr ?_;filter_upwards [b3 az] with t ht;simp only[if_pos ht]
  refine (px.congr (aA _ λ t=>(pk t).symm)).pC (4:RR)
 have T:∀ k:ℤ,∀ j:F3,ContinuousOn (λ t:RR=>(∫ x,‖fderiv RR (qc k (uS t):C3) x (e3 j)‖^6)^(1/6:RR)) (Icc a b):=λ k j=>vF ha hb s uS huS k j;have uj:∫⁻ t in Icc a b,(⨆ x:R3,‖(qk 1 cM (uS t):C3) x‖ₑ)^(4:RR) <= eR (wS*(3*E)*(C_L*(1+K₁))):=by
  have V:=zR hab 0 uS (η:=Real.sqrt (3*E)) (A2:=C_L*(1+K₁)) (b6 _) P0 (λ t ht j=>by
    rw[bT (by positivity)];have hv:=k7 (show (0:RR)<(2:RR)^(0:ℤ) by positivity) j (uS t)
    have hs:∫ x,‖fderiv RR (uS t:C3) x (e3 j)‖^2<=3*E:=(fK (f:=λ i:F3=>∫ x,‖fderiv RR (uS t:C3) x (e3 i)‖^2) (λ _ _=>iN λ _=>sN _) (f1 j)).trans (hgrad_u t ht);exact hv.trans hs)
   (λ k _ j=>T k j)
   (λ m _=>by
    have h:=hLTS_lo 0 (Finset.Ioc m 0) (λ j hj=>(bP.mp hj).2);simpa using h)
  simpa only [zpow_zero,bT (by positivity:(0:ℝ)<=3*E)] using V
 have pz:∫⁻ t in Icc a b,(⨆ x:R3,‖(qk ((2:RR)^n₀) C (uS t):C3) x‖ₑ)^(4:RR) <= eR (wS*(4*Real.pi^2*η_lo)*(C_L*(1+K₁))):=by
  have V:=zR hab n₀ uS (η:=Real.sqrt (4*Real.pi^2*η_lo)) (A2:=C_L*(1+K₁)) (b6 _) P0 (λ t ht j=>by rw[bT (by positivity)];exact hgrad_lo t ht j) (λ k _ j=>T k j) (λ m _=>by
    have h:=hLTS_lo n₀ (Finset.Ioc m n₀) (λ j hj=>(bP.mp hj).2);have ph:((2:RR)^n₀)^3<=1:=by
     have:=aS C.le hn 3;simpa using this
    refine h.trans (mL ?_ hC_L.le);nlinarith)
  simpa only [bT (by positivity:(0:ℝ)<=4*Real.pi^2*η_lo)] using V
 have pa:∫⁻ t in Icc a b,(⨆ x:R3,‖(qk ((2:RR)^n₀) C (uS t):C3) x‖ₑ)^(4:RR) <= eR (wS*(3*E)*(C_L*(1+K₁))):=by
  have V:=zR hab n₀ uS (η:=Real.sqrt (3*E)) (A2:=C_L*(1+K₁)) (b6 _) P0 (λ t ht j=>by
    rw[bT (by positivity)];have hv:=k7 C j (uS t);have hs:∫ x,‖fderiv RR (uS t:C3) x (e3 j)‖^2<=3*E:=(fK (f:=λ i:F3=>∫ x,‖fderiv RR (uS t:C3) x (e3 i)‖^2) (λ _ _=>iN λ _=>sN _) (f1 j)).trans (hgrad_u t ht);exact hv.trans hs)
   (λ k _ j=>T k j)
   (λ m _=>by
    have h:=hLTS_lo n₀ (Finset.Ioc m n₀) (λ j hj=>(bP.mp hj).2);have ph:((2:RR)^n₀)^3<=1:=by
     have:=aS C.le hn 3;simpa using this
    refine h.trans (mL ?_ hC_L.le);nlinarith)
  simpa only [bT (by positivity:(0:ℝ)<=3*E)] using V
 let L:RR->EE:=λ t=>⨆ N:ℕ,eR ((a8 (1:ℤ) (1+(N:ℤ))).sup' ⟨1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ j=>((2:RR)^j)^(-5/4:RR)*(∫ y,‖(qc j (uS t):C3) y‖^8)^(1/4:RR)));have R:∀ N:ℕ,a3 (λ t:RR=>(a8 (1:ℤ) (1+(N:ℤ))).sup' ⟨1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ j=>((2:RR)^j)^(-5/4:RR)*(∫ y,‖(qc j (uS t):C3) y‖^8)^(1/4:RR))) (Icc a b) vl:=λ N=>z3 _ _ _ (λ j _=>((k5 ha hb s uS huS j).2).const_mul _) (λ j _ t _=>by positivity);have ui:AEMeasurable L (vl.restrict (Icc a b)):=AEMeasurable.iSup λ N=>ab.measurable.comp_aemeasurable (R N).aE;have p6:∫⁻ t in Icc a b,L t<=eR (C_L*(1+K₁)):=by
  have ud:Monotone λ N:ℕ=>λ t:RR=>eR ((a8 (1:ℤ) (1+(N:ℤ))).sup' ⟨1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ j=>((2:RR)^j)^(-5/4:RR)*(∫ y,‖(qc j (uS t):C3) y‖^8)^(1/4:RR))):=λ p4 p1 hN t=>by
   refine ao (fSL' _ _ λ j hj=>?_);have hN':(p4:ℤ)<=(p1:ℤ):=by exact_mod_cast hN
   have hj':j∈a8 (1:ℤ) (1+(p1:ℤ)):=bN.mpr ⟨(bN.mp hj).1,by have:=(bN.mp hj).2;omega⟩;exact fLS (λ k=>((2:RR)^k)^(-5/4:RR)*(∫ y,‖(qc k (uS t):C3) y‖^8)^(1/4:RR)) hj'
  have pr:∀ N:ℕ,AEMeasurable (λ t:RR=>eR ((a8 (1:ℤ) (1+(N:ℤ))).sup' ⟨1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ j=>((2:RR)^j)^(-5/4:RR)*(∫ y,‖(qc j (uS t):C3) y‖^8)^(1/4:RR)))) (vl.restrict (Icc a b)):=λ N=>ab.measurable.comp_aemeasurable (R N).aE;rw[lIS pr (aA _ λ t=>λ p4 p1 hN=>ud hN t)];refine iSup_le λ N=>?_;rw[<- aX (R N) (aA _ λ t=>fLO _ (bN.mpr ⟨le_rfl,by omega⟩) P0)];exact ao (hLTS_hi (a8 (1:ℤ) (1+(N:ℤ))) ⟨1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ j hj=>by have:=(bN.mp hj).1;omega))
 let h8:RR->EE:=λ t=>(⨆ x:R3,‖(qk 1 cM (uS t):C3) x‖ₑ)^(4:RR);let H:RR->EE:=λ t=>(⨆ x:R3,‖(qk ((2:RR)^n₀) C (uS t):C3) x‖ₑ)^(4:RR);set D:RR:=8*wa^2*512*((zp*(2:RR)^(3/2:RR))^2*(2*C_M)^3)*16*r;set K:RR:=8*wa^2*512*F^(2/3:RR)*(wX*(3*E))^2*r;set U:RR:=8*vI^2*240^2*81*(F^(2/3:RR)*(2*(2*C_M+3*E)));set I:RR:=8*vI^2*240^2*81*64*(G^2*(v^(2/3:RR)*(2*C_M)^(5/3:RR)))*16;set h7:RR:=8*vI^2*240^2*81*64*(G^2*F^(1/3:RR)*(wX*(3*E))^2);have Q:0<=D/\0<=K/\0<=U/\0<=I/\0<=h7:=by
  have:=ww;have:=zw;have:=zc;exact ⟨P0,P0,P0,P0,P0⟩
 have uc:∀ t∈Icc a b,eR ((∫ x,‖(qA ε₀ r hε₀ hr (q8 (uS t)):C3) x‖^(6/5:RR))^(5/3:RR)) <= eR (D+I)*h8 t +eR (D+I)*H t +eR U*H t +eR (K+h7)*L t:=λ t ht=>by
  set u:=uS t;set e:=qk ((2:RR)^n₀) C u;set c:=qk 1 cM u-e;set d:=zl 1 cM u;set w:=c+d;set J:=q8 u-q8 w-q8 e;have p7:∀ x:R3,(u:C3) x=(e:C3) x+(w:C3) x:=λ x=>by change (u:R3->ℂ) x=(e:R3->ℂ) x+(((qk 1 cM u:R3->ℂ) x-(e:R3->ℂ) x) +((u:C3) x-(qk 1 cM u:C3) x));ring
  have p9:qA ε₀ r hε₀ hr (q8 u) = qA ε₀ r hε₀ hr (q8 w)+qA ε₀ r hε₀ hr J:=by
   have h0:=kB hε₀ hr hεr C hn₀_small u;have u3:∀ f g:SW R3 CC,qA ε₀ r hε₀ hr (f+g)=qA ε₀ r hε₀ hr f+qA ε₀ r hε₀ hr g:=λ f g=>by dsimp only [qA];rw[jb,jb];abel
   have hg:q8 u=q8 w+J+q8 e:=by dsimp only [J];abel
   rw[hg,u3,u3,h0,cu]
  have pd:(∫ x,‖(qA ε₀ r hε₀ hr (q8 u):C3) x‖^(6/5:RR))^(5/3:RR) <= 2*((∫ x,‖(qA ε₀ r hε₀ hr (q8 w):C3) x‖^(6/5:RR))^(5/6:RR))^2 +2*((∫ x,‖(qA ε₀ r hε₀ hr J:C3) x‖^(6/5:RR))^(5/6:RR))^2:=by
   have W:(∫ x,‖(qA ε₀ r hε₀ hr (q8 u):C3) x‖^(6/5:RR))^(5/3:RR) = ((∫ x,‖(qA ε₀ r hε₀ hr (q8 u):C3) x‖^(6/5:RR))^(5/6:RR))^2:=by rw[<- bv _ 2,<- bw (iN λ _=>by positivity)];norm_num
   rw[W];have V:=kU (qA ε₀ r hε₀ hr (q8 w)) (-(qA ε₀ r hε₀ hr J));have hg:qA ε₀ r hε₀ hr (q8 w) - -(qA ε₀ r hε₀ hr J)=qA ε₀ r hε₀ hr (q8 u):=by rw[p9];abel
   rw[hg] at V;have uw:∫ x,‖((-(qA ε₀ r hε₀ hr J):SW R3 CC):C3) x‖^(6/5:RR) = ∫ x,‖(qA ε₀ r hε₀ hr J:C3) x‖^(6/5:RR):=by congr 1;ext x;change ‖-((qA ε₀ r hε₀ hr J:R3->ℂ) x)‖^(6/5:ℝ)=_;rw[norm_neg]
   rw[uw] at V;nlinarith [sN ((∫ x,‖(qA ε₀ r hε₀ hr (q8 w):C3) x‖^(6/5:RR))^(5/6:RR) - (∫ x,‖(qA ε₀ r hε₀ hr J:C3) x‖^(6/5:RR))^(5/6:RR)),aS (aw (iN λ _=>by positivity) _) V 2]
  have u8:∫ x,‖(u:C3) x‖^6<=F:=(OMA.Energy3D.sobolev_L6_le_H1 u).trans (mL (aS (bi λ _ _=>iN λ _=>sN _) (hgrad_u t ht) 3) n0);have pb:∫ x,‖(e:C3) x‖^6<=F:=je hE C u (hgrad_u t ht);have p2:∫ x,‖(d:C3) x‖^6<=F:=jf hE cM u (hgrad_u t ht);have he:∀ x:R3,‖(e:C3) x‖<=G:=λ x=>(kh C u x).trans (mL (ax (iN λ _=>by positivity) u8 n0) (by have:=ww;positivity));have h9:∫ x,‖(c:C3) x‖^2<=2*C_M:=hmid_L2 t ht;have uo:∫ x,‖(d:C3) x‖^2<=3*E:=j5 hE u (hgrad_u t ht);have pc:∫ x,‖(w:C3) x‖^2<=2*(2*C_M+3*E):=by
   have v3:=sIP c 2 n0;have v2:=sIP d 2 n0;have hv:=bn (sIP w 2 n0) ((v3.const_mul 2).add (v2.const_mul 2)) λ x=>by dsimp only [Pi.add_apply];have p5:‖(w:C3) x‖<=‖(c:C3) x‖+‖(d:C3) x‖:=nA _ _;nlinarith [sN (‖(c:C3) x‖-‖(d:C3) x‖),aS (nN _) p5 2]
   dsimp only [Pi.add_apply] at hv;rw[iA (v3.const_mul 2) (v2.const_mul 2),b1,b1] at hv;linarith
  have P:∀ x:R3,‖(c:C3) x‖<=v:=λ x=>by
   have ut:qk 2 n0 c=c:=by
    simpa using kv cM c λ ξ hξ=>by
     have uq:fourier (c:C3) ξ=fourier (qk 1 cM u:C3) ξ - fourier (e:C3) ξ:=by rw[<- bE,<- bE,<- bE];change (SchwartzMap.fourierTransformCLM ℂ (qk 1 cM u-e)) ξ=_;rw[map_sub];rfl
     rw[uq,w5,w5];have V:2<=‖(1:ℝ)⁻¹ • ξ‖:=by simpa using hξ.le
     have h2:2<=‖((2:RR)^n₀)⁻¹ • ξ‖:=by rw[cd,rN (iV C.le),cA,cq C];nlinarith
     rw[qM V,qM h2];simp
   have hb:=ki (show (0:RR)<2 by norm_num) c x
   rw[ut] at hb;exact hb.trans (mL (ax (iN λ _=>sN _) h9 n0) (by have:=zc;positivity))
  have hz:(∫⁻ x:R3,‖(d:C3) x‖ₑ^(9/2:RR))^(4/3:RR) <= eR ((wX*(3*E))^2)*L t:=by
   have hp:=kS hE 0 u (hgrad_u t ht);have va:(∫⁻ x:R3,(‖(zl ((2:RR)^(0:ℤ)) P0 u:C3) x‖ₑ^(3:RR))^(3/2:RR)) = ∫⁻ x:R3,‖(d:C3) x‖ₑ^(9/2:RR):=by refine lC λ x=>?_;rw[<- eRM',show (3:ℝ)*(3/2)=9/2 by norm_num];simp only[zpow_zero];rfl
   rw[va] at hp;have uv:=eL hp (by norm_num:(0:RR)<=2);rw[<- eRM',show (2/3:ℝ)*2=4/3 by norm_num,eM _ _,am (by have:=vN;positivity) n0,
    show (2:RR)=((2:ℕ):RR) by norm_num,bv] at uv
   refine uv.trans (qu ?_ _);have pt:(⨆ N:ℕ,eR ((a8 ((0:ℤ)+1) ((0:ℤ)+1+(N:ℤ))).sup' ⟨(0:ℤ)+1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ k=>((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR))))^(2:RR) <= L t:=by
    have x7:Monotone (λ x:EE=>x^(2:RR)):=λ x y h=>eL h n0;have pe:(⨆ N:ℕ,eR ((a8 ((0:ℤ)+1) ((0:ℤ)+1+(N:ℤ))).sup' ⟨(0:ℤ)+1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ k=>((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR))))^(2:RR) = ⨆ N:ℕ,(eR ((a8 ((0:ℤ)+1) ((0:ℤ)+1+(N:ℤ))).sup' ⟨(0:ℤ)+1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ k=>((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR))))^(2:RR):=by
     refine le_antisymm ?_ (iSup_le λ N=>eL (le_iSup (λ M:ℕ=>eR ((a8 ((0:ℤ)+1) ((0:ℤ)+1+(M:ℤ))).sup' ⟨(0:ℤ)+1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ k=>((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR)))) N) n0);rw[show (2:ℝ)=(2:ℕ) by norm_num,bu,sq,ENNReal.iSup_mul]
     refine iSup_le λ p4=>?_;rw[ENNReal.mul_iSup];refine iSup_le λ p1=>?_;set N:=max p4 p1;have u4:∀ M≤N,(a8 ((0:ℤ)+1) ((0:ℤ)+1+(M:ℤ))).sup' ⟨(0:ℤ)+1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ k=>((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR)) <= (a8 ((0:ℤ)+1) ((0:ℤ)+1+(N:ℤ))).sup' ⟨(0:ℤ)+1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ k=>((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR)):=λ M hM=>fSL' _ _ λ k hk=>fLS (λ j=>((2:RR)^j)^(-5/8:RR)*(∫ y,‖(qc j u:C3) y‖^8)^(1/8:RR)) (show k∈a8 ((0:ℤ)+1) ((0:ℤ)+1+(N:ℤ)) from bN.mpr ⟨(bN.mp hk).1,by have x9:(M:ℤ)<=(N:ℤ):=Int.ofNat_le.mpr hM;have x8:=(bN.mp hk).2;omega⟩);refine (mM' (ao (u4 p4 (bd _ _))) (ao (u4 p1 (be _ _)))).trans ?_;rw[<- sq,<- bu,show ((2:ℕ):ℝ)=2 by norm_num]
     exact le_iSup (λ n:ℕ=>(eR _)^(2:RR)) N
    rw[pe];refine iSup_le λ N=>le_iSup_of_le N ?_;rw[am (fLO _ (bN.mpr ⟨le_rfl,by omega⟩) (by positivity)) (by norm_num)];refine ao ?_;rw[show (2:ℝ)=((2:ℕ):ℝ) by norm_num,bv]
    have vg:0<=(a8 ((0:ℤ)+1) ((0:ℤ)+1+(N:ℤ))).sup' ⟨(0:ℤ)+1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ k=>((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR)):=fLO _ (bN.mpr ⟨le_rfl,by omega⟩) P0;have pj:(a8 ((0:ℤ)+1) ((0:ℤ)+1+(N:ℤ))).sup' ⟨(0:ℤ)+1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ k=>((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR)) <= Real.sqrt ((a8 (1:ℤ) (1+(N:ℤ))).sup' ⟨1,bN.mpr ⟨le_rfl,by omega⟩⟩ (λ j=>((2:RR)^j)^(-5/4:RR)*(∫ y,‖(qc j u:C3) y‖^8)^(1/4:RR))):=by
     refine fSL' _ _ λ k hk=>?_;have hk':k∈a8 (1:ℤ) (1+(N:ℤ)):=by simpa only [zAd] using hk
     have ur:(((2:RR)^k)^(-5/8:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/8:RR))^2 = ((2:RR)^k)^(-5/4:RR)*(∫ y,‖(qc k u:C3) y‖^8)^(1/4:RR):=by rw[cm,<- bv _ 2,<- bw (by positivity),<- bv _ 2,<- bw (iN λ _=>by positivity)];norm_num
     rw[<- b7 (by positivity:0<=((2:ℝ)^k)^(-5/8:ℝ)*(∫ y,‖(qc k u:R3->ℂ) y‖^8)^(1/8:ℝ)),ur];exact b8 (fLS (λ j=>((2:RR)^j)^(-5/4:RR)*(∫ y,‖(qc j u:C3) y‖^8)^(1/4:RR)) hk')
    have W:=aS vg pj 2;rwa [bT (fLO _ (bN.mpr ⟨le_rfl,by omega⟩) (by positivity))] at W
   exact pt
  have ho:(⨆ x:R3,‖(c:C3) x‖ₑ)^(4:RR)<=(16:EE)*h8 t+(16:EE)*H t:=by
   have up:⨆ x:R3,‖(c:C3) x‖ₑ <= (⨆ x:R3,‖(qk 1 cM u:C3) x‖ₑ)+(⨆ x:R3,‖(e:C3) x‖ₑ):=by refine iSup_le λ x=>?_;have p5:‖(qk 1 cM u:C3) x-(e:C3) x‖ₑ <= ‖(qk 1 cM u:C3) x‖ₑ+‖(e:C3) x‖ₑ:=enorm_sub_le;exact p5.trans (c9 (le_iSup (λ y:R3=>‖(qk 1 cM u:C3) y‖ₑ) x) (le_iSup (λ y:R3=>‖(e:C3) y‖ₑ) x))
   have h4:=eL up (by norm_num:(0:RR)<=4);refine h4.trans ?_;set A:=⨆ x:R3,‖(qk 1 cM u:C3) x‖ₑ;set B:=⨆ x:R3,‖(e:C3) x‖ₑ;rcases le_total A B with vy | vv
   ·calc
     (A+B)^(4:RR)<=(B+B)^(4:RR):=eL (c9 vy le_rfl) n0
     _=((2:ℝ≥0∞)*B)^(4:ℝ):=by rw[two_mul]
     _=(16:EE)*B^(4:RR):=by rw[eM _ _ (by norm_num),show (4:ℝ)=((4:ℕ):ℝ) by norm_num,bu];norm_num
     _<=(16:EE)*A^(4:RR)+(16:EE)*B^(4:RR):=le_add_self
   ·calc
     (A+B)^(4:RR)<=(A+A)^(4:RR):=eL (c9 le_rfl vv) n0
     _=((2:ℝ≥0∞)*A)^(4:ℝ):=by rw[two_mul]
     _=(16:EE)*A^(4:RR):=by rw[eM _ _ (by norm_num),show (4:ℝ)=((4:ℕ):ℝ) by norm_num,bu];norm_num
     _<=(16:EE)*A^(4:RR)+(16:EE)*B^(4:RR):=le_self_add
  have pn:eR (2*((∫ x,‖(qA ε₀ r hε₀ hr (q8 w):C3) x‖^(6/5:RR))^(5/6:RR))^2) <= eR D*h8 t+eR D*H t+eR K*L t:=by
   have v8:=kj hε₀ hr hεr (q8 w);have pw:2*((∫ x,‖(qA ε₀ r hε₀ hr (q8 w):C3) x‖^(6/5:RR))^(5/6:RR))^2 <= 8*wa^2*r*(∫ y,‖(w:C3) y‖^5)^2:=by
    have vf:(λ y:R3=>‖(q8 w:C3) y‖)=λ y:R3=>‖(w:C3) y‖^5:=by ext y;rw[wi,nM,a9,rN (by positivity)];ring
    rw[vf] at v8;have W:=aS (aw (iN λ _=>by positivity) _) v8 2;have ub:(r^(1/2:RR))^2=r:=by rw[<- bv _ 2,<- bw hr.le];norm_num
    have ux:=mL W (by norm_num:(0:RR)<=2);refine ux.trans_eq ?_
    calc
     2*(2*wa*r^(1/2:RR)*∫ y,‖(w:C3) y‖^5)^2
      = 8*wa^2*(r^(1/2:RR))^2*(∫ y,‖(w:C3) y‖^5)^2:=r0
     _=8*wa^2*r*(∫ y,‖(w:R3->ℂ) y‖^5)^2:=by rw[ub]
   have v5:(∫ y,‖(w:C3) y‖^5)^2 <= 512*((∫ y,‖(c:C3) y‖^5)^2+(∫ y,‖(d:C3) y‖^5)^2):=by
    have u5:=sIP c 5 n0;have u6:=sIP d 5 n0;have V:=bn (sIP w 5 n0) ((u5.const_mul 16).add (u6.const_mul 16)) λ y=>by
     dsimp only [Pi.add_apply];have p5:‖(w:C3) y‖<=‖(c:C3) y‖+‖(d:C3) y‖:=nA _ _;have h5:=aS (nN _) p5 5;rcases le_total ‖(c:C3) y‖ ‖(d:C3) y‖ with hv | hv
     ·have:(‖(c:C3) y‖+‖(d:C3) y‖)^5<=(2*‖(d:C3) y‖)^5:=aS P0 l0 5
      have xa:(2*‖(d:C3) y‖)^5=32*‖(d:C3) y‖^5:=r0;have ha:=bs (nN ((c:C3) y)) 5;have uy:(‖(c:C3) y‖+‖(d:C3) y‖)^5 <= 16*‖(c:C3) y‖^5+16*‖(d:C3) y‖^5:=by
       have hA:=nN ((c:C3) y);have hB:=nN ((d:C3) y);have hx:∀ x y:RR,0<=x->0<=y->(x+y)^5<=16*x^5+16*y^5:=λ x y hx hy=>by
        have pl:16*x^5+16*y^5-(x+y)^5 = (x-y)^2*(15*x^3+25*x^2*y+25*x*y^2+15*y^3):=r0;nlinarith [sN (x-y),bs hx 3,bs hy 3,mN (sN x) hy,mN hx (sN y)]
       exact hx _ _ hA hB
      linarith
     ·have hA:=nN ((c:C3) y);have hB:=nN ((d:C3) y)
      have pl:16*‖(c:C3) y‖^5+16*‖(d:C3) y‖^5 - (‖(c:C3) y‖+‖(d:C3) y‖)^5 = (‖(c:C3) y‖-‖(d:C3) y‖)^2 *(15*‖(c:C3) y‖^3+25*‖(c:C3) y‖^2*‖(d:C3) y‖ +25*‖(c:C3) y‖*‖(d:C3) y‖^2+15*‖(d:C3) y‖^3):=r0;nlinarith [sN (‖(c:C3) y‖-‖(d:C3) y‖),bs hA 3,bs hB 3,mN (sN ‖(c:C3) y‖) hB,mN hA (sN ‖(d:C3) y‖)]
    dsimp only [Pi.add_apply] at V;rw[iA (u5.const_mul 16) (u6.const_mul 16),b1,b1] at V;have W:=aS (iN λ _=>by positivity) V 2;nlinarith [sN ((∫ y,‖(c:C3) y‖^5)-(∫ y,‖(d:C3) y‖^5))]
   have ue:eR ((∫ y,‖(c:C3) y‖^5)^2) <= eR ((zp*(2:RR)^(3/2:RR))^2*(2*C_M)^3)*((16:EE)*h8 t+(16:EE)*H t):=by
    have V:eR (∫ y,‖(c:C3) y‖^5) <= (⨆ y:R3,‖(c:C3) y‖ₑ)^(2:RR)*eR v*eR (2*C_M):=by
     rw[aX (sIP c 5 (by norm_num)) (aA _ λ _=>by positivity)]
     calc
      ∫⁻ y:R3,eR (‖(c:C3) y‖^5)
       <= ∫⁻ y:R3,((⨆ z:R3,‖(c:C3) z‖ₑ)^(2:RR)*eR v)*eR (‖(c:C3) y‖^2):=by
        refine lM λ y=>?_
        have h5:eR (‖(c:C3) y‖^5) =
          ‖(c:C3) y‖ₑ^(2:RR)*eR ‖(c:C3) y‖*eR (‖(c:C3) y‖^2):=by
         rw[<- cJ,am (nN _) (by norm_num),
          ay,<- aj (sN _),<- aj P0]
         congr 1;ring
        rw[h5]
        exact zh (mM' (eL (le_iSup (λ z:R3=>‖(c:C3) z‖ₑ) y) n0)
         (ao (P y))) _
      _=((⨆ z:R3,‖(c:C3) z‖ₑ)^(2:RR)*eR v)*∫⁻ y:R3,eR (‖(c:C3) y‖^2):=
        cB _ _ (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg n0
         (ne_top_of_le_ne_top au (iSup_le λ y=>by rw[<- cJ];exact ao (P y))))
         au)
      _<=((⨆ z:R3,‖(c:C3) z‖ₑ)^(2:RR)*eR v)*eR (2*C_M):=by
        rw[<- aX (sIP c 2 (by norm_num)) (aA _ λ _=>sN _)]
        exact qu (ao h9) _
    have W:=eL V (by norm_num:(0:RR)<=2);rw[am (iN λ _=>by positivity) (by norm_num),ay] at W;refine W.trans ?_;rw[eM _ _ (by norm_num),eM _ _ (by norm_num),<- eRM',show (2:RR)*(2:RR)=4 by norm_num,am hh n0,am,ay,ay]
    have v9:v^2*(2*C_M)^2=(zp*(2:RR)^(3/2:RR))^2*(2*C_M)^3:=by
     dsimp only [v];have vb:((2*C_M)^(1/2:RR))^2=2*C_M:=by rw[<- bv _ 2,<- bw (by positivity)];norm_num
     calc
      (zp*(2:RR)^(3/2:RR)*(2*C_M)^(1/2:RR))^2*(2*C_M)^2
       = (zp*(2:RR)^(3/2:RR))^2*((2*C_M)^(1/2:RR))^2*(2*C_M)^2:=r0
      _=(zp*(2:ℝ)^(3/2:ℝ))^2*(2*C_M)^3:=by rw[vb];ring
    rw[ca,<- aj (by positivity),v9,ce];exact qu ho _
   have v4:eR ((∫ y,‖(d:C3) y‖^5)^2) <= eR (F^(2/3:RR)*(wX*(3*E))^2)*L t:=by
    have hu:(3/2:RR).HolderConjugate 3:=by constructor <;> norm_num
    have V:eR (∫ y,‖(d:C3) y‖^5) <= (∫⁻ y:R3,‖(d:C3) y‖ₑ^(9/2:RR))^(2/3:RR) *(∫⁻ y:R3,‖(d:C3) y‖ₑ^(6:RR))^(1/3:RR):=by
     rw[aX (sIP d 5 (by norm_num)) (aA _ λ _=>by positivity)];have hg:(λ y:R3=>eR (‖(d:C3) y‖^5)) = λ y:R3=>(‖(d:C3) y‖ₑ^(3:RR))*(‖(d:C3) y‖ₑ^(2:RR)):=by
      ext y;rw[<- cJ,am (nN _) (by norm_num),am,<- aj P0,
       show (3:RR)=((3:ℕ):RR) by norm_num,bv,ay]
      congr 1;ring
     rw[hg];have hf:=c2 vl hu (f:=λ y:R3=>‖(d:C3) y‖ₑ^(3:RR)) (g:=λ y:R3=>‖(d:C3) y‖ₑ^(2:RR)) (d.cn.enorm.measurable.pC _).aE (d.cn.enorm.measurable.pC _).aE;refine hf.trans (cL ?_);congr 1
     ·rw[show (1/(3/2:ℝ))=2/3 by norm_num];congr 1
      refine lC λ y=>by rw[<- eRM'];norm_num
     ·congr 1;refine lC λ y=>by rw[<- eRM'];norm_num
    have W:=eL V (by norm_num:(0:RR)<=2);rw[am (iN λ _=>by positivity) (by norm_num),ay,eM _ _,<- eRM',<- eRM',
     show (2/3:RR)*2=4/3 by norm_num,show (1/3:RR)*2=2/3 by norm_num] at W
    have py:(∫⁻ y:R3,‖(d:C3) y‖ₑ^(6:RR))^(2/3:RR)<=eR (F^(2/3:RR)):=by
     have hg:∫⁻ y:R3,‖(d:C3) y‖ₑ^(6:RR)=eR (∫ y,‖(d:C3) y‖^6):=by
      rw[aX (sIP d 6 (by norm_num)) (aA _ λ _=>by positivity)];refine lC λ y=>by
       rw[<- cJ,am (nN _) (by norm_num),
        show (6:RR)=((6:ℕ):RR) by norm_num,bv]
     rw[hg,am (iN λ _=>by positivity) (by norm_num)];exact ao (ax (iN λ _=>by positivity) p2 n0)
    refine W.trans ((mM' hz py).trans (cL ?_));rw[mul_right_comm,<- aj (by positivity),ce ((wX*(3*E))^2)]
   have u0:eR (2*((∫ x,‖(qA ε₀ r hε₀ hr (q8 w):C3) x‖^(6/5:RR))^(5/6:RR))^2) <= eR (8*wa^2*r)*(eR 512 *(eR ((∫ y,‖(c:C3) y‖^5)^2) +eR ((∫ y,‖(d:C3) y‖^5)^2))):=by refine (ao (pw.trans (mL v5 P0))).trans (cL ?_);rw[aj (by positivity),aj (by norm_num:(0:ℝ)<=512),al (sN _) (sN _)]
   rw[mul_add,mul_add] at u0;refine u0.trans ((c9 (qu (qu ue _) _) (qu (qu v4 _) _)).trans (cL ?_));have un:(16:EE)=eR 16:=n0;have ul:eR (8*wa^2*r)*(eR 512*(eR ((zp*(2:RR)^(3/2:RR))^2*(2*C_M)^3)*(16*h8 t+16*H t))) = eR D*h8 t+eR D*H t:=by
    have hK:eR (8*wa^2*r)*eR 512*eR ((zp*(2:RR)^(3/2:RR))^2*(2*C_M)^3)*eR 16=eR D:=by rw[<- aj (by positivity),<- aj (by positivity),<- aj (by positivity)];congr 1;dsimp only [D];ring
    rw[un,<- hK];ring
   have x0:eR (8*wa^2*r)*(eR 512*(eR (F^(2/3:RR)*(wX*(3*E))^2)*L t)) = eR K*L t:=by
    have hK:eR (8*wa^2*r)*eR 512*eR (F^(2/3:RR)*(wX*(3*E))^2)=eR K:=by rw[<- aj (by positivity),<- aj (by positivity)];congr 1;dsimp only [K];ring
    rw[<- hK];ring
   rw[ul,x0]
  have pm:eR (2*((∫ x,‖(qA ε₀ r hε₀ hr J:C3) x‖^(6/5:RR))^(5/6:RR))^2) <= eR I*h8 t+eR I*H t+eR U*H t+eR h7*L t:=by
   have vj:=zH hε₀ hr J;have pv:2*((∫ x,‖(qA ε₀ r hε₀ hr J:C3) x‖^(6/5:RR))^(5/6:RR))^2 <= 8*vI^2*(∫ y,‖(J:C3) y‖^(6/5:RR))^(5/3:RR):=by
    have W:=aS (aw (iN λ _=>by positivity) _) vj 2;have us:(2*vI*(∫ y,‖(J:C3) y‖^(6/5:RR))^(5/6:RR))^2 = 4*vI^2*(∫ y,‖(J:C3) y‖^(6/5:RR))^(5/3:RR):=by rw[cm,<- bv ((∫ y,‖(J:R3->ℂ) y‖^(6/5:ℝ))^(5/6:ℝ)) 2,<- bw (iN λ _=>by positivity),show (5/6:ℝ)*((2:ℕ):ℝ)=5/3 by norm_num];ring
    rw[us] at W;linarith
   have pf:∀ y:R3,‖(J:C3) y‖ₑ <= eR 240*(‖(e:C3) y‖ₑ^(4:RR)*‖(w:C3) y‖ₑ +eR 8*(‖(e:C3) y‖ₑ*‖(c:C3) y‖ₑ^(4:RR)) +eR 8*(‖(e:C3) y‖ₑ*‖(d:C3) y‖ₑ^(4:RR))):=λ y=>by
    have hq:=kz ((e:C3) y) ((w:C3) y);have pq:(J:C3) y = ((‖(e:C3) y+(w:C3) y‖^4:RR):CC)*((e:C3) y+(w:C3) y) - ((‖(w:C3) y‖^4:RR):CC)*(w:C3) y - ((‖(e:C3) y‖^4:RR):CC)*(e:C3) y:=by dsimp only [J];change (q8 u:R3->ℂ) y-(q8 w:R3->ℂ) y-(q8 e:R3->ℂ) y=_;rw[wi,wi,wi,p7 y]
    have v6:‖(w:C3) y‖^4<=8*‖(c:C3) y‖^4+8*‖(d:C3) y‖^4:=by
     have p5:‖(w:C3) y‖<=‖(c:C3) y‖+‖(d:C3) y‖:=nA _ _;have h4:=aS (nN _) p5 4;have pl:8*‖(c:C3) y‖^4+8*‖(d:C3) y‖^4 - (‖(c:C3) y‖+‖(d:C3) y‖)^4 = (‖(c:C3) y‖-‖(d:C3) y‖)^2 *(7*‖(c:C3) y‖^2+10*‖(c:C3) y‖*‖(d:C3) y‖+7*‖(d:C3) y‖^2):=r0;nlinarith [sN (‖(c:C3) y‖-‖(d:C3) y‖),sN ‖(c:C3) y‖,sN ‖(d:C3) y‖,mN (nN ((c:C3) y)) (nN ((d:C3) y))]
    have ua:‖(J:C3) y‖<=240*(‖(e:C3) y‖^4*‖(w:C3) y‖ +8*(‖(e:C3) y‖*‖(c:C3) y‖^4) +8*(‖(e:C3) y‖*‖(d:C3) y‖^4)):=by rw[pq];nlinarith [hq,mL v6 (nN ((e:C3) y))]
    rw[<- cJ];refine (ao ua).trans (cL ?_);rw[aj (by norm_num:(0:ℝ)<=240),al,al,aj (by positivity:(0:RR)<=‖(e:C3) y‖^4),aj (by norm_num:(0:RR)<=8),aj (by norm_num:(0:RR)<=8),aj (nN ((e:C3) y)),aj (nN ((e:C3) y)),aq (nN _),aq (nN _),aq (nN _)];simp only[cJ,<- bu,show ((4:ℕ):ℝ)=4 by norm_num]
   have hl:∀ (X Y Z:EE) {p:RR},0<=p->(X+Y+Z)^p<=(3:EE)^p*(X^p+Y^p+Z^p):=λ X Y Z {p} hp=>by
    set M:=max X (max Y Z);have hv:X+Y+Z<=3*M:=by
     have V:X<=M:=bd _ _;have h2:Y<=M:=(bd _ _).trans (be _ _);have h3:Z<=M:=(be _ _).trans (be _ _)
     calc
      X+Y+Z<=M+M+M:=c9 (c9 V h2) h3
      _=3*M:=r0
    calc
     (X+Y+Z)^p<=(3*M)^p:=eL hv hp
     _=(3:EE)^p*M^p:=eM _ _ hp
     _<=(3:EE)^p*(X^p+Y^p+Z^p):=by
       refine qu ?_ _
       dsimp only [M]
       rcases le_total X (max Y Z) with V | V
       ·rw[max_eq_right V]
        rcases le_total Y Z with h2 | h2
        ·rw[max_eq_right h2];exact le_add_self
        ·rw[max_eq_left h2];exact le_add_self.trans le_self_add
       ·rw[max_eq_left V];exact le_self_add.trans le_self_add
   have pg:eR ((∫ y,‖(J:C3) y‖^(6/5:RR))^(5/3:RR)) <= eR (240^2*81) *((∫⁻ y:R3,(‖(e:C3) y‖ₑ^(4:RR)*‖(w:C3) y‖ₑ)^(6/5:RR))^(5/3:RR) +eR 64*(∫⁻ y:R3,(‖(e:C3) y‖ₑ*‖(c:C3) y‖ₑ^(4:RR))^(6/5:RR))^(5/3:RR) +eR 64*(∫⁻ y:R3,(‖(e:C3) y‖ₑ*‖(d:C3) y‖ₑ^(4:RR))^(6/5:RR))^(5/3:RR)):=by
    rw[<- am (iN λ _=>by positivity) (by norm_num),aX (qi J n0) (aA _ λ _=>by positivity)];have vu:∫⁻ y:R3,eR (‖(J:C3) y‖^(6/5:RR)) <= (eR 240^(6/5:RR)*(3:EE)^(6/5:RR)) *((∫⁻ y:R3,(‖(e:C3) y‖ₑ^(4:RR)*‖(w:C3) y‖ₑ)^(6/5:RR)) +eR 8^(6/5:RR)*(∫⁻ y:R3,(‖(e:C3) y‖ₑ*‖(c:C3) y‖ₑ^(4:RR))^(6/5:RR)) +eR 8^(6/5:RR)*(∫⁻ y:R3,(‖(e:C3) y‖ₑ*‖(d:C3) y‖ₑ^(4:RR))^(6/5:RR))):=by
     have v1:a5 λ y:R3=>(‖(e:C3) y‖ₑ^(4:RR)*‖(w:C3) y‖ₑ)^(6/5:RR):=((e.cn.enorm.measurable.pC _).mul w.cn.enorm.measurable).pC _;have v0:a5 λ y:R3=>(‖(e:C3) y‖ₑ*‖(c:C3) y‖ₑ^(4:RR))^(6/5:RR):=(e.cn.enorm.measurable.mul (c.cn.enorm.measurable.pC _)).pC _;have uz:a5 λ y:R3=>(‖(e:C3) y‖ₑ*‖(d:C3) y‖ₑ^(4:RR))^(6/5:RR):=(e.cn.enorm.measurable.mul (d.cn.enorm.measurable.pC _)).pC _;have u2:a5 λ y:R3=>(‖(e:C3) y‖ₑ^(4:RR)*‖(w:C3) y‖ₑ)^(6/5:RR) +eR 8^(6/5:RR)*(‖(e:C3) y‖ₑ*‖(c:C3) y‖ₑ^(4:RR))^(6/5:RR):=v1.add (v0.const_mul _);have uf:a5 λ y:R3=>((‖(e:C3) y‖ₑ^(4:RR)*‖(w:C3) y‖ₑ)^(6/5:RR) +eR 8^(6/5:RR)*(‖(e:C3) y‖ₑ*‖(c:C3) y‖ₑ^(4:RR))^(6/5:RR)) +eR 8^(6/5:RR)*(‖(e:C3) y‖ₑ*‖(d:C3) y‖ₑ^(4:RR))^(6/5:RR):=u2.add (uz.const_mul _);rw[<- lCM' _ v0,<- lCM' _ uz,<- lintegral_add_left v1,<- lintegral_add_left u2,<- lCM' _ uf];refine lM λ y=>?_;rw[<- am (nN _) (by norm_num),cJ];refine (eL (pf y) n0).trans ?_;rw[eM _ _ (by norm_num)];refine (qu (hl _ _ _ n0) _).trans (cL ?_);rw[<- ca,eM (eR 8) _ (by norm_num),eM (eR 8) _ (by norm_num)]
    have uu:=eL vu (by norm_num:(0:RR)<=5/3);refine uu.trans ?_;rw[eM _ _ (by norm_num),eM _ _ (by norm_num),<- eRM',<- eRM',show (6/5:RR)*(5/3)=2 by norm_num]
    refine (qu (hl _ _ _ n0) _).trans ?_;rw[<- ca];refine mM' ?_ (cL ?_)
    ·have um:(3:EE)^(5/3:RR)<=(3:EE)^(2:RR):=ENNReal.rpow_le_rpow_of_exponent_le n0 n0
     refine (qu um _).trans (cL ?_);rw[show (3:ℝ≥0∞)=eR 3 by norm_num,am,am,<- aj P0,<- aj P0]
     congr 1;norm_num
    ·rw[eM _ _ (by norm_num),eM _ _ (by norm_num),<- eRM',show (6/5:RR)*(5/3)=2 by norm_num,am]
     norm_num
   have vp:(∫⁻ y:R3,(‖(e:C3) y‖ₑ^(4:RR)*‖(w:C3) y‖ₑ)^(6/5:RR))^(5/3:RR) <= eR (F^(2/3:RR)*(2*(2*C_M+3*E)))*H t:=by
    have hu:(5/2:RR).HolderConjugate (5/3:RR):=by constructor <;> norm_num
    have V:∫⁻ y:R3,(‖(e:C3) y‖ₑ^(4:RR)*‖(w:C3) y‖ₑ)^(6/5:RR) <= (⨆ z:R3,‖(e:C3) z‖ₑ)^(12/5:RR) *∫⁻ y:R3,‖(e:C3) y‖ₑ^(12/5:RR)*‖(w:C3) y‖ₑ^(6/5:RR):=by
     rw[<- cB _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top au (iSup_le λ z=>by rw[<- cJ];exact ao (he z))))]
     refine lM λ y=>?_;rw[eM _ _ (by norm_num),<- eRM',show (4:ℝ)*(6/5)=(12/5)+(12/5) by norm_num,c4 (x:=‖(e:C3) y‖ₑ) (12/5) (12/5) n0 n0,ca]
     exact zh (eL (le_iSup (λ z:R3=>‖(e:C3) z‖ₑ) y) n0) _
    have hf:=c2 vl hu (f:=λ y:R3=>‖(e:C3) y‖ₑ^(12/5:RR)) (g:=λ y:R3=>‖(w:C3) y‖ₑ^(6/5:RR)) (e.cn.enorm.measurable.pC _).aE (w.cn.enorm.measurable.pC _).aE;have ul:(∫⁻ y:R3,(‖(e:C3) y‖ₑ^(12/5:RR))^(5/2:RR))^(1/(5/2:RR)) <= eR (F^(2/5:RR)):=by
     have hg:∫⁻ y:R3,(‖(e:C3) y‖ₑ^(12/5:RR))^(5/2:RR)=eR (∫ y,‖(e:C3) y‖^6):=by rw[aX (sIP e 6 (by norm_num)) (aA _ λ _=>by positivity)];refine lC λ y=>by rw[<- eRM',show (12/5:ℝ)*(5/2)=6 by norm_num,<- cJ,am,show (6:RR)=((6:ℕ):RR) by norm_num,bv]
     rw[hg,show (1/(5/2:ℝ))=2/5 by norm_num,am (iN λ _=>by positivity) (by norm_num)]
     exact ao (ax (iN λ _=>by positivity) pb n0)
    have vx:(∫⁻ y:R3,(‖(w:C3) y‖ₑ^(6/5:RR))^(5/3:RR))^(1/(5/3:RR)) <= eR ((2*(2*C_M+3*E))^(3/5:RR)):=by
     have hg:∫⁻ y:R3,(‖(w:C3) y‖ₑ^(6/5:RR))^(5/3:RR)=eR (∫ y,‖(w:C3) y‖^2):=by rw[aX (sIP w 2 (by norm_num)) (aA _ λ _=>sN _)];refine lC λ y=>by rw[<- eRM',show (6/5:ℝ)*(5/3)=2 by norm_num,<- cJ,am,ay]
     rw[hg,show (1/(5/3:ℝ))=3/5 by norm_num,am (iN λ _=>sN _) (by norm_num)]
     exact ao (ax (iN λ _=>sN _) pc n0)
    have hp:=eL (V.trans (qu (hf.trans (mM' ul vx)) _)) (by norm_num:(0:RR)<=5/3);refine hp.trans (cL ?_);rw[eM _ _ (by norm_num),eM _ _ (by norm_num),<- eRM',show (12/5:RR)*(5/3)=4 by norm_num,am,am,<- bw hi.le,<- bw P0,
     show (2/5:RR)*(5/3)=2/3 by norm_num,show (3/5:RR)*(5/3)=1 by norm_num,r1,
     <- aj P0,ce]
   have vo:(∫⁻ y:R3,(‖(e:C3) y‖ₑ*‖(c:C3) y‖ₑ^(4:RR))^(6/5:RR))^(5/3:RR) <= eR (G^2*(v^(2/3:RR)*(2*C_M)^(5/3:RR)))*((16:EE)*h8 t+(16:EE)*H t):=by
    have V:∫⁻ y:R3,(‖(e:C3) y‖ₑ*‖(c:C3) y‖ₑ^(4:RR))^(6/5:RR) <= (eR (G^(6/5:RR))*(⨆ z:R3,‖(c:C3) z‖ₑ)^(12/5:RR) *eR (v^(2/5:RR)))*eR (2*C_M):=by
     have v7:(eR (G^(6/5:RR))*(⨆ z:R3,‖(c:C3) z‖ₑ)^(12/5:RR) *eR (v^(2/5:RR)))≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top au (ENNReal.rpow_ne_top_of_nonneg n0 (ne_top_of_le_ne_top au (iSup_le λ z=>by rw[<- cJ];exact ao (P z))))) au
     calc
      ∫⁻ y:R3,(‖(e:C3) y‖ₑ*‖(c:C3) y‖ₑ^(4:RR))^(6/5:RR)
       <= ∫⁻ y:R3,(eR (G^(6/5:RR))*(⨆ z:R3,‖(c:C3) z‖ₑ)^(12/5:RR) *
         eR (v^(2/5:RR)))*eR (‖(c:C3) y‖^2):=by
        refine lM λ y=>?_
        rw[eM _ _ (by norm_num),<- eRM',
         show (4:RR)*(6/5)=(12/5)+((2/5)+2) by norm_num,
         c4 (x:=‖(c:C3) y‖ₑ) (12/5) (2/5+2) n0 n0,
         c4 (x:=‖(c:C3) y‖ₑ) (2/5) 2 n0 n0]
        have ha:‖(e:C3) y‖ₑ^(6/5:RR)<=eR (G^(6/5:RR)):=by
         rw[<- am h6 (by norm_num),<- cJ]
         exact eL (ao (he y)) n0
        have hb:‖(c:C3) y‖ₑ^(12/5:RR)<=(⨆ z:R3,‖(c:C3) z‖ₑ)^(12/5:RR):=
         eL (le_iSup (λ z:R3=>‖(c:C3) z‖ₑ) y) n0
        have hc:‖(c:C3) y‖ₑ^(2/5:RR)<=eR (v^(2/5:RR)):=by
         rw[<- am hh (by norm_num),<- cJ]
         exact eL (ao (P y)) n0
        have hd:‖(c:C3) y‖ₑ^(2:RR)=eR (‖(c:C3) y‖^2):=by rw[<- cJ,am (nN _) (by norm_num),ay]
        rw[hd,<- ca,<- ca]
        exact zh (mM' (mM' ha hb) hc) _
      _=(eR (G^(6/5:RR))*(⨆ z:R3,‖(c:C3) z‖ₑ)^(12/5:RR) *
         eR (v^(2/5:RR)))*∫⁻ y:R3,eR (‖(c:C3) y‖^2):=
        cB _ _ v7
      _<=(eR (G^(6/5:RR))*(⨆ z:R3,‖(c:C3) z‖ₑ)^(12/5:RR) *
         eR (v^(2/5:RR)))*eR (2*C_M):=by
        rw[<- aX (sIP c 2 (by norm_num)) (aA _ λ _=>sN _)]
        exact qu (ao h9) _
    have hp:=eL V (by norm_num:(0:RR)<=5/3);refine hp.trans ?_;rw[eM _ _ (by norm_num),eM _ _ (by norm_num),eM _ _,<- eRM',show (12/5:RR)*(5/3)=4 by norm_num,am,am,am,<- bw h6,show (6/5:RR)*(5/3)=2 by norm_num,ay,<- bw hh,show (2/5:RR)*(5/3)=2/3 by norm_num]
    have ve:eR (G^2)*(⨆ z:R3,‖(c:C3) z‖ₑ)^(4:RR) *eR (v^(2/3:RR))*eR ((2*C_M)^(5/3:RR)) = eR (G^2*(v^(2/3:RR)*(2*C_M)^(5/3:RR))) *(⨆ z:R3,‖(c:C3) z‖ₑ)^(4:RR):=by rw[aj (sN _),aj (by positivity)];ring
    rw[ve];exact qu ho _
   have vn:(∫⁻ y:R3,(‖(e:C3) y‖ₑ*‖(d:C3) y‖ₑ^(4:RR))^(6/5:RR))^(5/3:RR) <= eR (G^2*F^(1/3:RR)*(wX*(3*E))^2)*L t:=by
    have hu:(5/4:RR).HolderConjugate 5:=by constructor <;> norm_num
    have V:∫⁻ y:R3,(‖(e:C3) y‖ₑ*‖(d:C3) y‖ₑ^(4:RR))^(6/5:RR) <= eR (G^(6/5:RR)) *∫⁻ y:R3,‖(d:C3) y‖ₑ^(18/5:RR)*‖(d:C3) y‖ₑ^(6/5:RR):=by
     rw[<- cB _ _ au];refine lM λ y=>?_;rw[eM _ _ (by norm_num),<- eRM',
      show (4:RR)*(6/5)=(18/5)+(6/5) by norm_num,
      c4 (x:=‖(d:C3) y‖ₑ) (18/5) (6/5) n0 n0]
     have ha:‖(e:C3) y‖ₑ^(6/5:RR)<=eR (G^(6/5:RR)):=by rw[<- am h6 (by norm_num),<- cJ];exact eL (ao (he y)) n0
     exact zh ha _
    have hf:=c2 vl hu (f:=λ y:R3=>‖(d:C3) y‖ₑ^(18/5:RR)) (g:=λ y:R3=>‖(d:C3) y‖ₑ^(6/5:RR)) (d.cn.enorm.measurable.pC _).aE (d.cn.enorm.measurable.pC _).aE;have vz:(∫⁻ y:R3,(‖(d:C3) y‖ₑ^(18/5:RR))^(5/4:RR))^(1/(5/4:RR)) = (∫⁻ y:R3,‖(d:C3) y‖ₑ^(9/2:RR))^(4/5:RR):=by
     rw[show (1/(5/4:ℝ))=4/5 by norm_num];congr 1
     refine lC λ y=>by rw[<- eRM'];norm_num
    have vw:(∫⁻ y:R3,(‖(d:C3) y‖ₑ^(6/5:RR))^(5:RR))^(1/5:RR) <= eR (F^(1/5:RR)):=by
     have hg:∫⁻ y:R3,(‖(d:C3) y‖ₑ^(6/5:RR))^(5:RR)=eR (∫ y,‖(d:C3) y‖^6):=by rw[aX (sIP d 6 (by norm_num)) (aA _ λ _=>by positivity)];refine lC λ y=>by rw[<- eRM',show (6/5:ℝ)*5=6 by norm_num,<- cJ,am,show (6:RR)=((6:ℕ):RR) by norm_num,bv]
     rw[hg,am (iN λ _=>by positivity) (by norm_num)];exact ao (ax (iN λ _=>by positivity) p2 n0)
    rw[vz] at hf;have hp:=eL (V.trans (qu (hf.trans (qu vw _)) _)) (by norm_num:(0:RR)<=5/3);rw[eM _ _ (by norm_num),eM _ _ (by norm_num),<- eRM',show (4/5:RR)*(5/3)=4/3 by norm_num,am,am,<- bw h6,show (6/5:RR)*(5/3)=2 by norm_num,ay,<- bw hi.le,show (1/5:RR)*(5/3)=1/3 by norm_num] at hp
    refine hp.trans ((qu (zh hz _) _).trans (cL ?_));rw[aj (by positivity),aj (sN _)];ring
   have uk:eR (2*((∫ x,‖(qA ε₀ r hε₀ hr J:C3) x‖^(6/5:RR))^(5/6:RR))^2) <= eR (8*vI^2)*(eR (240^2*81) *(eR (F^(2/3:RR)*(2*(2*C_M+3*E)))*H t +eR 64*(eR (G^2*(v^(2/3:RR)*(2*C_M)^(5/3:RR)))*((16:EE)*h8 t+(16:EE)*H t)) +eR 64*(eR (G^2*F^(1/3:RR)*(wX*(3*E))^2)*L t))):=by refine (ao pv).trans ?_;rw[aj (by positivity)];exact qu (pg.trans (qu (c9 (c9 vp (qu vo _)) (qu vn _)) _)) _
   refine uk.trans (cL ?_);have un:(16:EE)=eR 16:=n0;have vt:eR (8*vI^2)*eR (240^2*81)=eR (8*vI^2*(240^2*81)):=(aj).symm;have vs:eR (8*vI^2*(240^2*81))*eR (F^(2/3:RR)*(2*(2*C_M+3*E)))=eR U:=by rw[<- aj (by positivity)];congr 1;dsimp only [U];ring
   have vr:eR (8*vI^2*(240^2*81))*eR 64*eR (G^2*(v^(2/3:RR)*(2*C_M)^(5/3:RR)))*eR 16=eR I:=by rw[<- aj (by positivity),<- aj (by positivity),<- aj (by positivity)];congr 1;dsimp only [I];ring
   have vq:eR (8*vI^2*(240^2*81))*eR 64*eR (G^2*F^(1/3:RR)*(wX*(3*E))^2)=eR h7:=by rw[<- aj (by positivity),<- aj (by positivity)];congr 1;dsimp only [h7];ring
   rw[un,<- vs,<- vr,<- vq,<- vt];ring
  refine (ao pd).trans ?_;rw[al (by positivity) (by positivity)];refine (c9 pn pm).trans (cL ?_);rw[al Q.1 Q.2.2.2.1,al Q.2.1 Q.2.2.2.2,add_mul,add_mul,add_mul];ring
 have ps:a3 (λ t=>(∫ x,‖(qA ε₀ r hε₀ hr (q8 (uS t)):C3) x‖^(6/5:RR))^(5/3:RR)) (Icc a b) vl:=(zO ha hb hε₀ hr s uS huS).2;have pp:AEMeasurable h8 (vl.restrict (Icc a b)):=hw cM;have p0:AEMeasurable H (vl.restrict (Icc a b)):=hw C;have p3:0<=(8*wa^2*512 *(((zp*(2:RR)^(3/2:RR))^2*(2*C_M)^3)*(32*wS*(3*E)*(C_L*(1+K₁))) +F^(2/3:RR)*((wX*(3*E))^2*(C_L*(1+K₁)))))*r +(8*vI^2*240^2*81 *(F^(2/3:RR)*(2*(2*C_M+3*E))*(wS*(4*Real.pi^2*η_lo)*(C_L*(1+K₁))) +64*(wa^2*(2:RR)^n₀*F^(1/3:RR)) *(v^(2/3:RR)*(2*C_M)^(5/3:RR)*(32*wS*(3*E)*(C_L*(1+K₁))) +F^(1/3:RR)*((wX*(3*E))^2*(C_L*(1+K₁)))))):=by
  have:=ww;have:=zw;have:=zc;have:=wD;have:=vN;positivity
 dsimp only [F,v] at p3;rw[<- c3 p3,aX ps (aA _ λ _=>aw (iN λ _=>aw (nN _) _) _)];have p8:∫⁻ t in Icc a b,eR ((∫ x,‖(qA ε₀ r hε₀ hr (q8 (uS t)):C3) x‖^(6/5:RR))^(5/3:RR)) <= eR (D+I)*(∫⁻ t in Icc a b,h8 t) +eR (D+I)*(∫⁻ t in Icc a b,H t) +eR U*(∫⁻ t in Icc a b,H t) +eR (K+h7)*(∫⁻ t in Icc a b,L t):=by refine (lMA ((b3 az).mono λ t ht=>uc t ht)).trans (cL ?_);have px:AEMeasurable (λ t=>eR (D+I)*h8 t) (vl.restrict (Icc a b)):=pp.const_mul _;have vm:AEMeasurable (λ t=>eR (D+I)*H t) (vl.restrict (Icc a b)):=p0.const_mul _;have vk:AEMeasurable (λ t=>eR U*H t) (vl.restrict (Icc a b)):=p0.const_mul _;have u7:AEMeasurable (λ t=>eR (D+I)*h8 t+eR (D+I)*H t) (vl.restrict (Icc a b)):=px.add vm;have uh:AEMeasurable (λ t=>eR (D+I)*h8 t+eR (D+I)*H t+eR U*H t) (vl.restrict (Icc a b)):=u7.add vk;rw[lAL uh,lAL u7,lAL px,cB _ _ au,cB _ _ au,cB _ _ au,cB _ _ au]
 refine p8.trans ?_;have u9:=c9 (c9 (c9 (qu uj (eR (D+I))) (qu pa (eR (D+I)))) (qu pz (eR U))) (qu p6 (eR (K+h7)));refine u9.trans (cL ?_);have po:G^2=wa^2*(2:RR)^n₀*F^(1/3:RR):=by dsimp only [G];rw[cm,cm,<- bv (((2:ℝ)^n₀)^(1/2:ℝ)) 2,<- bw C.le,<- bv (F^(1/6:RR)) 2,<- bw hi.le];norm_num
 rw[<- aj (p:=D+I) (by linarith [Q.1,Q.2.2.2.1]),<- aj (p:=U) Q.2.2.1,<- aj (p:=K+h7) (by linarith [Q.2.1,Q.2.2.2.2]),<- al (by have:=wD;positivity) (by have:=wD;positivity),<- al (by have:=wD;positivity) (by have:=wD;positivity),<- al (by have:=wD;positivity) P0];congr 1;dsimp only [D,K,U,I,h7];rw[po];dsimp only [F,v];ring
set_option maxHeartbeats 2400000 in
theorem cascade_h3_h3_main:OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3:=by
 intro E he p4 hf hE uy vo vp R hR uh T uw hd e l z s N J hx uz po uj pz W;obtain ⟨B,u3,us⟩:=kk;set hk:RR:=4096*(3*E)^3;have v4:0<hk:=P0;set A:RR:=8*wa^2*512 *(((zp*(2:RR)^(3/2:RR))^2*(2*hf)^3)*(32*wS*(3*E)*(p4*(1+he))) +hk^(2/3:RR)*((wX*(3*E))^2*(p4*(1+he))));have p3:0<=A:=by
  have:=ww;have:=zc;have:=wD;have:=vN;positivity
 set ug:RR:=B*A+1;refine ⟨ug,P0,λ r hr hr1 m=>?_⟩;have u1:∀ b:RR,0<b->b<r/2 -> ∫ a in {a:R3 | b<=‖a‖/\‖a‖<=r},‖e (T m) a‖^2<=ug*r:=λ b hε₀ hεr2=>by
  have h6:b<r:=l0;have h9:0<=T m:=by rw[<- uw];exact hd.monotone (Nat.zero_le m)
  have L:T m∈Icc 0 (T m):=⟨h9,le_rfl⟩;have pa:(∫ a:R3,(wG b r a)^2*‖e (T m) a‖^2)^(1/2:RR)<=(B*A*r)^(1/2:RR):=by
   refine le_of_forall_pos_le_add λ Z hδ=>?_;set D:RR:=8*vI^2*240^2*81*(hk^(2/3:RR)*(2*(2*hf+3*E)) *(wS*(4*Real.pi^2)*(p4*(1+he))));set C:RR:=8*vI^2*240^2*81*64*(wa^2*hk^(1/3:RR)) *((zp*(2:RR)^(3/2:RR)*(2*hf)^(1/2:RR))^(2/3:RR)*(2*hf)^(5/3:RR) *(32*wS*(3*E)*(p4*(1+he))) +hk^(1/3:RR)*((wX*(3*E))^2*(p4*(1+he))));have vr:0<=D:=by have:=zw;have:=wD;positivity
   have vq:0<=C:=by
    have:=zw;have:=ww;have:=zc;have:=wD;have:=vN;positivity
   set v:RR:=min 1 ((Z/6)^2/(B*(D+1)));have G:0<v:=lt_min cM P0;set h5:RR:=min (b/21) (min (1/(2*R v)) ((Z/6)^2/(B*(C+1))));have hm:0<h5:=by
    have ux:=hR v G;exact lt_min P0 (lt_min P0 P0)
   obtain ⟨hj,vm⟩:=exists_nat_gt (h5⁻¹);set d:ℤ:=-(hj:ℤ);have pb:d<=0:=by omega
   have c:(0:RR)<(2:RR)^d:=P0;have V:(2:RR)^d<h5:=by
    have v3:(hj:RR)<(2:RR)^hj:=by exact_mod_cast Nat.lt_two_pow_self
    have h1:h5⁻¹<(2:RR)^hj:=lt_trans vm v3;have h2:((2:RR)^hj)⁻¹<h5:=by rw[inv_lt_comm₀ (by positivity) hm];exact h1
    have uc:(2:RR)^d=((2:RR)^hj)⁻¹:=by dsimp only [d];rw[zpow_neg,zpow_natCast]
    rwa [uc]
   have ho:20*(2:RR)^d<b:=by
    have:=lT V (min_le_left _ _);linarith
   have hy:(2:RR)^d<=1:=by
    have h1:=lT V (min_le_left _ _);linarith
   have pm:2*(2:RR)^d<=1/R v:=by
    have h1:=lT V ((min_le_right _ _).trans (min_le_left _ _));have ux:=hR v G;have uc:2*(1/(2*R v))=1/R v:=by field_simp [(by linarith:R v≠0)]
    linarith
   set K:RR:=(b*Z/6)^2;have ha:0<K:=P0;obtain ⟨u4,x0⟩:=exists_nat_ge (2*r*R K);set M:ℕ:=max (max m 1) u4;have vb:m<=M:=cr (bd _ _) (bd _ _);have vs:1<=M:=cr (be _ _) (bd _ _);have vn:2*r<=(M+1:RR)/R K:=by
    have ux:0<R K:=lT cM (hR K ha);rw[cq ux];have hM1':(u4:RR)<=(M:RR):=by exact_mod_cast be (max m 1) u4
    linarith
   obtain ⟨vt,x3⟩:=pz m ((b/2*(Z/3))^2) P0;set w:RR:=Real.sqrt (2*hf)-Real.sqrt hf;have pe:0<w:=by dsimp only [w];exact sPs.mpr (Real.sqrt_lt_sqrt vp.le (by linarith))
   obtain ⟨vu,x4⟩:=pz M (((2:RR)^d*w)^2) P0;obtain ⟨u6,x2⟩:=exists_nat_ge (v⁻¹);obtain ⟨u5,x1⟩:=exists_nat_ge (K⁻¹);set k:ℕ:=max (max (max M uh) (max vt vu)) (max u6 u5);have ph:M<=k:=cr (bd _ _) (cr (bd _ _) (bd _ _));have hmk':m<=k:=cr vb ph;have vg:max M uh<=k:=cr (bd _ _) (bd _ _);have ve:vt<=k:=cr (bd _ _) (cr (be _ _) (bd _ _));have vf:vu<=k:=cr (be _ _) (cr (be _ _) (bd _ _));have un:((k+1:RR))⁻¹<=v:=by
    have h1:(u6:RR)<=(k:RR):=by exact_mod_cast cr (bd _ _) (be _ _)
    have h2:v⁻¹<=(k:RR)+1:=l0;rw[inv_le_comm₀ (by positivity) G];exact h2
   have um:((k+1:RR))⁻¹<=K:=by
    have h1:(u5:RR)<=(k:RR):=by exact_mod_cast cr (be _ _) (be _ _)
    have h2:K⁻¹<=(k:RR)+1:=l0;rw[inv_le_comm₀ (by positivity) ha];exact h2
   have ud:0<=T M:=by rw[<- uw];exact hd.monotone (Nat.zero_le M)
   have uv:T m<=T M:=hd.monotone vb;have hq:-(l k)<=z k+T m:=by linarith [(hx k).2.1]
   have hb:z k+T m<=z k+T M:=l0;have P:z k+T M<=l k:=(po M k ph).1;let q:RR->SW R3 CC:=λ t=>if h:t∈Icc (-(l k)) (l k) then Classical.choose ((s k).schwartz t h) else 0;have Q:∀ t∈Icc (-(l k)) (l k),(s k).u t=(q t:C3):=λ t ht=>by simp only[q,dif_pos ht];exact Classical.choose_spec ((s k).schwartz t ht)
   have Y:∀ t∈Icc (z k+T m) (z k+T M),(s k).u t=(q t:C3):=λ t ht=>Q t ⟨by linarith [hq,ht.1],by linarith [P,ht.2]⟩;have pu:∀ t∈Icc (z k+T m) (z k+T M),∑ j,∫ x,‖fderiv RR (q t:C3) x (e3 j)‖^2<=3*E:=λ t ht=>by
    have ht':t∈Icc (-(l k)) (l k):=⟨by linarith [hq,ht.1],by linarith [P,ht.2]⟩;have x6:energy ((q t:C3))<=(6/5)*E:=by rw[<- Q t ht',uz k t ht'];exact (hx k).2.2
    have py:∀ j:F3,Integrable (λ x:R3=>‖fderiv RR (q t:C3) x (e3 j)‖^2) vl:=λ j=>sIP (sP j (q t)) 2 n0;have vd:(1/2)*∑ j,∫ x,‖fderiv RR (q t:C3) x (e3 j)‖^2<=energy (q t:C3):=by rw[<- iFg fU λ j _=>py j,<- b1];refine bn ((iFb fU λ j _=>py j).const_mul _) (((iFb fU λ j _=>py j).const_mul _).add ((sIP (q t) 6 n0).const_mul _)) λ x=>by dsimp only [Pi.add_apply];linarith [show (0:ℝ)<=(1/6)*‖(q t:R3->ℂ) x‖^6 by positivity]
    linarith
   have pd:∀ t∈Icc (z k+T m) (z k+T M),∀ j:F3,∫ x,‖fderiv RR (qk ((2:RR)^d) c (q t):C3) x (e3 j)‖^2<=4*Real.pi^2*v:=λ t ht j=>by
    have v6:t-z k∈Icc 0 (T M):=⟨by linarith [ht.1,h9],by linarith [ht.2]⟩;have vv:=wK (qk ((2:RR)^d) c (q t));have py:∀ i:F3,Integrable (λ x:R3=>‖fderiv RR (qk ((2:RR)^d) c (q t):C3) x (e3 i)‖^2) vl:=λ i=>sIP (sP i (qk ((2:RR)^d) c (q t))) 2 n0;have pl:∫ x,‖fderiv RR (qk ((2:RR)^d) c (q t):C3) x (e3 j)‖^2 <= 4*Real.pi^2*∫ a:R3,‖a‖^2*‖fourier (qk ((2:RR)^d) c (q t):C3) a‖^2:=by rw[<- vv,iFg fU λ i _=>py i];refine fK (f:=λ i:F3=>∫ x,‖fderiv RR (qk ((2:RR)^d) c (q t):C3) x (e3 i)‖^2) (λ _ _=>iN λ _=>sN _) (f1 j)
    have uo:∫ a:R3,‖a‖^2*‖fourier (qk ((2:RR)^d) c (q t):C3) a‖^2<=v:=by
     set uk:Set R3:={a:R3 | ‖a‖<=N k (t-z k)/R v\/R v*N k (t-z k)<=‖a‖};have va:a6 uk:=(aC cN.measurable mC).union (aC mC cN.measurable);have h8:=(po M k ph).2.2.2.2.2 v un (t-z k) v6;rw[show z k+(t-z k)=t by ring,Y t ht] at h8
     refine cr ?_ h8;rw[<- iIn va];refine bn (wb _) ((wb (q t)).indicator va) λ a=>?_;rw[w5,nM,a9,bb,cm,cs]
     by_cases I:‖a‖<=2*(2:RR)^d
     ·have pq:a∈uk:=Or.inl (by
       have vz:1<=N k (t-z k):=(po M k ph).2.2.1 (t-z k) v6;have p2:0<R v:=lT cM (hR v G);exact I.trans (pm.trans (bB vz p2.le)))
      rw[iM pq];have h0:=qE (((2:RR)^d)⁻¹ • a);have h1:=qL (((2:RR)^d)⁻¹ • a);have hh:qo (((2:RR)^d)⁻¹ • a)^2<=1:=by nlinarith
      calc
       ‖a‖^2*(qo (((2:RR)^d)⁻¹ • a)^2*‖fourier (q t:C3) a‖^2)
        = qo (((2:RR)^d)⁻¹ • a)^2*(‖a‖^2*‖fourier (q t:C3) a‖^2):=r0
       _<=‖a‖^2*‖fourier (q t:C3) a‖^2:=br P0 hh
     ·push Not at I
      have h2:2<=‖((2:RR)^d)⁻¹ • a‖:=by rw[cd,rN (iV c.le),cA,cq c];linarith
      rw[qM h2,zPw (by norm_num),cK,ci];exact Set.indicator_nonneg (λ _ _=>by positivity) a
    exact pl.trans (mL uo P0)
   have pp:∀ t∈Icc (z k+T m) (z k+T M),∫ x,‖((qk 1 cM (q t)-qk ((2:RR)^d) c (q t):SW R3 CC):C3) x‖^2<=2*hf:=λ t ht=>by
    set t':RR:=t-z k;have ht':t'∈Icc 0 (T M):=⟨by linarith [ht.1,h9],by linarith [ht.2]⟩;rw[wu (qk 1 cM (q t)-qk ((2:ℝ)^d) c (q t))];let p:R3->RR:=λ a=>qo ((1:RR)⁻¹ • a)-qo (((2:RR)^d)⁻¹ • a);have u8:∀ a:R3,|p a|<=1:=λ a=>by dsimp only [p];have h1:=qE ((1:ℝ)⁻¹ • a);have h2:=qL ((1:ℝ)⁻¹ • a);have h3:=qE (((2:RR)^d)⁻¹ • a);have h4:=qL (((2:RR)^d)⁻¹ • a);exact abs_le.mpr ⟨l0,l0⟩
    have hv:∀ a:R3,‖a‖<=(2:RR)^d->p a=0:=λ a I=>by
     dsimp only [p];have h1:‖(1:ℝ)⁻¹ • a‖<=1:=by simpa using I.trans hy
     have h2:‖((2:RR)^d)⁻¹ • a‖<=1:=by rw[cd,rN (iV c.le),cA,div_le_one c];exact I
     rw[wd h1,wd h2,cx]
    have pw:∀ a:R3,‖fourier ((qk 1 cM (q t)-qk ((2:RR)^d) c (q t):SW R3 CC):C3) a‖^2 = (p a)^2*‖fourier (q t:C3) a‖^2:=λ a=>by
     have v8:fourier ((qk 1 cM (q t)-qk ((2:RR)^d) c (q t):SW R3 CC):C3) a = ((p a:RR):CC)*fourier (q t:C3) a:=by
      have h1:fourier ((qk 1 cM (q t)-qk ((2:RR)^d) c (q t):SW R3 CC):C3) a = (SchwartzMap.fourierTransformCLM CC (qk 1 cM (q t)-qk ((2:RR)^d) c (q t))) a:=by rw[<- bE];rfl
      rw[h1,map_sub];change (fourier (qk 1 cM (q t)):R3->ℂ) a-(fourier (qk ((2:ℝ)^d) c (q t)):R3->ℂ) a=_;rw[bE,bE,w5,w5];dsimp only [p];push_cast;ring
     rw[v8,nM,a9,bb,cm,cs]
    simp_rw [pw];have hl:∀ a:R3,(p a)^2<=1:=λ a=>by
     have h:=u8 a;rw[<- cs (p a)];nlinarith [aN (p a)]
    have h7:Continuous p:=(qI (1:RR)⁻¹).cn.sub (qI ((2:RR)^d)⁻¹).cn;have p9:Integrable (λ a:R3=>(p a)^2*‖e t' a‖^2) vl:=(W M t' ht').1.mono' ((h7.pow 2).aM.mul ((J t').1.norm.pow 2)) (aA _ λ a=>by rw[rN (by positivity)];exact br (sN _) (hl a))
    have v2:∫ a:R3,(p a)^2*‖e t' a‖^2<=hf:=(bn p9 (W M t' ht').1 λ a=>br (sN _) (hl a)).trans (W M t' ht').2;have p0:∫ a:R3,‖a‖^2*‖fourier (q t:C3) a-e t' a‖^2<=((2:RR)^d*w)^2:=by
     have hc:=x4 k vf t' ht';rwa [show z k+t'=t by dsimp only [t'];ring,Y t ht] at hc
    have X:a4 (fourier (q t:C3)) vl:=by rw[<- bE];exact (fourier (q t)).continuous.aestronglyMeasurable
    have H:Integrable (λ a:R3=>‖a‖^2*‖fourier (q t:C3) a-e t' a‖^2) vl:=by refine (((wb (q t)).const_mul 2).add ((J t').2.const_mul 2)).mono' ((cN.pow 2).aM.mul ((X.sub (J t').1).norm.pow 2)) (aA _ λ a=>by rw[rN (by positivity)];dsimp only [Pi.add_apply];have ul:=nS (fourier (q t:C3) a) (e t' a);nlinarith [sN (‖fourier (q t:C3) a‖-‖e t' a‖),aS (nN _) ul 2,sN ‖a‖])
    have p8:Integrable (λ a:R3=>(p a)^2*‖fourier (q t:C3) a-e t' a‖^2) vl:=(H.const_mul (((2:RR)^d)⁻¹^2)).mono' ((h7.pow 2).aM.mul ((X.sub (J t').1).norm.pow 2)) (aA _ λ a=>by
       rw[rN (by positivity)]
       by_cases I:‖a‖<=(2:RR)^d
       ·rw[hv a I,zPw (by norm_num),cK];positivity
       ·push Not at I
        have hz:(p a)^2<=((2:RR)^d)⁻¹^2*‖a‖^2:=(hl a).trans (by
         rw[inv_pow,cA,one_le_div (sq_pos_of_pos c)];exact aS c.le I.le 2)
        calc
         (p a)^2*‖fourier (q t:C3) a-e t' a‖^2
          <= (((2:RR)^d)⁻¹^2*‖a‖^2)*‖fourier (q t:C3) a-e t' a‖^2:=
           mR hz (sN _)
         _=((2:RR)^d)⁻¹^2*(‖a‖^2*‖fourier (q t:C3) a-e t' a‖^2):=by ring)
    have v1:∫ a:R3,(p a)^2*‖fourier (q t:C3) a-e t' a‖^2<=w^2:=by
     calc
      ∫ a:R3,(p a)^2*‖fourier (q t:C3) a-e t' a‖^2
       <= ∫ a:R3,((2:RR)^d)⁻¹^2*(‖a‖^2*‖fourier (q t:C3) a-e t' a‖^2):=by
        refine bn p8 (H.const_mul _) λ a=>?_
        by_cases I:‖a‖<=(2:RR)^d
        ·rw[hv a I,zPw (by norm_num),cK];positivity
        ·push Not at I
         have hz:(p a)^2<=((2:RR)^d)⁻¹^2*‖a‖^2:=(hl a).trans (by
          rw[inv_pow,cA,one_le_div (sq_pos_of_pos c)]
          exact aS c.le I.le 2)
         calc
          (p a)^2*‖fourier (q t:C3) a-e t' a‖^2
           <= (((2:RR)^d)⁻¹^2*‖a‖^2)*‖fourier (q t:C3) a-e t' a‖^2:=
            mR hz (sN _)
          _=((2:RR)^d)⁻¹^2*(‖a‖^2*‖fourier (q t:C3) a-e t' a‖^2):=r0
      _=((2:RR)^d)⁻¹^2*∫ a:R3,‖a‖^2*‖fourier (q t:C3) a-e t' a‖^2:=b1 _ _
      _<=((2:RR)^d)⁻¹^2*((2:RR)^d*w)^2:=mL p0 P0
      _=w^2:=by field_simp [c.ne']
    have ua:eR ((∫ a:R3,(p a)^2*‖fourier (q t:C3) a‖^2)^(1/2:RR)) <= eR (Real.sqrt hf+w):=by
     have vh:Integrable (λ a:R3=>(p a)^2*‖fourier (q t:C3) a‖^2) vl:=by
      have h1:=sIP (SchwartzMap.fourierTransformCLM CC (qk 1 cM (q t)-qk ((2:RR)^d) c (q t))) 2 n0;exact h1.congr (aA _ λ a=>by change ‖(fourier (qk 1 cM (q t)-qk ((2:ℝ)^d) c (q t)):R3->ℂ) a‖^2=_;rw[bE];exact pw a)
     have U:∀ (g:C3),Integrable (λ a:R3=>(p a)^2*‖g a‖^2) vl -> eR ((∫ a:R3,(p a)^2*‖g a‖^2)^(1/2:RR)) = eLpNorm (λ a:R3=>((p a:RR):CC)*g a) 2 vl:=λ g hg=>by rw[eLR (by norm_num) (by norm_num)];simp only[c1];rw[<- am (iN λ _=>by positivity) (by norm_num),aX hg (aA _ λ _=>by positivity)];congr 1;refine lC λ a=>?_;rw[<- cJ,am (nN _) (by norm_num),ay,nM,a9,bb,cm,cs]
     rw[U _ vh];have hp:(λ a:R3=>((p a:RR):CC)*fourier (q t:C3) a) = (λ a:R3=>((p a:RR):CC)*e t' a) +(λ a:R3=>((p a:RR):CC)*(fourier (q t:C3) a-e t' a)):=by ext a;dsimp only [Pi.add_apply];ring
     rw[hp];have hw:=eLpNorm_add_le ((aa.comp h7).aM.mul (J t').1) ((aa.comp h7).aM.mul (X.sub (J t').1)) (by norm_num:(1:EE)<=2);have vk:(Complex.ofReal ∘ p)*e t'=λ a:R3=>((p a:RR):CC)*e t' a:=rfl;have vj:(Complex.ofReal ∘ p)*(fourier (q t:C3)-e t')=λ a:R3=>((p a:RR):CC)*(fourier (q t:C3) a-e t' a):=rfl;rw[vk,vj,<- U _ p9,<- U _ p8] at hw;refine hw.trans ?_;rw[<- al (by positivity) (by positivity)];refine ao (c9 ?_ ?_)
     ·rw[<- bS];exact b8 v2
     ·rw[<- bS];exact (b8 v1).trans_eq (b7 pe.le)
    have v9:=(c3 P0).mp ua;rw[show Real.sqrt hf+w=Real.sqrt (2*hf) by dsimp only [w];ring,<- bS] at v9
    have hh:=aS (b6 _) v9 2;rwa [bT (iN λ _=>by positivity),bT (by positivity)] at hh
   have p5:Icc (z k+T m) (z k+T M) ⊆ Icc (z k) (z k+T M):=Icc_subset_Icc l0 le_rfl;have hs:∀ n:ℤ,∀ S:Finset ℤ,(∀ j∈S,j<=n) -> ∑ j∈S,∑ r_i:F3,∫ t in Icc (z k+T m) (z k+T M),(∫ y,‖fderiv RR (qc j (q t):C3) y (e3 r_i)‖^6)^(1/3:RR) <= p4*(1+((2:RR)^n)^3*he):=λ n S hS=>by
    have h1:=(uj M k vs vg n).1 S hS;refine cr (ck λ j _=>ck λ r_i _=>?_) h1;have u0:=vF (hx k).2.1 P (s k) q (λ t ht=>Q t ⟨by linarith [(hx k).2.1,ht.1],by linarith [P,ht.2]⟩) j r_i;have pk:a3 (λ t=>(∫ y,‖fderiv RR (qc j (q t):C3) y (e3 r_i)‖^6)^(1/3:RR)) (Icc (z k) (z k+T M)) vl:=by
     have uc:(λ t=>(∫ y,‖fderiv RR (qc j (q t):C3) y (e3 r_i)‖^6)^(1/3:RR)) = λ t=>((∫ y,‖fderiv RR (qc j (q t):C3) y (e3 r_i)‖^6)^(1/6:RR))^2:=by ext t;rw[<- bv _ 2,<- bw (iN λ _=>by positivity)];norm_num
     rw[uc];exact (u0.pow 2).integrableOn_Icc
    have px:∀ t∈Icc (z k) (z k+T M),(∫ y,‖fderiv RR (qc j (q t):C3) y (e3 r_i)‖^6)^(1/3:RR) = (∫ y,‖fderiv RR (fourierInv λ a=>(((Real.smoothTransition ((4-‖((2:RR)^j)⁻¹ • a‖^2)/3) - Real.smoothTransition ((4-‖((2:RR)^(j-1))⁻¹ • a‖^2)/3)):RR):CC)*fourier ((s k).u t) a) y (eSg r_i (1:RR))‖^6)^(1/3:RR):=λ t ht=>by
     have h1':=Q t ⟨by linarith [(hx k).2.1,ht.1],by linarith [P,ht.2]⟩;rw[h1',ke j (q t)]
    rw[<- bm az px];exact sMS pk (aA _ λ _=>by positivity) p5.eventuallyLE
   have hu:∀ S:Finset ℤ,∀ hS:S.Nonempty,(∀ j∈S,(0:ℤ)<=j) -> ∫ t in Icc (z k+T m) (z k+T M),S.sup' hS (λ j=>((2:RR)^j)^(-5/4:RR)*(∫ y,‖(qc j (q t):C3) y‖^8)^(1/4:RR)) <= p4*(1+he):=λ S hS hS0=>by
    have h1:=(uj M k vs vg 0).2 S hS hS0;simp only[zpow_zero,oPw,cw] at h1;have ub:a3 (λ t=>S.sup' hS (λ j=>((2:RR)^j)^(-5/4:RR)*(∫ y,‖(qc j (q t):C3) y‖^8)^(1/4:RR))) (Icc (z k) (z k+T M)) vl:=z3 S hS _ (λ j _=>((k5 (hx k).2.1 P (s k) q (λ t ht=>Q t ⟨by linarith [(hx k).2.1,ht.1],by linarith [P,ht.2]⟩) j).2).const_mul _) (λ j _ t _=>by positivity);have ur:∀ t∈Icc (z k) (z k+T M),S.sup' hS (λ j=>((2:RR)^j)^(-5/4:RR)*(∫ y,‖(qc j (q t):C3) y‖^8)^(1/4:RR)) = S.sup' hS (λ j=>((2:RR)^j)^(-5/4:RR)*(∫ y,‖fourierInv (λ a=>(((Real.smoothTransition ((4-‖((2:RR)^j)⁻¹ • a‖^2)/3) - Real.smoothTransition ((4-‖((2:RR)^(j-1))⁻¹ • a‖^2)/3)):RR):CC)*fourier ((s k).u t) a) y‖^8)^(1/4:RR)):=λ t ht=>by refine Finset.sup'_congr hS rfl λ j _=>?_;have h1':=Q t ⟨by linarith [(hx k).2.1,ht.1],by linarith [P,ht.2]⟩;rw[h1',ke j (q t)]
    rw[<- bm az ur] at h1;exact (sMS ub (aA _ λ t=>fLO _ hS.choose_spec P0) p5.eventuallyLE).trans h1
   have p1:(∫ a:R3,(wG b r a)^2*‖e (T m) a‖^2)^(1/2:RR) <= (∫ a:R3,(wG b r a)^2*‖fourier ((s k).u (z k+T m)) a‖^2)^(1/2:RR)+Z/3:=by
    have ps:=x3 k ve (T m) L;rw[Y (z k+T m) (left_mem_Icc.mpr hb)] at ps ⊢;have X:a4 (fourier (q (z k+T m):C3)) vl:=by rw[<- bE];exact (fourier (q (z k+T m))).continuous.aestronglyMeasurable
    have H:Integrable (λ a:R3=>‖a‖^2*‖fourier (q (z k+T m):C3) a-e (T m) a‖^2) vl:=by refine (((wb (q (z k+T m))).const_mul 2).add ((J (T m)).2.const_mul 2)).mono' ((cN.pow 2).aM.mul ((X.sub (J (T m)).1).norm.pow 2)) (aA _ λ a=>by rw[rN (by positivity)];dsimp only [Pi.add_apply];have ul:=nS (fourier (q (z k+T m):C3) a) (e (T m) a);nlinarith [sN (‖fourier (q (z k+T m):C3) a‖-‖e (T m) a‖),aS (nN _) ul 2,sN ‖a‖])
    have hi:∀ a:R3,(wG b r a)^2<=1:=λ a=>by
     have h:=vQ hε₀ h6 a;rw[<- cs (wG b r a)];nlinarith [aN (wG b r a)]
    have u2:∀ a:R3,(wG b r a)^2*‖e (T m) a-fourier (q (z k+T m):C3) a‖^2 <= (b/2)⁻¹^2*(‖a‖^2*‖fourier (q (z k+T m):C3) a-e (T m) a‖^2):=λ a=>by
     rw[norm_sub_rev]
     by_cases I:‖a‖<=b/2
     ·rw[vR hε₀ h6 I,zPw (by norm_num),cK];positivity
     ·push Not at I
      have hz:(wG b r a)^2<=(b/2)⁻¹^2*‖a‖^2:=(hi a).trans (by
       rw[inv_pow,cA,one_le_div (by positivity)];exact aS P0 I.le 2)
      calc
       (wG b r a)^2*‖fourier (q (z k+T m):C3) a-e (T m) a‖^2
        <= ((b/2)⁻¹^2*‖a‖^2)*‖fourier (q (z k+T m):C3) a-e (T m) a‖^2:=
         mR hz (sN _)
       _=(b/2)⁻¹^2*(‖a‖^2*‖fourier (q (z k+T m):C3) a-e (T m) a‖^2):=r0
    have p7:Integrable (λ a:R3=>(wG b r a)^2*‖e (T m) a-fourier (q (z k+T m):C3) a‖^2) vl:=(H.const_mul ((b/2)⁻¹^2)).mono' (((zf b r).pow 2).aM.mul (((J (T m)).1.sub X).norm.pow 2)) (aA _ λ a=>by rw[rN (by positivity)];exact u2 a)
    have v0:∫ a:R3,(wG b r a)^2*‖e (T m) a-fourier (q (z k+T m):C3) a‖^2<=(Z/3)^2:=by
     calc
      ∫ a:R3,(wG b r a)^2*‖e (T m) a-fourier (q (z k+T m):C3) a‖^2
       <= ∫ a:R3,(b/2)⁻¹^2*(‖a‖^2*‖fourier (q (z k+T m):C3) a-e (T m) a‖^2):=
        bn p7 (H.const_mul _) u2
      _=(b/2)⁻¹^2*∫ a:R3,‖a‖^2*‖fourier (q (z k+T m):C3) a-e (T m) a‖^2:=b1 _ _
      _<=(b/2)⁻¹^2*((b/2*(Z/3))^2):=mL ps P0
      _=(Z/3)^2:=by field_simp [(by positivity:b/2≠0)]
    have u9:Integrable (λ a:R3=>(wG b r a)^2*‖e (T m) a‖^2) vl:=(W m (T m) L).1.mono' (((zf b r).pow 2).aM.mul ((J (T m)).1.norm.pow 2)) (aA _ λ a=>by rw[rN (by positivity)];exact br (sN _) (hi a))
    have pv:Integrable (λ a:R3=>(wG b r a)^2*‖fourier (q (z k+T m):C3) a‖^2) vl:=by
     have h1:=sIP (SchwartzMap.fourierTransformCLM CC (qA b r hε₀ hr (q (z k+T m)))) 2 n0;refine h1.congr (aA _ λ a=>?_);change ‖(fourier (qA b r hε₀ hr (q _)):R3->ℂ) a‖^2=_;rw[bE,zs hε₀ hr,nM,a9,bb,cm,cs]
    have U:∀ (g:C3),Integrable (λ a:R3=>(wG b r a)^2*‖g a‖^2) vl -> eR ((∫ a:R3,(wG b r a)^2*‖g a‖^2)^(1/2:RR)) = eLpNorm (λ a:R3=>((wG b r a:RR):CC)*g a) 2 vl:=λ g hg=>by rw[eLR (by norm_num) (by norm_num)];simp only[c1];rw[<- am (iN λ _=>by positivity) (by norm_num),aX hg (aA _ λ _=>by positivity)];congr 1;refine lC λ a=>?_;rw[<- cJ,am (nN _) (by norm_num),ay,nM,a9,bb,cm,cs]
    rw[<- c3 (by positivity),al (by positivity) (by positivity),U _ u9];have hp:(λ a:R3=>((wG b r a:RR):CC)*e (T m) a) = (λ a:R3=>((wG b r a:RR):CC)*fourier (q (z k+T m):C3) a) +(λ a:R3=>((wG b r a:RR):CC)*(e (T m) a-fourier (q (z k+T m):C3) a)):=by ext a;dsimp only [Pi.add_apply];ring
    rw[hp];have hw:=eLpNorm_add_le (μ:=vl) ((aa.comp (zf b r)).aM.mul X) ((aa.comp (zf b r)).aM.mul ((J (T m)).1.sub X)) (by norm_num:(1:EE)<=2);have uu:(Complex.ofReal ∘ wG b r)*fourier (q (z k+T m):C3) = λ a:R3=>((wG b r a:RR):CC)*fourier (q (z k+T m):C3) a:=rfl;have ut:(Complex.ofReal ∘ wG b r)*(e (T m)-fourier (q (z k+T m):C3)) = λ a:R3=>((wG b r a:RR):CC)*(e (T m) a-fourier (q (z k+T m):C3) a):=rfl;rw[uu,ut,<- U _ pv,<- U _ p7] at hw;refine hw.trans (c9 le_rfl (ao ?_));rw[<- bS];exact (b8 v0).trans_eq (b7 P0)
   have pc:(∫ a:R3,(wG b r a)^2*‖fourier ((s k).u (z k+T M)) a‖^2)^(1/2:RR)<=Z/3:=by
    rw[<- bS,<- b7 (by positivity:(0:ℝ)<=Z/3)];refine b8 ?_;set uf:Set R3:={a:R3 | ‖a‖<=N k (T M)/R K\/R K*N k (T M)<=‖a‖};have ui:a6 uf:=(aC cN.measurable mC).union (aC mC cN.measurable);have h8:=(po M k ph).2.2.2.2.2 K um (T M) ⟨ud,le_rfl⟩;rw[Y (z k+T M) (right_mem_Icc.mpr hb)] at h8 ⊢;have pt:Integrable (λ a:R3=>(wG b r a)^2*‖fourier (q (z k+T M):C3) a‖^2) vl:=by
     have h1:=sIP (SchwartzMap.fourierTransformCLM CC (qA b r hε₀ hr (q (z k+T M)))) 2 n0;refine h1.congr (aA _ λ a=>?_);change ‖(fourier (qA b r hε₀ hr (q _)):R3->ℂ) a‖^2=_;rw[bE,zs hε₀ hr,nM,a9,bb,cm,cs]
    calc
     ∫ a:R3,(wG b r a)^2*‖fourier (q (z k+T M):C3) a‖^2
      <= ∫ a:R3,(b/2)⁻¹^2*uf.indicator (λ a=>‖a‖^2*‖fourier (q (z k+T M):C3) a‖^2) a:=by
       refine bn pt (((wb (q (z k+T M))).indicator ui).const_mul _) λ a=>?_
       by_cases hlo:‖a‖<=b/2
       ·rw[vR hε₀ h6 hlo,zPw (by norm_num),cK]
        exact mN P0 (Set.indicator_nonneg (λ _ _=>by positivity) a)
       ·push Not at hlo
        by_cases hhi:2*r<=‖a‖
        ·rw[kT hε₀ h6 hhi,zPw (by norm_num),cK]
         exact mN P0 (Set.indicator_nonneg (λ _ _=>by positivity) a)
        ·push Not at hhi
         have pq:a∈uf:=Or.inl (by
          have vy:(M+1:RR)<=N k (T M):=(po M k ph).2.2.2.1
          have p2:0<R K:=lT cM (hR K ha)
          exact hhi.le.trans (vn.trans (bB vy p2.le)))
         rw[iM pq]
         have hh:(wG b r a)^2<=1:=by
          have h:=vQ hε₀ h6 a
          rw[<- cs (wG b r a)];nlinarith [aN (wG b r a)]
         have hz:(wG b r a)^2<=(b/2)⁻¹^2*‖a‖^2:=hh.trans (by
          rw[inv_pow,cA,one_le_div (by positivity)]
          exact aS P0 hlo.le 2)
         calc
          (wG b r a)^2*‖fourier (q (z k+T M):C3) a‖^2
           <= ((b/2)⁻¹^2*‖a‖^2)*‖fourier (q (z k+T M):C3) a‖^2:=
            mR hz (sN _)
          _=(b/2)⁻¹^2*(‖a‖^2*‖fourier (q (z k+T M):C3) a‖^2):=r0
     _=(b/2)⁻¹^2*∫ a in uf,‖a‖^2*‖fourier (q (z k+T M):C3) a‖^2:=by rw[b1,iIn ui]
     _<=(b/2)⁻¹^2*K:=mL h8 P0
     _=(Z/3)^2:=by dsimp only [K];field_simp [hε₀.ne'];norm_num
   have vi:=us hq hb P hε₀ h6 (s k) q Y;have x5:=ks hE uy vo vp hr hr1 hε₀ h6 G pb ho hq hb P (s k) q Y pu pd pp hs hu;have h3p':∫ t in Icc (z k+T m) (z k+T M),(∫ x,‖(qA b r hε₀ hr (q8 (q t)):C3) x‖^(6/5:RR))^(5/3:RR) <= A*r+D*v+C*(2:RR)^d:=by refine x5.trans (cL ?_);dsimp only [A,D,C,hk];ring
   have pg:B*(D*v)<=(Z/6)^2:=by
    have h1:v<=(Z/6)^2/(B*(D+1)):=min_le_right _ _;have h2:B*D*v<=B*(D+1)*((Z/6)^2/(B*(D+1))):=cl (mL (lAN zero_le_one) u3.le) h1 G.le P0;rw[mDC _ (by positivity:B*(D+1)≠0)] at h2;linarith [show B*(D*v)=B*D*v by ring]
   have pf:B*(C*(2:RR)^d)<=(Z/6)^2:=by
    have h1:(2:RR)^d<=(Z/6)^2/(B*(C+1)):=V.le.trans ((min_le_right _ _).trans (min_le_right _ _));have h2:B*C*(2:RR)^d<=B*(C+1)*((Z/6)^2/(B*(C+1))):=cl (mL (lAN zero_le_one) u3.le) h1 c.le P0;rw[mDC _ (by positivity:B*(C+1)≠0)] at h2;linarith [show B*(C*(2:RR)^d)=B*C*(2:RR)^d by ring]
   have pn:B^(1/2:RR) *(∫ t in Icc (z k+T m) (z k+T M),(∫ x,‖(qA b r hε₀ hr (q8 (q t)):C3) x‖^(6/5:RR))^(5/3:RR))^(1/2:RR) <= (B*A*r)^(1/2:RR)+Z/3:=by
    rw[<- rM u3.le (iN λ _=>by positivity),<- bS,<- bS];have v7:B*∫ t in Icc (z k+T m) (z k+T M),(∫ x,‖(qA b r hε₀ hr (q8 (q t)):C3) x‖^(6/5:RR))^(5/3:RR) <= (Real.sqrt (B*A*r)+Z/3)^2:=by
     have h1:=mL h3p' u3.le;have hh:(Real.sqrt (B*A*r)+Z/3)^2 = B*A*r+2*Real.sqrt (B*A*r)*(Z/3)+(Z/3)^2:=by rw[add_sq,bT (mN (mN u3.le p3) hr.le)]
     have vx:(Z/6)^2+(Z/6)^2<=(Z/3)^2:=by nlinarith only [hδ]
     have ue:0<=2*Real.sqrt (B*A*r)*(Z/3):=mN (mN n0 (b6 _)) P0;linarith only [h1,hh,pg,pf,vx,ue]
    exact (b8 v7).trans_eq (b7 (aD (b6 _) P0))
   calc
    (∫ a:R3,(wG b r a)^2*‖e (T m) a‖^2)^(1/2:RR)
     <= (∫ a:R3,(wG b r a)^2*‖fourier ((s k).u (z k+T m)) a‖^2)^(1/2:RR)+Z/3:=p1
    _<=((∫ a:R3,(wG b r a)^2*‖fourier ((s k).u (z k+T M)) a‖^2)^(1/2:RR) +
       B^(1/2:RR)*(∫ t in Icc (z k+T m) (z k+T M),
        (∫ x,‖(qA b r hε₀ hr (q8 (q t)):C3) x‖^(6/5:RR))^(5/3:RR))^(1/2:RR))+Z/3:=
      c9 vi le_rfl
    _<=(Z/3+((B*A*r)^(1/2:RR)+Z/3))+Z/3:=
      c9 (c9 pc pn) le_rfl
    _=(B*A*r)^(1/2:RR)+Z:=r0
  have hh:=aS (aw (iN λ _=>by positivity) _) pa 2;rw[<- bv _ 2,<- bw (iN λ _=>by positivity),<- bv _ 2,<- bw P0,
   show (1/2:RR)*(2:ℕ)=1 by norm_num,r1,r1] at hh
  have p6:a6 {a:R3 | b<=‖a‖/\‖a‖<=r}:=(aC mC cN.measurable).inter (aC cN.measurable mC);have pt:Integrable (λ a:R3=>(wG b r a)^2*‖e (T m) a‖^2) vl:=(W m (T m) L).1.mono' (((zf b r).pow 2).aM.mul ((J (T m)).1.norm.pow 2)) (aA _ λ a=>by rw[rN (by positivity)];exact br (sN _) (by have h:=vQ hε₀ h6 a;rw[<- cs (wG b r a)];nlinarith only [h,aN (wG b r a)]))
  calc
   ∫ a in {a:R3 | b<=‖a‖/\‖a‖<=r},‖e (T m) a‖^2
    = ∫ a:R3,({a:R3 | b<=‖a‖/\‖a‖<=r}).indicator (λ a=>‖e (T m) a‖^2) a:=
     (iIn p6).symm
   _<=∫ a:R3,(wG b r a)^2*‖e (T m) a‖^2:=by
     refine bn ((W m (T m) L).1.indicator p6) pt λ a=>?_
     by_cases I:b<=‖a‖/\‖a‖<=r
     ·rw[iM (show a∈{a:R3 | b<=‖a‖/\‖a‖<=r} from I),
       jd hε₀ h6 I.1 I.2,oPw,cw]
     ·rw[aR (show a∉{a:R3 | b<=‖a‖/\‖a‖<=r} from I)];positivity
   _<=B*A*r:=hh
   _<=ug*r:=by dsimp only [ug];nlinarith
 have h9:0<=T m:=by rw[<- uw];exact hd.monotone (Nat.zero_le m)
 have L:T m∈Icc 0 (T m):=⟨h9,le_rfl⟩;let F:ℕ->RR:=λ n=>(r/4)/((n:RR)+1);have pj:∀ n:ℕ,0<F n:=λ n=>by dsimp only [F];positivity
 have u7:∀ n:ℕ,F n<r/2:=λ n=>by dsimp only [F];rw[dLt (by positivity)];have hn:(0:RR)<=(n:RR):=Nat.cast_nonneg n;nlinarith
 have pr:a6 {a:R3 | ‖a‖<=r}:=aC cN.measurable mC;have vc:Tendsto (λ n:ℕ=>∫ a in {a:R3 | F n<=‖a‖/\‖a‖<=r},‖e (T m) a‖^2) atTop (𝓝 (∫ a in {a:R3 | ‖a‖<=r},‖e (T m) a‖^2)):=by
  have uq:∀ n:ℕ,∫ a in {a:R3 | F n<=‖a‖/\‖a‖<=r},‖e (T m) a‖^2 = ∫ a:R3,({a:R3 | F n<=‖a‖/\‖a‖<=r}).indicator (λ a=>‖e (T m) a‖^2) a:=λ n=>(iIn ((aC mC cN.measurable).inter pr)).symm;have up:∫ a in {a:R3 | ‖a‖<=r},‖e (T m) a‖^2 = ∫ a:R3,({a:R3 | ‖a‖<=r}).indicator (λ a=>‖e (T m) a‖^2) a:=(iIn pr).symm;simp_rw [uq,up];refine bM (λ a:R3=>‖e (T m) a‖^2) (λ n=>(W m (T m) L).1.aM.indicator ((aC mC cN.measurable).inter pr)) (W m (T m) L).1 ?_ ?_
  ·intro n;refine aA _ λ a=>?_
   by_cases I:F n<=‖a‖/\‖a‖<=r
   ·rw[iM (show a∈{a:R3 | F n<=‖a‖/\‖a‖<=r} from I),rN (sN _)]
   ·rw[aR (show a∉{a:R3 | F n<=‖a‖/\‖a‖<=r} from I),nZ];exact sN _
  ·have vw:∀ᵐ a:R3 ∂vl,a≠0:=by
    rw[ae_iff];simp only[Classical.not_not,Set.ofPred_eq_eq_singleton,measure_singleton]
   filter_upwards [vw] with a I;have v5:0<‖a‖:=norm_pos_iff.mpr I
   by_cases hξr:‖a‖<=r
   ·obtain ⟨N,hN⟩:=exists_nat_gt ((r/4)/‖a‖)
    refine c7.congr' (Filter.eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have hn':(N:RR)<=(n:RR):=by exact_mod_cast hn
    have vd:F n<=‖a‖:=by dsimp only [F];rw[cp (by positivity)];have h1:(r/4)/‖a‖<(n:RR)+1:=l0;rw[dLt v5] at h1;linarith [h1,ce ((n:ℝ)+1) ‖a‖]
    dsimp only;rw[iM (show a∈{a:R3 | ‖a‖<=r} from hξr),iM (show a∈{a:R3 | F n<=‖a‖/\‖a‖<=r} from ⟨vd,hξr⟩)]
   ·refine c7.congr' (oF λ n=>?_)
    dsimp only;rw[aR (show a∉{a:R3 | ‖a‖<=r} from hξr),aR (show a∉{a:R3 | F n<=‖a‖/\‖a‖<=r} from λ h=>hξr h.2)]
 exact le_of_tendsto vc (oF λ n=>u1 (F n) (pj n) (u7 n))
end
end OMA.CascadeH3H3
theorem OMA.solution:OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3:=
 OMA.CascadeH3H3.cascade_h3_h3_main
