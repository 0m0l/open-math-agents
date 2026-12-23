import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H2.R1.H2`
(Maximal LWP/perturbation-theory diagonal extension for rapid frequency cascades).
Credit: @ssydyc2
-/

open MeasureTheory Filter Set Real Complex
open scoped Topology ENNReal NNReal
open Filter.Eventually (of_forall)
open EuclideanSpace (single)
open Function (uncurry)
open ENNReal (ofReal_rpow_of_nonneg ofReal_ne_top ofReal_le_ofReal ofReal_toReal ofReal_pos ofReal_le_ofReal_iff ofReal_lt_ofReal_iff ofReal_lt_top toReal_ofReal toReal_nonneg toReal_pos toReal_mul toReal_pow toReal_rpow lintegral_mul_le_Lp_mul_Lq mul_rpow_of_nonneg zero_rpow_of_pos top_rpow_of_pos)
namespace OMA.CA
noncomputable section
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace Metric
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace ContDiff
abbrev O:=ℝ
abbrev Z:=EuclideanSpace ℝ (Fin 3)
abbrev CC:=ℂ
abbrev V:=ℂ
abbrev EE:=ℝ≥0∞
abbrev J:=Fin 3
abbrev Q:=Z->CC
abbrev vl {α:Type*} [MeasureSpace α]:Measure α:=volume
abbrev Y {α:Type*} [MeasureSpace α]:Measure α:=volume
abbrev e:=ENNReal.ofReal
abbrev G:=Complex.I
abbrev L:=starRingEnd CC
abbrev vR {α:Type*} [MeasureSpace α] (s:Set α):Measure α:=volume.restrict s
abbrev LS:=NLSCritical.LocalSchwartzSolution
abbrev SW:=SchwartzMap
abbrev Ig:=@Integrable
abbrev D:=@Integrable
abbrev iO:=@IntegrableOn
abbrev CO:=@ContinuousOn
abbrev Mb:=@Measurable
abbrev AM:=@AEMeasurable
abbrev AS:=@AEStronglyMeasurable
abbrev SM:=@StronglyMeasurable
abbrev HD:=@HasDerivAt
abbrev DA:=@DifferentiableAt
abbrev HC:=@HasCompactSupport
abbrev CD:=@ContDiff
abbrev a5:=@ContDiffOn
abbrev Ms:=@MeasurableSet
abbrev a6:=MeasurableSpace
abbrev Me:=@Measure
abbrev a7:=Lp.fourierTransformₗᵢ
abbrev fC:=Real.fourierChar
abbrev eS (j:Fin 3) (a:O):Z:=EuclideanSpace.single j a
abbrev W (j:Fin 3) (a:O):Z:=EuclideanSpace.single j a
abbrev fU {α:Type*} [Fintype α]:Finset α:=Finset.univ
abbrev lA:=@Lp.aestronglyMeasurable
abbrev pI:=Real.pi
abbrev uC:=@Function.uncurry
abbrev cB:=@Metric.closedBall
abbrev mB:=@Metric.ball
abbrev cE:=Complex.exp
abbrev HG:=Real.HolderConjugate
abbrev HT:=@Function.HasTemperateGrowth
abbrev a8:=@Nat.ceil
abbrev a9:=NormedAddCommGroup
abbrev aa:=Complex.ofRealCLM
abbrev ab:=Complex.conjCLE
abbrev ac:=Complex.reCLM
abbrev ad:=Complex.imCLM
lemma p0 {p:Prop} (h:p:=by positivity):p:=h
lemma X {p:Prop} (h:p:=by positivity):p:=h
lemma n0 {p:Prop} (h:p:=by norm_num):p:=h
lemma U {p:Prop} (h:p:=by norm_num):p:=h
lemma l0 {p:Prop} (h:p:=by linarith):p:=h
lemma K {p:Prop} (h:p:=by linarith):p:=h
lemma R0 {p:Prop} (h:p:=by ring):p:=h
alias oF:=Filter.Eventually.of_forall
alias B:=Filter.Eventually.of_forall
alias aA:=ae_of_all
lemma af {p q:O} (hp:0<=p:=by positivity):e (p*q)=e p*e q:=ENNReal.ofReal_mul hp
lemma ag {p q:O} (hp:0<=p:=by positivity) (hq:0<=q:=by positivity):e (p+q)=e p+e q:=ENNReal.ofReal_add hp hq
lemma ah {p r:O} (hp:0<=p:=by positivity) (hr:0<=r:=by norm_num):e p^r=e (p^r):=ENNReal.ofReal_rpow_of_nonneg hp hr
lemma ai {p q:O} (h:p<=q):e p<=e q:=ENNReal.ofReal_le_ofReal h
lemma aj {p q:O} (hq:0<=q):e p<=e q ↔ p<=q:=ENNReal.ofReal_le_ofReal_iff hq
lemma ak {p q:O} (hq:0<q):e p<e q ↔ p<q:=ENNReal.ofReal_lt_ofReal_iff hq
lemma al:Continuous e:=ENNReal.continuous_ofReal
lemma eL {x y:EE} {z:O} (h:x<=y) (hz:0<=z:=by norm_num):x^z<=y^z:=ENNReal.rpow_le_rpow h hz
lemma eM (x y:EE) {z:O} (hz:0<=z:=by norm_num):(x*y)^z=x^z*y^z:=ENNReal.mul_rpow_of_nonneg x y hz
lemma rM {x y:O} (hx:0<=x:=by positivity) (hy:0<=y:=by positivity) (z:O):(x*y)^z=x^z*y^z:=Real.mul_rpow hx hy
lemma am {r:O}:e r≠⊤:=ENNReal.ofReal_ne_top
lemma eLt {p:O}:e p<⊤:=ENNReal.ofReal_lt_top
lemma an:e 0=0:=ENNReal.ofReal_zero
lemma aQ:e 1=1:=ENNReal.ofReal_one
lemma ap {a:EE} (h:a≠⊤):e a.toReal=a:=ENNReal.ofReal_toReal h
lemma aq {p:O} (hp:0<=p):(e p).toReal=p:=ENNReal.toReal_ofReal hp
lemma ar {p:O} (hp:0<=p) (n:ℕ):e (p^n)=(e p)^n:=ENNReal.ofReal_pow hp n
lemma eIv {p:O} (hp:0<p):e p⁻¹=(e p)⁻¹:=ENNReal.ofReal_inv_of_pos hp
lemma eRZ' {p:O}:e p=0 ↔ p<=0:=ENNReal.ofReal_eq_zero
lemma aU {E:Type*} [SeminormedAddCommGroup E] (x:E):e ‖x‖=‖x‖ₑ:=ofReal_norm x
lemma av {α:Type*} [MeasurableSpace α] {μ:Measure α} {f:α->O} (hf:Integrable f μ) (hnn:0≤ᵐ[μ] f):e (∫ a,f a ∂μ)=∫⁻ a,e (f a) ∂μ:=ofReal_integral_eq_lintegral_ofReal hf hnn
lemma eRSum {ι:Type*} {s:Finset ι} {f:ι->O} (h:∀ i∈s,0<=f i):e (∑ i∈s,f i)=∑ i∈s,e (f i):=ENNReal.ofReal_sum_of_nonneg h
alias mM':=mul_le_mul'
alias aw:=mul_le_mul_of_nonneg_left
alias ax:=mul_le_mul_of_nonneg_right
alias ay:=pow_le_pow_left₀
alias az:=Real.rpow_le_rpow
alias aB:=Real.rpow_mul
alias aC:=Real.rpow_natCast
alias aF:=Real.rpow_one
alias c7:=Real.rpow_nonneg
alias rP2:=Real.rpow_two
alias aH:=Real.rpow_add
alias aI:=Real.rpow_pos_of_pos
alias rSR:=Real.sqrt_eq_rpow
alias aJ:=Real.sqrt_sq
alias aK:=Real.sqrt_zero
alias aL:=Real.continuous_sqrt
alias aN:=Real.zero_rpow
alias aP:=ENNReal.rpow_mul
alias eR1':=ENNReal.rpow_one
alias aR:=ENNReal.rpow_natCast
alias aS:=ENNReal.rpow_add_of_nonneg
alias eTm:=ENNReal.toReal_mono
alias aT:=ENNReal.toReal_ofNat
alias aV:=ENNReal.rpow_ne_top_of_nonneg
alias aW:=ENNReal.continuous_rpow_const
alias aX:=top_rpow_of_pos
alias aY:=ENNReal.lintegral_mul_le_Lp_mul_Lq
alias aZ:=ENNReal.lintegral_Lp_add_le
alias b2:=lintegral_const_mul'
alias lCM':=lintegral_const_mul
alias eH:=lintegral_add_left'
alias b4:=lintegral_mono_set
alias b5:=lintegral_congr
alias ej:=lintegral_congr_ae
alias b7:=lintegral_mono
alias b8:=lintegral_mono_ae
alias b9:=lintegral_indicator
alias ba:=lintegral_lintegral_swap
alias bb:=lintegral_eq_zero_iff'
alias bc:=MeasureTheory.lintegral_add_left_eq_self
alias bd:=lintegral_liminf_le
alias bf:=setLIntegral_mono_ae'
alias bg:=setLIntegral_congr_fun
alias bh:=setLIntegral_le_lintegral
alias bi:=eLpNorm_eq_lintegral_rpow_enorm_toReal
alias bj:=eLpNorm_congr_ae
alias bk:=memLp_two_iff_integrable_sq_norm
alias bl:=Lp.memLp
alias bm:=Lp.norm_def
alias bn:=Lp.ext
alias bo:=Lp.eLpNorm_ne_top
alias bp:=L2.inner_def
alias iN:=integral_nonneg
alias bq:=integral_congr_ae
alias br:=integral_mono
alias bs:=integral_mono_ae
alias bt:=integral_mono_of_nonneg
alias bu:=norm_integral_le_integral_norm
alias bv:=setIntegral_mono_on
alias bw:=setIntegral_mono_set
alias sIN:=setIntegral_nonneg
alias sICF:=setIntegral_congr_fun
alias bx:=integrableOn_const
alias bz:=integral_const_mul
alias bA:=integral_add
alias bB:=integral_sub
alias bC:=integral_zero
alias bD:=integral_zero_measure
alias iFg:=integral_finset_sum
alias iFb:=integrable_finset_sum
alias bE:=integrable_finsetSum
alias bF:=integral_finsetSum
alias bG:=integrable_indicator_iff
alias bH:=integral_indicator
alias bI:=integral_eq_zero_iff_of_nonneg
alias bJ:=add_le_add
alias bK:=mul_le_mul
alias nN:=norm_nonneg
alias P:=norm_nonneg
alias nM:=norm_mul
alias nP:=norm_pow
alias bL:=norm_add_le
alias bM:=norm_sub_le
alias nZ:=norm_zero
alias bN:=Complex.norm_conj
alias bO:=Complex.norm_real
alias bP:=Complex.norm_I
alias bQ:=Complex.real_smul
alias bR:=Complex.continuous_ofReal
alias bS:=Complex.continuous_exp
alias bT:=Complex.continuous_conj
alias bU:=Complex.continuous_re
alias bV:=Complex.abs_re_le_norm
alias bW:=Complex.normSq_eq_norm_sq
alias bX:=Complex.normSq_apply
alias bY:=Complex.mul_re
alias bZ:=Complex.sub_re
alias c0:=Complex.conj_ofReal
alias c1:=Complex.ofReal_zero
alias cNZ:=Complex.ofReal_ne_zero
alias c2:=Real.continuous_fourierChar
alias c3:=Real.fourierChar_apply
alias c4:=Real.fourier_eq
alias c5:=Real.fourierInv_eq
alias c6:=Real.norm_eq_abs
alias rNN':=Real.norm_of_nonneg
alias c8:=Real.volume_singleton
alias c9:=real_inner_comm
alias aO:=abs_of_nonneg
alias ca:=abs_of_pos
alias cb:=abs_nonneg
alias cc:=sq_abs
alias cd:=abs_mul
alias sN:=sq_nonneg
alias ce:=pow_nonneg
alias mN:=mul_nonneg
alias dN:=div_nonneg
alias aD:=add_nonneg
alias cf:=div_pos
alias cg:=Nat.cast_nonneg
alias ch:=le_rfl
alias ci:=lt_of_le_of_lt
alias lT:=lt_of_lt_of_le
alias cj:=lt_of_le_of_ne
alias ck:=le_of_eq
alias cl:=le_total
alias cm:=le_max_left
alias co:=le_max_right
alias cp:=le_of_max_le_left
alias cq:=le_of_max_le_right
alias cr:=max_eq_left
alias cs:=max_eq_right
alias ct:=min_le_left
alias cu:=min_le_right
alias cv:=lt_min
alias cw:=mul_le_of_le_one_left
alias cx:=div_le_div_of_nonneg_right
alias cy:=div_le_div_of_nonneg_left
alias cz:=div_le_iff₀
alias lDI:=le_div_iff₀
alias cA:=div_lt_iff₀
alias mIC:=mul_inv_cancel₀
alias cD:=one_div_mul_cancel
alias cF:=mul_one_div_cancel
alias cG:=zero_smul
alias cH:=if_pos
alias cJ:=if_neg
alias cK:=map_sub
alias cL:=add_sub_cancel
alias cM:=sub_add_cancel
alias cP:=add_sub_cancel_left
alias cQ:=sub_zero
alias cR:=dist_eq_norm
alias cS:=measurableSet_Icc
alias cT:=measurableSet_Ioc
alias cU:=measurableSet_Ioi
alias cV:=measurableSet_closedBall
alias cW:=measurableSet_le
alias cX:=measurableSet_lt
alias cY:=MeasurableSet.univ
alias cZ:=Icc_subset_Icc
alias d0:=Ioo_subset_Icc_self
alias d1:=Set.uIcc_subset_Icc
alias d2:=Set.mem_inter_iff
alias d3:=Metric.mem_closedBall
alias d4:=Metric.continuousWithinAt_iff
alias d5:=dist_zero_right
alias d6:=mem_preimage
alias d7:=Set.mem_ofPred_eq
alias d8:=ae_restrict_mem
alias d9:=ae_restrict_of_forall_mem
alias da:=ae_restrict_of_ae_restrict_of_subset
alias db:=Finset.sum_le_sum
alias dc:=Finset.sum_congr
alias dd:=Finset.single_le_sum
alias de:=Finset.mul_sum
alias dh:=Finset.sum_mul
alias di:=Finset.sum_nonneg
alias dj:=Finset.sum_insert
alias dk:=Finset.card_fin
alias f1:=Finset.mem_univ
alias mC:=measurable_const
alias dl:=measurable_fst
alias dm:=measurable_snd
alias dn:=measurable_id
alias dp:=measurable_of_restrict_of_restrict_compl
alias cC:=continuous_const
alias H:=continuous_const
alias dq:=continuous_fst
alias dr:=continuous_snd
alias ds:=continuous_id
alias cN:=continuous_norm
alias dt:=continuous_of_dominated
alias dv:=continuousOn_finsetSum
alias dx:=Pi.add_apply
alias dy:=Pi.sub_apply
alias dz:=Pi.zero_apply
alias dA:=Pi.smul_apply
alias dB:=PiLp.norm_apply_le
alias dD:=PiLp.continuous_apply
alias dE:=Matrix.cons_val_zero
alias dF:=RCLike.inner_apply
alias dG:=SchwartzMap.fourier_coe
alias sFI:=SchwartzMap.fourierInv_coe
alias dH:=SchwartzMap.coeFn_toLp
alias sSL:=SchwartzMap.smulLeftCLM_apply_apply
alias sTF:=SchwartzMap.toLp_fourier_eq
alias sDR:=SchwartzMap.denseRange_toLpCLM
alias dJ:=SchwartzMap.fderivCLM
alias dK:=SchwartzMap.toLpCLM
alias dL:=SchwartzMap.evalCLM
alias dM:=Circle.smul_def
alias dO:=norm_smul
alias dP:=smul_eq_mul
alias dQ:=mul_assoc
alias dR:=mul_comm
alias mP:=mul_pow
alias dS:=pow_succ
alias dT:=zero_pow
alias dU:=add_zero
alias dV:=zero_add
alias dW:=mul_one
alias dX:=one_mul
alias dY:=zero_mul
alias dZ:=mul_zero
alias e0:=sub_self
alias e1:=MeasureTheory.integral_Icc_eq_integral_Ioc
alias e2:=intervalIntegral.integral_of_le
alias e4:=intervalIntegral.integral_congr
alias e5:=intervalIntegral.intervalIntegrable_rpow'
alias e6:=intervalIntegral.integral_add_adjacent_intervals
alias e7:=intervalIntegral.integral_const_mul
alias e8:=intervalIntegral.integral_eq_sub_of_hasDerivAt
alias e9:=intervalIntegral.tendsto_integral_filter_of_dominated_convergence
alias ea:=intervalIntegral.continuousOn_primitive_interval'
alias eb:=intervalIntegrable_iff_integrableOn_Icc_of_le
alias ec:=measurableEmbedding_addLeft
alias ed:=measurePreserving_add_left
alias ee:=measurePreserving_add_right
alias ef:=Measure.restrict_singleton
alias eg:=Measure.restrict_congr_set
alias eh:=Measure.restrict_restrict
alias mRL:=Measure.restrict_le_self
alias eVP:=EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
alias ei:=Lp.coeFn_sub
alias lCA':=Lp.coeFn_add
alias ek:=Lp.coeFn_smul
alias cON:=ContinuousLinearMap.le_opNorm
alias el:=LinearIsometryEquiv.apply_symm_apply
alias iM:=Set.indicator_of_mem
alias en:=Set.indicator_of_notMem
alias eo:=congrFun
alias ep:=congrArg
alias er:=ENNReal.zero_rpow_of_pos
alias es:=tendsto_const_nhds
alias et:=tendsto_nhds_unique
alias eu:=tendsto_iff_norm_sub_tendsto_zero
alias ev:=tendsto_integral_of_dominated_convergence
alias tIF:=tendsto_integral_filter_of_dominated_convergence
alias tNW:=tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
alias ew:=tendsto_one_div_add_atTop_nhds_zero_nat
alias fLF:=Filter.liminf_le_of_frequently_le'
alias fEM:=Filter.eventually_of_mem
alias mML:=Monotone.map_liminf_of_continuousAt
alias ex:=eventually_nhdsWithin_of_forall
alias ey:=isCompact_closedBall
alias ez:=isCompact_Icc
alias eA:=HasCompactSupport.of_support_subset_isCompact
alias eB:=hasDerivAt_id
alias eC:=fderiv_fun_sub
alias hDI':=hasDerivAt_integral_of_dominated_loc_of_deriv_le
alias iMD':=MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
alias vFC:=VectorFourier.fourierIntegral_continuous
alias eD:=Real.holderConjugate_iff
alias eE:=Function.comp_apply
alias eF:=Function.comp_def
alias dC:=contDiff_const
alias dI:=contDiff_id
alias eG:=one_pos
alias lAN:=le_add_of_nonneg_right
alias eI:=IntegrableOn.mono_set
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
abbrev _root_.LinearIsometryEquiv.cn:=@LinearIsometryEquiv.continuous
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
end
end OMA.CA
namespace H3N
noncomputable section
open OMA.CA
section RealInterpolation
lemma w4 {d:Type*} [a6 d] (c:Me d) {f:d->O} (a:∀x,0<=f x) (b:AM f c) {r:O} (g:0<r):∫⁻ x,e ((f x)^r) ∂c=∫⁻ t in Ioi (0:O),c {x | t<f x}*e (r*t^(r-1)):=by have h:∀t > (0:O),IntervalIntegrable (λ s:O=>r*s^(r-1)) Y 0 t:=(by intro t m;have n:IntervalIntegrable (λ s:O=>s^(r-1)) Y 0 t:=e5 K;exact n.const_mul r);have j:∀ᵐ t ∂vR (Ioi (0:O)),0<=r*t^(r-1):=(by filter_upwards[d8 cU]with t m;exact mN g.le (c7 (le_of_lt m) _));have k:=lintegral_comp_eq_lintegral_meas_lt_mul c (B a) b h j;convert k using 1;refine b5 λ x=>?_;congr 1;rw[e7,integral_rpow (Or.inl K)];rw[cM,aN g.ne',cQ];field_simp[g.ne']
lemma wF {r B:O} (hr:2<r) (a:0<=B):∫⁻ t in Ioi (0:O),(if t<=B then e (t^(r-3)) else 0)=e (B^(r-2)/(r-2)):=by have c:∀t:O,(if t<=B then e (t^(r-3)) else 0)=(Iic B).indicator (λ t=>e (t^(r-3))) t:=λ t=>(by simp[Set.indicator]);simp_rw[c];rw[b9 measurableSet_Iic,eh measurableSet_Iic];have b:Iic B ∩ Ioi (0:O)=Ioc 0 B:=Set.inter_comm _ _;rw[b];have d:IntervalIntegrable (λ t:O=>t^(r-3)) Y 0 B:=e5 K;have g:∀t∈Ioc (0:O) B,0<=t^(r-3):=λ t ht=>c7 ht.1.le _;rw[<- av d.1 (d9 cT g)];congr 1;rw[<- e2 a,integral_rpow (Or.inl K)];have f:r-3+1=r-2:=R0;rw[f,aN K,cQ]
lemma xk {h:Type*} [a6 h] (a:Me h) [SigmaFinite a] {T:(h->V)->(h->V)} {M r:O} (q:0<M) (s:2<r) (m:∀g:h->V,AS g a->AS (T g) a) (n:∀f₁ f₂:h->V,MemLp f₁ 2 a->MemLp f₂ 2 a -> ∀ᵐ x ∂a,‖T (f₁+f₂) x‖<=‖T f₁ x‖+‖T f₂ x‖) (j:∀g:h->V,D g a->MemLp g 2 a->∀ᵐ x ∂a,‖T g x‖<=M*∫y,‖g y‖ ∂a) (k:∀g:h->V,MemLp g 2 a -> ∫⁻ x,e (‖T g x‖^2) ∂a<=∫⁻ x,e (‖g x‖^2) ∂a) {f:h->V} (d:MemLp f 2 a) (b:D (λ x=>‖f x‖^(r/(r-1))) a):∫⁻ x,e (‖T f x‖^r) ∂a<=e (4*r*2^(r-2)/(r-2)*M^(r-2) *(∫x,‖f x‖^(r/(r-1)) ∂a)^(r-1)):=by
 have h0:AS f a:=d.aM;have hz:AS (T f) a:=m f h0;set z:O:=r/(r-1) with F;have h4:0<r-1:=K;have pz:0<r-2:=K;have hi:0<r:=K;have pp:1<z:=(by rw[F,one_lt_div h4];linarith);have po:z<2:=(by rw[F,cA h4];linarith);have pl:z-1=1/(r-1):=(by rw[F];field_simp[h4.ne'];ring);have R:1-z=-1/(r-1):=(by rw[F];field_simp[h4.ne'];ring);set A:O:=∫x,‖f x‖^z ∂a with pb;have pk:0<=A:=iN λ x=>c7 (P _) _
 by_cases hA0:A=0
 ·have p5:(λ x=>‖f x‖^z) =ᵐ[a] 0:=(bI (λ x=>c7 (P _) _) b).mp hA0
  have hk:f =ᵐ[a] 0:=by
   filter_upwards[p5]with x hx;simp only[dz] at hx ⊢
   by_contra hne
   have pq:0<‖f x‖:=norm_pos_iff.mpr hne;exact (aI pq z).ne' hx
  have hu:D f a:=(integrable_zero h V a).congr hk.symm;have pw:∀ᵐ x ∂a,‖T f x‖=0:=by
   filter_upwards[j f hu d]with x hx;have pf:∫y,‖f y‖ ∂a=0:=by
    rw[bq (hk.mono λ y hy=>show ‖f y‖=(0:O) by simp[hy])]
    exact bC _ _
   rw[pf,dZ] at hx;exact le_antisymm hx (P _)
  have pe:∫⁻ x,e (‖T f x‖^r) ∂a=0:=(by rw[bb (hz.norm.aE.pC r |>.ennreal_ofReal)];filter_upwards[pw]with x hx;simp[hx,aN hi.ne']);rw[pe];exact bot_le
 have hc:0<A:=cj pk (Ne.symm hA0);rw[w4 a (λ x=>P _) hz.norm.aE hi];let c:O->O:=λ t=>(2*M*A/t)^(r-1);have p8:∀{t:O},0<t->0<c t:=λ {t} ht=>aI X _;have p7:∀{t:O},0<t->(c t)^(1-z)*A=t/(2*M):=by
  intro t ht;have ph:0<2*M*A/t:=X;dsimp only[c];rw[<- rpow_mul ph.le,R];have hv:(r-1)*(-1/(r-1))=-1:=by field_simp[h4.ne']
  rw[hv,rpow_neg_one,inv_div];field_simp[q.ne',hc.ne',ht.ne']
 have ha:∀t∈Ioi (0:O),a {x | t<‖T f x‖}<=e (4/t^2) *∫⁻ x,(if ‖f x‖<=c t then e (‖f x‖^2) else 0) ∂a:=by
  intro t ht;have E:0<t:=ht;have w:0<c t:=p8 E;let N:=h0.mk f;have hb:SM N:=h0.stronglyMeasurable_mk;have I:f =ᵐ[a] N:=h0.ae_eq_mk;let S:Set h:={x | c t<‖N x‖};have hS:Ms S:=cX mC hb.norm.measurable;let f₁:h->V:=λ x=>if x∈S then f x else 0;let f₂:h->V:=λ x=>if x∈S then 0 else f x;have hl:f=f₁+f₂:=(by ext x;simp only[dx,f₁,f₂];split_ifs <;> simp);have hs:AS f₁ a:=(by refine (h0.indicator hS).congr ?_;exact oF λ x=>by simp[f₁,Set.indicator])
  have hf:AS f₂ a:=(by refine (h0.indicator hS.compl).congr ?_;exact oF λ x=>by simp[f₂,Set.indicator])
  have h6:∀ᵐ x ∂a,‖f₁ x‖<=(c t)^(1-z)*‖f x‖^z:=by
   filter_upwards[I]with x hx;simp only[f₁,S,d7,<- hx];split_ifs with he
   ·have pc:1<=(‖f x‖/c t)^(z-1):=one_le_rpow (by rw[one_le_div w];exact he.le) K
    have C:0<‖f x‖:=w.trans he;rw[div_rpow C.le w.le,one_le_div (aI w _)] at pc;have hj:=aw pc (c7 w.le (1-z));rw[<- rpow_add w,show (1-z)+(z-1)=0 by ring,rpow_zero] at hj
    have ho:=aw hj C.le;rw[dW] at ho
    calc
     ‖f x‖<=‖f x‖*((c t)^(1-z)*‖f x‖^(z-1)):=ho
     _=(c t)^(1-z)*(‖f x‖^(1:O)*‖f x‖^(z-1)):=(by rw[rpow_one];ring)
     _=(c t)^(1-z)*‖f x‖^z:=(by rw[<- rpow_add C,show (1:O)+(z-1)=z by ring])
   ·rw[nZ];exact mN (c7 w.le _) (c7 (P _) _)
  have h5:D f₁ a:=(b.const_mul ((c t)^(1-z))).mono' hs h6;have h7:M*∫y,‖f₁ y‖ ∂a<=t/2:=by
   have hq:∫y,‖f₁ y‖ ∂a<=(c t)^(1-z)*A:=by
    calc
     ∫y,‖f₁ y‖ ∂a<=∫y,(c t)^(1-z)*‖f y‖^z ∂a:=bs h5.norm (b.const_mul _) h6
     _=(c t)^(1-z)*A:=bz _ _
   calc
    M*∫y,‖f₁ y‖ ∂a<=M*((c t)^(1-z)*A):=aw hq q.le
    _=M*(t/(2*M)):=by rw[p7 E]
    _=t/2:=by field_simp[q.ne']
  have hh:∀ᵐ x ∂a,‖f₂ x‖^2<=(c t)^(2-z)*‖f x‖^z:=by
   filter_upwards[I]with x hx;simp only[f₂,S,d7,<- hx];split_ifs with he
   ·rw[nZ,dT U]
    exact mN (c7 w.le _) (c7 (P _) _)
   ·push Not at he
    by_cases hfx0:‖f x‖=0
    ·rw[hfx0,dT U,aN K,dZ]
    ·have C:0<‖f x‖:=cj (P _) (Ne.symm hfx0)
     have hn:‖f x‖^(2-z)<=(c t)^(2-z):=rpow_le_rpow C.le he K
     calc
      ‖f x‖^2=‖f x‖^(2:O):=(rpow_natCast _ 2).symm
      _=‖f x‖^(2-z)*‖f x‖^z:=(by rw[<- rpow_add C,show (2-z)+z=2 by ring])
      _<=(c t)^(2-z)*‖f x‖^z:=ax hn (c7 C.le _)
  have pg:D (λ x=>‖f₂ x‖^2) a:=by
   refine (b.const_mul ((c t)^(2-z))).mono' ?_ ?_
   ·exact (hf.norm.pow 2)
   ·filter_upwards[hh]with x hx
    rw[rNN' (sN _)];exact hx
  have h9:MemLp f₁ 2 a:=(by refine (d.indicator hS).ae_eq ?_;exact oF λ x=>by simp[f₁,Set.indicator])
  have h8:MemLp f₂ 2 a:=(by refine (d.indicator hS.compl).ae_eq ?_;exact oF λ x=>by simp[f₂,Set.indicator])
  have hw:∀ᵐ x ∂a,t<‖T f x‖->(t/2)^2<=‖T f₂ x‖^2:=(by filter_upwards[n f₁ f₂ h9 h8,j f₁ h5 h9]with x pt pv he;rw[<- hl] at pt;have py:‖T f₁ x‖<=t/2:=pv.trans h7;have pu:t/2<=‖T f₂ x‖:=K;exact ay K pu 2);have p2:a {x | t<‖T f x‖}<=a {x | e ((t/2)^2)<=e (‖T f₂ x‖^2)}:=(by apply measure_mono_ae;filter_upwards[hw]with x hx he;exact ai (hx he));have hp:e ((t/2)^2) *a {x | e ((t/2)^2)<=e (‖T f₂ x‖^2)}<=∫⁻ x,e (‖T f₂ x‖^2) ∂a:=mul_meas_ge_le_lintegral₀ ((m f₂ hf).norm.pow 2 |>.aE.ennreal_ofReal) _;have px:e (4/t^2)*e ((t/2)^2)=1:=by
   rw[<- af X];have j:(4/t^2)*(t/2)^2=1:=by field_simp[E.ne'];norm_num
   rw[j,aQ]
  have p3:a {x | t<‖T f x‖}<=e (4/t^2)*∫⁻ x,e (‖f₂ x‖^2) ∂a:=by
   calc
    a {x | t<‖T f x‖}
     <= a {x | e ((t/2)^2)<=e (‖T f₂ x‖^2)}:=p2
    _=1*a {x | e ((t/2)^2)<=e (‖T f₂ x‖^2)}:=(dX _).symm
    _=e (4/t^2)*(e ((t/2)^2) *a {x | e ((t/2)^2)<=e (‖T f₂ x‖^2)}):=(by rw[<- dQ,px])
    _<=e (4/t^2)*∫⁻ x,e (‖T f₂ x‖^2) ∂a:=mM' ch hp
    _<=e (4/t^2)*∫⁻ x,e (‖f₂ x‖^2) ∂a:=mM' ch (k f₂ h8)
  refine p3.trans (mM' ch (ck (ej ?_)));filter_upwards[I]with x hx;simp only[f₂,S,d7,<- hx]
  by_cases h3:‖f x‖<=c t
  ·rw[cJ (not_lt.mpr h3),cH h3]
  ·rw[cH (lt_of_not_ge h3),cJ h3,nZ,dT U,an]
 let N:=h0.mk f;have hb:SM N:=h0.stronglyMeasurable_mk;have I:f =ᵐ[a] N:=h0.ae_eq_mk;have p1:∫⁻ t in Ioi (0:O),a {x | t<‖T f x‖}*e (r*t^(r-1))<=∫⁻ t in Ioi (0:O),∫⁻ x,(if ‖N x‖<=c t then e (4*r*t^(r-3)*‖N x‖^2) else 0) ∂a:=by
  refine bf cU (oF λ t ht=>?_);have E:0<t:=ht;have hm:=ha t ht;have hj:a {x | t<‖T f x‖}*e (r*t^(r-1))<=(e (4/t^2) *∫⁻ x,(if ‖f x‖<=c t then e (‖f x‖^2) else 0) ∂a) *e (r*t^(r-1)):=by gcongr
  refine hj.trans_eq ?_;rw[dR (e (4/t^2)),dQ,<- af X,dR _ (e _),<- b2 _ _ am];refine ej ?_;filter_upwards[I]with x hx;rw[hx];split_ifs
  ·rw[<- af X]
   congr 1;have hn:t^(r-1)/t^2=t^(r-3):=(by rw[<- rpow_natCast t 2,<- rpow_sub E];congr 1;ring)
   calc
    (4/t^2*(r*t^(r-1)))*‖N x‖^2
     = 4*r*(t^(r-1)/t^2)*‖N x‖^2:=R0
    _=4*r*t^(r-3)*‖N x‖^2:=by rw[hn]
  ·simp
 refine p1.trans ?_;have hd:Mb (λ p:O × h=>if ‖N p.2‖<=c p.1 then e (4*r*p.1^(r-3)*‖N p.2‖^2) else 0):=(by have ps:Mb c:=((mC.div dn).pC (r-1));have pn:Ms {p:O × h | ‖N p.2‖<=c p.1}:=cW (hb.norm.measurable.comp dm) (ps.comp dl);have pm:Mb (λ p:O × h=>e (4*r*p.1^(r-3)*‖N p.2‖^2)):=(((mC.mul (dl.pC (r-3))).mul ((hb.norm.measurable.comp dm).pC 2))).ennreal_ofReal;exact pm.ite pn mC);rw[ba hd.aE];have p4:∀x:h,∫⁻ t in Ioi (0:O),(if ‖N x‖<=c t then e (4*r*t^(r-3)*‖N x‖^2) else 0)=e (4*r/(r-2)*(2*M*A)^(r-2)*‖N x‖^z):=by
  intro x
  by_cases hx0:‖N x‖=0
  ·simp[hx0,aN (K:z≠0)]
  have v:0<‖N x‖:=cj (P _) (Ne.symm hx0);set B:O:=2*M*A*‖N x‖^(1-z) with pa;have p9:0<B:=X;have pr:∀t∈Ioi (0:O),(‖N x‖<=c t↔t<=B):=by
   intro t ht;have E:0<t:=ht;dsimp only[c,B];constructor
   ·intro h3
    have j:=rpow_le_rpow v.le h3 (inv_nonneg.mpr h4.le);rw[<- rpow_mul X,mIC h4.ne',rpow_one] at j;rw[lDI E] at j;have k:=ax j (c7 v.le (-1/(r-1)));rw[mul_right_comm,<- rpow_add v,show (r-1)⁻¹+-1/(r-1)=0 by field_simp[h4.ne'];ring,rpow_zero,dX] at k
    simpa[R] using k
   ·intro h3
    have j:‖N x‖^(1/(r-1))<=2*M*A/t:=by
     rw[lDI E];have k:=ax h3 (c7 v.le (1/(r-1)));rw[dQ,<- rpow_add v,R,
      show -1/(r-1)+1/(r-1)=0 by ring,rpow_zero,dW] at k
     linarith[dR t (‖N x‖^(1/(r-1)))]
    have k:=rpow_le_rpow (c7 v.le _) j h4.le;rw[<- rpow_mul v.le,cD h4.ne',rpow_one] at k;exact k
  have p6:∫⁻ t in Ioi (0:O),(if ‖N x‖<=c t then e (4*r*t^(r-3)*‖N x‖^2) else 0)=e (4*r*‖N x‖^2) *∫⁻ t in Ioi (0:O),(if t<=B then e (t^(r-3)) else 0):=by
   rw[<- b2 _ _ am];refine bg cU λ t ht=>?_;simp only[pr t ht]
   by_cases h3:t<=B
   ·rw[cH h3,cH h3,<- af X]
    congr 1;ring
   ·rw[cJ h3,cJ h3,dZ]
  rw[p6,wF s p9.le,<- af X];congr 1;rw[pa,mul_rpow X (c7 v.le _),<- rpow_mul v.le];have hv:2+(1-z)*(r-2)=z:=(by rw[F];field_simp[h4.ne'];ring)
  calc
   4*r*‖N x‖^2*((2*M*A)^(r-2)*‖N x‖^((1-z)*(r-2))/(r-2))
    = 4*r/(r-2)*(2*M*A)^(r-2) *(‖N x‖^2*‖N x‖^((1-z)*(r-2))):=R0
   _=4*r/(r-2)*(2*M*A)^(r-2)*‖N x‖^z:=(by rw[<- rpow_natCast ‖N x‖ 2,<- rpow_add v,show ((2:ℕ):O)+(1-z)*(r-2)=z by norm_num;exact hv])
 simp_rw[p4];have hg:∫⁻ x,e (4*r/(r-2)*(2*M*A)^(r-2)*‖N x‖^z) ∂a=e (4*r/(r-2)*(2*M*A)^(r-2)) *∫⁻ x,e (‖f x‖^z) ∂a:=(by rw[<- b2 _ _ am];refine ej ?_;filter_upwards[I]with x hx;rw[hx,<- af X]);rw[hg,<- av b (oF λ x=>c7 (P _) _),<- pb,<- af X];refine ck (ep e ?_);rw[mul_rpow X hc.le,mul_rpow U q.le];have pj:A^(r-2)*A=A^(r-1):=by
  calc
   A^(r-2)*A=A^(r-2)*A^(1:O):=by rw[rpow_one]
   _=A^((r-2)+1):=(rpow_add hc _ _).symm
   _=A^(r-1):=by congr 1;ring
 calc
  4*r/(r-2)*(2^(r-2)*M^(r-2)*A^(r-2))*A
   = 4*r*2^(r-2)/(r-2)*M^(r-2)*(A^(r-2)*A):=R0
  _=4*r*2^(r-2)/(r-2)*M^(r-2)*A^(r-1):=by rw[pj]
end RealInterpolation
section HardyLittlewoodSobolev1D
def qt (a:O) (g:O->EE) (t:O):EE:=
 ∫⁻ s,e (|t-s|^(-a))*g s
lemma wY (a:O) {g:O->EE} (b:Mb g):Mb (qt a g):=by unfold qt;have c:Mb (λ p:O × O=>e (|p.1-p.2|^(-a))*g p.2):=((((dl.sub dm).abs.pC (-a)).ennreal_ofReal).mul (b.comp dm));exact c.lintegral_prod_right'
lemma wq {a R:O} (c:0<a) (d:a<1) (b:0<R):∫⁻ u:O,(if |u|<=R then e (|u|^(-a)) else 0)=e (2/(1-a)*R^(1-a)):=by
 have m:∀u:O,(if |u|<=R then e (|u|^(-a)) else 0)=(Icc (-R) R).indicator (λ u=>e (|u|^(-a))) u:=λ u=>(by simp[Set.indicator,abs_le]);simp_rw[m];rw[b9 cS];have j:∫⁻ u in Icc (-R) R,e (|u|^(-a))=(∫⁻ u in Ioc (-R) 0,e (|u|^(-a))) +(∫⁻ u in Ioc 0 R,e (|u|^(-a))):=(by rw[eg Ioc_ae_eq_Icc.symm,<- lintegral_union cT (Ioc_disjoint_Ioc_of_le ch),Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr b.le) b.le]);rw[j];have f:∫⁻ u in Ioc (0:O) R,e (|u|^(-a))=e (R^(1-a)/(1-a)):=(by have k:∫⁻ u in Ioc (0:O) R,e (|u|^(-a))=∫⁻ u in Ioc (0:O) R,e (u^(-a)):=bg cT λ u hu=>(by rw[ca hu.1]);rw[k];have n:IntervalIntegrable (λ u:O=>u^(-a)) Y 0 R:=e5 K;rw[<- av n.1 (d9 cT λ u hu=>c7 hu.1.le _)];congr 1;rw[<- e2 b.le,integral_rpow (Or.inl K)];rw[(R0:-a+1=1-a),aN K,cQ]);have g:∫⁻ u in Ioc (-R) 0,e (|u|^(-a))=∫⁻ u in Ioc (0:O) R,e (|u|^(-a)):=by
  have q:∫⁻ u in Ioc (-R) 0,e (|u|^(-a))=∫⁻ u in Ioo (-R) 0,e (|u|^(-a)):=(by rw[eg (Ioo_ae_eq_Ioc (μ:=(Y:Me O))).symm]);have p:∫⁻ u in Ioc (0:O) R,e (|u|^(-a))=∫⁻ u in Ioo (0:O) R,e (|u|^(-a)):=(by rw[eg (Ioo_ae_eq_Ioc (μ:=(Y:Me O))).symm]);rw[q,p,<- b9 measurableSet_Ioo,<- b9 measurableSet_Ioo,<- lintegral_neg_eq_self];refine b5 λ u=>?_;simp only[Set.indicator,Set.mem_Ioo,abs_neg]
  by_cases h:0<u/\u<R
  ·rw[cH ⟨K,K⟩,cH h]
  ·have r:¬(-R < -u/\-u<0):=λ ⟨ha,hb⟩=>h ⟨K,K⟩
   rw[cJ r,cJ h]
 rw[g,f,<- ag X X];congr 1;ring
lemma xL {a R:O} (c:1<a) (b:0<R):∫⁻ u:O,(if R < |u| then e (|u|^(-a)) else 0)=e (2/(a-1)*R^(1-a)):=by
 have f:∀u:O,(if R < |u| then e (|u|^(-a)) else 0)=(Iio (-R) ∪ Ioi R).indicator (λ u=>e (|u|^(-a))) u:=λ u=>by
  simp only[Set.indicator,Set.mem_union,Set.mem_Iio,Set.mem_Ioi,lt_abs]
  by_cases h:R<u\/R < -u
  ·have m:u < -R\/R<u:=by rcases h with p | n;exact Or.inr p;exact Or.inl K
   rw[cH h,cH m]
  ·have m:¬(u < -R\/R<u):=by
    rintro (p | n)
    ·exact h (Or.inr K)
    ·exact h (Or.inl n)
   rw[cJ h,cJ m]
 simp_rw[f];rw[b9 (measurableSet_Iio.union cU),lintegral_union cU (Set.disjoint_left.mpr λ u hu1 hu2=>by simp only[Set.mem_Iio,Set.mem_Ioi] at hu1 hu2;linarith)];have g:∫⁻ u in Ioi R,e (|u|^(-a))=e (R^(1-a)/(a-1)):=(by have d:∫⁻ u in Ioi R,e (|u|^(-a))=∫⁻ u in Ioi R,e (u^(-a)):=bg cU λ u hu=>(by rw[ca (b.trans hu)]);rw[d];have k:iO (λ u:O=>u^(-a)) (Ioi R) Y:=integrableOn_Ioi_rpow_of_lt K b;rw[<- av k (d9 cU λ u hu=>c7 (b.trans hu).le _)];congr 1;rw[integral_Ioi_rpow_of_lt K b];rw[(R0:-a+1=1-a)];field_simp[(K:a-1≠0),(K:1-a≠0)];ring);have j:∫⁻ u in Iio (-R),e (|u|^(-a))=∫⁻ u in Ioi R,e (|u|^(-a)):=by
  rw[<- b9 measurableSet_Iio,<- b9 cU,<- lintegral_neg_eq_self];refine b5 λ u=>?_;simp only[Set.indicator,Set.mem_Iio,Set.mem_Ioi,abs_neg]
  by_cases h:R<u
  ·rw[cH K,cH h]
  ·rw[cJ K,cJ h]
 rw[j,g,<- ag X X];congr 1;ring
lemma wI {K g:O->EE} (a:Mb K) (b:Mb g) {p:O} (c:1<=p):∫⁻ t,(∫⁻ s,K (t-s)*g s)^p<=(∫⁻ u,K u)^p*∫⁻ s,(g s)^p:=by
 by_cases hp1:p=1
 ·subst hp1
  simp only[eR1'];have E:Mb (λ p:O × O=>K (p.1-p.2)*g p.2):=(a.comp (dl.sub dm)).mul (b.comp dm);rw[ba E.aE];have f:∀s:O,∫⁻ t,K (t-s)*g s=(∫⁻ u,K u)*g s:=λ s=>(by have k:Mb (λ t:O=>K (t-s)):=a.comp (dn.sub mC);rw[lintegral_mul_const _ k,lintegral_sub_right_eq_self K s]);simp_rw[f];rw[lCM' _ b]
 have v:1<p:=cj c (Ne.symm hp1);set h:O:=p/(p-1);have d:p.HolderConjugate h:=eD.mpr ⟨v,by
  dsimp only[h];field_simp[(l0:p-1≠0)];ring⟩
 have r:∀t:O,(∫⁻ s,K (t-s)*g s)^p<=(∫⁻ u,K u)^(p-1)*∫⁻ s,K (t-s)*(g s)^p:=by
  intro t;have n:∀s:O,K (t-s)*g s=(K (t-s)^(1/h))*(K (t-s)^(1/p)*g s):=λ s=>by
   rw[<- dQ];congr 1;have j:0<h:=d.symm.pos;have m:K (t-s)^(1/h+1/p)=K (t-s)^(1/h)*K (t-s)^(1/p):=aS (x:=K (t-s)) (1/h) (1/p) X X;rw[<- m,show 1/h+1/p=1 by
     rw[add_comm,one_div,one_div];exact d.inv_add_inv_eq_one,
    eR1']
  simp_rw[n];have C:AM (λ s=>K (t-s)^(1/h)) Y:=((a.comp (mC.sub dn)).pC _).aE;have A:AM (λ s=>K (t-s)^(1/p)*g s) Y:=(((a.comp (mC.sub dn)).pC _).mul b).aE;have F:=aY Y d.symm C A;have y:=eL F (l0: 0<=p);rw[eM _ _ l0] at y;have M:((∫⁻ s,(K (t-s)^(1/h))^h)^(1/h))^p=(∫⁻ u,K u)^(p-1):=(by have j:0<h:=d.symm.pos;have w:h≠0:=j.ne';have z:∀s,(K (t-s)^(1/h))^h=K (t-s):=λ s=>(by rw[<- aP,cD w,eR1']);simp_rw[z];rw[lintegral_sub_left_eq_self K t,<- aP];congr 1;dsimp only[h];field_simp[(l0:p-1≠0),(l0:p≠0)]);have I:((∫⁻ s,(K (t-s)^(1/p)*g s)^p)^(1/p))^p=∫⁻ s,K (t-s)*(g s)^p:=(by rw[<- aP,cD l0,eR1'];refine b5 λ s=>?_;rw[eM _ _ l0,<- aP,cD l0,eR1']);rw[M,I] at y;exact y
 calc
  ∫⁻ t,(∫⁻ s,K (t-s)*g s)^p
   <= ∫⁻ t,(∫⁻ u,K u)^(p-1)*∫⁻ s,K (t-s)*(g s)^p:=b7 r
  _=(∫⁻ u,K u)^(p-1)*∫⁻ t,∫⁻ s,K (t-s)*(g s)^p:=by
    rw[lCM' _]
    exact ((a.comp (dl.sub dm)).mul ((b.pC p).comp dm)).lintegral_prod_right'
  _=(∫⁻ u,K u)^(p-1)*((∫⁻ u,K u)*∫⁻ s,(g s)^p):=by
    congr 1
    have E:Mb (λ q:O × O=>K (q.1-q.2)*(g q.2)^p):=(a.comp (dl.sub dm)).mul ((b.pC p).comp dm)
    rw[ba E.aE]
    have f:∀s:O,∫⁻ t,K (t-s)*(g s)^p=(∫⁻ u,K u)*(g s)^p:=λ s=>by
     have k:Mb (λ t:O=>K (t-s)):=a.comp (dn.sub mC)
     rw[lintegral_mul_const _ k,lintegral_sub_right_eq_self K s]
    simp_rw[f]
    rw[lCM' _ (b.pC p)]
  _=(∫⁻ u,K u)^p*∫⁻ s,(g s)^p:=by
    rw[<- dQ]
    congr 1
    have m:(∫⁻ u,K u)^((p-1)+1)=(∫⁻ u,K u)^(p-1)*(∫⁻ u,K u)^(1:O):=aS (x:=∫⁻ u,K u) (p-1) 1 l0 zero_le_one
    rw[show (∫⁻ u,K u)^p=(∫⁻ u,K u)^((p-1)+1) by rw[cM],m,eR1']
lemma yi {q:O} (hq:2<q) {g:O->EE} (d:Mb g) {M:O} (f:0<M) (c:∫⁻ s,g s<=e M) {a:O} (b:0<a):Y {t:O | e a<qt (2/q) g t}<=e (4*2^(q/2-1)/(1-2/q)*(M/a)^(q/2)):=by
 set n:O:=2/q with j;have S:0<n:=X;have N:n<1:=(by rw[j,div_lt_one K];linarith);set R:O:=(2*M/a)^(q/2) with w;have v:0<R:=X;let h:O->EE:=λ u=>if |u|<=R then e (|u|^(-n)) else 0;let m:O->EE:=λ u=>if R < |u| then e (|u|^(-n)) else 0;have k:Mb h:=(dn.abs.pC (-n) |>.ennreal_ofReal).ite (cW dn.abs mC) mC;have E:∀t:O,qt n g t=(∫⁻ s,h (t-s)*g s)+(∫⁻ s,m (t-s)*g s):=by
  intro t;have h2:Mb (λ s:O=>h (t-s)*g s):=(k.comp (mC.sub dn)).mul d;rw[qt,<- lintegral_add_left h2];refine b5 λ s=>?_;simp only[h,m]
  by_cases hle:|t-s|<=R
  ·rw[cH hle,cJ (not_lt.mpr hle),dY,dU]
  ·rw[cJ hle,cH (lt_of_not_ge hle),dY,dV]
 have F:∀t:O,∫⁻ s,m (t-s)*g s<=e (a/2):=by
  intro t;have y:∀s,m (t-s)<=e (R^(-n)):=λ s=>by
   simp only[m];split_ifs with h3
   ·exact ai (rpow_le_rpow_of_nonpos v h3.le K)
   ·exact bot_le
  calc
   ∫⁻ s,m (t-s)*g s
    <= ∫⁻ s,e (R^(-n))*g s:=b7 λ s=>mM' (y s) ch
   _=e (R^(-n))*∫⁻ s,g s:=lCM' _ d
   _<=e (R^(-n))*e M:=mM' ch c
   _=e (R^(-n)*M):=(af).symm
   _=e (a/2):=by
     congr 1
     rw[w,<- rpow_mul X,j]
     have C:q/2*-(2/q)=-1:=(by field_simp[(K:q≠0)]);rw[C,rpow_neg_one,inv_div]
     field_simp[f.ne',b.ne']
 have x:{t:O | e a<qt n g t} ⊆
   {t:O | e (a/2)<=∫⁻ s,h (t-s)*g s}:=by
  intro t ht;simp only[d7] at ht ⊢;rw[E t] at ht
  by_contra hlt
  push Not at hlt;have I:(∫⁻ s,h (t-s)*g s)+(∫⁻ s,m (t-s)*g s)<=e (a/2)+e (a/2):=bJ hlt.le (F t);rw[<- ag X X,add_halves] at I;exact not_le.mpr ht I
 have A:Mb (λ t=>∫⁻ s,h (t-s)*g s):=((k.comp (dl.sub dm)).mul (d.comp dm)).lintegral_prod_right';have z:=mul_meas_ge_le_lintegral₀ (μ:=Y) A.aE (e (a/2));have r:=wI k d ch;simp only[eR1'] at r;have p:∫⁻ u,h u=e (2/(1-n)*R^(1-n)):=wq S N v;have h0:e (2/a)*e (a/2)=1:=by
  rw[<- af X];have h1:2/a*(a/2)=1:=by field_simp[b.ne']
  rw[h1,aQ]
 calc
  Y {t:O | e a<qt n g t}
   <= Y {t:O | e (a/2)<=∫⁻ s,h (t-s)*g s}:=measure_mono x
  _=e (2/a)*(e (a/2) *Y {t:O | e (a/2)<=∫⁻ s,h (t-s)*g s}):=(by rw[<- dQ,h0,dX])
  _<=e (2/a)*∫⁻ t,∫⁻ s,h (t-s)*g s:=mM' ch z
  _<=e (2/a)*((∫⁻ u,h u)*∫⁻ s,g s):=mM' ch r
  _<=e (2/a)*(e (2/(1-n)*R^(1-n))*e M):=(by rw[p];exact mM' ch (mM' ch c))
  _=e (4*2^(q/2-1)/(1-n)*(M/a)^(q/2)):=by
     rw[<- af X,<- af X]
     congr 1
     rw[w,<- rpow_mul X,j]
     have C:q/2*(1-2/q)=q/2-1:=(by field_simp[(K:q≠0)]);rw[C,mul_div_assoc,mul_rpow U X]
     have T:(M/a)^(q/2-1)*(M/a)=(M/a)^(q/2):=by
      calc
       (M/a)^(q/2-1)*(M/a)
        = (M/a)^(q/2-1)*(M/a)^(1:O):=by rw[rpow_one]
       _=(M/a)^(q/2):=by rw[<- rpow_add X,cM]
     calc
      2/a*(2/(1-2/q)*(2^(q/2-1)*(M/a)^(q/2-1))*M)
       = 4*2^(q/2-1)/(1-2/q)*((M/a)^(q/2-1)*(M/a)):=R0
      _=4*2^(q/2-1)/(1-2/q)*(M/a)^(q/2):=by rw[T]
lemma vu {d:Type*} [a6 d] (μ:Me d) [SigmaFinite μ] {F:d->EE} (f:Mb F) {q:O} (b:0<q):∫⁻ x,(F x)^q ∂μ=∫⁻ a in Ioi (0:O),μ {x | e a<F x} *e (q*a^(q-1)):=by
 have t:∀y:EE,y^q=∫⁻ lam in Ioi (0:O),(if e lam<y then e (q*lam^(q-1)) else 0):=by
  intro y;rcases eq_or_ne y ⊤ with rfl | r
  ·rw[aX b]
   have N:∀lam∈Ioi (0:O),(if e lam<(⊤:EE) then e (q*lam^(q-1)) else 0)=e (q*lam^(q-1)):=λ lam _=>cH ofReal_lt_top;rw[bg cU N];symm;rw[eq_top_iff];refine le_of_forall_lt λ c hc=>?_;rcases lt_or_ge c ⊤ with w | _
   ·set B:O:=(c.toReal+1)^(1/q)+1
    have j:0<B:=X;have S:∫⁻ lam in Ioc (0:O) B,e (q*lam^(q-1))<=∫⁻ lam in Ioi (0:O),e (q*lam^(q-1)):=b4 Ioc_subset_Ioi_self;have m:IntervalIntegrable (λ s:O=>q*s^(q-1)) Y 0 B:=(e5 K).const_mul q;have k:∫⁻ lam in Ioc (0:O) B,e (q*lam^(q-1))=e (B^q):=(by rw[<- av m.1 (d9 cT λ s hs=>mN b.le (c7 hs.1.le _))];congr 1;rw[<- e2 j.le,e7,integral_rpow (Or.inl K),cM,aN b.ne',cQ];field_simp[b.ne']);have R:c<e (B^q):=by
     rw[<- ap w.ne];apply ak (aI j q) |>.mpr;have T:(c.toReal+1)^(1/q)<B:=by dsimp [B];linarith
     have h2:c.toReal+1<B^q:=by
      calc
       c.toReal+1=((c.toReal+1)^(1/q))^q:=(by rw[<- rpow_mul X,cD b.ne',rpow_one])
       _<B^q:=rpow_lt_rpow X T b
     linarith
    exact R.trans_le (k ▸ S)
   ·exact False.elim (not_lt.mpr (le_refl ⊤) (ci (by assumption) hc))
  ·set a:O:=y.toReal
   have n:0<=a:=toReal_nonneg;have z:y=e a:=(ap r).symm;rw[z,ah n b.le];have C:∀lam∈Ioi (0:O),(if e lam<e a then e (q*lam^(q-1)) else 0)=(Iio a).indicator (λ lam=>e (q*lam^(q-1))) lam:=λ lam hlam=>by
    simp only[Set.indicator,Set.mem_Iio];have M:e lam<e a↔lam<a:=by
     constructor
     ·intro h
      by_contra hge
      push Not at hge;exact not_le.mpr h (ai hge)
     ·intro h
      exact (ak (lt_trans hlam h)).mpr h
    simp only[M]
   rw[bg cU C,b9 measurableSet_Iio,eh measurableSet_Iio];have v:Iio a ∩ Ioi (0:O)=Ioo 0 a:=Set.inter_comm _ _;rw[v,eg (Ioo_ae_eq_Ioc (μ:=(Y:Me O)))];have m:IntervalIntegrable (λ s:O=>q*s^(q-1)) Y 0 a:=(e5 K).const_mul q;rw[<- av m.1 (d9 cT λ s hs=>mN b.le (c7 hs.1.le _))];congr 1;rw[<- e2 n,e7,integral_rpow (Or.inl K),cM,aN b.ne',cQ];field_simp[b.ne']
 have g:Mb (λ p:d × O=>if e p.2<F p.1 then e (q*p.2^(q-1)) else 0):=(by have E:Ms {p:d × O | e p.2<F p.1}:=cX (ENNReal.measurable_ofReal.comp dm) (f.comp dl);have k:Mb (λ p:d × O=>e (q*p.2^(q-1))):=((mC.mul (dm.pC (q-1))).ennreal_ofReal);exact k.ite E mC)
 calc
  ∫⁻ x,(F x)^q ∂μ
   = ∫⁻ x,(∫⁻ lam in Ioi (0:O),if e lam<F x then e (q*lam^(q-1)) else 0) ∂μ:=b5 λ x=>t (F x)
  _=∫⁻ lam in Ioi (0:O),(∫⁻ x,(if e lam<F x then e (q*lam^(q-1)) else 0) ∂μ):=ba (μ:=μ) (ν:=vR (Ioi (0:O))) g.aE
  _=∫⁻ lam in Ioi (0:O),μ {x | e lam<F x} *e (q*lam^(q-1)):=by
     refine bg cU λ lam _=>?_
     have A:Ms {x:d | e lam<F x}:=cX mC f
     have I:∀x:d,(if e lam<F x then e (q*lam^(q-1)) else 0) =
       {x:d | e lam<F x}.indicator (λ _=>e (q*lam^(q-1))) x:=λ x=>by
      simp[Set.indicator]
     simp_rw[I]
     rw[b9 A,setLIntegral_const,dR]
lemma yl {q:O} (hq:2<q) {g:O->EE} (d:Mb g) {M:O} (f:0<M) (c:∫⁻ s,(g s)^(2*q/(2*q-3))<=e M) {a:O} (b:0<a):Y {t:O | e a<qt (2/q) g t}<=e ((2/(1-2/q))^(2*q/(2*q-3)) *6^(3*(2*q-4)/(2*q-3))*2^(2*q) *M^(2*q-3)/a^(2*q)):=by
 set v:O:=2/q with r;set h:O:=2*q/(2*q-3) with j;set k:O:=2*q/3 with p;have F:0<2*q-3:=K;have hm:0<v:=X;have hl:v<1:=(by rw[r,div_lt_one K];linarith);have w:1<h:=(by rw[j,one_lt_div F];linarith);have C:h.HolderConjugate k:=eD.mpr ⟨w,by
  rw[j,p];field_simp[F.ne',(K:q≠0)];ring⟩
 set N:O:=M^(1/h) with A;have z:0<N:=X;set R:O:=6^3*(2*N/a)^(2*q) with S;have y:0<R:=X;let n:O->EE:=λ u=>if |u|<=R then e (|u|^(-v)) else 0;let m:O->EE:=λ u=>if R < |u| then e (|u|^(-v)) else 0;have x:Mb n:=(dn.abs.pC (-v) |>.ennreal_ofReal).ite (cW dn.abs mC) mC;have h5:Mb m:=(dn.abs.pC (-v) |>.ennreal_ofReal).ite (cX mC dn.abs) mC;have h8:∀t:O,qt v g t=(∫⁻ s,n (t-s)*g s)+(∫⁻ s,m (t-s)*g s):=by
  intro t;have hp:Mb (λ s:O=>n (t-s)*g s):=(x.comp (mC.sub dn)).mul d;rw[qt,<- lintegral_add_left hp];refine b5 λ s=>?_;simp only[n,m]
  by_cases hle:|t-s|<=R
  ·rw[cH hle,cJ (not_lt.mpr hle),dY,dU]
  ·rw[cJ hle,cH (lt_of_not_ge hle),dY,dV]
 have E:∫⁻ u,(m u)^k=e (6*R^(-1/3:O)):=by
  have hn:∀u:O,(m u)^k=if R < |u| then e (|u|^(-(4/3:O))) else 0:=λ u=>by
   simp only[m];split_ifs with hu
   ·rw[ah (c7 (cb _) _) X,<- rpow_mul (cb _),r,p]
    congr 2;field_simp[(K:q≠0)];ring
   ·rw[er X]
  simp_rw[hn];rw[xL (U: (1:O)<4/3) y];congr 1;norm_num
 have ha:∀t:O,∫⁻ s,m (t-s)*g s<=e (a/2):=by
  intro t;have hb:Mb (λ s:O=>m (t-s)):=h5.comp (mC.sub dn);have hH:=aY Y C.symm hb.aE d.aE;have h9:∫⁻ s,(m (t-s))^k=∫⁻ u,(m u)^k:=lintegral_sub_left_eq_self (λ u=>(m u)^k) t;rw[h9,E] at hH
  calc
   ∫⁻ s,m (t-s)*g s
    <= (e (6*R^(-1/3:O)))^(1/k)*(∫⁻ s,(g s)^h)^(1/h):=hH
   _<=(e (6*R^(-1/3:O)))^(1/k)*(e M)^(1/h):=mM' ch (eL c X)
   _=e ((6*R^(-1/3:O))^(1/k)*N):=by
      rw[ah X X,ah f.le X,
       <- af X,A]
   _=e (a/2):=by
      congr 1
      have hc:6*R^(-1/3:O)=(2*N/a)^(-(2*q/3)):=by
       rw[S,mul_rpow X X,<- rpow_mul X]
       have h6:(6:O)*((6:O)^3)^(-1/3:O)=1:=by
        rw[<- rpow_natCast (6:O) 3,<- rpow_mul U]
        norm_num
       rw[<- dQ,h6,dX]
       congr 1;ring
      rw[hc,<- rpow_mul X]
      have hh:-(2*q/3)*(1/k)=-1:=(by rw[p];field_simp[(K:q≠0)])
      rw[hh,rpow_neg_one,inv_div]
      field_simp[z.ne',b.ne']
 have h2:{t:O | e a<qt v g t} ⊆
   {t:O | e ((a/2)^h)<=(∫⁻ s,n (t-s)*g s)^h}:=by
  intro t ht;simp only[d7] at ht ⊢;rw[h8 t] at ht;have hr:e (a/2)<=∫⁻ s,n (t-s)*g s:=by
   by_contra hlt
   push Not at hlt;have hf:(∫⁻ s,n (t-s)*g s)+(∫⁻ s,m (t-s)*g s)<=e (a/2)+e (a/2):=bJ hlt.le (ha t);rw[<- ag X X,add_halves] at hf;exact not_le.mpr ht hf
  rw[<- ah X X];exact eL hr X
 have h4:Mb (λ t=>(∫⁻ s,n (t-s)*g s)^h):=(((x.comp (dl.sub dm)).mul (d.comp dm)).lintegral_prod_right').pC h;have h3:=mul_meas_ge_le_lintegral₀ (μ:=Y) h4.aE (e ((a/2)^h));have h7:=wI x d w.le;have I:∫⁻ u,n u=e (2/(1-v)*R^(1-v)):=wq hm hl y;have ho:e ((2/a)^h)*e ((a/2)^h)=1:=by
  rw[<- af X,<- mul_rpow X X];have h1:2/a*(a/2)=1:=by field_simp[b.ne']
  rw[h1,one_rpow,aQ]
 calc
  Y {t:O | e a<qt v g t}
   <= Y {t:O | e ((a/2)^h)<=(∫⁻ s,n (t-s)*g s)^h}:=measure_mono h2
  _=e ((2/a)^h)*(e ((a/2)^h) *Y {t:O | e ((a/2)^h)<=(∫⁻ s,n (t-s)*g s)^h}):=(by rw[<- dQ,ho,dX])
  _<=e ((2/a)^h)*∫⁻ t,(∫⁻ s,n (t-s)*g s)^h:=mM' ch h3
  _<=e ((2/a)^h)*((∫⁻ u,n u)^h*∫⁻ s,(g s)^h):=mM' ch h7
  _<=e ((2/a)^h) *((e (2/(1-v)*R^(1-v)))^h*e M):=(by rw[I];exact mM' ch (mM' ch c))
  _=e ((2/(1-2/q))^h*6^(3*(2*q-4)/(2*q-3)) *2^(2*q)*M^(2*q-3)/a^(2*q)):=by
     rw[ah X X,
      <- af X,<- af X]
     congr 1
     have hs:1-v=(q-2)/q:=(by rw[r];field_simp[(K:q≠0)]);have T:(1-v)*h=(2*q-4)/(2*q-3):=(by rw[hs,j];field_simp[(K:q≠0),F.ne'];ring)
     have h0:h+2*q*((1-v)*h)=2*q:=(by rw[T,j];field_simp[F.ne'];ring)
     have hd:(R^(1-v))^h=6^(3*(2*q-4)/(2*q-3)) *(2*N/a)^(2*q*((1-v)*h)):=by
      rw[<- rpow_mul y.le,S,mul_rpow X X,
       <- rpow_natCast (6:O) 3,<- rpow_mul U,<- rpow_mul X,
       T]
      congr 2;ring
     rw[mul_rpow X X,hd,r]
     have hj:M=N^h:=(by rw[A,<- rpow_mul f.le,cD X,rpow_one])
     have he:N^(2*q)=M^(2*q-3):=by
      rw[A,<- rpow_mul f.le,j]
      congr 1;field_simp[(K:q≠0),F.ne']
     have hi:(2/a)^h*(2*N/a)^(2*q*((1-v)*h))*M=2^(2*q)*M^(2*q-3)/a^(2*q):=by
      have h1:(2/a)^h*M=(2*N/a)^h:=(by rw[hj,mul_div_right_comm,mul_rpow X z.le])
      calc
       (2/a)^h*(2*N/a)^(2*q*((1-v)*h))*M
        = ((2/a)^h*M)*(2*N/a)^(2*q*((1-v)*h)):=R0
       _=(2*N/a)^h*(2*N/a)^(2*q*((1-v)*h)):=by rw[h1]
       _=(2*N/a)^(h+2*q*((1-v)*h)):=(rpow_add X _ _).symm
       _=(2*N/a)^(2*q):=by rw[h0]
       _=2^(2*q)*N^(2*q)/a^(2*q):=(by rw[div_rpow X b.le,mul_rpow U z.le])
       _=2^(2*q)*M^(2*q-3)/a^(2*q):=by rw[he]
     have hk:1-2/q=1-v:=rfl
     calc
      (2/a)^h*((2/(1-2/q))^h *(6^(3*(2*q-4)/(2*q-3)) *(2*N/a)^(2*q*((1-v)*h)))*M)
       = (2/(1-2/q))^h*6^(3*(2*q-4)/(2*q-3)) *((2/a)^h*(2*N/a)^(2*q*((1-v)*h))*M):=R0
      _=(2/(1-2/q))^h*6^(3*(2*q-4)/(2*q-3)) *(2^(2*q)*M^(2*q-3)/a^(2*q)):=by rw[hi]
      _=(2/(1-2/q))^h*6^(3*(2*q-4)/(2*q-3)) *2^(2*q)*M^(2*q-3)/a^(2*q):=R0
lemma yr {q:O} (a:2<q):∃C:O,0<C/\∀g:O->O,Mb g->(∀s,0<=g s) -> D (λ s=>(g s)^(q/(q-1))) Y -> ∫⁻ t,(qt (2/q) (λ s=>e (g s)) t)^q<=e (C*(∫s,(g s)^(q/(q-1)))^(q-1)):=by
 set R:O:=2/q with hy;set p:O:=q/(q-1) with w;set f:O:=2*q/(2*q-3) with S;have M:0<q-1:=K;have uo:0<q-2:=K;have z:0<2*q-3:=K;have v:0<q:=K;have un:0<R:=X;have um:R<1:=(by rw[hy,div_lt_one v];linarith);have uh:1<p:=(by rw[w,one_lt_div M];linarith);have u8:p<f:=(by rw[w,S,div_lt_div_iff₀ M z];nlinarith);set K1:O:=4*2^(q/2-1)/(1-2/q)*2^(q/2);set K2:O:=(2/(1-2/q))^f*6^(3*(2*q-4)/(2*q-3))*2^(2*q)*2^(2*q);set C:O:=q*K1+(2*q-3)*K2;have ug:0<K1:=(by dsimp only[K1];positivity);have uf:0<K2:=(by dsimp only[K2];positivity);have pu:0<C:=(by dsimp only[C];positivity);refine ⟨C,pu,?_⟩;have u1:∀g:O->O,Mb g->(∀s,0<=g s) -> D (λ s=>(g s)^p) Y -> ∫s,(g s)^p=1 -> ∫⁻ t,(qt R (λ s=>e (g s)) t)^q<=e C:=by
  intro g hg k y pm;have pe:Mb (λ s=>e (g s)):=ENNReal.measurable_ofReal.comp hg;rw[vu Y (wY R pe) v];have py:∀b∈Ioi (0:O),Y {t:O | e b<qt R (λ s=>e (g s)) t}<=(e (K1*b^(1-q)) *∫⁻ s,(if b^(q-1)<g s then e (g s) else 0)) +(e (K2*b^(-1-q/(2*q-3)-(q-1))) *∫⁻ s,(if g s<=b^(q-1) then e ((g s)^f) else 0)):=by
   intro b m;have d:0<b:=m;set c:O:=b^(q-1) with hl;have F:0<c:=aI d _;let r:O->EE:=λ s=>if c<g s then e (g s) else 0;let n:O->EE:=λ s=>if c<g s then 0 else e (g s);have h0:Mb r:=pe.ite (cX mC hg) mC;have h8:Mb n:=mC.ite (cX mC hg) pe;have hp:∀t,qt R (λ s=>e (g s)) t=qt R r t+qt R n t:=λ t=>(by have u2:Mb (λ s=>e (|t-s|^(-R))*r s):=(((mC.sub dn).abs.pC (-R)).ennreal_ofReal).mul h0;rw[qt,qt,qt,<- lintegral_add_left u2];refine b5 λ s=>?_;simp only[r,n];split_ifs <;> simp);have ph:{t:O | e b<qt R (λ s=>e (g s)) t} ⊆
     {t:O | e (b/2)<qt R r t} ∪
     {t:O | e (b/2)<qt R n t}:=by
    intro t ht;simp only[Set.mem_union,d7] at ht ⊢;rw[hp t] at ht
    by_contra hnot
    push Not at hnot;have px:=bJ hnot.1 hnot.2;rw[<- ag X X,add_halves] at px;exact not_le.mpr ht px
   have hi:Y {t:O | e b<qt R (λ s=>e (g s)) t}<=Y {t:O | e (b/2)<qt R r t} +Y {t:O | e (b/2)<qt R n t}:=(measure_mono ph).trans (measure_union_le _ _);have p7:∀s,r s<=e (c^(1-p)*(g s)^p):=λ s=>by
    simp only[r];split_ifs with p4
    ·apply ai
     have j:0<g s:=F.trans p4;have h1:1<=(g s/c)^(p-1):=one_le_rpow (by rw[one_le_div F];exact p4.le) K;rw[div_rpow j.le F.le,one_le_div (aI F _)] at h1;have h2:=aw h1 (c7 F.le (1-p));rw[<- rpow_add F,show (1-p)+(p-1)=0 by ring,rpow_zero] at h2
     have h3:=aw h2 j.le;rw[dW] at h3
     calc
      g s<=g s*(c^(1-p)*(g s)^(p-1)):=h3
      _=c^(1-p)*((g s)^(1:O)*(g s)^(p-1)):=by rw[rpow_one];ring
      _=c^(1-p)*(g s)^p:=by rw[<- rpow_add j,show (1:O)+(p-1)=p by ring]
    ·exact bot_le
   have u6:c^(1-p)=b⁻¹:=by
    rw[hl,<- rpow_mul d.le,w];have pa:(q-1)*(1-q/(q-1))=-1:=by field_simp[M.ne'];ring
    rw[pa,rpow_neg_one]
   have ho:∫⁻ s,r s<=e (b⁻¹):=by
    calc
     ∫⁻ s,r s<=∫⁻ s,e (c^(1-p)*(g s)^p):=b7 p7
     _=e (c^(1-p))*∫⁻ s,e ((g s)^p):=by
       rw[<- b2 _ _ am]
       exact b5 λ s=>af
     _=e (b⁻¹):=(by rw[u6,<- av y (oF λ s=>c7 (k s) _),pm,aQ,dW])
   have pg:Y {t:O | e (b/2)<qt R r t}<=e (K1*b^(1-q)) *∫⁻ s,(if c<g s then e (g s) else 0):=by
    set M1:O:=(∫⁻ s,r s).toReal with pc;have hc:∫⁻ s,r s≠⊤:=(ho.trans_lt ofReal_lt_top).ne;have ps:M1<=b⁻¹:=(by have:=eTm am ho;rwa[toReal_ofReal X] at this)
    by_cases hM1_0:M1=0
    ·have hw:∫⁻ s,r s=0:=by
      rw[<- ap hc,<- pc,hM1_0,an]
     have p8:r =ᵐ[Y] 0:=(lintegral_eq_zero_iff h0).mp hw;have h7:∀t,qt R r t=0:=λ t=>by
      rw[qt];refine (bb ?_).mpr ?_
      ·exact ((((mC.sub dn).abs.pC (-R)).ennreal_ofReal).mul h0).aE
      ·filter_upwards[p8]with s hs;simp[hs]
     have ha:{t:O | e (b/2)<qt R r t}=∅:=(by ext t;simp[h7 t]);rw[ha,measure_empty];exact bot_le
    have E:0<M1:=cj toReal_nonneg (Ne.symm hM1_0);have ua:=yi a h0 E (ck (ap hc).symm) (X: 0<b/2);refine ua.trans ?_;rw[show (∫⁻ s,if c<g s then e (g s) else 0)=e M1 from (ap hc).symm,<- af X];apply ai;have pb:M1/(b/2)=2*(M1/b):=R0;rw[pb,mul_rpow U X,div_rpow E.le d.le];have ue:M1^(q/2)<=(b⁻¹)^(q/2-1)*M1:=by
     calc
      M1^(q/2)=M1^(q/2-1)*M1:=by
        conv_lhs=>rw[show q/2=(q/2-1)+1 by ring]
        rw[rpow_add E,rpow_one]
      _<=(b⁻¹)^(q/2-1)*M1:=ax (rpow_le_rpow E.le ps K) E.le
    have T:(b⁻¹)^(q/2-1)/b^(q/2)=b^(1-q):=(by rw[inv_rpow d.le,div_eq_mul_inv,<- rpow_neg d.le,<- rpow_neg d.le,<- rpow_add d];congr 1;ring)
    calc
     4*2^(q/2-1)/(1-2/q)*(2^(q/2)*(M1^(q/2)/b^(q/2)))
      = K1*(M1^(q/2)/b^(q/2)):=by dsimp only[K1];ring
     _<=K1*((b⁻¹)^(q/2-1)*M1/b^(q/2)):=(by gcongr)
     _=K1*(((b⁻¹)^(q/2-1)/b^(q/2))*M1):=R0
     _=K1*b^(1-q)*M1:=by rw[T];ring
   have p5:∀s,(n s)^f<=e (c^(f-p)*(g s)^p):=λ s=>by
    simp only[n];split_ifs with p4
    ·rw[er X];exact bot_le
    ·push Not at p4
     rw[ah (k s) X];apply ai
     by_cases hgs0:g s=0
     ·rw[hgs0,aN X,aN X,dZ]
     ·have j:0<g s:=cj (k s) (Ne.symm hgs0)
      calc
       (g s)^f=(g s)^(f-p)*(g s)^p:=(by rw[<- rpow_add j,cM])
       _<=c^(f-p)*(g s)^p:=ax (rpow_le_rpow j.le p4 K) X
   have pq:c^(f-p)=b^(q/(2*q-3)):=by
    rw[hl,<- rpow_mul d.le,S,w];congr 1;apply mul_right_cancel₀ (mul_ne_zero M.ne' z.ne')
    calc
     (q-1)*(2*q/(2*q-3)-q/(q-1))*((q-1)*(2*q-3))
      = (q-1)*(q-1)*(2*q/(2*q-3)*(2*q-3))-(q-1)*(2*q-3)*(q/(q-1)*(q-1)):=R0
     _=(q-1)*(q-1)*(2*q)-(q-1)*(2*q-3)*q:=(by rw[div_mul_cancel₀ _ z.ne',div_mul_cancel₀ _ M.ne'])
     _=q*(q-1):=R0
     _=q/(2*q-3)*(2*q-3)*(q-1):=by rw[div_mul_cancel₀ _ z.ne']
     _=q/(2*q-3)*((q-1)*(2*q-3)):=R0
   have hn:∫⁻ s,(n s)^f<=e (b^(q/(2*q-3))):=by
    calc
     ∫⁻ s,(n s)^f<=∫⁻ s,e (c^(f-p)*(g s)^p):=b7 p5
     _=e (c^(f-p))*∫⁻ s,e ((g s)^p):=by
       rw[<- b2 _ _ am]
       exact b5 λ s=>af
     _=e (b^(q/(2*q-3))):=(by rw[pq,<- av y (oF λ s=>c7 (k s) _),pm,aQ,dW])
   have pf:Y {t:O | e (b/2)<qt R n t}<=e (K2*b^(-1-q/(2*q-3)-(q-1))) *∫⁻ s,(if g s<=c then e ((g s)^f) else 0):=by
    set M2:O:=(∫⁻ s,(n s)^f).toReal with hf;have hb:∫⁻ s,(n s)^f≠⊤:=(hn.trans_lt ofReal_lt_top).ne;have pr:M2<=b^(q/(2*q-3)):=(by have:=eTm am hn;rwa[toReal_ofReal X] at this);have pt:(∫⁻ s,if g s<=c then e ((g s)^f) else 0)=e M2:=by
     rw[hf,ap hb];refine b5 λ s=>?_;simp only[n]
     by_cases h6:g s<=c
     ·rw[cH h6,cJ (not_lt.mpr h6),ah (k s) X]
     ·rw[cJ h6,cH (lt_of_not_ge h6),er X]
    by_cases hM2_0:M2=0
    ·have hu:∫⁻ s,(n s)^f=0:=by
      rw[<- ap hb,<- hf,hM2_0,an]
     have p6:(λ s=>(n s)^f) =ᵐ[Y] 0:=(lintegral_eq_zero_iff (h8.pC f)).mp hu;have hv:n =ᵐ[Y] 0:=(by filter_upwards[p6]with s hs;simp only[dz] at hs ⊢;exact (ENNReal.rpow_eq_zero_iff.mp hs).elim (λ h=>h.1) (λ h=>by linarith[h.2]));have h7:∀t,qt R n t=0:=λ t=>by
      rw[qt];refine (bb ?_).mpr ?_
      ·exact ((((mC.sub dn).abs.pC (-R)).ennreal_ofReal).mul h8).aE
      ·filter_upwards[hv]with s hs;simp[hs]
     have ha:{t:O | e (b/2)<qt R n t}=∅:=(by ext t;simp[h7 t]);rw[ha,measure_empty];exact bot_le
    have h5:0<M2:=cj toReal_nonneg (Ne.symm hM2_0);have u9:=yl a h8 h5 (ck (ap hb).symm) (X: 0<b/2);refine u9.trans ?_;rw[pt,<- af X];apply ai;have pb:(b/2)^(2*q)=b^(2*q)/2^(2*q):=div_rpow d.le U (2*q);rw[pb,div_div_eq_mul_div];have ud:M2^(2*q-3)<=(b^(q/(2*q-3)))^(2*q-4)*M2:=by
     calc
      M2^(2*q-3)=M2^(2*q-4)*M2:=by
        conv_lhs=>rw[show 2*q-3=(2*q-4)+1 by ring]
        rw[rpow_add h5,rpow_one]
      _<=(b^(q/(2*q-3)))^(2*q-4)*M2:=ax (rpow_le_rpow h5.le pr K) h5.le
    have T:(b^(q/(2*q-3)))^(2*q-4)/b^(2*q)=b^(-1-q/(2*q-3)-(q-1)):=by
     rw[<- rpow_mul d.le,<- rpow_sub d];congr 1;apply mul_right_cancel₀ z.ne'
     calc
      (q/(2*q-3)*(2*q-4)-2*q)*(2*q-3)
       = (q/(2*q-3)*(2*q-3))*(2*q-4)-2*q*(2*q-3):=R0
      _=q*(2*q-4)-2*q*(2*q-3):=by rw[div_mul_cancel₀ _ z.ne']
      _=(-1-(q-1))*(2*q-3)-q:=R0
      _=(-1-(q-1))*(2*q-3)-(q/(2*q-3)*(2*q-3)):=(by rw[div_mul_cancel₀ _ z.ne'])
      _=(-1-q/(2*q-3)-(q-1))*(2*q-3):=R0
    calc
     (2/(1-2/q))^f*6^(3*(2*q-4)/(2*q-3))*2^(2*q) *M2^(2*q-3)*2^(2*q)/b^(2*q)
      = K2*(M2^(2*q-3)/b^(2*q)):=by dsimp only[K2];ring
     _<=K2*((b^(q/(2*q-3)))^(2*q-4)*M2/b^(2*q)):=by gcongr
     _=K2*(((b^(q/(2*q-3)))^(2*q-4)/b^(2*q))*M2):=R0
     _=K2*b^(-1-q/(2*q-3)-(q-1))*M2:=by rw[T];ring
   exact hi.trans (bJ pg pf)
  have pz:∫⁻ b in Ioi (0:O),Y {t:O | e b<qt R (λ s=>e (g s)) t} *e (q*b^(q-1))<=(∫⁻ b in Ioi (0:O),∫⁻ s,(if b^(q-1)<g s then e (q*K1*g s) else 0)) +(∫⁻ b in Ioi (0:O),∫⁻ s,(if g s<=b^(q-1) then e (q*K2*b^(-1-q/(2*q-3))*(g s)^f) else 0)):=by
   have hr:Mb (λ b:O=>∫⁻ s,if b^(q-1)<g s then e (q*K1*g s) else 0):=(by have u0:Mb (λ u:O × O=>if u.1^(q-1)<g u.2 then e (q*K1*g u.2) else 0):=((mC.mul (hg.comp dm)).ennreal_ofReal).ite (cX (dl.pC (q-1)) (hg.comp dm)) mC;exact u0.lintegral_prod_right');rw[<- lintegral_add_left hr];refine bf cU (oF λ b m=>?_);have d:0<b:=m;have ht:=mM' (py b m) (le_refl (e (q*b^(q-1))));refine ht.trans_eq ?_;rw[add_mul];congr 1
   ·rw[mul_right_comm,<- af X,<- b2 _ _ am]
    refine b5 λ s=>?_;split_ifs
    ·rw[<- af X]
     congr 1;have p1:b^(1-q)*b^(q-1)=1:=(by rw[<- rpow_add d,show (1-q)+(q-1)=0 by ring,rpow_zero])
     calc
      K1*b^(1-q)*(q*b^(q-1))*g s
       = q*K1*(b^(1-q)*b^(q-1))*g s:=R0
      _=q*K1*g s:=by rw[p1,dW]
    ·simp
   ·rw[mul_right_comm,<- af X,<- b2 _ _ am]
    refine b5 λ s=>?_;split_ifs
    ·rw[<- af X]
     congr 1;have p1:b^(-1-q/(2*q-3)-(q-1))*b^(q-1)=b^(-1-q/(2*q-3)):=(by rw[<- rpow_add d,cM])
     calc
      K2*b^(-1-q/(2*q-3)-(q-1))*(q*b^(q-1))*(g s)^f
       = q*K2*(b^(-1-q/(2*q-3)-(q-1))*b^(q-1))*(g s)^f:=R0
      _=q*K2*b^(-1-q/(2*q-3))*(g s)^f:=by rw[p1]
    ·simp
  refine pz.trans ?_;have ul:(∫⁻ b in Ioi (0:O),∫⁻ s,if b^(q-1)<g s then e (q*K1*g s) else 0)=e (q*K1):=by
   have u2:Mb (λ u:O × O=>if u.1^(q-1)<g u.2 then e (q*K1*g u.2) else 0):=((mC.mul (hg.comp dm)).ennreal_ofReal).ite (cX (dl.pC (q-1)) (hg.comp dm)) mC;rw[ba u2.aE];have h9:∀s,(∫⁻ b in Ioi (0:O),if b^(q-1)<g s then e (q*K1*g s) else 0)=e (q*K1*(g s)^p):=by
    intro s
    by_cases hgs0:g s=0
    ·have hh:∀b∈Ioi (0:O),¬(b^(q-1)<g s):=λ b m=>by
      rw[hgs0];exact not_lt.mpr (c7 (le_of_lt m) _)
     rw[bg cU (λ b m=>cJ (hh b m)),lintegral_zero,hgs0,aN X,dZ,an]
    have j:0<g s:=cj (k s) (Ne.symm hgs0);set B:O:=(g s)^(1/(q-1));have I:0<B:=X;have p3:∀b∈Ioi (0:O),(b^(q-1)<g s↔b<B):=λ b m=>by
     have d:0<b:=m;constructor
     ·intro u3
      have h1:=rpow_lt_rpow (c7 d.le _) u3 (X: 0<1/(q-1));rwa[<- rpow_mul d.le,cF M.ne',rpow_one] at h1
     ·intro u3
      have h1:=rpow_lt_rpow d.le u3 M;rwa[<- rpow_mul j.le,cD M.ne',rpow_one] at h1
    have p2:∀b∈Ioi (0:O),(if b^(q-1)<g s then e (q*K1*g s) else 0)=(Iio B).indicator (λ _=>e (q*K1*g s)) b:=λ b m=>(by simp only[p3 b m,Set.indicator,Set.mem_Iio]);rw[bg cU p2,b9 measurableSet_Iio,eh measurableSet_Iio,
     show Iio B ∩ Ioi (0:O)=Ioo 0 B from Set.inter_comm _ _,
     setLIntegral_const,Real.volume_Ioo,cQ,
     <- af X]
    congr 1;dsimp only[B]
    calc
     q*K1*g s*(g s)^(1/(q-1))
      = q*K1*((g s)^(1:O)*(g s)^(1/(q-1))):=by rw[rpow_one];ring
     _=q*K1*(g s)^p:=by
       rw[<- rpow_add j,w]
       congr 2;field_simp[M.ne'];ring
   simp_rw[h9];rw[<- av (y.const_mul (q*K1)) (oF λ s=>mN X (c7 (k s) _)),bz,pm,dW]
  have uk:(∫⁻ b in Ioi (0:O),∫⁻ s,if g s<=b^(q-1) then e (q*K2*b^(-1-q/(2*q-3))*(g s)^f) else 0)=e ((2*q-3)*K2):=by
   have uj:Mb (λ u:O × O=>if g u.2<=u.1^(q-1) then e (q*K2*u.1^(-1-q/(2*q-3))*(g u.2)^f) else 0):=(((mC.mul (dl.pC (-1-q/(2*q-3)))).mul ((hg.comp dm).pC f)).ennreal_ofReal).ite (cW (hg.comp dm) (dl.pC (q-1))) mC;rw[ba uj.aE];have h9:∀s,(∫⁻ b in Ioi (0:O),if g s<=b^(q-1) then e (q*K2*b^(-1-q/(2*q-3))*(g s)^f) else 0)=e ((2*q-3)*K2*(g s)^p):=by
    intro s
    by_cases hgs0:g s=0
    ·simp[hgs0,aN (X: f≠0),aN (X: p≠0)]
    have j:0<g s:=cj (k s) (Ne.symm hgs0);set B:O:=(g s)^(1/(q-1));have I:0<B:=X;have p3:∀b∈Ioi (0:O),(g s<=b^(q-1)↔B<=b):=λ b m=>by
     have d:0<b:=m;constructor
     ·intro h6
      have h1:=rpow_le_rpow j.le h6 (X: 0<=1/(q-1));rwa[<- rpow_mul d.le,cF M.ne',rpow_one] at h1
     ·intro h6
      have h1:=rpow_le_rpow I.le h6 M.le;rwa[<- rpow_mul j.le,cD M.ne',rpow_one] at h1
    have pp:(∫⁻ b in Ioi (0:O),if g s<=b^(q-1) then e (q*K2*b^(-1-q/(2*q-3))*(g s)^f) else 0)=e (q*K2*(g s)^f) *∫⁻ b in Ioi B,e (b^(-1-q/(2*q-3))):=by
     have hz:(∫⁻ b in Ioi B,e (b^(-1-q/(2*q-3))))=∫⁻ b in Ioi (0:O),(if B<=b then e (b^(-1-q/(2*q-3))) else 0):=by
      have p2:∀b:O,(if B<=b then e (b^(-1-q/(2*q-3))) else 0)=(Ici B).indicator (λ b=>e (b^(-1-q/(2*q-3)))) b:=λ b=>(by simp[Set.indicator]);simp_rw[p2];rw[b9 measurableSet_Ici,eh measurableSet_Ici,
       show Ici B ∩ Ioi (0:O)=Ici B from Set.inter_eq_left.mpr (λ x hx=>I.trans_le hx),
       eg (Ioi_ae_eq_Ici (μ:=(Y:Me O))).symm]
     rw[hz,<- b2 _ _ am];refine bg cU λ b m=>?_;simp only[p3 b m]
     by_cases h6:B<=b
     ·rw[cH h6,cH h6,<- af X]
      congr 1;ring
     ·rw[cJ h6,cJ h6,dZ]
    rw[pp];have hk:-1-q/(2*q-3) < -1:=by linarith[cf v z]
    have hj:iO (λ b:O=>b^(-1-q/(2*q-3))) (Ioi B) Y:=integrableOn_Ioi_rpow_of_lt hk I;rw[<- av hj (d9 cU λ b m=>c7 (I.trans m).le _),integral_Ioi_rpow_of_lt hk I,<- af X];congr 1;have po:-1-q/(2*q-3)+1=-(q/(2*q-3)):=R0;rw[po];have pv:B^(-(q/(2*q-3)))=(g s)^(p-f):=by
     dsimp only[B];rw[<- rpow_mul j.le,w,S];congr 1;apply mul_right_cancel₀ (mul_ne_zero M.ne' z.ne')
     calc
      1/(q-1)*-(q/(2*q-3))*((q-1)*(2*q-3))
       = -(1/(q-1)*(q-1))*(q/(2*q-3)*(2*q-3)):=R0
      _=-q:=by rw[cD M.ne',div_mul_cancel₀ _ z.ne'];ring
      _=q*(2*q-3)-2*q*(q-1):=R0
      _=(q/(q-1)*(q-1))*(2*q-3)-(2*q/(2*q-3)*(2*q-3))*(q-1):=(by rw[div_mul_cancel₀ _ M.ne',div_mul_cancel₀ _ z.ne'])
      _=(q/(q-1)-2*q/(2*q-3))*((q-1)*(2*q-3)):=R0
    rw[pv];have ub:q*K2*(g s)^f*(-(g s)^(p-f) / -(q/(2*q-3)))=(2*q-3)*K2*((g s)^f*(g s)^(p-f)):=(by field_simp[v.ne',z.ne']);rw[ub,<- rpow_add j,cL]
   simp_rw[h9];rw[<- av (y.const_mul ((2*q-3)*K2)) (oF λ s=>mN X (c7 (k s) _)),bz,pm,dW]
  rw[ul,uk,<- ag X X]
 intro g hg k y;set A:O:=∫s,(g s)^p with pw;have u7:0<=A:=iN λ s=>c7 (k s) _
 by_cases hA0:A=0
 ·have pk:(λ s=>(g s)^p) =ᵐ[Y] 0:=(bI (λ s=>c7 (k s) _) y).mp hA0
  have pl:g =ᵐ[Y] 0:=by
   filter_upwards[pk]with s hs;simp only[dz] at hs ⊢
   by_contra hne
   have uc:0<g s:=cj (k s) (Ne.symm hne);exact (aI uc p).ne' hs
  have ui:∀t,qt R (λ s=>e (g s)) t=0:=λ t=>by
   rw[qt];refine (bb ?_).mpr ?_
   ·exact ((((mC.sub dn).abs.pC (-R)).ennreal_ofReal).mul (ENNReal.measurable_ofReal.comp hg)).aE
   ·filter_upwards[pl]with s hs;simp[hs]
  have hh:∫⁻ t,(qt R (λ s=>e (g s)) t)^q=0:=(by simp_rw[ui,er v,lintegral_zero]);rw[hh];exact bot_le
 have hd:0<A:=cj u7 (Ne.symm hA0);set N:O:=A^(1/p) with hm;have h4:0<N:=X;let g0:O->O:=λ s=>g s/N;have u4:Mb g0:=hg.div_const N;have pn:∀s,0<=g0 s:=λ s=>dN (k s) h4.le;have he:∀s,(g0 s)^p=(g s)^p/A:=λ s=>(by dsimp only[g0];rw[div_rpow (k s) h4.le,hm,<- rpow_mul hd.le,cD X,rpow_one]);have p9:D (λ s=>(g0 s)^p) Y:=(by simp_rw[he];exact y.div_const A);have u5:∫s,(g0 s)^p=1:=(by simp_rw[he];rw[integral_div,<- pw,div_self hd.ne']);have pj:∀t,qt R (λ s=>e (g s)) t=e N*qt R (λ s=>e (g0 s)) t:=λ t=>(by rw[qt,qt,<- b2 _ _ am];refine b5 λ s=>?_;rw[mul_left_comm,<- af h4.le];congr 2;dsimp only[g0];field_simp[h4.ne']);simp_rw[pj,eM _ _ v.le];rw[b2 _ _ (aV v.le am)]
 calc
  (e N)^q*∫⁻ t,(qt R (λ s=>e (g0 s)) t)^q
   <= (e N)^q*e C:=mM' ch (u1 g0 u4 pn p9 u5)
  _=e (C*A^(q-1)):=by
    rw[ah h4.le v.le,
     <- af X]
    congr 1
    rw[hm,<- rpow_mul hd.le,w]
    have pa:1/(q/(q-1))*q=q-1:=(by field_simp[v.ne',M.ne']);rw[pa,dR]
end HardyLittlewoodSobolev1D
section ChristKiselev
def vi (k j:ℕ):Set O:=
 {u:O | (2*j:O)/(2:O)^(k+1)<=u/\u<(2*j+1:O)/(2:O)^(k+1)}
def qq (k j:ℕ):Set O:=
 {v:O | (2*j+1:O)/(2:O)^(k+1)<=v/\if j+1=2^k then v<=1 else v<(2*j+2:O)/(2:O)^(k+1)}
lemma xl (k j:ℕ):Ms (vi k j):=
 (cW mC dn).inter (cX dn mC)
lemma w0 (k j:ℕ):Ms (qq k j):=by
 unfold qq;split_ifs
 ·exact (cW mC dn).inter (cW dn mC)
 ·exact (cW mC dn).inter (cX dn mC)
lemma vc (k:ℕ):Set.PairwiseDisjoint (Finset.range (2^k):Set ℕ) (qq k):=by
 intro b p a n s;rw[Function.onFun,Set.disjoint_left];intro v j h;simp only[Finset.mem_coe,Finset.mem_range] at p n;rcases lt_or_gt_of_ne s with t | t
 ·have g:b+1≠2^k:=by omega
  have c:v<(2*b+2:O)/(2:O)^(k+1):=(by have:=j.2;rwa[cJ g] at this);have d:(2*a+1:O)/(2:O)^(k+1)<=v:=h.1;have m:(0:O)<(2:O)^(k+1):=X;have q:(2*a+1:O)<(2*b+2:O):=(by have:=(div_lt_div_iff_of_pos_right m).mp (ci d c);exact this);have r:(2*b+2:O)<=(2*a:O):=(by exact_mod_cast (show 2*b+2<=2*a by omega));linarith
 ·have f:a+1≠2^k:=by omega
  have c:v<(2*a+2:O)/(2:O)^(k+1):=(by have:=h.2;rwa[cJ f] at this);have d:(2*b+1:O)/(2:O)^(k+1)<=v:=j.1;have m:(0:O)<(2:O)^(k+1):=X;have q:(2*b+1:O)<(2*a+2:O):=(div_lt_div_iff_of_pos_right m).mp (ci d c);have r:(2*a+2:O)<=(2*b:O):=(by exact_mod_cast (show 2*a+2<=2*b by omega));linarith
lemma vD {u v:O} (c:0<=u) (a:u<v) (b:v<=1):∃! p:Σ k:ℕ,Fin (2^k),u∈vi p.1 p.2.val/\v∈qq p.1 p.2.val:=by
 have h4:∃k:ℕ,∃m:ℕ,m<2^(k+1)/\u<(m:O)/(2:O)^(k+1)/\(m:O)/(2:O)^(k+1)<=v:=by
  have p3:0 < min (v-u) (1-u):=cv K K;obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one p3 (U: (1/2:O)<1);have f:(0:O)<(2:O)^(k+1):=X;have hj:1/(2:O)^(k+1) < min (v-u) (1-u):=(by have h1:(1/2:O)^(k+1)<=(1/2:O)^k:=pow_le_pow_of_le_one U U (Nat.le_succ k);have h2:1/(2:O)^(k+1)=(1/2:O)^(k+1):=(by rw[one_div_pow]);linarith);have hw:1/(2:O)^(k+1)<v-u:=lT hj (ct _ _);have pa:1/(2:O)^(k+1)<1-u:=lT hj (cu _ _)
  by_cases hv1:v=1
  ·refine ⟨k,2^(k+1)-1,Nat.sub_lt (pow_pos U _) Nat.one_pos,?_,?_⟩
   ·have hy:((2^(k+1)-1:ℕ):O)=(2:O)^(k+1)-1:=by
     rw[Nat.cast_sub (Nat.one_le_pow _ _ U)];simp
    rw[hy,sub_div,div_self f.ne'];linarith
   ·rw[hv1,div_le_one f]
    exact_mod_cast Nat.sub_le (2^(k+1)) 1
  ·have hh:v<1:=cj b hv1
   have hg:0<v:=ci c a;set m:ℕ:=⌊v*(2:O)^(k+1)⌋₊;have hc:(m:O)<=v*(2:O)^(k+1):=Nat.floor_le (mN hg.le f.le);have p6:v*(2:O)^(k+1)-1<(m:O):=(by have:=Nat.lt_floor_add_one (v*(2:O)^(k+1));linarith);refine ⟨k,m,?_,?_,(cz f).mpr hc⟩
   ·have h0:(m:O)<(2:O)^(k+1):=by
     calc
      (m:O)<=v*(2:O)^(k+1):=hc
      _<1*(2:O)^(k+1):=mul_lt_mul_of_pos_right hh f
      _=(2:O)^(k+1):=dX _
    exact_mod_cast h0
   ·rw[lt_div_iff₀ f]
    have p2:=mul_lt_mul_of_pos_right hw f;rw[cD f.ne'] at p2;linarith
 classical
 set k:ℕ:=Nat.find h4 with h7;have he:∃m:ℕ,m<2^(k+1)/\u<(m:O)/(2:O)^(k+1)/\(m:O)/(2:O)^(k+1)<=v:=h7 ▸ Nat.find_spec h4;have C:∀x<k,¬∃m:ℕ,m<2^(x+1)/\u<(m:O)/(2:O)^(x+1)/\(m:O)/(2:O)^(x+1)<=v:=λ x hk'=>Nat.find_min h4 (h7 ▸ hk');rcases he with ⟨m,z,hr,hn⟩;have f:(0:O)<(2:O)^(k+1):=X;have p4:0 < m:=by
  by_contra hm0
  have:m=0:=(by omega);rw[this,Nat.cast_zero,zero_div] at hr;linarith
 have p5:m % 2=1:=by
  by_contra hnot
  have h5:m=2*(m/2):=(by omega);rcases Nat.eq_zero_or_pos k with hf | h6
  ·rw[hf] at z;norm_num at z;omega
  ·set x:=k-1
   have n:x+1=k:=(by omega);apply C x (by omega);refine ⟨m/2,?_,?_,?_⟩
   ·have ph:2*(m/2)<2*2^(x+1):=by
     rw[<- pow_succ',n,<- h5];exact z
    omega
   ·have s:((m/2:ℕ):O)/(2:O)^(x+1)=(m:O)/(2:O)^(k+1):=by
     have:(m:O)=2*((m/2:ℕ):O):=(by exact_mod_cast h5);rw[this,<- n,dS];ring
    rwa[s]
   ·have s:((m/2:ℕ):O)/(2:O)^(x+1)=(m:O)/(2:O)^(k+1):=by
     have:(m:O)=2*((m/2:ℕ):O):=(by exact_mod_cast h5);rw[this,<- n,dS];ring
    rwa[s]
 set j:ℕ:=m/2;have T:m=2*j+1:=(by omega);have q:j<2^k:=(by have:2*j+1<2*2^k:=(by rw[<- pow_succ',<- T];exact z);omega);have R:(2*j:O)/(2:O)^(k+1)<=u:=by
  by_contra F
  push Not at F;rcases Nat.eq_zero_or_pos k with hf | h6
  ·rw[hf] at q;norm_num at q
   have p9:j=0:=(by omega);rw[p9] at F;simp at F;linarith
  ·set x:=k-1
   have n:x+1=k:=(by omega);apply C x (by omega);refine ⟨j,n ▸ q,?_,?_⟩
   ·have s:(j:O)/(2:O)^(x+1)=(2*j:O)/(2:O)^(k+1):=by
     rw[<- n,dS];ring
    rwa[s]
   ·have s:(j:O)/(2:O)^(x+1)=(2*j:O)/(2:O)^(k+1):=by
     rw[<- n,dS];ring
    rw[s];have S:(2*j:O)/(2:O)^(k+1)<=(m:O)/(2:O)^(k+1):=(by apply cx _ X;exact_mod_cast (show 2*j<=m by omega));exact S.trans hn
 have y:u<(2*j+1:O)/(2:O)^(k+1):=(by have:(m:O)=(2*j+1:O):=(by exact_mod_cast T);rwa[<- this]);have hi:(2*j+1:O)/(2:O)^(k+1)<=v:=(by have:(m:O)=(2*j+1:O):=(by exact_mod_cast T);rwa[<- this]);have t:v∈qq k j:=by
  refine ⟨hi,?_⟩;split_ifs with A
  ·exact b
  ·by_contra hge
   push Not at hge;rcases Nat.eq_zero_or_pos k with hf | h6
   ·rw[hf] at q A;norm_num at q A;omega
   ·set x:=k-1
    have n:x+1=k:=(by omega);apply C x (by omega);refine ⟨j+1,by rw[n];omega,?_,?_⟩
    ·have s:((j+1:ℕ):O)/(2:O)^(x+1)=(2*j+2:O)/(2:O)^(k+1):=by
      rw[Nat.cast_add,Nat.cast_one,<- n,dS];ring
     rw[s];have S:(2*j+1:O)/(2:O)^(k+1)<=(2*j+2:O)/(2:O)^(k+1):=(by apply cx _ X;linarith);exact lT y S
    ·have s:((j+1:ℕ):O)/(2:O)^(x+1)=(2*j+2:O)/(2:O)^(k+1):=by
      rw[Nat.cast_add,Nat.cast_one,<- n,dS];ring
     rwa[s]
 refine ⟨⟨k,⟨j,q⟩⟩,⟨⟨R,y⟩,t⟩,?_⟩;rintro ⟨x,⟨j',ht⟩⟩ ⟨hz,ho⟩;have n:x=k:=by
  by_contra hne
  have I:∀(r h w g:ℕ),r<h->w<2^r->g<2^h -> u∈vi r w->v∈qq r w -> u∈vi h g->v∈qq h g->False:=by
   intro r h w g F p8 p7 hq hl hp h9;set d:ℕ:=h-r-1;have hd:r+1+(d+1)=h+1:=by omega
   set M:ℕ:=(2*w+1)*2^d;have E:(2*w+1:O)/(2:O)^(r+1)=(2*M:O)/(2:O)^(h+1):=(by rw[<- hd,pow_add,dS];have hM:(M:O)=(2*w+1:O)*(2:O)^d:=(by dsimp only[M];push_cast;ring);rw[hM];field_simp;rw[pow_add,pow_add,dS];ring);have ha:(0:O)<(2:O)^(h+1):=X;have pe:g<M:=(by have h0:(2*g:O)/(2:O)^(h+1)<(2*M:O)/(2:O)^(h+1):=ci hp.1 (E ▸ hq.2);have p1:(2*g:O)<(2*M:O):=(div_lt_div_iff_of_pos_right ha).mp h0;have:2*g<2*M:=(by exact_mod_cast p1);omega);have pb:M<2^h:=by
    have h1:2*w+1<2^(r+1):=(by rw[pow_succ'];omega);have h2:(2*w+1)*2^d<2^(r+1)*2^d:=Nat.mul_lt_mul_of_pos_right h1 X;rw[<- pow_add,show r+1+d=h by omega] at h2
    exact h2
   have h3:(2*M:O)/(2:O)^(h+1)<=v:=E ▸ hl.1;have hm:v<=(2*g+2:O)/(2:O)^(h+1):=by
    have h2:=h9.2;split_ifs at h2 with A
    ·have h1:(2*g+2:O)/(2:O)^(h+1)=1:=by
      have:(2*g+2:O)=2*((g+1:ℕ):O):=(by push_cast;ring);rw[this,A,pow_succ'];push_cast;field_simp
     rw[h1];exact h2
    ·exact h2.le
   have hb:(2*M:O)<=(2*g+2:O):=(div_le_div_iff_of_pos_right ha).mp (h3.trans hm);have pc:2*M<=2*g+2:=(by exact_mod_cast hb);have pf:M=g+1:=(by omega);have h8:g+1≠2^h:=(by omega);have N:v<(2*g+2:O)/(2:O)^(h+1):=(by have h2:=h9.2;rwa[cJ h8] at h2);have pg:(2*M:O)=(2*g+2:O):=(by exact_mod_cast (show 2*M=2*g+2 by omega));rw[pg] at h3;exact not_lt.mpr h3 N
  rcases lt_or_gt_of_ne hne with F | F
  ·exact I x k j' j F ht q hz ho ⟨R,y⟩ t
  ·exact I k x j j' F q ht ⟨R,y⟩ t hz ho
 subst n;have hs:j'=j:=by
  by_contra hne
  have hx:=vc k (Finset.mem_coe.mpr (Finset.mem_range.mpr ht)) (Finset.mem_coe.mpr (Finset.mem_range.mpr q)) hne;exact Set.disjoint_left.mp hx ho t
 congr 1;exact Fin.ext hs
lemma xC {b:Type*} [a6 b] (a:Me b) {f:ℕ->b->EE} (c:∀n,Mb (f n)) {q:O} (d:1<=q):(∫⁻ x,(∑' n,f n x)^q ∂a)^(1/q)<=∑' n,(∫⁻ x,(f n x)^q ∂a)^(1/q):=by
 have g:0<q:=K;have s:∀N:ℕ,(∫⁻ x,(∑n∈Finset.range N,f n x)^q ∂a)^(1/q)<=∑n∈Finset.range N,(∫⁻ x,(f n x)^q ∂a)^(1/q):=by
  intro N
  induction N with
  | zero=>
   simp only[Finset.range_zero,Finset.sum_empty,er g,lintegral_zero,er (X: 0<1/q),le_refl]
  | succ N ih=>
   rw[Finset.sum_range_succ];have h:∀x,∑n∈Finset.range (N+1),f n x=(∑n∈Finset.range N,f n x)+f N x:=λ x=>Finset.sum_range_succ _ N;simp_rw[h];have v:AM (λ x=>∑n∈Finset.range N,f n x) a:=(Finset.measurable_sum _ λ n _=>c n).aE;have k:=aZ v (c N).aE d;exact k.trans (bJ ih ch)
 have j:Monotone (λ N x=>(∑n∈Finset.range N,f n x)^q):=(by intro m n t x;exact eL (Finset.sum_le_sum_of_subset (Finset.range_mono t)) g.le);have r:∀x,(∑' n,f n x)^q=⨆ N:ℕ,(∑n∈Finset.range N,f n x)^q:=λ x=>(by rw[ENNReal.tsum_eq_iSup_nat];have p:Continuous (λ y:EE=>y^q):=aW;exact (OrderIso.map_iSup (ENNReal.orderIsoRpow q g) _).symm ▸ rfl);simp_rw[r];rw[lintegral_iSup (λ N=>(Finset.measurable_sum _ λ n _=>c n).pC q) j];have p:Continuous (λ y:EE=>y^(1/q)):=aW;rw[show (⨆ N,∫⁻ x,(∑n∈Finset.range N,f n x)^q ∂a)^(1/q)=⨆ N,(∫⁻ x,(∑n∈Finset.range N,f n x)^q ∂a)^(1/q) from OrderIso.map_iSup (ENNReal.orderIsoRpow (1/q) X) _];refine iSup_le λ N=>(s N).trans ?_;rw[ENNReal.tsum_eq_iSup_nat];exact le_iSup (λ M=>∑n∈Finset.range M,(∫⁻ x,(f n x)^q ∂a)^(1/q)) N
lemma wV {T M a b:O} (j:0<T) (n:0<M) (p:0<=a) (h:a<=b) (m:b<=1) {g:O->O} (d:∀s,0<=g s) (c:iO g (Icc 0 T) Y) (k:∫ s in Icc 0 T,g s=M):∫⁻ s in {s∈Icc 0 T | a<=(∫ r in Icc 0 s,g r)/M/\(∫ r in Icc 0 s,g r)/M<b},e (g s)<=e (M*(b-a)):=by
 let R:O->O:=λ s=>(∫ r in Icc 0 s,g r)/M;have t:∀s∈Icc 0 T,R s=(∫ r in (0:O)..s,g r)/M:=λ s N=>(by dsimp only[R];rw[e2 N.1,eg (Ioc_ae_eq_Icc (μ:=Y))]);have A:CO R (Icc 0 T):=(by have h6:CO (λ s=>(∫ r in (0:O)..s,g r)/M) (Icc 0 T):=(by refine ContinuousOn.div_const ?_ M;have hi:∀s∈Icc 0 T,IntervalIntegrable g Y 0 s:=λ s N=>(by rw[eb N.1];exact c.mono_set (cZ ch N.2));have h7:CO (λ s=>∫ r in (0:O)..s,g r) (Icc 0 T):=(by have hI:IntervalIntegrable g Y 0 T:=(eb j.le).mpr c;have:=ea (a:=0) hI left_mem_uIcc;exact this.mono (by rw[uIcc_of_le j.le]));exact h7);exact h6.congr t);have z:MonotoneOn R (Icc 0 T):=(by intro hw ho hv hh h9;dsimp only[R];apply cx _ n.le;exact bw (c.mono_set (cZ ch hh.2)) (B d) (B (cZ ch h9)));have hl:R 0=0:=(by rw[t 0 ⟨ch,j.le⟩,intervalIntegral.integral_same,zero_div]);have S:R T=1:=(by dsimp only[R];rw[k,div_self n.ne']);have hc:=intermediate_value_Icc j.le A;rw[hl,S] at hc;let Sa:Set O:={s∈Icc 0 T | a<=R s};let Sb:Set O:={s∈Icc 0 T | b<=R s};have h5:Sa.Nonempty:=⟨T,⟨j.le,ch⟩,by rw[S];exact h.trans m⟩;have I:Sb.Nonempty:=⟨T,⟨j.le,ch⟩,by rw[S];exact m⟩;have w:BddBelow Sa:=⟨0,λ s N=>N.1.1⟩;have E:BddBelow Sb:=⟨0,λ s N=>N.1.1⟩;set sa:O:=sInf Sa;set sb:O:=sInf Sb;have q:sa∈Icc 0 T:=by
  constructor
  ·exact le_csInf h5 λ s N=>N.1.1
  ·exact csInf_le w ⟨⟨j.le,ch⟩,by rw[S];exact h.trans m⟩
 have v:sb∈Icc 0 T:=by
  constructor
  ·exact le_csInf I λ s N=>N.1.1
  ·exact csInf_le E ⟨⟨j.le,ch⟩,by rw[S];exact m⟩
 have h3:IsClosed Sa:=(by have F:IsClosed (Icc (0:O) T):=isClosed_Icc;exact A.preimage_isClosed_of_isClosed F isClosed_Ici);have h0:IsClosed Sb:=A.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici;have hf:sa∈Sa:=h3.csInf_mem h5 w;have he:sb∈Sb:=h0.csInf_mem I E;have hd:R sa=a:=(by apply le_antisymm _ hf.2;obtain ⟨s',h8,C⟩:=hc ⟨p,h.trans m⟩;have h9:sa<=s':=csInf_le w ⟨h8,C.ge⟩;exact (z q h8 h9).trans C.le);have h4:R sb=b:=(by apply le_antisymm _ he.2;obtain ⟨s',h8,C⟩:=hc ⟨p.trans h,m⟩;have h9:sb<=s':=csInf_le E ⟨h8,C.ge⟩;exact (z v h8 h9).trans C.le);have hg:sa<=sb:=csInf_le_csInf w I λ s N=>⟨N.1,h.trans N.2⟩;have hm:{s∈Icc 0 T | a<=R s/\R s<b} ⊆ Icc sa sb:=by
  intro s ⟨N,hk,hp⟩;refine ⟨csInf_le w ⟨N,hk⟩,?_⟩
  by_contra hgt
  push Not at hgt;have hx:b<=R s:=h4 ▸ z v N hgt.le;linarith
 have hj:∫ s in Icc sa sb,g s=M*(b-a):=(by have h1:=e1 (f:=g) (μ:=Y) (x:=sa) (y:=sb);have h2:∫ s in Ioc sa sb,g s=(∫ s in (0:O)..sb,g s)-(∫ s in (0:O)..sa,g s):=(by rw[<- e2 hg];have hu:IntervalIntegrable g Y 0 sa:=(eb q.1).mpr (c.mono_set (cZ ch q.2));have ht:IntervalIntegrable g Y sa sb:=(eb hg).mpr (c.mono_set (cZ q.1 v.2));linarith[e6 hu ht]);rw[h1,h2];have hr:∫ r in (0:O)..sa,g r=M*a:=(by have:=t sa q;rw[hd] at this;have hn:=(eq_div_iff n.ne').mp this;linarith);have hq:∫ r in (0:O)..sb,g r=M*b:=(by have:=t sb v;rw[h4] at this;have hn:=(eq_div_iff n.ne').mp this;linarith);rw[hr,hq];ring)
 calc
  ∫⁻ s in {s∈Icc 0 T | a<=R s/\R s<b},e (g s)
   <= ∫⁻ s in Icc sa sb,e (g s):=b4 hm
  _=e (∫ s in Icc sa sb,g s):=(av (c.mono_set (cZ q.1 v.2)) (B d)).symm
  _=e (M*(b-a)):=by rw[hj]
open Classical in
lemma yu {p q T A:O} (hp:1<=p) (x:p<q) (z:0<T) (y:0<A) {w:O->O} (v:Mb w) (b:∀s,0<=w s) (c:iO (λ s=>(w s)^p) (Icc 0 T) Y) (d:0<∫ s in Icc 0 T,(w s)^p) {f:Set O->O->EE} {a:O->EE} (g:∀E,Ms E->Mb (f E)) (m:∀E,Ms E->E ⊆ Icc 0 T -> (∫⁻ t in Icc 0 T,(f E t)^q)^(1/q)<=e A*(∫⁻ s in E,e ((w s)^p))^(1/p)) (n:∀t∈Icc 0 T,
   let M:=∫ s in Icc 0 T,(w s)^p;let Φ:O->O:=λ s=>(∫ r in Icc 0 s,(w r)^p)/M
   a t<=∑' k:ℕ,∑j∈Finset.range (2^k),if Φ t∈qq k j then f {s∈Icc 0 T | Φ s∈vi k j} t else 0):
  (∫⁻ t in Icc 0 T,(a t)^q)^(1/q)<=e (A*(2:O)^(-(1/p))/(1-(2:O)^(-(1/p-1/q)))) *(∫⁻ s in Icc 0 T,e ((w s)^p))^(1/p):=by
 set M:O:=∫ s in Icc 0 T,(w s)^p with h6;let Φ:O->O:=λ s=>(∫ r in Icc 0 s,(w r)^p)/M;have h5:0<p:=K;have F:0<q:=K;have hl:1<=q:=K;let I:O->O:=λ s=>(∫ r in Icc 0 (min s T),(w r)^p)/M;have N:∀s∈Icc 0 T,Φ s=I s:=λ s hs=>(by dsimp only[Φ,I];rw[min_eq_left hs.2]);have S:Mb I:=(by have h1:Mb (λ s:O=>∫ r in Icc 0 (min s T),(w r)^p):=(by have p1:Mb (λ u:O × O=>if 0<=u.2/\u.2<=min u.1 T then e ((w u.2)^p) else 0):=(((v.comp dm).pC p).ennreal_ofReal).ite ((cW mC dm).inter (cW dm (dl.min mC))) mC;have hc:Mb (λ s:O=>(∫⁻ r,if 0<=r/\r<=min s T then e ((w r)^p) else 0).toReal):=p1.lintegral_prod_right'.ennreal_toReal;have hu:(λ s:O=>(∫⁻ r,if 0<=r/\r<=min s T then e ((w r)^p) else 0).toReal)=(λ s:O=>∫ r in Icc 0 (min s T),(w r)^p):=(by ext s;have hr:iO (λ r=>(w r)^p) (Icc 0 (min s T)) Y:=c.mono_set (cZ ch (cu s T));have p9:∀r,(if 0<=r/\r<=min s T then e ((w r)^p) else 0)=(Icc 0 (min s T)).indicator (λ r=>e ((w r)^p)) r:=λ r=>(by simp[Set.indicator]);simp_rw[p9];rw[b9 cS,<- av hr (B λ r=>c7 (b r) _),toReal_ofReal (iN λ r=>c7 (b r) _)]);exact hu ▸ hc);exact h1.div_const M);let C:ℕ->ℕ->Set O:=λ k j=>{s∈Icc 0 T | Φ s∈vi k j};have h9:∀k j,C k j=Icc 0 T ∩ I ⁻¹' vi k j:=λ k j=>by
  ext s;simp only[C,d7,d2,Set.mem_preimage];constructor
  ·rintro ⟨hs,hw⟩;exact ⟨hs,N s hs ▸ hw⟩
  ·rintro ⟨hs,hw⟩;exact ⟨hs,(N s hs).symm ▸ hw⟩
 have R:∀k j,Ms (C k j):=λ k j=>(by rw[h9];exact cS.inter (S (xl k j)));have h4:∀k j,C k j ⊆ Icc 0 T:=λ _ _ _ hs=>hs.1;let Fk:ℕ->O->EE:=λ k t=>∑j∈Finset.range (2^k),if I t∈qq k j then f (C k j) t else 0;have p6:∀k,Mb (Fk k):=λ k=>(by refine Finset.measurable_sum _ λ j _=>?_;exact (g (C k j) (R k j)).ite (S (w0 k j)) mC);have hm:∀t∈Icc 0 T,a t<=∑' k:ℕ,Fk k t:=λ t ht=>(by refine (n t ht).trans_eq ?_;refine tsum_congr λ k=>dc rfl λ j _=>?_;have p8:(∫ r in Icc 0 t,(w r)^p)/M=I t:=N t ht;simp only[p8,C,Φ]);have hh:(∫⁻ t in Icc 0 T,(a t)^q)^(1/q)<=∑' k:ℕ,(∫⁻ t in Icc 0 T,(Fk k t)^q)^(1/q):=(by have p3:(∫⁻ t in Icc 0 T,(a t)^q)^(1/q)<=(∫⁻ t in Icc 0 T,(∑' k:ℕ,Fk k t)^q)^(1/q):=eL (bf cS (B λ t ht=>eL (hm t ht) F.le)) X;exact p3.trans (xC (vR (Icc 0 T)) p6 hl));have ho:∀k:ℕ,(∫⁻ t in Icc 0 T,(Fk k t)^q)^(1/q)<=e (A*M^(1/p)*(2:O)^(-(1/p))) *(e ((2:O)^(-(1/p-1/q))))^k:=by
  intro k;have hg:∀t,(Fk k t)^q=∑j∈Finset.range (2^k),if I t∈qq k j then (f (C k j) t)^q else 0:=by
   intro t
   by_cases hex:∃j∈Finset.range (2^k),I t∈qq k j
   ·rcases hex with ⟨j0,hq,h2⟩
    have hz:Fk k t=f (C k j0) t:=by
     dsimp only[Fk];rw[Finset.sum_eq_single j0]
     ·exact cH h2
     ·intro j hj p2
      have h3:=vc k (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hq) p2;exact cJ (λ h=>Set.disjoint_left.mp h3 h h2)
     ·intro h;exact False.elim (h hq)
    have hy:(∑j∈Finset.range (2^k),if I t∈qq k j then (f (C k j) t)^q else 0)=(f (C k j0) t)^q:=by
     rw[Finset.sum_eq_single j0]
     ·exact cH h2
     ·intro j hj p2
      have h3:=vc k (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hq) p2;exact cJ (λ h=>Set.disjoint_left.mp h3 h h2)
     ·intro h;exact False.elim (h hq)
    rw[hz,hy]
   ·push Not at hex
    have h0:Fk k t=0:=Finset.sum_eq_zero λ j hj=>cJ (hex j hj);have pf:(∑j∈Finset.range (2^k),if I t∈qq k j then (f (C k j) t)^q else 0)=0:=Finset.sum_eq_zero λ j hj=>cJ (hex j hj);rw[h0,pf,er F]
  simp_rw[hg];rw[lintegral_finsetSum _ λ j _=>((g (C k j) (R k j)).pC q).ite (S (w0 k j)) mC];have hx:∀j∈Finset.range (2^k),∫⁻ t in Icc 0 T,(if I t∈qq k j then (f (C k j) t)^q else 0)<=e (A^q*(M/(2:O)^(k+1))^(q/p)):=by
   intro j hj;have pc:j<2^k:=Finset.mem_range.mp hj;have p5:∫⁻ t in Icc 0 T,(if I t∈qq k j then (f (C k j) t)^q else 0)<=∫⁻ t in Icc 0 T,(f (C k j) t)^q:=b7 λ t=>by split_ifs <;> [exact ch;exact bot_le]
   have hv:∫⁻ t in Icc 0 T,(f (C k j) t)^q<=(e A*(∫⁻ s in C k j,e ((w s)^p))^(1/p))^q:=(by have h1:=eL (m (C k j) (R k j) (h4 k j)) F.le;rwa[<- aP,cD F.ne',eR1'] at h1);have ha:(0:O)<=(2*j:O)/(2:O)^(k+1):=X;have pe:(2*j:O)/(2:O)^(k+1)<=(2*j+1:O)/(2:O)^(k+1):=(by apply cx _ X;linarith);have hb:(2*j+1:O)/(2:O)^(k+1)<=1:=by
    rw[div_le_one X];have:2*j+1<=2^(k+1):=by rw[pow_succ'];omega
    exact_mod_cast this
   have he:=wV z d ha pe hb (λ s=>c7 (b s) p) c h6.symm;have h8:(2*j+1:O)/(2:O)^(k+1)-(2*j:O)/(2:O)^(k+1)=1/(2:O)^(k+1):=R0;rw[h8,mul_one_div] at he;have hn:∫⁻ s in C k j,e ((w s)^p)<=e (M/(2:O)^(k+1)):=he
   calc
    ∫⁻ t in Icc 0 T,(if I t∈qq k j then (f (C k j) t)^q else 0)
     <= ∫⁻ t in Icc 0 T,(f (C k j) t)^q:=p5
    _<=(e A*(∫⁻ s in C k j,e ((w s)^p))^(1/p))^q:=hv
    _<=(e A*(e (M/(2:O)^(k+1)))^(1/p))^q:=eL (mM' ch (eL hn X)) F.le
    _=e (A^q*(M/(2:O)^(k+1))^(q/p)):=by
      rw[eM _ _ F.le,<- aP,one_div_mul_eq_div,ah y.le F.le,ah X X,
       <- af X]
  have hd:(∑j∈Finset.range (2^k),∫⁻ t in Icc 0 T,(if I t∈qq k j then (f (C k j) t)^q else 0))<=e ((2:O)^k*(A^q*(M/(2:O)^(k+1))^(q/p))):=by
   calc
    (∑j∈Finset.range (2^k),∫⁻ t in Icc 0 T,(if I t∈qq k j then (f (C k j) t)^q else 0))
     <= ∑_j∈Finset.range (2^k),e (A^q*(M/(2:O)^(k+1))^(q/p)):=db hx
    _=(2^k:ℕ)*e (A^q*(M/(2:O)^(k+1))^(q/p)):=(by simp[Finset.sum_const,nsmul_eq_mul])
    _=e ((2:O)^k*(A^q*(M/(2:O)^(k+1))^(q/p))):=(by rw[<- ENNReal.ofReal_natCast,<- af X];push_cast;rfl)
  refine (eL hd X).trans_eq ?_;rw[ah X X,<- ar X,<- af X];congr 1;rw[mul_rpow X X,mul_rpow X X,<- rpow_mul y.le,cF F.ne',rpow_one,<- rpow_mul X,
   show q/p*(1/q)=1/p by field_simp[h5.ne',F.ne'],
   div_rpow d.le X,
   <- rpow_natCast (2:O) k,<- rpow_mul U,
   <- rpow_natCast (2:O) (k+1),<- rpow_mul U,
   <- rpow_natCast ((2:O)^(-(1/p-1/q))) k,<- rpow_mul U]
  have p7:(2:O)^((k:O)*(1/q))*(M^(1/p)/(2:O)^(((k+1:ℕ):O)*(1/p)))=M^(1/p)*(2:O)^(-(1/p))*(2:O)^(-(1/p-1/q)*(k:O)):=by
   have h7:(2:O)^((k:O)*(1/q))/(2:O)^(((k+1:ℕ):O)*(1/p))=(2:O)^(-(1/p))*(2:O)^(-(1/p-1/q)*(k:O)):=(by rw[<- rpow_sub U,<- rpow_add U];congr 1;push_cast;ring)
   calc
    (2:O)^((k:O)*(1/q))*(M^(1/p)/(2:O)^(((k+1:ℕ):O)*(1/p)))
     = M^(1/p)*((2:O)^((k:O)*(1/q))/(2:O)^(((k+1:ℕ):O)*(1/p))):=R0
    _=M^(1/p)*((2:O)^(-(1/p))*(2:O)^(-(1/p-1/q)*(k:O))):=by rw[h7]
    _=M^(1/p)*(2:O)^(-(1/p))*(2:O)^(-(1/p-1/q)*(k:O)):=R0
  calc
   (2:O)^((k:O)*(1/q))*(A*(M^(1/p)/(2:O)^(((k+1:ℕ):O)*(1/p))))
    = A*((2:O)^((k:O)*(1/q))*(M^(1/p)/(2:O)^(((k+1:ℕ):O)*(1/p)))):=R0
   _=A*(M^(1/p)*(2:O)^(-(1/p))*(2:O)^(-(1/p-1/q)*(k:O))):=by rw[p7]
   _=A*M^(1/p)*(2:O)^(-(1/p))*(2:O)^(-(1/p-1/q)*(k:O)):=R0
 set r:O:=(2:O)^(-(1/p-1/q)) with hk;have hi:0<r:=X;have pb:r<1:=(by rw[hk];have pa:-(1/p-1/q)<0:=(by have:1/q<1/p:=one_div_lt_one_div_of_lt h5 x;linarith);exact rpow_lt_one_of_one_lt_of_neg U pa);have p4:∑' k:ℕ,(e r)^k=e (1/(1-r)):=(by rw[ENNReal.tsum_geometric,<- aQ,<- ENNReal.ofReal_sub _ hi.le,one_div,eIv K]);have hf:(∫⁻ s in Icc 0 T,e ((w s)^p))^(1/p)=e (M^(1/p)):=(by rw[<- av c (B λ s=>c7 (b s) _),<- h6,ah d.le X])
 calc
  (∫⁻ t in Icc 0 T,(a t)^q)^(1/q)
   <= ∑' k:ℕ,(∫⁻ t in Icc 0 T,(Fk k t)^q)^(1/q):=hh
  _<=∑' k:ℕ,e (A*M^(1/p)*(2:O)^(-(1/p)))*(e r)^k:=ENNReal.tsum_le_tsum ho
  _=e (A*M^(1/p)*(2:O)^(-(1/p)))*∑' k:ℕ,(e r)^k:=ENNReal.tsum_mul_left
  _=e (A*M^(1/p)*(2:O)^(-(1/p)))*e (1/(1-r)):=(by rw[p4])
  _=e (A*(2:O)^(-(1/p))/(1-r)) *(∫⁻ s in Icc 0 T,e ((w s)^p))^(1/p):=by
    rw[hf,<- af X,<- af X]
    congr 1;ring
end ChristKiselev
section SchrodingerPropagator
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
abbrev L2R3:=Lp (α:=Z) V 2 (Y:Me Z)
def q5 (t:O) (a:Z):V:=
 cE ((-(4*π^2*t*‖a‖^2):O)*G)
lemma qg (t:O) (a:Z):‖q5 t a‖=1:=by unfold q5;exact Complex.norm_exp_ofReal_mul_I _
lemma qI (t:O):Mb (q5 t):=by unfold q5;exact bS.measurable.comp ((bR.measurable.comp ((mC.mul (cN.measurable.pC 2)).neg)).mul mC)
lemma qf (t:O):Continuous (q5 t):=by unfold q5;exact bS.comp ((bR.comp ((H.mul (cN.pow 2)).neg)).mul H)
lemma xG (a:Z):q5 0 a=1:=by simp[q5]
lemma yq (t s:O) (a:Z):q5 (t+s) a=q5 t a*q5 s a:=by simp only[q5,<- Complex.exp_add];congr 1;push_cast;ring
lemma xI (t:O) (a:Z):L (q5 t a)=q5 (-t) a:=by simp only[q5,<- Complex.exp_conj];congr 1;simp only[map_mul,c0,Complex.conj_I];push_cast;ring
lemma qz (t:O) (g:L2R3):MemLp (λ ξ=>q5 t ξ*(g:Q) ξ) 2 Y:=by
 refine (bl g).mono ?_ ?_
 ·exact (qI t).aM.mul (lA g)
 ·exact B λ ξ=>by rw[nM,qg,dX]
def qe (t:O):L2R3 →ₗᵢ[V] L2R3 where
 toFun g:=(qz t g).toLp (λ ξ=>q5 t ξ*(g:Q) ξ)
 map_add' g₁ g₂:=(by apply bn;filter_upwards[(qz t (g₁+g₂)).coeFn_toLp,(qz t g₁).coeFn_toLp,(qz t g₂).coeFn_toLp,lCA' g₁ g₂,lCA' ((qz t g₁).toLp _) ((qz t g₂).toLp _)]with a h1 h2 h3 h4 h5;rw[h1,h5,dx,h2,h3,h4,dx,mul_add])
 map_smul' c g:=(by apply bn;filter_upwards[(qz t (c•g)).coeFn_toLp,(qz t g).coeFn_toLp,ek c g,ek c ((qz t g).toLp _)]with a h1 h2 h3 h4;rw[h1,RingHom.id_apply,h4,dA,h2,h3,dA,dP,dP];ring)
 norm_map' g:=(by simp only[bm,LinearMap.coe_mk,AddHom.coe_mk];congr 1;refine (bj (qz t g).coeFn_toLp).trans ?_;refine eLpNorm_congr_norm_ae (B λ a=>?_);rw[nM,qg,dX])
lemma qw (t:O) (g:L2R3):(qe t g:Q) =ᵐ[Y] λ ξ=>q5 t ξ*(g:Q) ξ:=
 (qz t g).coeFn_toLp
lemma ya (g:L2R3):qe 0 g=g:=by apply bn;filter_upwards[qw 0 g]with ξ a;rw[a,xG,dX]
lemma yb (t s:O) (g:L2R3):qe t (qe s g)=qe (t+s) g:=by apply bn;filter_upwards[qw t (qe s g),qw s g,qw (t+s) g]with ξ h1 h2 h3;rw[h1,h2,h3,yq,dQ]
lemma y5 (t:O) (b a:L2R3):inner V (qe t b) a=inner V b (qe (-t) a):=by rw[bp,bp];refine bq ?_;filter_upwards[qw t b,qw (-t) a]with ξ d c;rw[d,c,dF,dF,map_mul,xI];ring
def o (t:O):L2R3 →ₗᵢ[V] L2R3:=
 ((a7 Z V).symm.toLinearIsometry.comp (qe t)).comp (a7 Z V).toLinearIsometry
lemma yv (f:L2R3):o 0 f=f:=by simp[o,ya]
lemma vh (t s:O) (f:L2R3):o t (o s f)=o (t+s) f:=by simp[o,yb]
lemma vQ (t:O) (f g:L2R3):inner V (o t f) g=inner V f (o (-t) g):=by have b:o t f=(a7 Z V).symm (qe t (a7 Z V f)):=rfl;have a:o (-t) g=(a7 Z V).symm (qe (-t) (a7 Z V g)):=rfl;rw[b,a,<- (a7 Z V).inner_map_map,el,y5,<- (a7 Z V).symm.inner_map_map,LinearIsometryEquiv.symm_apply_apply]
open Classical in
def vF (t:O) (f:Q):Q:=
 if h:MemLp f 2 Y then (o t (h.toLp f):Q) else 0
lemma qW (t:O) {f:Q} (a:MemLp f 2 Y):vF t f=(o t (a.toLp f):Q):=by simp[vF,a]
lemma wt (t:O) (f:Q):AS (vF t f) Y:=by
 by_cases h:MemLp f 2 Y
 ·rw[qW t h];exact lA _
 ·simp[vF,h];exact aestronglyMeasurable_zero
lemma wo (t:O) {f:Q} (a:MemLp f 2 Y):∫⁻ x,e (‖vF t f x‖^2)=∫⁻ x,e (‖f x‖^2):=by rw[qW t a];have b:‖o t (a.toLp f)‖=‖a.toLp f‖:=(o t).norm_map _;have c:∀g:L2R3,∫⁻ x,e (‖(g:Q) x‖^2)=e (‖g‖^2):=λ g=>(by have j:=bm g;have k:eLpNorm (g:Q) 2 Y=(∫⁻ x,e (‖(g:Q) x‖^2))^(1/2:O):=(by rw[bi U U];simp only[aT];congr 1;refine b5 λ x=>?_;rw[<- aU,ah,rpow_two]);have d:eLpNorm (g:Q) 2 Y≠⊤:=bo g;rw[j,ar toReal_nonneg,ap d,k,<- aR,<- aP];norm_num);rw[c,b,<- c];refine ej ?_;filter_upwards[a.coeFn_toLp]with x h;rw[h]
lemma yh (t:O) {b a:Q} (d:MemLp b 2 Y) (c:MemLp a 2 Y):∀ᵐ x,‖vF t (b+a) x‖<=‖vF t b x‖+‖vF t a x‖:=by have f:MemLp (b+a) 2 Y:=d.add c;rw[qW t f,qW t d,qW t c];have g:f.toLp (b+a)=d.toLp b+c.toLp a:=(by apply bn;filter_upwards[f.coeFn_toLp,lCA' (d.toLp b) (c.toLp a),d.coeFn_toLp,c.coeFn_toLp]with x ha hb hc hd;rw[ha,hb,dx,dx,hc,hd]);rw[g,map_add];filter_upwards[lCA' (o t (d.toLp b)) (o t (c.toLp a))]with x h;rw[h,dx];exact bL _ _
lemma qi (r:O):‖(fC r:V)‖=1:=
 mem_sphere_zero_iff_norm.mp (fC r).2
lemma vs {f:Q} (b:D f Y) (a:MemLp f 2 Y):((a7 Z V (a.toLp f):L2R3):Q) =ᵐ[Y] 𝓕 f:=by
 have j:Continuous (𝓕 f):=vFC c2 (innerSL O).continuous₂ b;have w:∀c,‖𝓕 f c‖<=∫x,‖f x‖:=λ c=>by
  rw[c4]
  calc
   ‖∫x,fC (-⟪x,c⟫_O)•f x‖
    <= ∫x,‖fC (-⟪x,c⟫_O)•f x‖:=bu _
   _=∫x,‖f x‖:=by
     refine bq (B λ x=>?_)
     simp[dM,qi]
 have s:LocallyIntegrable (λ c=>((a7 Z V (a.toLp f):L2R3):Q) c - 𝓕 f c) Y:=((bl _).locallyIntegrable U).sub j.locallyIntegrable
 suffices hzero:(λ c=>((a7 Z V (a.toLp f):L2R3):Q) c - 𝓕 f c) =ᵐ[Y] 0 by filter_upwards[hzero]with c y;exact sub_eq_zero.mp y
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero s λ g hg_smth hg_supp=>?_;let k:SW Z V:=(hg_supp.comp_left c1).toSchwartzMap (aa.contDiff.comp hg_smth);have d:∀c,(k:Q) c=(g c:V):=λ _=>rfl;have h:∀c,L ((k:Q) c)=(g c:V):=λ c=>(by rw[d,c0]);have r:inner V (k.toLp 2 Y) (a7 Z V (a.toLp f))=∫c,g c•𝓕 f c:=(by have M:inner V (k.toLp 2 Y) (a7 Z V (a.toLp f))=inner V ((𝓕⁻ k).toLp 2 Y) (a.toLp f):=(by have E:=(a7 Z V).symm.inner_map_map (k.toLp 2 Y) (a7 Z V (a.toLp f));rw[LinearIsometryEquiv.symm_apply_apply] at E;rw[<- E];congr 1;exact SchwartzMap.toLp_fourierInv_eq k);rw[M,bp];have v:∫x,inner V (((𝓕⁻ k).toLp 2 Y:Q) x) ((a.toLp f:Q) x)=∫x,L (((𝓕⁻ k:SW Z V):Q) x)*f x:=(by refine bq ?_;filter_upwards[dH (𝓕⁻ k) 2 Y,a.coeFn_toLp]with x E S;rw[E,S,dF,dR]);rw[v];have n:∀x,L (((𝓕⁻ k:SW Z V):Q) x)=∫c,fC (-⟪x,c⟫_O)•(g c:V):=λ x=>(by rw[sFI,c5];rw[<- integral_conj];refine bq (B λ c=>?_);simp only[dM,dP,map_mul,h];congr 1;rw[c3,c3,<- Complex.exp_conj];congr 1;simp[c9 x c,dR,map_ofNat]);simp_rw[n];have q:D (uC λ x c:Z=>(fC (-⟪x,c⟫_O)•(g c:V))*f x) (volume.prod Y):=(by have R:AS (uC λ x c:Z=>(fC (-⟪x,c⟫_O)•(g c:V))*f x) (volume.prod Y):=(by have N:Continuous (λ p:Z × Z=>fC (-⟪p.1,p.2⟫_O)•(g p.2:V)):=(c2.comp (continuous_inner.neg)).smul (bR.comp (hg_smth.cn.comp dr));exact N.aM.mul (b.aM.comp_fst));have I:D (uC λ x c:Z=>‖f x‖*‖(g c:V)‖) (volume.prod Y):=b.norm.mul_prod (k.integrable.norm);refine I.mono' R (B λ ⟨x,c⟩=>?_);simp[uC,dM,qi,dR]);have F:∫x,(∫c,fC (-⟪x,c⟫_O)•(g c:V))*f x=∫c,(g c:V)*𝓕 f c:=(by have z:∀x,(∫c,fC (-⟪x,c⟫_O)•(g c:V))*f x=∫c,(fC (-⟪x,c⟫_O)•(g c:V))*f x:=λ x=>(integral_mul_const _ _).symm;simp_rw[z];rw[integral_integral_swap q];refine bq (B λ c=>?_);dsimp only;rw[c4,<- bz];refine bq (B λ x=>?_);simp only[dM,dP];ring);rw[F];refine bq (B λ c=>?_);dsimp only;rw[bQ]);have m:inner V (k.toLp 2 Y) (a7 Z V (a.toLp f))=∫c,g c•((a7 Z V (a.toLp f):L2R3):Q) c:=(by rw[bp];refine bq ?_;filter_upwards[dH k 2 Y]with c y;rw[y,dF,h,bQ,dR]);have C:D (λ c=>g c•((a7 Z V (a.toLp f):L2R3):Q) c) Y:=(by have E:D (λ c=>(k:Q) c*((a7 Z V (a.toLp f):L2R3):Q) c) Y:=(k.memLp 2 Y).integrable_mul (bl _);refine E.congr (B λ c=>?_);dsimp only;rw[d,bQ]);have A:D (λ c=>g c•𝓕 f c) Y:=by
  refine (k.integrable.norm.const_mul (∫x,‖f x‖)).mono' ?_ ?_
  ·exact (hg_smth.cn.smul j).aM
  ·exact B λ c=>(by rw[dO,c6,d,bO,c6,dR];exact ax (w c) (cb _))
 have t:∫c,g c•(((a7 Z V (a.toLp f):L2R3):Q) c - 𝓕 f c)=(∫c,g c•((a7 Z V (a.toLp f):L2R3):Q) c) - ∫c,g c•𝓕 f c:=(by simp_rw[smul_sub];exact bB C A);rw[t,<- m,r,e0]
lemma qA {g:Q} (b:D g Y) (a:MemLp g 2 Y):(((a7 Z V).symm (a.toLp g):L2R3):Q) =ᵐ[Y] 𝓕⁻ g:=by
 have j:Continuous (𝓕⁻ g):=vFC c2 (innerSL O).continuous₂.neg b;have w:∀x,‖𝓕⁻ g x‖<=∫c,‖g c‖:=λ x=>(by rw[c5];refine (bu _).trans_eq ?_;refine bq (B λ c=>?_);simp[dM,qi]);have r:LocallyIntegrable (λ x=>(((a7 Z V).symm (a.toLp g):L2R3):Q) x - 𝓕⁻ g x) Y:=((bl _).locallyIntegrable U).sub j.locallyIntegrable
 suffices hzero:(λ x=>(((a7 Z V).symm (a.toLp g):L2R3):Q) x - 𝓕⁻ g x) =ᵐ[Y] 0 by filter_upwards[hzero]with x M;exact sub_eq_zero.mp M
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero r λ h hh_smth hh_supp=>?_;let k:SW Z V:=(hh_supp.comp_left c1).toSchwartzMap (aa.contDiff.comp hh_smth);have d:∀x,(k:Q) x=(h x:V):=λ _=>rfl;have f:∀x,L ((k:Q) x)=(h x:V):=λ x=>c0 _;have q:inner V (k.toLp 2 Y) ((a7 Z V).symm (a.toLp g))=∫x,h x•𝓕⁻ g x:=(by have I:inner V (k.toLp 2 Y) ((a7 Z V).symm (a.toLp g))=inner V ((𝓕 k).toLp 2 Y) (a.toLp g):=(by have C:=(a7 Z V).inner_map_map (k.toLp 2 Y) ((a7 Z V).symm (a.toLp g));rw[el] at C;rw[<- C];congr 1;exact sTF k);rw[I,bp];have v:∫c,inner V (((𝓕 k).toLp 2 Y:Q) c) ((a.toLp g:Q) c)=∫c,L (((𝓕 k:SW Z V):Q) c)*g c:=(by refine bq ?_;filter_upwards[dH (𝓕 k) 2 Y,a.coeFn_toLp]with c C S;rw[C,S,dF,dR]);rw[v];have t:∀c,L (((𝓕 k:SW Z V):Q) c)=∫x,fC ⟪x,c⟫_O•(h x:V):=λ c=>(by rw[dG,c4,<- integral_conj];refine bq (B λ x=>?_);simp only[dM,dP,map_mul,f];congr 1;rw[c3,c3,<- Complex.exp_conj];congr 1;simp[dR,map_ofNat]);simp_rw[t];have n:D (uC λ c x:Z=>(fC ⟪x,c⟫_O•(h x:V))*g c) (volume.prod Y):=(by have R:AS (uC λ c x:Z=>(fC ⟪x,c⟫_O•(h x:V))*g c) (volume.prod Y):=(by have N:Continuous (λ p:Z × Z=>fC ⟪p.2,p.1⟫_O•(h p.2:V)):=(c2.comp (continuous_inner.comp (dr.prodMk dq))).smul (bR.comp (hh_smth.cn.comp dr));exact N.aM.mul (b.aM.comp_fst));have F:D (uC λ c x:Z=>‖g c‖*‖(h x:V)‖) (volume.prod Y):=b.norm.mul_prod (k.integrable.norm);refine F.mono' R (B λ ⟨c,x⟩=>?_);simp[uC,dM,qi,dR]);have E:∫c,(∫x,fC ⟪x,c⟫_O•(h x:V))*g c=∫x,(h x:V)*𝓕⁻ g x:=(by have y:∀c,(∫x,fC ⟪x,c⟫_O•(h x:V))*g c=∫x,(fC ⟪x,c⟫_O•(h x:V))*g c:=λ c=>(integral_mul_const _ _).symm;simp_rw[y];rw[integral_integral_swap n];refine bq (B λ x=>?_);dsimp only;rw[c5,<- bz];refine bq (B λ c=>?_);simp only[dM,dP,c9 c x];ring);rw[E];refine bq (B λ x=>?_);dsimp only;rw[bQ]);have m:inner V (k.toLp 2 Y) ((a7 Z V).symm (a.toLp g))=∫x,h x•(((a7 Z V).symm (a.toLp g):L2R3):Q) x:=(by rw[bp];refine bq ?_;filter_upwards[dH k 2 Y]with x M;rw[M,dF,f,bQ,dR]);have A:D (λ x=>h x•(((a7 Z V).symm (a.toLp g):L2R3):Q) x) Y:=(by have C:D (λ x=>(k:Q) x*(((a7 Z V).symm (a.toLp g):L2R3):Q) x) Y:=(k.memLp 2 Y).integrable_mul (bl _);refine C.congr (B λ x=>?_);dsimp only;rw[d,bQ]);have z:D (λ x=>h x•𝓕⁻ g x) Y:=by
  refine (k.integrable.norm.const_mul (∫c,‖g c‖)).mono' ?_ ?_
  ·exact (hh_smth.cn.smul j).aM
  ·exact B λ x=>(by rw[dO,c6,d,bO,c6,dR];exact ax (w x) (cb _))
 have s:∫x,h x•((((a7 Z V).symm (a.toLp g):L2R3):Q) x - 𝓕⁻ g x)=(∫x,h x•(((a7 Z V).symm (a.toLp g):L2R3):Q) x) - ∫x,h x•𝓕⁻ g x:=(by simp_rw[smul_sub];exact bB A z);rw[s,<- m,q,e0]
lemma wE {t:O} (d:t≠0) {f:Q} (c:D f Y) (a:MemLp f 2 Y):∀ᵐ x,‖vF t f x‖<=(4*π*|t|)^(-(3/2:O))*∫y,‖f y‖:=by
 have h5:((a7 Z CC (a.toLp f):L2R3):Q) =ᵐ[Y] 𝓕 f:=vs c a;have h6:MemLp (𝓕 f) 2 Y:=(bl _).ae_eq h5;have q:Continuous (𝓕 f):=vFC c2 (innerSL O).continuous₂ c;have hp:∀j,‖𝓕 f j‖<=∫y,‖f y‖:=λ j=>by
  rw[c4]
  calc
   ‖∫y,fC (-⟪y,j⟫_O)•f y‖
    <= ∫y,‖fC (-⟪y,j⟫_O)•f y‖:=bu _
   _=∫y,‖f y‖:=by
     refine bq (B λ y=>?_)
     simp[dM,qi]
 let b:ℕ -> CC:=λ n=>((4*π^2:O):CC)*(((1/((n:O)+1):O):CC)+(t:CC)*G);have z:∀n:ℕ,0<(b n).re:=λ n=>(by have hh:(b n).re=4*π^2*(1/((n:O)+1)):=(by dsimp only[b];rw[Complex.re_ofReal_mul,Complex.add_re,Complex.ofReal_re,bY,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im];ring);rw[hh];positivity);have s:∀n:ℕ,4*π^2*|t|<=‖b n‖:=λ n=>by
  dsimp only[b];have h1:‖((4*π^2:O):CC)‖=4*π^2:=(by rw[bO,rNN' X]);have h2:|t|<=‖(((1/((n:O)+1):O):CC)+(t:CC)*G)‖:=by
   have pb:(((1/((n:O)+1):O):CC)+(t:CC)*G).im=t:=by simp
   calc
    |t|=|(((1/((n:O)+1):O):CC)+(t:CC)*G).im|:=by rw[pb]
    _<=‖(((1/((n:O)+1):O):CC)+(t:CC)*G)‖:=Complex.abs_im_le_norm _
  rw[nM,h1];exact aw h2 X
 let m:ℕ->Q:=λ n j=>cE (-(b n)*((‖j‖^2:O):CC));have r:∀n j,‖m n j‖<=1:=λ n j=>(by dsimp only[m];rw[Complex.norm_exp];apply Real.exp_le_one_iff.mpr;have hh:(-(b n)*((‖j‖^2:O):CC)).re=-((b n).re*‖j‖^2):=(by rw[dR,Complex.re_ofReal_mul,Complex.neg_re];ring);rw[hh];nlinarith[z n,sN ‖j‖]);have T:∀n,D (m n) Y:=λ n=>(by have h:=GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=Z) (z n) 0 0;simpa[m] using h);have k:∀n,Continuous (m n):=λ n=>bS.comp (H.mul (bR.comp (cN.pow 2)));let g:ℕ->Q:=λ n j=>m n j*𝓕 f j;have pc:∀n,D (g n) Y:=λ n=>by
  refine ((T n).norm.const_mul (∫y,‖f y‖)).mono' ?_ ?_
  ·exact ((k n).mul q).aM
  ·exact B λ j=>(by dsimp only[g];rw[nM,dR];exact ax (hp j) (P _))
 have v:∀n,MemLp (g n) 2 Y:=λ n=>(by refine h6.mono ((k n).mul q).aM (B λ j=>?_);dsimp only[g];rw[nM];exact cw (P _) (r n j));have F:∀n x,‖𝓕⁻ (g n) x‖<=(4*π*|t|)^(-(3/2:O))*∫y,‖f y‖:=by
  intro n x;have N:D (uC λ j y:Z=>fC ⟪x,j⟫_O•(m n j*(fC (-⟪y,j⟫_O)•f y))) (volume.prod Y):=by
   have hk:AS (uC λ j y:Z=>fC ⟪x,j⟫_O•(m n j*(fC (-⟪y,j⟫_O)•f y))) (volume.prod Y):=by
    have pf:Continuous (λ p:Z × Z=>fC ⟪x,p.1⟫_O•(m n p.1*(fC (-⟪p.2,p.1⟫_O):CC))):=by
     have p2:Continuous (λ p:Z × Z=>fC ⟪x,p.1⟫_O):=c2.comp (H.inner dq);have p1:Continuous (λ p:Z × Z=>(fC (-⟪p.2,p.1⟫_O):CC)):=
      continuous_subtype_val.comp (c2.comp ((dr.inner dq).neg))
     exact p2.smul (((k n).comp dq).mul p1)
    have pe:(uC λ j y:Z=>fC ⟪x,j⟫_O•(m n j*(fC (-⟪y,j⟫_O)•f y)))=λ p:Z × Z=>(fC ⟪x,p.1⟫_O•(m n p.1*(fC (-⟪p.2,p.1⟫_O):CC)))*f p.2:=(by ext ⟨j,y⟩;simp[uC,dM,dQ]);rw[pe];exact pf.aM.mul (c.aM.comp_snd)
   have hn:D (uC λ j y:Z=>‖m n j‖*‖f y‖) (volume.prod Y):=(T n).norm.mul_prod c.norm;refine hn.mono' hk (B λ ⟨j,y⟩=>?_);simp[uC,dM,qi]
  have hd:𝓕⁻ (g n) x=∫y,𝓕 (m n) (y-x)*f y:=by
   rw[c5];have hv:∀j,fC ⟪j,x⟫_O•g n j=∫y,fC ⟪x,j⟫_O•(m n j*(fC (-⟪y,j⟫_O)•f y)):=λ j=>(by dsimp only[g];rw[c9 j x,c4,dM,dP,<- bz,<- bz];refine bq (B λ y=>?_);simp only[dM,dP]);simp_rw[hv];rw[integral_integral_swap N];refine bq (B λ y=>?_);dsimp only;rw[c4,<- integral_mul_const];refine bq (B λ j=>?_);simp only[dM,dP];have hz:(fC ⟪x,j⟫_O:CC)*(fC (-⟪y,j⟫_O):CC)=(fC (-⟪j,y-x⟫_O):CC):=(by rw[c3,c3,c3,<- Complex.exp_add];congr 1;rw[inner_sub_right,c9 j y,c9 j x];push_cast;ring)
   calc
    (fC ⟪x,j⟫_O:CC)*(m n j*((fC (-⟪y,j⟫_O):CC)*f y))
     = ((fC ⟪x,j⟫_O:CC)*(fC (-⟪y,j⟫_O):CC))*m n j*f y:=R0
    _=(fC (-⟪j,y-x⟫_O):CC)*m n j*f y:=by rw[hz]
  rw[hd];have hc:∀w:Z,‖𝓕 (m n) w‖<=(4*π*|t|)^(-(3/2:O)):=by
   intro w;have p8:=fourier_gaussian_innerProductSpace (V:=Z) (z n) w;have p9:Module.finrank O Z=3:=finrank_euclideanSpace_fin
   rw[p9] at p8;have hy:𝓕 (m n) w=((π:CC)/b n)^((3:CC)/2) *cE (-(π:CC)^2*((‖w‖^2:O):CC)/b n):=(by simpa[m] using p8);rw[hy,nM];have hm:‖cE (-(π:CC)^2*((‖w‖^2:O):CC)/b n)‖<=1:=(by rw[Complex.norm_exp];apply Real.exp_le_one_iff.mpr;have hh:(-(π:CC)^2*((‖w‖^2:O):CC)/b n).re=-(π^2*‖w‖^2*(b n).re/Complex.normSq (b n)):=(by have hj:-(π:CC)^2*((‖w‖^2:O):CC)=((-(π^2*‖w‖^2):O):CC):=(by push_cast;ring);rw[div_eq_mul_inv,hj,Complex.re_ofReal_mul,Complex.inv_re];ring);rw[hh];have p6:0<=Complex.normSq (b n):=Complex.normSq_nonneg _;have p5:0<=π^2*‖w‖^2*(b n).re:=mN X (z n).le;linarith[dN p5 p6]);have hi:‖((π:CC)/b n)^((3:CC)/2)‖<=(4*π*|t|)^(-(3/2:O)):=by
    have M:(π:CC)/b n≠0:=(by apply div_ne_zero (cNZ.mpr pi_ne_zero);intro h0;have:=z n;rw[h0,Complex.zero_re] at this;exact lt_irrefl 0 this);have I:‖((π:CC)/b n)^((3:CC)/2)‖=‖(π:CC)/b n‖^(3/2:O):=by
     rw[Complex.cpow_def_of_ne_zero M,Complex.norm_exp,Real.rpow_def_of_pos (norm_pos_iff.mpr M)];congr 1;have ph:((3:CC)/2)=((3/2:O):CC):=by push_cast;rfl
     rw[ph,bY,Complex.ofReal_re,Complex.ofReal_im,dZ,cQ,Complex.log_re]
    rw[I,norm_div,bO,rNN' pi_pos.le];have hb:π/‖b n‖<=(4*π*|t|)⁻¹:=(by have pg:0<4*π*|t|:=X;have ho:0<‖b n‖:=lT X (s n);rw[cz ho,inv_mul_eq_div,lDI pg];have:=s n;nlinarith[pi_pos,abs_pos.mpr d]);rw[rpow_neg X,<- inv_rpow X];exact rpow_le_rpow X hb U
   exact (mul_le_of_le_one_right (P _) hm).trans hi
  calc
   ‖∫y,𝓕 (m n) (y-x)*f y‖
    <= ∫y,‖𝓕 (m n) (y-x)*f y‖:=bu _
   _<=∫y,(4*π*|t|)^(-(3/2:O))*‖f y‖:=by
     refine bt (B λ _=>P _) (c.norm.const_mul _) (B λ y=>?_)
     dsimp only;rw[nM]
     exact ax (hc (y-x)) (P _)
   _=(4*π*|t|)^(-(3/2:O))*∫y,‖f y‖:=bz _ _
 have C:Tendsto (λ n:ℕ=>(a7 Z CC).symm ((v n).toLp (g n))) atTop (𝓝 (o t (a.toLp f))):=by
  have h9:o t (a.toLp f)=(a7 Z CC).symm (qe t (a7 Z CC (a.toLp f))):=rfl;rw[h9];refine ((a7 Z CC).symm.cn.tendsto _).comp ?_;rw[eu];have h8:∀n:ℕ,‖(v n).toLp (g n)-qe t (a7 Z CC (a.toLp f))‖^2=∫j,‖(m n j-q5 t j)*𝓕 f j‖^2:=λ n=>(by have E:(((v n).toLp (g n)-qe t (a7 Z CC (a.toLp f)):L2R3):Q) =ᵐ[Y] λ j=>(m n j-q5 t j)*𝓕 f j:=(by filter_upwards[ei ((v n).toLp (g n)) _,(v n).coeFn_toLp,qw t _,h5]with j h1 h2 h3 h4;rw[h1,dy,h2,h3,h4];dsimp only[g];ring);have ha:=(bl ((v n).toLp (g n)-qe t (a7 Z CC (a.toLp f)))).ae_eq E;have hs:‖(v n).toLp (g n)-qe t (a7 Z CC (a.toLp f))‖^2=(∫⁻ j,e (‖(m n j-q5 t j)*𝓕 f j‖^2)).toReal:=(by have h2:eLpNorm (((v n).toLp (g n)-qe t (a7 Z CC (a.toLp f)):L2R3):Q) 2 Y=(∫⁻ j,e (‖(m n j-q5 t j)*𝓕 f j‖^2))^(1/2:O):=(by rw[bj E,bi U U];simp only[aT];congr 1;refine b5 λ j=>?_;rw[<- aU,ah,rpow_two]);rw[bm,<- toReal_pow,h2,<- aR,<- aP];norm_num);rw[hs];have hl:D (λ j=>‖(m n j-q5 t j)*𝓕 f j‖^2) Y:=ha.norm.integrable_sq;rw[<- av hl (B λ _=>sN _),toReal_ofReal (iN λ _=>sN _)]);have A:Tendsto (λ n:ℕ=>∫j,‖(m n j-q5 t j)*𝓕 f j‖^2) atTop (𝓝 0):=by
   have hn:D (λ j=>4*‖𝓕 f j‖^2) Y:=h6.norm.integrable_sq.const_mul 4;have h0:(0:O)=∫ pl:Z,(0:O):=(by simp);rw[h0];refine ev (λ j=>4*‖𝓕 f j‖^2) ?_ hn ?_ ?_
   ·intro n
    exact (((k n).sub (qf t)).mul q).norm.pow 2 |>.aM
   ·intro n
    exact B λ j=>by
     rw[rNN' (sN _),nM,mP];have pk:‖m n j-q5 t j‖<=2:=by
      calc
       ‖m n j-q5 t j‖<=‖m n j‖+‖q5 t j‖:=bM _ _
       _<=1+1:=bJ (r n j) (qg t j).le
       _=2:=U
     have pa:‖m n j-q5 t j‖^2<=4:=(by nlinarith[P (m n j-q5 t j)]);exact ax pa (sN _)
   ·refine B λ j=>?_
    have hu:Tendsto (λ n:ℕ=>m n j) atTop (𝓝 (q5 t j)):=(by have he:Tendsto (λ n:ℕ=>-(b n)*((‖j‖^2:O):CC)) atTop (𝓝 ((-(4*π^2*t*‖j‖^2):O)*G)):=(by have pj:Tendsto (λ n:ℕ=>(1/((n:O)+1):O)) atTop (𝓝 0):=ew;have p3:Tendsto (λ n:ℕ=>((1/((n:O)+1):O):CC)) atTop (𝓝 0):=(bR.tendsto 0).comp pj;have hw:Tendsto b atTop (𝓝 (((4*π^2:O):CC)*((0:CC)+(t:CC)*G))):=es.mul (p3.add es);have p7:=(hw.neg).mul_const ((‖j‖^2:O):CC);convert p7 using 2;push_cast;ring);exact (bS.tendsto _).comp he);have h7:Tendsto (λ n:ℕ=>‖(m n j-q5 t j)*𝓕 f j‖^2) atTop (𝓝 0):=(by have h1:=((hu.sub (es (x:=q5 t j))).mul_const (𝓕 f j)).norm.pow 2;simpa using h1);exact h7
  have hg:=(aL.tendsto 0).comp A;rw[aK] at hg;refine hg.congr λ n=>?_;dsimp only[Function.comp_apply];rw[<- h8 n,aJ (P _)]
 have hf:TendstoInMeasure Y (λ n:ℕ=>(((a7 Z CC).symm ((v n).toLp (g n)):L2R3):Q)) atTop ((o t (a.toLp f):L2R3):Q):=(by refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) U U (λ n=>lA _) (lA _) ?_;have h1:=(eu.mp C);have h2:=(al.tendsto 0).comp h1;rw[an] at h2;refine h2.congr λ n=>?_;dsimp only[Function.comp_apply];rw[bm,ap (bo _)];exact bj (ei _ _));obtain ⟨φ,p4,hq⟩:=hf.exists_seq_tendsto_ae;rw[qW t a];have S:∀ᵐ x,∀n:ℕ,(((a7 Z CC).symm ((v (φ n)).toLp (g (φ n))):L2R3):Q) x=𝓕⁻ (g (φ n)) x:=ae_all_iff.mpr λ n=>qA (pc (φ n)) (v (φ n));filter_upwards[hq,S]with x hr hx;have R:Tendsto (λ n=>‖𝓕⁻ (g (φ n)) x‖) atTop (𝓝 ‖(o t (a.toLp f):Q) x‖):=(by refine hr.norm.congr λ n=>?_;rw[hx n]);exact le_of_tendsto' R λ n=>F (φ n) x
lemma xx {t r:O} (c:t≠0) (d:2<r) {f:Q} (b:MemLp f 2 Y) (a:D (λ x=>‖f x‖^(r/(r-1))) Y):∫⁻ x,e (‖vF t f x‖^r)<=e (4*r*2^(r-2)/(r-2) *((4*π*|t|)^(-(3/2:O)))^(r-2) *(∫x,‖f x‖^(r/(r-1)))^(r-1)):=xk Y (M:=(4*π*|t|)^(-(3/2:O))) (r:=r) X d (λ g _=>wt t g) (λ h f₂ h₁ h₂=>yh t h₁ h₂) (λ g hg1 hg2=>wE c hg1 hg2) (λ g hg2=>(wo t hg2).le) b a
end SchrodingerPropagator
section StrichartzEstimates
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
lemma qm (f:L2R3):Continuous (λ t:O=>o t f):=by
 rw[continuous_iff_continuousAt];intro a;rw[ContinuousAt,eu];set g:L2R3:=a7 Z V f;have d:∀t:O,‖o t f-o a f‖^2=∫b,‖(q5 t b-q5 a b)*(g:Q) b‖^2:=λ t=>(by have q:‖o t f-o a f‖=‖qe t g-qe a g‖:=(by have m:o t f-o a f=(a7 Z V).symm (qe t g-qe a g):=(by rw[cK];rfl);rw[m,(a7 Z V).symm.norm_map]);rw[q];have c:((qe t g-qe a g:L2R3):Q) =ᵐ[Y] λ b=>(q5 t b-q5 a b)*(g:Q) b:=(by filter_upwards[ei (qe t g) (qe a g),qw t g,qw a g]with b q r h3;rw[q,dy,r,h3];ring);have n:=(bl (qe t g-qe a g)).ae_eq c;have r:eLpNorm ((qe t g-qe a g:L2R3):Q) 2 Y=(∫⁻ b,e (‖(q5 t b-q5 a b)*(g:Q) b‖^2))^(1/2:O):=(by rw[bj c,bi U U];simp only[aT];congr 1;refine b5 λ b=>?_;rw[<- aU,ah,rpow_two]);have k:‖qe t g-qe a g‖^2=(∫⁻ b,e (‖(q5 t b-q5 a b)*(g:Q) b‖^2)).toReal:=(by rw[bm,<- toReal_pow,r,<- aR,<- aP];norm_num);rw[k,<- av n.norm.integrable_sq (B λ _=>sN _),toReal_ofReal (iN λ _=>sN _)]);have j:Tendsto (λ t:O=>∫b,‖(q5 t b-q5 a b)*(g:Q) b‖^2) (𝓝 a) (𝓝 0):=by
  have p:D (λ b=>4*‖(g:Q) b‖^2) Y:=(bl g).norm.integrable_sq.const_mul 4;have w:(0:O)=∫ y:Z,(0:O):=(by simp);rw[w];refine tIF (λ b=>4*‖(g:Q) b‖^2) ?_ ?_ p ?_
  ·exact B λ t=>(((qf t).sub (qf a)).aM.mul (lA g)).norm.pow 2
  ·exact B λ t=>B λ b=>by
    rw[rNN' (sN _),nM,mP];have s:‖q5 t b-q5 a b‖<=2:=by
     calc
      ‖q5 t b-q5 a b‖<=‖q5 t b‖+‖q5 a b‖:=bM _ _
      _=2:=by rw[qg,qg];norm_num
    have k:‖q5 t b-q5 a b‖^2<=4:=(by nlinarith[P (q5 t b-q5 a b)]);exact ax k (sN _)
  ·refine B λ b=>?_
   have v:Continuous (λ t:O=>q5 t b):=(by unfold q5;exact bS.comp ((bR.comp (((H.mul ds).mul H).neg)).mul H));have q:=(((v.tendsto a).sub (es (x:=q5 a b))).mul_const ((g:Q) b)).norm.pow 2;simpa using q
 have h:=(aL.tendsto 0).comp j;rw[aK] at h;refine h.congr λ t=>?_;dsimp only[Function.comp_apply];rw[<- d t,aJ (P _)]
lemma wW:Continuous (λ p:O × L2R3=>o p.1 p.2):=by rw[Metric.continuous_iff];intro ⟨c,a⟩ d j;have k:=Metric.continuous_iff.mp (qm a) c (d/2) K;obtain ⟨h,g,b⟩:=k;refine ⟨min h (d/2),cv g K,λ ⟨t,f⟩ hdist=>?_⟩;rw[Prod.dist_eq,max_lt_iff] at hdist;have h1:dist (o t f) (o t a)<d/2:=(by rw[cR,<- cK,(o t).norm_map,<- cR];exact hdist.2.trans_le (cu _ _));have h2:dist (o t a) (o c a)<d/2:=b t (hdist.1.trans_le (ct _ _));exact (dist_triangle _ (o t a) _).trans_lt K
lemma v4 {X:Type*} [a6 X] {a:Me X} {t:X->O} {F:X -> L2R3} (b:AS t a) (c:AS F a):AS (λ x=>o (t x) (F x)) a:=by
 let j:=b.mk t;let h:=c.mk F;have d:=b.stronglyMeasurable_mk;have g:=c.stronglyMeasurable_mk;refine ⟨λ x=>o (j x) (h x),?_,?_⟩
 ·refine stronglyMeasurable_of_tendsto atTop (f:=λ n x=>o (d.approx n x) (g.approx n x)) (λ n=>((d.approx n).pair (g.approx n) |>.map (λ p:O × L2R3=>o p.1 p.2)).stronglyMeasurable) ?_
  rw[tendsto_pi_nhds];intro x;rw[Metric.tendsto_atTop];intro s y;have w:=Metric.tendsto_atTop.mp (g.tendsto_approx x) (s/2) K;have v:=Metric.tendsto_atTop.mp (((qm (h x)).tendsto (j x)).comp (d.tendsto_approx x)) (s/2) K;obtain ⟨r,m⟩:=w;obtain ⟨q,k⟩:=v;refine ⟨max r q,λ n hn=>?_⟩;have ha:dist (o (d.approx n x) (g.approx n x)) (o (d.approx n x) (h x)) < s/2:=(by rw[cR,<- cK,(o _).norm_map,<- cR];exact m n (le_trans (cm _ _) hn));have hb:dist (o (d.approx n x) (h x)) (o (j x) (h x)) < s/2:=k n (le_trans (co _ _) hn);exact (dist_triangle _ _ _).trans_lt K
 ·filter_upwards[b.ae_eq_mk,c.ae_eq_mk]with x w v
  rw[w,v]
lemma wd {F:O -> L2R3} {a:Me O} (b:AS F a):AS (λ s=>o (-s) (F s)) a:=
 v4 continuous_neg.aM b
lemma ql {F:O -> L2R3} {E:Set O} (a:iO F E Y):iO (λ s=>o (-s) (F s)) E Y:=
 a.norm.mono' (wd a.aM) (B λ s=>by rw[(o (-s)).norm_map])
def qo (r:O) (v:L2R3):EE:=
 ∫⁻ x,e (‖(v:Q) x‖^r)
def q0 (r:O) (v:L2R3):EE:=
 (qo r v)^(1/r)
lemma v0 {r:O} {v:L2R3} {f:Q} (h:(v:Q) =ᵐ[Y] f):qo r v=∫⁻ x,e (‖f x‖^r):=by unfold qo;refine ej ?_;filter_upwards[h]with x a;rw[a]
lemma xT {r:O} {v:L2R3} {f:Q} (h:(v:Q) =ᵐ[Y] f):q0 r v=(∫⁻ x,e (‖f x‖^r))^(1/r):=by unfold q0;rw[v0 h]
lemma yf {r:O} (a:0<r):qo r 0=0:=by rw[v0 (Lp.coeFn_zero V 2 Y)];simp[aN a.ne']
lemma wu {r:O} (a:0<r):q0 r 0=0:=by unfold q0;rw[yf a,er X]
lemma wM {r:O} (a:0<r) (v:L2R3):qo r v=0↔v=0:=by
 constructor
 ·intro d
  have h:AM (λ x=>e (‖(v:Q) x‖^r)) Y:=(((lA v).norm.aE).pC r).ennreal_ofReal;have c:=(bb h).mp d;apply bn;filter_upwards[c,Lp.coeFn_zero V 2 Y]with x f g;rw[g,dz];simp only[dz,eRZ'] at f
  by_contra hne
  have b:0<‖(v:Q) x‖:=norm_pos_iff.mpr hne;exact not_lt.mpr f (aI b r)
 ·intro d;rw[d,yf a]
lemma wC {r:O} (a:0<r) (v:L2R3):q0 r v=0↔v=0:=by
 unfold q0;rw[ENNReal.rpow_eq_zero_iff];constructor
 ·rintro (⟨b,_⟩ | ⟨_,c⟩)
  ·exact (wM a v).mp b
  ·linarith[show (0:O)<1/r by positivity]
 ·intro b;left;exact ⟨(wM a v).mpr b,X⟩
lemma wv {r:O} (a:0<r) (c:V) (v:L2R3):q0 r (c•v)=e ‖c‖*q0 r v:=by unfold q0;rw[v0 (ek c v)];have b:∀x,e (‖(c•(v:Q)) x‖^r)=e (‖c‖^r)*e (‖(v:Q) x‖^r):=λ x=>(by rw[dA,dP,nM,mul_rpow (P _) (P _),af (c7 (P _) _)]);simp_rw[b];rw[b2 _ _ am,eM _ _ X,ah (c7 (P _) _) X,<- rpow_mul (P _),cF a.ne',rpow_one];rfl
lemma vn {r:O} (c:1<=r) (b a:L2R3):q0 r (b+a)<=q0 r b+q0 r a:=by have f:0<r:=K;have h:q0 r (b+a)<=(∫⁻ x,(e ‖(b:Q) x‖+e ‖(a:Q) x‖)^r)^(1/r):=(by unfold q0;rw[v0 (lCA' b a)];refine eL (b7 λ x=>?_) X;rw[dx,<- ag (P _) (P _),ah X f.le];exact ai (rpow_le_rpow (P _) (bL _ _) f.le));have g:=aZ ((lA b).norm.aE.ennreal_ofReal) ((lA a).norm.aE.ennreal_ofReal) c;have d:∀v:L2R3,(∫⁻ x,(e ‖(v:Q) x‖)^r)^(1/r)=q0 r v:=λ v=>(by unfold q0 qo;congr 1;refine b5 λ x=>?_;rw[ah (P _) f.le]);rw[d b,d a] at g;exact h.trans g
lemma wm {r:O} (c:1<=r) {b:Type*} (s:Finset b) (v:b -> L2R3):q0 r (∑i∈s,v i)<=∑i∈s,q0 r (v i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[wu (K: 0<r)]
 | insert a s ha ih=>
  rw[dj ha,dj ha];exact (vn c _ _).trans (bJ ch ih)
lemma xi {r:O} (b:0<r) {v:ℕ -> L2R3} {w:L2R3} (a:Tendsto v atTop (𝓝 w)):qo r w<=atTop.liminf (λ n=>qo r (v n)):=by
 by_cases htop:atTop.liminf (λ n=>qo r (v n))=⊤
 ·rw[htop];exact le_top
 obtain ⟨q,j,c⟩:=exists_seq_tendsto_liminf (f:=atTop) (u:=λ n=>qo r (v n));have s:Tendsto (v ∘ q) atTop (𝓝 w):=a.comp c;have m:TendstoInMeasure Y (λ n=>((v (q n):L2R3):Q)) atTop ((w:Q)):=(by refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) U U (λ n=>lA _) (lA _) ?_;have F:=eu.mp s;have A:=(al.tendsto 0).comp F;rw[an] at A;refine A.congr λ n=>?_;dsimp only[Function.comp_apply];rw[bm,ap (bo _)];exact bj (ei _ _));obtain ⟨t,g,k⟩:=m.exists_seq_tendsto_ae;have d:qo r w<=atTop.liminf (λ n=>qo r (v (q (t n)))):=(by unfold qo;have y:(λ x=>e (‖(w:Q) x‖^r)) =ᵐ[Y] λ x=>atTop.liminf (λ n=>e (‖(v (q (t n)):Q) x‖^r)):=(by filter_upwards[k]with x C;have E:Continuous (λ z:V=>e (‖z‖^r)):=al.comp (cN.rpow_const λ _=>Or.inr b.le);exact ((E.tendsto _).comp C).liminf_eq.symm);rw[ej y];exact lintegral_liminf_le' λ n=>(((lA _).norm.aE).pC r).ennreal_ofReal);have h:atTop.liminf (λ n=>qo r (v (q (t n))))=atTop.liminf (λ n=>qo r (v n)):=(j.comp g.tendsto_atTop).liminf_eq;rw[h] at d;exact d
lemma x6 {r:O} (d:0<r) {v:ℕ -> L2R3} {w:L2R3} (c:Tendsto v atTop (𝓝 w)):q0 r w<=atTop.liminf (λ n=>q0 r (v n)):=by have h:=xi d c;have g:=eL h (X: 0<=1/r);refine g.trans_eq ?_;have j:Continuous (λ x:EE=>x^(1/r)):=aW;exact (mML (f:=λ x:EE=>x^(1/r)) (λ a b hab=>eL hab X) (λ n=>qo r (v n)) j.continuousAt)
lemma xX {r:O} (a:0<r) (c:EE):IsClosed {v:L2R3 | qo r v<=c}:=by rw[<- isSeqClosed_iff_isClosed];intro v w d b;exact (xi a b).trans (fLF (B d).frequently)
lemma qp {r:O} (a:0<r) {X:Type*} [a6 X] {f:X -> L2R3} (b:SM f):Mb (λ x=>q0 r (f x)):=by let _:a6 L2R3:=borel L2R3;have _:BorelSpace L2R3:=⟨rfl⟩;have d:Mb (qo r):=(by refine measurable_of_Ioi λ c=>?_;have g:IsOpen (qo r ⁻¹' Ioi c):=(by have h:qo r ⁻¹' Ioi c={v:L2R3 | qo r v<=c}ᶜ:=(by ext v;simp[Set.mem_Ioi,not_le]);rw[h];exact (xX a c).isOpen_compl);exact g.measurableSet);exact (d.pC (1/r)).comp b.measurable
lemma wH {t r:O} (a:t≠0) (b:2<r) (v:L2R3):q0 r (o t v)<=e ((4*r*2^(r-2)/(r-2) *(4*π)^(-(3/2:O)*(r-2)))^(1/r) *|t|^(-(3/2:O)*(1-2/r))) *q0 (r/(r-1)) v:=by
 have g:0<r:=K;have A:0<r-1:=K;have C:0<r-2:=K;set k:O:=r/(r-1) with m;have y:0<k:=X
 by_cases htop:q0 k v=⊤
 ·rw[htop,ENNReal.mul_top]
  ·exact le_top
  ·apply ne_of_gt;rw[ofReal_pos]
   have h1:0<4*r*2^(r-2)/(r-2):=X;have h2:0<(4*π)^(-(3/2:O)*(r-2)):=aI X _;have h3:0 < |t|^(-(3/2:O)*(1-2/r)):=aI (abs_pos.mpr a) _;positivity
 have c:qo k v≠⊤:=(by intro h;apply htop;unfold q0;rw[h,aX X]);have j:D (λ x=>‖(v:Q) x‖^k) Y:=(by refine ⟨(((lA v).norm.aE).pC k).aM,?_⟩;rw[hasFiniteIntegral_iff_ofReal (B λ _=>c7 (P _) _)];exact c.lt_top);have n:=xx a b (bl v) j;have p:(bl v).toLp (v:Q)=v:=Lp.toLp_coeFn v (bl v);rw[qW t (bl v),p] at n;have z:qo r (o t v)<=e (4*r*2^(r-2)/(r-2) *((4*π*|t|)^(-(3/2:O)))^(r-2) *(∫x,‖(v:Q) x‖^k)^(r-1)):=n;have f:0<=∫x,‖(v:Q) x‖^k:=iN λ _=>c7 (P _) _;have d:q0 k v=e ((∫x,‖(v:Q) x‖^k)^(1/k)):=(by unfold q0 qo;rw[<- av j (B λ _=>c7 (P _) _),ah f X]);rw[d];unfold q0;refine (eL z X).trans_eq ?_;rw[ah X X,<- af X];congr 1;rw[mul_rpow X X,mul_rpow X X,<- rpow_mul X,<- rpow_mul f,mul_rpow X (cb t),mul_rpow X X,<- rpow_mul X,<- rpow_mul (cb t)]
 conv_rhs=>
  rw[mul_rpow X X,<- rpow_mul X]
 have w:(r-1)*(1/r)=1/k:=(by rw[m];field_simp[g.ne',A.ne']);have s:-(3/2:O)*((r-2)*(1/r))=-(3/2:O)*(1-2/r):=(by field_simp[g.ne']);have q:-(3/2:O)*(r-2)*(1/r)=-(3/2:O)*((r-2)*(1/r)):=R0;rw[w,q,s];ring
lemma w7 {q r:O} (c:2<q) (b:2<r) (a:2/q+3/r=3/2):∃C:O,0<C/\∀(E:Set O),Ms E -> ∀(F:O -> L2R3),iO F E Y -> e ‖∫ s in E,o (-s) (F s)‖<=e C *(∫⁻ s in E,(q0 (r/(r-1)) (F s))^(q/(q-1)))^(1/(q/(q-1))):=by
 classical
 have hl:0<q:=K;have pk:0<q-1:=K;have hk:0<r:=K;have pp:0<r-1:=K;have u3:0<r-2:=K;set f:O:=q/(q-1) with M;set S:O:=r/(r-1) with hc;have g:0<f:=X;have A:0<S:=X;have hx:1<f:=(by rw[M,one_lt_div pk];linarith);have pq:1<S:=(by rw[hc,one_lt_div pp];linarith);have p3:f.HolderConjugate q:=(by refine eD.mpr ⟨hx,?_⟩;rw[M];field_simp[hl.ne',pk.ne'];ring);have p2:r.HolderConjugate S:=(by refine eD.mpr ⟨K,?_⟩;rw[hc];field_simp[hk.ne',pp.ne'];ring);have hw:-(3/2:O)*(1-2/r)=-(2/q):=(by have:-(3/2:O)*(1-2/r)=-(3/2)+3/r:=R0;linarith);obtain ⟨m,he,pc⟩:=yr c;set d:O:=(4*r*2^(r-2)/(r-2)*(4*π)^(-(3/2:O)*(r-2)))^(1/r);have z:0<d:=(by dsimp only[d];have h1:0<4*r*2^(r-2)/(r-2):=X;have h2:0<(4*π)^(-(3/2:O)*(r-2)):=aI X _;positivity);set C:O:=Real.sqrt (d*m^(1/q)) with pe;have hp:0<C:=Real.sqrt_pos.mpr X;refine ⟨C,hp,λ E hE F hF_int=>?_⟩
 by_cases htop:(∫⁻ s in E,(q0 S (F s))^f)^(1/f)=⊤
 ·rw[htop,ENNReal.mul_top (ofReal_pos.mpr hp).ne'];exact le_top
 have y:∫⁻ s in E,(q0 S (F s))^f≠⊤:=(by intro h;apply htop;rw[h,aX X]);let h6:O -> L2R3:=hF_int.aM.mk F;have h4:SM h6:=hF_int.aM.stronglyMeasurable_mk;have h5:F =ᵐ[vR E] h6:=hF_int.aM.ae_eq_mk;let w:O->O:=λ s=>if s∈E then (q0 S (h6 s)).toReal else 0;have hj:Mb w:=((qp A h4).ennreal_toReal).ite hE mC;have j:∀s,0<=w s:=λ s=>(by dsimp only[w];split_ifs <;> [exact toReal_nonneg;exact ch]);have N:∀ᵐ s ∂vR E,q0 S (h6 s)≠⊤:=(by have pv:∫⁻ s in E,(q0 S (h6 s))^f<⊤:=(by have pl:∫⁻ s in E,(q0 S (h6 s))^f=∫⁻ s in E,(q0 S (F s))^f:=(by refine ej ?_;filter_upwards[h5]with s hs;rw[hs]);rw[pl];exact y.lt_top);have u0:=ae_lt_top ((qp A h4).pC f) pv.ne;filter_upwards[u0]with s hs p4;rw[p4,aX g] at hs;exact lt_irrefl ⊤ hs);have n:∀ᵐ s ∂vR E,e (w s)=q0 S (F s):=(by filter_upwards[d8 hE,h5,N]with s hs u2 py;dsimp only[w];rw[cH hs,u2,ap py]);have h7:D (λ s=>(w s)^f) Y:=by
  have hm:AS (λ s=>(w s)^f) Y:=(hj.pC f).aM;refine ⟨hm,?_⟩;rw[hasFiniteIntegral_iff_ofReal (B λ s=>c7 (j s) _)];have hy:∀s,e ((w s)^f)=E.indicator (λ s=>e ((w s)^f)) s:=λ s=>by
   by_cases hs:s∈E
   ·rw[iM hs]
   ·rw[en hs];dsimp only[w];rw[cJ hs,aN g.ne',an]
  have k:(∫⁻ s,e ((w s)^f))=∫⁻ s,E.indicator (λ s=>e ((w s)^f)) s:=b5 hy;rw[k,b9 hE];have pa:∫⁻ s in E,e ((w s)^f)=∫⁻ s in E,(q0 S (F s))^f:=(by refine ej ?_;filter_upwards[n]with s hs;rw[<- ah (j s) g.le,hs]);rw[pa];exact y.lt_top
 have hf:e (∫s,(w s)^f)=∫⁻ s in E,(q0 S (F s))^f:=by
  rw[av h7 (B λ s=>c7 (j s) _)];have hy:∀s,e ((w s)^f)=E.indicator (λ s=>e ((w s)^f)) s:=λ s=>by
   by_cases hs:s∈E
   ·rw[iM hs]
   ·rw[en hs];dsimp only[w];rw[cJ hs,aN g.ne',an]
  have k:(∫⁻ s,e ((w s)^f))=∫⁻ s,E.indicator (λ s=>e ((w s)^f)) s:=b5 hy;rw[k,b9 hE];refine ej ?_;filter_upwards[n]with s hs;rw[<- ah (j s) g.le,hs]
 set I:L2R3:=∫ s in E,o (-s) (F s) with hn;have ho:iO (λ s=>o (-s) (F s)) E Y:=ql hF_int;have hv:inner V I I=∫ t in E,inner V I (o (-t) (F t)):=(by have h1:=((innerSL V I).integral_comp_comm ho).symm;simpa[hn] using h1);have hu:∀t:O,inner V I (o (-t) (F t))=∫ s in E,inner V (o (-s) (F s)) (o (-t) (F t)):=λ t=>(by have h1:inner V (o (-t) (F t)) I=∫ s in E,inner V (o (-t) (F t)) (o (-s) (F s)):=(by have h0:=((innerSL V (o (-t) (F t))).integral_comp_comm ho).symm;simpa[hn] using h0);have h2:inner V I (o (-t) (F t))=L (inner V (o (-t) (F t)) I):=(inner_conj_symm _ _).symm;rw[h2,h1,<- integral_conj];refine bq (B λ s=>?_);exact inner_conj_symm _ _);have v:iO (λ t=>∫ s in E,‖inner V (o (t-s) (F s)) (F t)‖) E Y:=by
  have hz:iO (λ t=>(∫ s in E,‖F s‖)*‖F t‖) E Y:=hF_int.norm.const_mul _;have ht:AS (λ t=>∫ s in E,‖inner V (o (t-s) (F s)) (F t)‖) (vR E):=(by have pn:AS (λ p:O × O=>o (p.1-p.2) (F p.2)) ((vR E).prod (vR E)):=v4 (dq.sub dr).aM hF_int.aM.comp_snd;have pm:AS (λ p:O × O=>F p.1) ((vR E).prod (vR E)):=hF_int.aM.comp_fst;have p7:AS (uC λ t s=>‖inner V (o (t-s) (F s)) (F t)‖) ((vR E).prod (vR E)):=(pn.inner pm).norm;exact p7.integral_prod_right');refine hz.mono' ht (B λ t=>?_);rw[rNN' (iN λ _=>P _),<- integral_mul_const];refine bt (B λ _=>P _) (hF_int.norm.mul_const _) (B λ s=>?_)
  calc
   ‖inner V (o (t-s) (F s)) (F t)‖
    <= ‖o (t-s) (F s)‖*‖F t‖:=norm_inner_le_norm _ _
   _=‖F s‖*‖F t‖:=by rw[(o (t-s)).norm_map]
 have h9:‖I‖^2<=∫ t in E,∫ s in E,‖inner V (o (t-s) (F s)) (F t)‖:=(by have h1:‖I‖^2=‖inner V I I‖:=(by rw[inner_self_eq_norm_sq_to_K,nP];simp);have h2:‖inner V I I‖<=∫ t in E,‖inner V I (o (-t) (F t))‖:=(by rw[hv];exact bu _);have h3:∀t,‖inner V I (o (-t) (F t))‖<=∫ s in E,‖inner V (o (t-s) (F s)) (F t)‖:=λ t=>(by rw[hu t];refine (bu _).trans_eq ?_;refine bq (B λ s=>?_);dsimp only;rw[<- vQ t,vh,(R0:t+-s=t-s)]);rw[h1];exact h2.trans (bt (B λ _=>P _) v (B h3)));have hd:e (‖I‖^2)<=∫⁻ t in E,∫⁻ s in E,e ‖inner V (o (t-s) (F s)) (F t)‖:=by
  have p5:e (‖I‖^2)<=e (∫ t in E,∫ s in E,‖inner V (o (t-s) (F s)) (F t)‖):=ai h9;refine p5.trans ?_;rw[av v (B λ _=>iN λ _=>P _)];refine b7 λ t=>?_;have p8:iO (λ s=>‖inner V (o (t-s) (F s)) (F t)‖) E Y:=by
   have hz:iO (λ s=>‖F s‖*‖F t‖) E Y:=hF_int.norm.mul_const _;have pr:AS (λ s=>‖inner V (o (t-s) (F s)) (F t)‖) (vR E):=(by have h1:AS (λ s=>o (t-s) (F s)) (vR E):=v4 (H.sub ds).aM hF_int.aM;exact (h1.inner aestronglyMeasurable_const).norm);refine hz.mono' pr (B λ s=>?_);rw[rNN' (P _)]
   calc
    ‖inner V (o (t-s) (F s)) (F t)‖
     <= ‖o (t-s) (F s)‖*‖F t‖:=norm_inner_le_norm _ _
    _=‖F s‖*‖F t‖:=by rw[(o (t-s)).norm_map]
  rw[av p8 (B λ _=>P _)]
 have hh:∀t s:O,t-s≠0 -> e ‖inner V (o (t-s) (F s)) (F t)‖<=e d*e (|t-s|^(-(2/q))) *q0 S (F s)*q0 S (F t):=λ t s pg=>by
  have u1:‖inner V (o (t-s) (F s)) (F t)‖<=∫x,‖(o (t-s) (F s):Q) x‖*‖(F t:Q) x‖:=(by rw[bp];refine (bu _).trans_eq ?_;refine bq (B λ x=>?_);simp only[dF,nM,RCLike.norm_conj,dR]);have hg:D (λ x=>‖(o (t-s) (F s):Q) x‖*‖(F t:Q) x‖) Y:=(bl _).norm.integrable_mul (bl _).norm;have pt:e (∫x,‖(o (t-s) (F s):Q) x‖*‖(F t:Q) x‖)<=q0 r (o (t-s) (F s))*q0 S (F t):=by
   rw[av hg (B λ _=>mN (P _) (P _))];have pl:(λ x=>e (‖(o (t-s) (F s):Q) x‖*‖(F t:Q) x‖))=λ x=>e ‖(o (t-s) (F s):Q) x‖*e ‖(F t:Q) x‖:=(by ext x;exact af (P _));rw[pl];have pz:=aY Y p2 ((lA (o (t-s) (F s))).norm.aE.ennreal_ofReal) ((lA (F t)).norm.aE.ennreal_ofReal);refine pz.trans_eq ?_;congr 1
   ·unfold q0 qo;congr 1
    refine b5 λ x=>ah (P _) hk.le
   ·unfold q0 qo;congr 1
    refine b5 λ x=>ah (P _) A.le
  have p1:=wH pg b (F s);rw[hw] at p1;have p9:q0 r (o (t-s) (F s))<=e d*e (|t-s|^(-(2/q)))*q0 S (F s):=(by refine p1.trans_eq ?_;rw[af z.le])
  calc
   e ‖inner V (o (t-s) (F s)) (F t)‖
    <= e (∫x,‖(o (t-s) (F s):Q) x‖*‖(F t:Q) x‖):=ai u1
   _<=q0 r (o (t-s) (F s))*q0 S (F t):=pt
   _<=(e d*e (|t-s|^(-(2/q)))*q0 S (F s)) *q0 S (F t):=mM' p9 ch
 have h8:∫⁻ t in E,∫⁻ s in E,e ‖inner V (o (t-s) (F s)) (F t)‖<=e d*∫⁻ t,e (w t) *qt (2/q) (λ s=>e (w s)) t:=by
  have ha:∀ᵐ t ∂vR E,(∫⁻ s in E,e ‖inner V (o (t-s) (F s)) (F t)‖)<=e d*(e (w t) *qt (2/q) (λ s=>e (w s)) t):=by
   filter_upwards[n]with t ph;have p6:∀ᵐ s ∂vR E,t-s≠0:=(by have h0:Y ({t}:Set O)=0:=c8;have h1:∀ᵐ s ∂Y,s≠t:=(by rw[ae_iff];simp[h0]);filter_upwards[ae_restrict_of_ae h1]with s hs;exact sub_ne_zero.mpr hs.symm)
   calc
    ∫⁻ s in E,e ‖inner V (o (t-s) (F s)) (F t)‖
     <= ∫⁻ s in E,e d*e (|t-s|^(-(2/q))) *e (w s)*e (w t):=by
      refine b8 ?_
      filter_upwards[p6,n]with s pg pj
      rw[pj,ph]
      exact hh t s pg
    _=e d*e (w t) *∫⁻ s in E,e (|t-s|^(-(2/q)))*e (w s):=by
      rw[<- b2 _ _ (ENNReal.mul_ne_top am am)]
      refine b5 λ s=>?_;ring
    _<=e d*(e (w t) *qt (2/q) (λ s=>e (w s)) t):=by
      rw[dQ,qt]
      exact mM' ch (mM' ch (bh _ _))
  calc
   ∫⁻ t in E,∫⁻ s in E,e ‖inner V (o (t-s) (F s)) (F t)‖
    <= ∫⁻ t in E,e d*(e (w t) *qt (2/q) (λ s=>e (w s)) t):=b8 ha
   _=e d*∫⁻ t in E,e (w t) *qt (2/q) (λ s=>e (w s)) t:=b2 _ _ am
   _<=e d*∫⁻ t,e (w t) *qt (2/q) (λ s=>e (w s)) t:=mM' ch (bh _ _)
 have hi:∫⁻ t,e (w t)*qt (2/q) (λ s=>e (w s)) t<=(∫⁻ t,(e (w t))^f)^(1/f) *(∫⁻ t,(qt (2/q) (λ s=>e (w s)) t)^q)^(1/q):=aY Y p3 (ENNReal.measurable_ofReal.comp hj).aE (wY (2/q) (ENNReal.measurable_ofReal.comp hj)).aE;have pu:=pc w hj j h7;have pb:∫⁻ t,(e (w t))^f=e (∫s,(w s)^f):=(by rw[av h7 (B λ s=>c7 (j s) _)];refine b5 λ s=>ah (j s) g.le);have hb:e (‖I‖^2)<=e (d*m^(1/q)) *(e (∫s,(w s)^f))^(2/f):=by
  have R:0<=∫s,(w s)^f:=iN λ s=>c7 (j s) _
  calc
   e (‖I‖^2)
    <= e d*∫⁻ t,e (w t) *qt (2/q) (λ s=>e (w s)) t:=hd.trans h8
   _<=e d*((e (∫s,(w s)^f))^(1/f) *(e (m*(∫s,(w s)^f)^(q-1)))^(1/q)):=by
     refine mM' ch (hi.trans ?_)
     rw[pb]
     exact mM' ch (eL pu X)
   _=e (d*m^(1/q)) *(e (∫s,(w s)^f))^(2/f):=by
     rw[ah R X,ah X X,ah R X,
      <- af X,<- af z.le,
      <- af X]
     congr 1
     rw[mul_rpow he.le (c7 R _),<- rpow_mul R]
     have pw:(q-1)*(1/q)=1/f:=(by rw[M];field_simp[hl.ne',pk.ne'])
     rw[pw]
     have px:(∫s,(w s)^f)^(1/f)*(∫s,(w s)^f)^(1/f)=(∫s,(w s)^f)^(2/f):=by
      by_cases hA0:∫s,(w s)^f=0
      ·rw[hA0,aN X,aN X,dZ]
      ·have pf:0<∫s,(w s)^f:=cj R (Ne.symm hA0)
       rw[<- rpow_add pf];congr 1;ring
     calc
      d*((∫s,(w s)^f)^(1/f)*(m^(1/q)*(∫s,(w s)^f)^(1/f)))
       = d*m^(1/q)*((∫s,(w s)^f)^(1/f)*(∫s,(w s)^f)^(1/f)):=R0
      _=d*m^(1/q)*(∫s,(w s)^f)^(2/f):=by rw[px]
 have T:=eL hb (U: (0:O)<=1/2);have ps:(e (‖I‖^2))^(1/2:O)=e ‖I‖:=(by rw[ah (sN _) U,<- rpow_natCast ‖I‖ 2,<- rpow_mul (P _)];norm_num);have po:(e (d*m^(1/q)) *(e (∫s,(w s)^f))^(2/f))^(1/2:O)=e C*(∫⁻ s in E,(q0 S (F s))^f)^(1/f):=(by rw[eM _ _,ah,<- rSR,<- pe,<- aP,show 2/f*(1/2)=1/f by ring,hf])
 rw[ps,po] at T;exact T
lemma qY {q r:O} (j:2<q) (g:2<r) (d:2/q+3/r=3/2):∃C:O,0<C/\∀(T:O),0<T->∀(f:L2R3),(∫⁻ t in Icc (-T) T,(q0 r (o t f))^q)^(1/q)<=e C*e ‖f‖:=by
 have y:0<q:=l0;have ul:0<q-1:=l0;have w:0<r:=l0;have hh:0<r-1:=l0;have u8:0<r-2:=l0;set q':O:=q/(q-1) with hw;set r':O:=r/(r-1) with he;have um:0<q':=X;have uk:0<r':=X;obtain ⟨C,hp,ud⟩:=w7 j g d;refine ⟨C,hp,λ T hT=>?_⟩;have p6:∀ψ:SW Z V,(∫⁻ t in Icc (-T) T,(q0 r (o t (ψ.toLp 2 Y)))^q)^(1/q)<=e C*e ‖ψ.toLp 2 Y‖:=by
  intro ψ;let f:L2R3:=ψ.toLp 2 Y;let R:SW Z V:=𝓕 ψ;let U:O->Q:=λ t x=>∫ ξ,fC ⟪ξ,x⟫_O•(q5 t ξ*(R:Q) ξ);have pw:∀t:O,(o t f:Q) =ᵐ[Y] U t:=λ t=>(by have h1:o t f=(a7 Z V).symm (qe t (R.toLp 2 Y)):=(by show (a7 Z V).symm (qe t (a7 Z V f))=_;congr 2;exact sTF ψ);have uy:D (λ ξ=>q5 t ξ*(R:Q) ξ) Y:=(by refine R.integrable.norm.mono' ((qI t).aM.mul R.cn.aM) (B λ ξ=>?_);rw[nM,qg,dX]);have uc:MemLp (λ ξ=>q5 t ξ*(R:Q) ξ) 2 Y:=(by refine (R.memLp 2 Y).mono ((qI t).aM.mul R.cn.aM) (B λ ξ=>?_);rw[nM,qg,dX]);have pz:qe t (R.toLp 2 Y)=uc.toLp (λ ξ=>q5 t ξ*(R:Q) ξ):=(by apply bn;filter_upwards[qw t (R.toLp 2 Y),dH R 2 Y,uc.coeFn_toLp]with ξ ha hb hc;rw[ha,hb,hc]);rw[h1,pz];refine (qA uy uc).trans (B λ x=>?_);exact c5 _ _);have h8:∀t x,‖U t x‖<=∫ ξ,‖(R:Q) ξ‖:=λ t x=>(by dsimp only[U];refine (bu _).trans_eq ?_;refine bq (B λ ξ=>?_);simp[dM,qi,qg]);have p3:Continuous (uC U):=by
   have un:D (λ ξ=>‖(R:Q) ξ‖) Y:=R.integrable.norm;refine dt (bound:=λ ξ=>‖(R:Q) ξ‖) ?_ ?_ un ?_
   ·intro ⟨t,x⟩
    have hc:Continuous (λ ξ=>fC ⟪ξ,x⟫_O•(q5 t ξ*(R:Q) ξ)):=(c2.comp (ds.inner H)).smul ((qf t).mul R.cn);exact hc.aM
   ·intro ⟨t,x⟩
    exact B λ ξ=>(by simp[dM,qi,qg])
   ·refine B λ ξ=>?_
    have pv:Continuous (λ t:O=>q5 t ξ):=(by unfold q5;exact bS.comp ((bR.comp (((H.mul ds).mul H).neg)).mul H));exact (c2.comp (H.inner dr)).smul ((pv.comp dq).mul H)
  have h5:∀t:O,Continuous (U t):=λ t=>(by have hc:Continuous (λ x:Z=>uC U (t,x)):=p3.comp (H.prodMk ds);exact hc);have hg:∀x:Z,Continuous (λ t=>U t x):=λ x=>(by have hc:Continuous (λ t:O=>uC U (t,x)):=p3.comp (ds.prodMk H);exact hc);set B0:O:=∫ ξ,‖(R:Q) ξ‖;have ut:0<=B0:=iN λ _=>P _;let uN:ℕ->O->Q:=λ N t x=>if ‖x‖<=(N:O)+1 then U t x else 0;let A:ℕ->O->O:=λ N t=>∫x,‖uN N t x‖^r;have p2:∀N:ℕ,Y (cB (0:Z) ((N:O)+1))<⊤:=λ N=>measure_closedBall_lt_top;have M:∀N:ℕ,D (λ x:Z=>if ‖x‖<=(N:O)+1 then (1:O) else 0) Y:=λ N=>(by have pt:(λ x:Z=>if ‖x‖<=(N:O)+1 then (1:O) else 0)=(cB (0:Z) ((N:O)+1)).indicator (λ _=>(1:O)):=(by ext x;simp[Set.indicator,d3,d5]);rw[pt];exact (bG cV).mpr (bx (hs:=(p2 N).ne)));have F:∀N t,D (λ x=>‖uN N t x‖^r) Y:=λ N t=>by
   refine ((M N).const_mul (B0^r)).mono' ?_ ?_
   ·have hm:Mb (λ x:Z=>‖uN N t x‖^r):=(((h5 t).measurable.ite (cW cN.measurable mC) mC).norm).pC r
    exact hm.aM
   ·exact B λ x=>by
     rw[rNN' (c7 (P _) _)];dsimp only[uN];split_ifs with hx
     ·rw[dW];exact rpow_le_rpow (P _) (h8 t x) w.le
     ·simp[aN w.ne']
  have z:∀N:ℕ,Continuous (A N):=λ N=>by
   refine dt (bound:=λ x=>B0^r*if ‖x‖<=(N:O)+1 then (1:O) else 0) ?_ ?_ ((M N).const_mul (B0^r)) ?_
   ·intro t
    exact (F N t).aM
   ·intro t
    exact B λ x=>by
     rw[rNN' (c7 (P _) _)];dsimp only[uN];split_ifs with hx
     ·rw[dW];exact rpow_le_rpow (P _) (h8 t x) w.le
     ·simp[aN w.ne']
   ·refine B λ x=>?_
    dsimp only[uN]
    by_cases hx:‖x‖<=(N:O)+1
    ·simp only[cH hx]
     exact ((hg x).norm).rpow_const λ _=>Or.inr w.le
    ·simp only[cJ hx];exact H
  have hj:∀N t,0<=A N t:=λ N t=>iN λ _=>c7 (P _) _;have pj:∀N:ℕ,
    let EN:Set O:={t∈Icc (-T) T | 1/((N:O)+1)<=A N t}
    (∫⁻ t in EN,e ((A N t)^(q/r)))^(1/q)<=e C*e ‖f‖:=by
   intro N EN;have h6:Ms EN:=cS.inter (cW mC (z N).measurable);set u6:O:=1/((N:O)+1);have E:0<u6:=X;let k:O->O:=λ t=>(max (A N t) u6)^((q-r)/r);have h7:Continuous k:=((z N).max H).rpow_const λ t=>Or.inl (lT E (co _ _)).ne';have v:∀t,0<k t:=λ t=>aI (lT E (co _ _)) _;have hf:∀t∈EN,k t=(A N t)^((q-r)/r):=λ t ht=>(by dsimp only[k];rw[cr ht.2]);let gN:O->Q:=λ t x=>((k t:O):V)*(((‖uN N t x‖^(r-2):O):V)*uN N t x);have h4:∀t x,‖gN t x‖=k t*‖uN N t x‖^(r-1):=λ t x=>by
    dsimp only[gN];rw[nM,nM,bO,bO,rNN' (v t).le,rNN' (c7 (P _) _)];congr 1
    by_cases h0:‖uN N t x‖=0
    ·rw[h0,aN u8.ne',aN hh.ne',dY]
    ·have pp:0<‖uN N t x‖:=cj (P _) (Ne.symm h0)
     conv_rhs=>rw[show r-1=(r-2)+1 by ring]
     rw[rpow_add pp,rpow_one]
   have I:∀t,MemLp (gN t) 2 Y:=λ t=>by
    have hm:AS (gN t) Y:=(by have u5:Mb (uN N t):=(h5 t).measurable.ite (cW cN.measurable mC) mC;exact (mC.mul ((bR.measurable.comp (u5.norm.pC (r-2))).mul u5)).aM);rw[bk hm];refine ((M N).const_mul ((k t*B0^(r-1))^2)).mono' (hm.norm.pow 2) (B λ x=>?_);rw[rNN' (sN _),h4];dsimp only[uN];split_ifs with hx
    ·rw[dW]
     have pg:k t*‖U t x‖^(r-1)<=k t*B0^(r-1):=aw (rpow_le_rpow (P _) (h8 t x) hh.le) (v t).le;exact ay X pg 2
    ·simp[aN hh.ne']
   let GN:O -> L2R3:=λ t=>(I t).toLp (gN t);have pk:Continuous GN:=by
    rw[continuous_iff_continuousAt];intro p;rw[ContinuousAt,eu];have pe:∀t,‖GN t-GN p‖^2=∫x,‖gN t x-gN p x‖^2:=λ t=>by
     have hv:((GN t-GN p:L2R3):Q) =ᵐ[Y] λ x=>gN t x-gN p x:=(by filter_upwards[ei (GN t) (GN p),(I t).coeFn_toLp,(I p).coeFn_toLp]with x h1 h2 h3;rw[h1,dy,h2,h3]);have hz:=(bl (GN t-GN p)).ae_eq hv;have h2:eLpNorm ((GN t-GN p:L2R3):Q) 2 Y=(∫⁻ x,e (‖gN t x-gN p x‖^2))^(1/2:O):=(by rw[bj hv,bi n0 n0];simp only[aT];congr 1;refine b5 λ x=>?_;rw[<- aU,ah,rpow_two]);rw[bm,<- toReal_pow,h2,<- aR,<- aP,
      show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
      <- av hz.norm.integrable_sq (B λ _=>sN _),
      toReal_ofReal (iN λ _=>sN _)]
    have ph:∀ᶠ t in 𝓝 p,k t<=k p+1:=(h7.tendsto p).eventually (Iio_mem_nhds l0) |>.mono λ _ h=>h.le;have pn:Tendsto (λ t=>∫x,‖gN t x-gN p x‖^2) (𝓝 p) (𝓝 0):=by
     set K:=(2*(k p+1)*B0^(r-1))^2;have h0:(0:O)=∫ _x:Z,(0:O):=(by simp);rw[h0];refine tIF (λ x=>K*if ‖x‖<=(N:O)+1 then (1:O) else 0) ?_ ?_ ((M N).const_mul K) ?_
     ·exact B λ t=>(((I t).aM.sub (I p).aM).norm.pow 2)
     ·refine ph.mono λ t ht=>B λ x=>?_
      rw[rNN' (sN _)]
      by_cases hx:‖x‖<=(N:O)+1
      ·rw[cH hx,dW]
       have pg:‖gN t x-gN p x‖<=2*(k p+1)*B0^(r-1):=by
        calc
         ‖gN t x-gN p x‖<=‖gN t x‖+‖gN p x‖:=bM _ _
         _=k t*‖uN N t x‖^(r-1)+k p*‖uN N p x‖^(r-1):=(by rw[h4,h4])
         _<=(k p+1)*B0^(r-1)+(k p+1)*B0^(r-1):=by
           dsimp only[uN];rw[cH hx,cH hx]
           exact bJ (bK ht (rpow_le_rpow (P _) (h8 t x) hh.le) (c7 (P _) _) (by linarith[v p])) (bK l0 (rpow_le_rpow (P _) (h8 p x) hh.le) (c7 (P _) _) (by linarith[v p]))
         _=2*(k p+1)*B0^(r-1):=R0
       exact ay (P _) pg 2
      ·rw[cJ hx,dZ]
       have m1:gN t x=0:=(by simp[gN,uN,cJ hx]);have ur:gN p x=0:=(by simp[gN,uN,cJ hx]);simp[m1,ur]
     ·refine B λ x=>?_
      have uo:Continuous (λ t=>gN t x):=by
       dsimp only[gN,uN]
       by_cases hx:‖x‖<=(N:O)+1
       ·simp only[cH hx]
        have up:Continuous (λ t=>U t x):=hg x;exact (bR.comp h7).mul ((bR.comp (up.norm.rpow_const λ _=>Or.inr u8.le)).mul up)
       ·simp only[cJ hx,dZ];exact H
      have h1:=((uo.tendsto p).sub (es (x:=gN p x))).norm.pow 2;simpa using h1
    have pm:=(aL.tendsto 0).comp pn;rw[aK] at pm;refine pm.congr λ t=>?_;dsimp only[Function.comp_apply];rw[<- pe t,aJ (P _)]
   have p5:iO GN EN Y:=(pk.integrableOn_Icc (a:=-T) (b:=T)).mono_set λ _ ht=>ht.1;have px:∀t∈EN,(q0 r' (GN t))^q'=e ((A N t)^(q/r)):=λ t ht=>by
    have S:0<A N t:=lT E ht.2;rw[xT (I t).coeFn_toLp];have ux:∀x,e (‖gN t x‖^r')=e ((k t)^r')*e (‖uN N t x‖^r):=λ x=>(by rw[h4,mul_rpow (v t).le (c7 (P _) _),<- rpow_mul (P _),show (r-1)*r'=r by rw[he];field_simp[hh.ne'],af (c7 (v t).le _)])
    simp_rw[ux];rw[b2 _ _ am,<- av (F N t) (B λ _=>c7 (P _) _),<- af (c7 (v t).le _),<- aP,ah X X];congr 1;rw[hf t ht,<- rpow_mul S.le,
     show (q-r)/r*r'=(q-r)/(r-1) by rw[he];field_simp[w.ne',hh.ne']]
    conv_lhs=>
     rw[show (A N t)^((q-r)/(r-1))*A N t=(A N t)^((q-1)/(r-1)) by
      rw[show (A N t)^((q-r)/(r-1))*A N t=(A N t)^((q-r)/(r-1))*(A N t)^(1:O) by rw[rpow_one],<- rpow_add S]
      congr 1;field_simp[hh.ne'];ring]
    rw[<- rpow_mul S.le];congr 1;rw[hw,he];field_simp[y.ne',ul.ne',w.ne',hh.ne']
   have p8:∀t∈EN,inner V (GN t) (o t f)=((A N t^(q/r):O):V):=λ t ht=>by
    have S:0<A N t:=lT E ht.2;rw[bp];have u1:∫x,inner V ((GN t:Q) x) ((o t f:Q) x)=∫x,(((k t*‖uN N t x‖^r:O):V)):=by
     refine bq ?_;filter_upwards[(I t).coeFn_toLp,pw t]with x h1 h2;rw[h1,h2,dF];dsimp only[gN,uN]
     by_cases hx:‖x‖<=(N:O)+1
     ·simp only[cH hx,map_mul,c0]
      have uw:U t x*L (U t x)=((‖U t x‖^2:O):V):=(by rw[dR,Complex.conj_mul',Complex.ofReal_pow])
      calc
       U t x*((k t:V)*((‖U t x‖^(r-2):O)*L (U t x)))
        = (k t:V)*((‖U t x‖^(r-2):O):V)*(U t x*L (U t x)):=R0
       _=(k t:V)*((‖U t x‖^(r-2):O):V)*((‖U t x‖^2:O):V):=by rw[uw]
       _=((k t*(‖U t x‖^(r-2)*‖U t x‖^2):O):V):=by push_cast;ring
       _=((k t*‖U t x‖^r:O):V):=by
         congr 2
         by_cases h0:‖U t x‖=0
         ·rw[h0,aN u8.ne',aN w.ne',dY]
         ·have pp:0<‖U t x‖:=cj (P _) (Ne.symm h0)
          rw[<- rpow_natCast ‖U t x‖ 2,<- rpow_add pp]
          congr 1;norm_num
     ·simp[cJ hx,aN w.ne']
    rw[u1];have pq:(∫x,((k t*‖uN N t x‖^r:O):V))=((∫x,k t*‖uN N t x‖^r:O):V):=aa.integral_comp_comm ((F N t).const_mul (k t));rw[pq,bz,hf t ht];congr 1;rw[show (A N t)^((q-r)/r)*A N t=(A N t)^((q-r)/r)*(A N t)^(1:O) by rw[rpow_one],<- rpow_add S]
    congr 1;field_simp[w.ne'];ring
   have hd:iO (λ t=>(A N t)^(q/r)) EN Y:=(by have hc:Continuous (λ t=>(max (A N t) u6)^(q/r)):=((z N).max H).rpow_const λ t=>Or.inl (lT E (co _ _)).ne';refine ((hc.integrableOn_Icc (a:=-T) (b:=T)).mono_set λ _ ht=>ht.1).congr_fun ?_ h6;intro t ht;dsimp only;rw[cr ht.2]);set J:O:=∫ t in EN,(A N t)^(q/r) with us;have hl:0<=J:=iN λ t=>c7 (hj N t) _;have p4:∫⁻ t in EN,e ((A N t)^(q/r))=e J:=(av hd (B λ t=>c7 (hj N t) _)).symm;rw[p4,ah hl X,<- af hp.le];apply ai
   by_cases hJ0:J=0
   ·rw[hJ0,aN X];positivity
   have hk:0<J:=cj hl (Ne.symm hJ0);have p1:=ud EN h6 GN p5;have ho:∫⁻ s in EN,(q0 r' (GN s))^q'=e J:=(by rw[<- p4];exact bg h6 px);rw[ho,ah hl X,<- af hp.le] at p1;have hy:‖∫ s in EN,o (-s) (GN s)‖<=C*J^(1/q'):=(ofReal_le_ofReal_iff X).mp p1;have uf:J<=‖∫ s in EN,o (-s) (GN s)‖*‖f‖:=by
    have ug:((J:O):V)=inner V (∫ s in EN,o (-s) (GN s)) f:=(by have h1:inner V f (∫ s in EN,o (-s) (GN s))=∫ s in EN,inner V f (o (-s) (GN s)):=(by have h0:=((innerSL V f).integral_comp_comm (ql p5)).symm;simpa using h0);have h2:inner V (∫ s in EN,o (-s) (GN s)) f=L (inner V f (∫ s in EN,o (-s) (GN s))):=(inner_conj_symm _ _).symm;rw[h2,h1,<- integral_conj];have h3:(∫ s in EN,L (inner V f (o (-s) (GN s))))=∫ s in EN,inner V (GN s) (o s f):=(by refine bq (B λ s=>?_);dsimp only;rw[inner_conj_symm,vQ (-s),neg_neg]);have pq:((J:O):V)=∫ t in EN,(((A N t)^(q/r):O):V):=(aa.integral_comp_comm hd).symm;rw[h3,pq];exact sICF h6 λ t ht=>(p8 t ht).symm)
    calc
     J=‖((J:O):V)‖:=by rw[bO,rNN' hl]
     _=‖inner V (∫ s in EN,o (-s) (GN s)) f‖:=by rw[ug]
     _<=‖∫ s in EN,o (-s) (GN s)‖*‖f‖:=norm_inner_le_norm _ _
   have uq:J<=C*J^(1/q')*‖f‖:=uf.trans (ax hy (P _));have u4:J^(1/q)=J/J^(1/q'):=by
    rw[eq_div_iff (aI hk _).ne',<- rpow_add hk,hw];have:1/q+1/(q/(q-1))=1:=by field_simp[y.ne',ul.ne'];ring
    rw[this,rpow_one]
   rw[u4,cz (aI hk _)];linarith
  have pc:∀t∈Icc (-T) T,(q0 r (o t f))^q<=atTop.liminf (λ N:ℕ=>if 1/((N:O)+1)<=A N t then e ((A N t)^(q/r)) else 0):=by
   intro t _;have u3:qo r (o t f)=∫⁻ x,e (‖U t x‖^r):=v0 (pw t);have h9:Tendsto (λ N:ℕ=>e (A N t)) atTop (𝓝 (qo r (o t f))):=by
    rw[u3];have u7:∀N:ℕ,e (A N t)=∫⁻ x,(if ‖x‖<=(N:O)+1 then e (‖U t x‖^r) else 0):=λ N=>by
     rw[av (F N t) (B λ _=>c7 (P _) _)];refine b5 λ x=>?_;dsimp only[uN];split_ifs with hx
     ·rfl
     ·simp[aN w.ne']
    simp_rw[u7];have pr:Monotone (λ N:ℕ=>λ x:Z=>if ‖x‖<=(N:O)+1 then e (‖U t x‖^r) else 0):=by
     intro n m u9 x;dsimp only;split_ifs with h1 h2
     ·exact ch
     ·exfalso;apply h2;linarith[show (n:O)<=m by exact_mod_cast u9]
     ·exact bot_le
     ·exact ch
    have ua:∀N:ℕ,Mb (λ x:Z=>if ‖x‖<=(N:O)+1 then e (‖U t x‖^r) else 0):=λ N=>(((h5 t).norm.measurable.pC r).ennreal_ofReal).ite (cW cN.measurable mC) mC;have uj:(λ x=>⨆ N:ℕ,if ‖x‖<=(N:O)+1 then e (‖U t x‖^r) else 0)=λ x=>e (‖U t x‖^r):=by
     ext x;apply le_antisymm
     ·exact iSup_le λ N=>by split_ifs <;> [exact ch;exact bot_le]
     ·obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖
      exact le_iSup_of_le N (by rw[cH l0])
    rw[<- uj,lintegral_iSup ua pr];exact tendsto_atTop_iSup λ n m u9=>b7 (pr u9)
   by_cases h0:qo r (o t f)=0
   ·unfold q0;rw[h0,er X,er y]
    exact bot_le
   have ui:0<qo r (o t f):=pos_iff_ne_zero.mpr h0;have uz:∀ᶠ N:ℕ in atTop,1/((N:O)+1)<=A N t:=by
    obtain ⟨c,u2,ue⟩:∃c:O,0<c/\e c<qo r (o t f):=by
     by_cases htop:qo r (o t f)=⊤
     ·exact ⟨1,eG,by rw[htop];exact ofReal_lt_top⟩
     ·have uv:0<(qo r (o t f)).toReal:=toReal_pos h0 htop
      refine ⟨(qo r (o t f)).toReal/2,l0,?_⟩
      conv_rhs=>rw[<- ap htop]
      exact (ak uv).mpr l0
    have h1:∀ᶠ N:ℕ in atTop,e c<e (A N t):=h9.eventually (Ioi_mem_nhds ue);have h2:∀ᶠ N:ℕ in atTop,1/((N:O)+1)<c:=ew.eventually (Iio_mem_nhds u2);filter_upwards[h1,h2]with N uh m3;have m2:c<A N t:=(ak (by
     by_contra pg;push Not at pg
     rw[eRZ'.mpr pg] at uh;exact not_lt.mpr bot_le uh)).mp uh
    linarith
   have pf:Tendsto (λ N:ℕ=>if 1/((N:O)+1)<=A N t then e ((A N t)^(q/r)) else 0) atTop (𝓝 ((q0 r (o t f))^q)):=(by have h1:Tendsto (λ N:ℕ=>(e (A N t))^(q/r)) atTop (𝓝 ((qo r (o t f))^(q/r))):=(aW.tendsto _).comp h9;have pl:(qo r (o t f))^(q/r)=(q0 r (o t f))^q:=(by unfold q0;rw[<- aP,one_div_mul_eq_div]);rw[pl] at h1;refine h1.congr' (uz.mono λ N hN=>?_);dsimp only;rw[cH hN,ah (hj N t) X]);exact pf.liminf_eq.ge
  have hi:∫⁻ t in Icc (-T) T,(q0 r (o t f))^q<=atTop.liminf (λ N:ℕ=>∫⁻ t in Icc (-T) T,if 1/((N:O)+1)<=A N t then e ((A N t)^(q/r)) else 0):=(by refine (b8 (d9 cS pc)).trans ?_;refine bd λ N=>?_;exact (((z N).measurable.pC (q/r)).ennreal_ofReal).ite (cW mC (z N).measurable) mC);have p9:∀N:ℕ,(∫⁻ t in Icc (-T) T,if 1/((N:O)+1)<=A N t then e ((A N t)^(q/r)) else 0)<=(e C*e ‖f‖)^q:=λ N=>by
   let EN:Set O:={t∈Icc (-T) T | 1/((N:O)+1)<=A N t};have h6:Ms EN:=cS.inter (cW mC (z N).measurable);have m0:(∫⁻ t in Icc (-T) T,if 1/((N:O)+1)<=A N t then e ((A N t)^(q/r)) else 0)=∫⁻ t in EN,e ((A N t)^(q/r)):=by
    have pt:∀t∈Icc (-T) T,(if 1/((N:O)+1)<=A N t then e ((A N t)^(q/r)) else 0)=EN.indicator (λ t=>e ((A N t)^(q/r))) t:=λ t ht=>by
     by_cases h:1/((N:O)+1)<=A N t
     ·rw[cH h,iM (show t∈EN from ⟨ht,h⟩)]
     ·rw[cJ h,en (λ hz=>h hz.2)]
    rw[bg cS pt,b9 h6,eh h6,Set.inter_eq_left.mpr (λ _ h=>h.1)]
   rw[m0];have h1:=eL (pj N) y.le;rwa[<- aP,cD y.ne',eR1'] at h1
  have ps:∫⁻ t in Icc (-T) T,(q0 r (o t f))^q<=(e C*e ‖f‖)^q:=hi.trans (fLF (B p9).frequently);have p7:=eL ps (X: 0<=1/q);rwa[<- aP,cF y.ne',eR1'] at p7
 intro f;have u0:DenseRange (dK O V 2 (Y:Me Z)):=sDR n0;have pu:∀n:ℕ,∃ψ:SW Z V,dist (ψ.toLp 2 Y) f<1/((n:O)+1):=λ n=>(by have hz:f∈closure (Set.range (dK O V 2 (Y:Me Z))):=u0 f;obtain ⟨_,⟨ψ,rfl⟩,hdist⟩:=Metric.mem_closure_iff.mp hz (1/((n:O)+1)) X;exact ⟨ψ,by rwa[dist_comm] at hdist⟩);choose ψ hψ using pu;have hu:Tendsto (λ n:ℕ=>(ψ n).toLp 2 Y) atTop (𝓝 f):=(by rw[Metric.tendsto_atTop];intro ε uu;obtain ⟨N,hN⟩:=exists_nat_one_div_lt uu;refine ⟨N,λ n hn=>(hψ n).trans_le ?_⟩;exact (one_div_le_one_div_of_le X (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le);have po:∀t,(q0 r (o t f))^q<=atTop.liminf (λ n=>(q0 r (o t ((ψ n).toLp 2 Y)))^q):=λ t=>(by have py:Tendsto (λ n=>o t ((ψ n).toLp 2 Y)) atTop (𝓝 (o t f)):=((o t).cn.tendsto f).comp hu;have h1:=eL (x6 w py) y.le;refine h1.trans_eq ?_;exact (mML (f:=λ x:EE=>x^q) (λ a b hab=>eL hab y.le) (λ n=>q0 r (o t ((ψ n).toLp 2 Y))) aW.continuousAt));have hi:∫⁻ t in Icc (-T) T,(q0 r (o t f))^q<=atTop.liminf (λ n=>∫⁻ t in Icc (-T) T,(q0 r (o t ((ψ n).toLp 2 Y)))^q):=(by refine (b7 po).trans ?_;refine bd λ n=>?_;exact (qp w (qm _).stronglyMeasurable).pC q);have pa:∀n:ℕ,∫⁻ t in Icc (-T) T,(q0 r (o t ((ψ n).toLp 2 Y)))^q<=(e C*e ‖(ψ n).toLp 2 Y‖)^q:=λ n=>(by have h1:=eL (p6 (ψ n)) y.le;rwa[<- aP,cD y.ne',eR1'] at h1);have pb:Tendsto (λ n:ℕ=>(e C*e ‖(ψ n).toLp 2 Y‖)^q) atTop (𝓝 ((e C*e ‖f‖)^q)):=(by have h1:=(al.tendsto _).comp hu.norm;have h2:Tendsto (λ n:ℕ=>e C*e ‖(ψ n).toLp 2 Y‖) atTop (𝓝 (e C*e ‖f‖)):=ENNReal.Tendsto.const_mul h1 (Or.inr (am (r:=C)));exact (aW.tendsto _).comp h2);have ub:∫⁻ t in Icc (-T) T,(q0 r (o t f))^q<=(e C*e ‖f‖)^q:=by
  calc
   ∫⁻ t in Icc (-T) T,(q0 r (o t f))^q
    <= atTop.liminf (λ n=>∫⁻ t in Icc (-T) T,(q0 r (o t ((ψ n).toLp 2 Y)))^q):=hi
   _<=atTop.liminf (λ n=>(e C*e ‖(ψ n).toLp 2 Y‖)^q):=Filter.liminf_le_liminf (B pa)
   _=(e C*e ‖f‖)^q:=pb.liminf_eq
 have p7:=eL ub (X: 0<=1/q);rwa[<- aP,cF y.ne',eR1'] at p7
lemma xt {c d a b:O} (m:2<c) (j:2<d) (g:2/c+3/d=3/2) (k:2<a) (h:2<b) (f:2/a+3/b=3/2):∃C:O,0<C/\∀(T:O),0<T->∀(E:Set O),Ms E -> ∀(F:O -> L2R3),iO F E Y -> (∫⁻ t in Icc (-T) T,(q0 d (o t (∫ s in E,o (-s) (F s))))^c)^(1/c)<=e C *(∫⁻ s in E,(q0 (b/(b-1)) (F s))^(a/(a-1)))^(1/(a/(a-1))):=by
 obtain ⟨p,n,w⟩:=qY m j g;obtain ⟨q,v,r⟩:=w7 k h f;refine ⟨p*q,X,λ T hT E hE F hF=>?_⟩
 calc
  (∫⁻ t in Icc (-T) T,(q0 d (o t (∫ s in E,o (-s) (F s))))^c)^(1/c)
   <= e p*e ‖∫ s in E,o (-s) (F s)‖:=w T hT (∫ s in E,o (-s) (F s))
  _<=e p*(e q *(∫⁻ s in E,(q0 (b/(b-1)) (F s))^(a/(a-1)))^(1/(a/(a-1)))):=mM' ch (r E hE F hF)
  _=e (p*q) *(∫⁻ s in E,(q0 (b/(b-1)) (F s))^(a/(a-1)))^(1/(a/(a-1))):=(by rw[<- dQ,af n.le])
lemma vB {b d c f:O} (z:2<b) (q:2<d) (m:2/b+3/d=3/2) (v:2<c) (n:2<f) (g:2/c+3/f=3/2) (I:c/(c-1)<b):∃C:O,0<C/\∀(T:O),0<T->∀(F:O -> L2R3),iO F (Icc 0 T) Y -> (∫⁻ t in Icc 0 T,(q0 d (o t (∫ s in Icc 0 t,o (-s) (F s))))^b)^(1/b)<=e C *(∫⁻ s in Icc 0 T,(q0 (f/(f-1)) (F s))^(c/(c-1)))^(1/(c/(c-1))):=by
 have pr:0<b:=l0;have hf:0<d:=l0;have ut:0<c:=l0;have ui:0<c-1:=l0;have ma:0<f-1:=l0;set p:O:=c/(c-1) with uk;set h5:O:=f/(f-1) with uq;have uj:1<=p:=(by rw[uk,one_le_div ui];linarith);have hn:0<p:=X;have h7:0<h5:=X;obtain ⟨A,um,uc⟩:=xt z q m v n g;set K:O:=A*(2:O)^(-(1/p))/(1-(2:O)^(-(1/p-1/b)));have pw:0<K:=(by dsimp only[K];have up:0<1-(2:O)^(-(1/p-1/b)):=(by have m6:-(1/p-1/b)<0:=(by have:=one_div_lt_one_div_of_lt hn I;linarith);linarith[rpow_lt_one_of_one_lt_of_neg (n0: (1:O)<2) m6]);positivity);refine ⟨K,pw,λ T hT F hF_int=>?_⟩
 classical
 by_cases htop:(∫⁻ s in Icc 0 T,(q0 h5 (F s))^p)^(1/p)=⊤
 ·rw[htop,ENNReal.mul_top (ofReal_pos.mpr pw).ne'];exact le_top
 have hl:∫⁻ s in Icc 0 T,(q0 h5 (F s))^p≠⊤:=(by intro h;apply htop;rw[h,aX X]);let pe:O -> L2R3:=hF_int.aM.mk F;have pb:SM pe:=hF_int.aM.stronglyMeasurable_mk;have pc:F =ᵐ[vR (Icc 0 T)] pe:=hF_int.aM.ae_eq_mk;let w:O->O:=λ s=>(q0 h5 (pe s)).toReal;have uo:Mb w:=(qp h7 pb).ennreal_toReal;have h4:∀s,0<=w s:=λ _=>toReal_nonneg;have p1:∀ᵐ s ∂vR (Icc 0 T),q0 h5 (pe s)≠⊤:=(by have m5:∫⁻ s in Icc 0 T,(q0 h5 (pe s))^p<⊤:=(by have ho:∫⁻ s in Icc 0 T,(q0 h5 (pe s))^p=∫⁻ s in Icc 0 T,(q0 h5 (F s))^p:=(by refine ej ?_;filter_upwards[pc]with s R;rw[R]);rw[ho];exact hl.lt_top);have uz:=ae_lt_top ((qp h7 pb).pC p) m5.ne;filter_upwards[uz]with s R ud;rw[ud,aX hn] at R;exact lt_irrefl ⊤ R);have ha:∀ᵐ s ∂vR (Icc 0 T),e (w s)=q0 h5 (F s):=(by filter_upwards[pc,p1]with s mf hv;dsimp only[w];rw[mf,ap hv]);have he:iO (λ s=>(w s)^p) (Icc 0 T) Y:=(by refine ⟨(uo.pC p).aM,?_⟩;rw[hasFiniteIntegral_iff_ofReal (B λ s=>c7 (h4 s) _)];have pk:∫⁻ s in Icc 0 T,e ((w s)^p)=∫⁻ s in Icc 0 T,(q0 h5 (F s))^p:=(by refine ej ?_;filter_upwards[ha]with s R;rw[<- ah (h4 s) hn.le,R]);rw[pk];exact hl.lt_top);set M:O:=∫ s in Icc 0 T,(w s)^p with mb;have m2:0<=M:=iN λ s=>c7 (h4 s) _
 by_cases hM0:M=0
 ·have u3:(λ s=>(w s)^p) =ᵐ[vR (Icc 0 T)] 0:=(bI (λ s=>c7 (h4 s) _) he).mp hM0
  have ul:∀ᵐ s ∂vR (Icc 0 T),F s=0:=by
   filter_upwards[u3,ha]with s R u2;simp only[dz] at R;have us:w s=0:=by
    by_contra hv
    have u4:0<w s:=cj (h4 s) (Ne.symm hv);exact (aI u4 p).ne' R
   rw[us,an] at u2;exact (wC h7 (F s)).mp u2.symm
  have pp:∀t∈Icc 0 T,(∫ s in Icc 0 t,o (-s) (F s))=0:=λ t ht=>(by have up:Icc 0 t ⊆ Icc 0 T:=cZ ch ht.2;have h0:∀ᵐ s ∂vR (Icc 0 t),o (-s) (F s)=0:=(by filter_upwards[da up ul]with s R;rw[R,map_zero]);rw[bq h0,bC]);have po:(∫⁻ t in Icc 0 T,(q0 d (o t (∫ s in Icc 0 t,o (-s) (F s))))^b)^(1/b)=0:=(by have ho:∀t∈Icc 0 T,(q0 d (o t (∫ s in Icc 0 t,o (-s) (F s))))^b=0:=λ t ht=>(by rw[pp t ht,map_zero,wu hf,er pr]);rw[bg cS ho,lintegral_zero,er X]);rw[po];exact bot_le
 have hp:0<M:=cj m2 (Ne.symm hM0);let Op:Set O->O->EE:=λ E t=>q0 d (o t (∫ s in E,o (-s) (F s)));let un:O->EE:=λ t=>q0 d (o t (∫ s in Icc 0 t,o (-s) (F s)));have m1:∀E,Ms E->Mb (Op E):=λ E _=>qp hf (qm _).stronglyMeasurable;have ua:∀E,Ms E->E ⊆ Icc 0 T -> (∫⁻ t in Icc 0 T,(Op E t)^b)^(1/b)<=e A*(∫⁻ s in E,e ((w s)^p))^(1/p):=(by intro E hE px;have m9:iO F E Y:=hF_int.mono_set px;have h1:=uc T hT E hE F m9;have uf:Icc 0 T ⊆ Icc (-T) T:=cZ l0 ch;have h2:(∫⁻ t in Icc 0 T,(Op E t)^b)^(1/b)<=(∫⁻ t in Icc (-T) T,(Op E t)^b)^(1/b):=eL (b4 uf) X;have pk:∫⁻ s in E,(q0 h5 (F s))^p=∫⁻ s in E,e ((w s)^p):=(by refine ej ?_;filter_upwards[da px ha]with s R;rw[<- R,ah (h4 s) hn.le]);rw[pk] at h1;exact h2.trans h1);have uh:∀t∈Icc 0 T,
   let M0:=∫ s in Icc 0 T,(w s)^p;let Φ:O->O:=λ s=>(∫ r in Icc 0 s,(w r)^p)/M0
   un t<=∑' k:ℕ,∑j∈Finset.range (2^k),if Φ t∈qq k j then Op {s∈Icc 0 T | Φ s∈vi k j} t else 0:=by
  intro t ht;dsimp only;let Φ:O->O:=λ s=>(∫ r in Icc 0 s,(w r)^p)/M;have h9:CO Φ (Icc 0 T):=(by have hI:IntervalIntegrable (λ r=>(w r)^p) Y 0 T:=(eb hT.le).mpr he;have hc:=(ea (a:=0) hI left_mem_uIcc).div_const M;rw[Set.uIcc_of_le hT.le] at hc;refine hc.congr λ s R=>?_;dsimp only[Φ];rw[e2 R.1,<- e1 (x:=0) (y:=s)]);have pa:MonotoneOn Φ (Icc 0 T):=(by intro mh pg mg pq mc;dsimp only[Φ];apply cx _ hp.le;exact bw (he.mono_set (cZ ch pq.2)) (B λ r=>c7 (h4 r) _) (B (cZ ch mc)));have h6:∀s∈Icc 0 T,0<=Φ s/\Φ s<=1:=λ s R=>by
   constructor
   ·exact dN (iN λ r=>c7 (h4 r) _) hp.le
   ·rw[div_le_one hp]
    exact bw he (B λ r=>c7 (h4 r) _) (B (cZ ch R.2))
  let hi:Set O:={s∈Icc 0 T | Φ s<Φ t};let hd:Set O:={s∈Icc 0 t | Φ s=Φ t};have pt:hi ⊆ Icc 0 t:=by
   intro s ⟨R,u5⟩;refine ⟨R.1,?_⟩
   by_contra hgt;push Not at hgt
   exact not_le.mpr u5 (pa ht R hgt.le)
  have ub:Icc 0 t=hi ∪ hd:=by
   ext s;constructor
   ·intro R
    have m3:s∈Icc 0 T:=⟨R.1,R.2.trans ht.2⟩;rcases lt_or_eq_of_le (pa m3 ht R.2) with u5 | ho
    ·exact Or.inl ⟨m3,u5⟩
    ·exact Or.inr ⟨R,ho⟩
   ·rintro (h | h)
    ·exact pt h
    ·exact h.1
  have u1:∀ᵐ s ∂vR hd,F s=0:=by
   have u0:hd.Nonempty:=⟨t,⟨ht.1,ch⟩,rfl⟩;have hz:BddBelow hd:=⟨0,λ s R=>R.1.1⟩;have p4:IsClosed hd:=(by have uy:CO Φ (Icc 0 t):=h9.mono (cZ ch ht.2);exact uy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton);set hu:O:=sInf hd;have S:hu∈hd:=p4.csInf_mem u0 hz;have pu:hd ⊆ Icc hu t:=λ s R=>⟨csInf_le hz R,R.1.2⟩;have pn:∫ s in Icc hu t,(w s)^p=0:=(by have hI:IntervalIntegrable (λ r=>(w r)^p) Y 0 T:=(eb hT.le).mpr he;have m8:=e6 (hI.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (Set.mem_uIcc_of_le S.1.1 (S.1.2.trans ht.2)))) (hI.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le S.1.1 (S.1.2.trans ht.2)) (Set.mem_uIcc_of_le ht.1 ht.2)));rw[e2 S.1.1,e2 S.1.2,e2 ht.1,<- e1 (x:=0) (y:=hu),<- e1 (x:=hu) (y:=t),<- e1 (x:=0) (y:=t)] at m8;have m7:∫ r in Icc 0 hu,(w r)^p=∫ r in Icc 0 t,(w r)^p:=(by have:=S.2;dsimp only[Φ] at this;exact (div_left_inj' hp.ne').mp this);linarith);have ur:(λ s=>(w s)^p) =ᵐ[vR (Icc hu t)] 0:=(bI (λ s=>c7 (h4 s) _) (he.mono_set (cZ S.1.1 ht.2))).mp pn;have ug:hd ⊆ Icc 0 T:=λ s R=>⟨R.1.1,R.1.2.trans ht.2⟩;filter_upwards[da pu ur,da ug ha]with s R u2;simp only[dz] at R;have us:w s=0:=by
    by_contra hv
    have u4:0<w s:=cj (h4 s) (Ne.symm hv);exact (aI u4 p).ne' R
   rw[us,an] at u2;exact (wC h7 (F s)).mp u2.symm
  have u7:Ms hi:=by
   obtain ⟨U,hy,ps⟩:=continuousOn_iff'.mp h9 (Iio (Φ t)) isOpen_Iio;have ho:hi=Icc 0 T ∩ U:=by
    ext s;simp only[hi,d7,d2];have hg:=Set.ext_iff.mp ps s;simp only[d2,Set.mem_preimage,Set.mem_Iio] at hg
    tauto
   rw[ho];exact cS.inter hy.measurableSet
  have u8:Ms hd:=(by have uy:CO Φ (Icc 0 t):=h9.mono (cZ ch ht.2);exact (uy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).measurableSet);have pj:∫ s in Icc 0 t,o (-s) (F s)=∫ s in hi,o (-s) (F s):=(by have ux:Disjoint hi hd:=Set.disjoint_left.mpr λ s h1 h2=>(ne_of_lt h1.2) h2.2;rw[ub,setIntegral_union ux u8 (ql (hF_int.mono_set (λ s R=>R.1))) (ql (hF_int.mono_set (λ s R=>⟨R.1.1,R.1.2.trans ht.2⟩)))];have h0:∫ s in hd,o (-s) (F s)=0:=(by have uz:∀ᵐ s ∂vR hd,o (-s) (F s)=0:=(by filter_upwards[u1]with s R;rw[R,map_zero]);rw[bq uz,bC]);rw[h0,dU]);let h8:ℕ->ℕ->Set O:=λ k j=>{s∈Icc 0 T | Φ s∈vi k j};have hh:∀k j,Ms (h8 k j):=λ k j=>by
   have mi:vi k j=Ico ((2*j:O)/(2:O)^(k+1)) ((2*j+1:O)/(2:O)^(k+1)):=rfl;have h1:IsClosed (Ici ((2*j:O)/(2:O)^(k+1))):=isClosed_Ici;have h2:IsOpen (Iio ((2*j+1:O)/(2:O)^(k+1))):=isOpen_Iio;have me:Ms {s∈Icc 0 T | (2*j:O)/(2:O)^(k+1)<=Φ s}:=(h9.preimage_isClosed_of_isClosed isClosed_Icc h1).measurableSet;obtain ⟨U,hy,ps⟩:=continuousOn_iff'.mp h9 (Iio ((2*j+1:O)/(2:O)^(k+1))) h2;have md:Ms {s∈Icc 0 T | Φ s<(2*j+1:O)/(2:O)^(k+1)}:=by
    have ho:{s∈Icc 0 T | Φ s<(2*j+1:O)/(2:O)^(k+1)}=Icc 0 T ∩ U:=by
     ext s;have hg:=Set.ext_iff.mp ps s;simp only[d7,d2,Set.mem_preimage,Set.mem_Iio] at hg ⊢
     tauto
    rw[ho];exact cS.inter hy.measurableSet
   have ho:h8 k j={s∈Icc 0 T | (2*j:O)/(2:O)^(k+1)<=Φ s} ∩
     {s∈Icc 0 T | Φ s<(2*j+1:O)/(2:O)^(k+1)}:=by
    ext s;simp only[h8,vi,d7,d2];tauto
   rw[ho];exact me.inter md
  let pf:ℕ -> L2R3:=λ k=>∑j∈Finset.range (2^k),if Φ t∈qq k j then ∫ s in h8 k j,o (-s) (F s) else 0;let h3:ℕ -> L2R3:=λ N=>∑k∈Finset.range N,pf k;have hm:Tendsto h3 atTop (𝓝 (∫ s in hi,o (-s) (F s))):=by
   let BN:ℕ->Set O:=λ N=>⋃ k∈Finset.range N,⋃ j∈Finset.range (2^k),if Φ t∈qq k j then h8 k j else ∅;have p2:∀N,BN N ⊆ hi:=λ N s R=>by
    simp only[BN,Set.mem_iUnion,Finset.mem_range] at R;obtain ⟨k,_,j,hj,hg⟩:=R;split_ifs at hg with hR
    ·refine ⟨hg.1,lT hg.2.2 hR.1⟩
    ·exact False.elim hg
   have hx:∀p6 p8 p5 p7,p8<2^p6->p7<2^p5 -> Φ t∈qq p6 p8->Φ t∈qq p5 p7 -> (p6≠p5\/p8≠p7)->Disjoint (h8 p6 p8) (h8 p5 p7):=by
    intro p6 p8 p5 p7 uw uv u9 m0 hv;rw[Set.disjoint_left];intro s pg pq;have u5:Φ s<Φ t:=lT pg.2.2 u9.1;obtain ⟨p,_,pm⟩:=vD (h6 s pg.1).1 u5 (h6 t ht).2;have h1:(⟨p6,⟨p8,uw⟩⟩:Σ k:ℕ,Fin (2^k))=p:=pm _ ⟨pg.2,u9⟩;have h2:(⟨p5,⟨p7,uv⟩⟩:Σ k:ℕ,Fin (2^k))=p:=pm _ ⟨pq.2,m0⟩;have ho:=h1.trans h2.symm;rcases hv with hk | hj
    ·exact hk (ep Sigma.fst ho)
    ·cases ho;exact hj rfl
   have ph:∀N,h3 N=∫ s in BN N,o (-s) (F s):=λ N=>by
    have pv:∀k j,iO (λ s=>o (-s) (F s)) (h8 k j) Y:=λ k j=>ql (hF_int.mono_set λ _ h=>h.1);have py:∀s,(BN N).indicator (λ s=>o (-s) (F s)) s=∑k∈Finset.range N,∑j∈Finset.range (2^k),if Φ t∈qq k j then (h8 k j).indicator (λ s=>o (-s) (F s)) s else 0:=by
     intro s
     by_cases R:s∈BN N
     ·rw[iM R]
      simp only[BN,Set.mem_iUnion,Finset.mem_range] at R;obtain ⟨hr,uu,p9,hw,hb⟩:=R;have hq:Φ t∈qq hr p9:=(by by_contra h;rw[cJ h] at hb;exact hb);rw[cH hq] at hb;rw[Finset.sum_eq_single hr]
      ·rw[Finset.sum_eq_single p9]
       ·rw[cH hq,iM hb]
       ·intro j hj hv
        split_ifs with hR
        ·exact en (Set.disjoint_left.mp (hx hr p9 hr j hw (Finset.mem_range.mp hj) hq hR (Or.inr hv.symm)) hb) _
        ·rfl
       ·intro h;exact False.elim (h (Finset.mem_range.mpr hw))
      ·intro k hk hv
       refine Finset.sum_eq_zero λ j hj=>?_;split_ifs with hR
       ·exact en (Set.disjoint_left.mp (hx hr p9 k j hw (Finset.mem_range.mp hj) hq hR (Or.inl hv.symm)) hb) _
       ·rfl
      ·intro h;exact False.elim (h (Finset.mem_range.mpr uu))
     ·rw[en R]
      symm;refine Finset.sum_eq_zero λ k hk=>Finset.sum_eq_zero λ j hj=>?_;split_ifs with hR
      ·refine en (λ hg=>R ?_) _
       simp only[BN,Set.mem_iUnion,Finset.mem_range];exact ⟨k,Finset.mem_range.mp hk,j,Finset.mem_range.mp hj,by rw[cH hR];exact hg⟩
      ·rfl
    have pl:Ms (BN N):=MeasurableSet.biUnion (Finset.countable_toSet _) λ k _=>MeasurableSet.biUnion (Finset.countable_toSet _) λ j _=>(by split_ifs <;> [exact hh k j;exact MeasurableSet.empty]);rw[<- bH pl];simp_rw[py];rw[bF]
    ·refine dc rfl λ k _=>?_
     dsimp only[pf];rw[bF]
     ·refine dc rfl λ j _=>?_
      split_ifs
      ·exact (bH (hh k j)).symm
      ·exact (bC O L2R3).symm
     ·intro j _
      split_ifs
      ·exact (bG (hh k j)).mpr (pv k j)
      ·exact integrable_zero _ _ _
    ·intro k _
     refine bE _ λ j _=>?_;split_ifs
     ·exact (bG (hh k j)).mpr (pv k j)
     ·exact integrable_zero _ _ _
   have pl:∀N,Ms (BN N):=λ N=>MeasurableSet.biUnion (Finset.countable_toSet _) λ k _=>MeasurableSet.biUnion (Finset.countable_toSet _) λ j _=>(by split_ifs <;> [exact hh k j;exact MeasurableSet.empty]);have p3:h3=λ N=>∫s,(BN N).indicator (λ s=>o (-s) (F s)) s:=(by ext N;rw[ph N,bH (pl N)]);rw[p3,<- bH u7];refine ev (λ s=>(Icc 0 T).indicator (λ s=>‖F s‖) s) (λ N=>((bG (pl N)).mpr (ql (hF_int.mono_set λ s R=>(p2 N R).1))).aM) ((bG cS).mpr hF_int.norm) (λ N=>B λ s=>?_) (B λ s=>?_)
   ·by_cases R:s∈BN N
    ·rw[iM R,iM (p2 N R).1,(o (-s)).norm_map]
    ·rw[en R,nZ]
     exact Set.indicator_nonneg (λ _ _=>P _) _
   ·by_cases R:s∈hi
    ·obtain ⟨⟨hr,⟨p9,hw⟩⟩,⟨hL₀,hq⟩,_⟩:=vD (h6 s R.1).1 R.2 (h6 t ht).2
     refine es.congr' (eventually_atTop.mpr ⟨hr+1,λ N hN=>?_⟩);have hg:s∈BN N:=(by simp only[BN,Set.mem_iUnion,Finset.mem_range];exact ⟨hr,by omega,p9,hw,by rw[cH hq];exact ⟨R.1,hL₀⟩⟩);dsimp only;rw[iM R,iM hg]
    ·refine es.congr λ N=>?_
     rw[en R,en (λ h=>R (p2 N h))]
  have ue:Tendsto (λ N=>o t (h3 N)) atTop (𝓝 (o t (∫ s in Icc 0 t,o (-s) (F s)))):=(by rw[pj];exact ((o t).cn.tendsto _).comp hm);have m4:=x6 hf ue;have pz:∀N:ℕ,q0 d (o t (h3 N))<=∑' k:ℕ,∑j∈Finset.range (2^k),if Φ t∈qq k j then Op (h8 k j) t else 0:=λ N=>by
   dsimp only[h3,pf];rw[map_sum]
   calc
    q0 d (∑k∈Finset.range N,o t (∑j∈Finset.range (2^k),if Φ t∈qq k j then ∫ s in h8 k j,o (-s) (F s) else 0))
     <= ∑k∈Finset.range N,q0 d (o t (∑j∈Finset.range (2^k),if Φ t∈qq k j then ∫ s in h8 k j,o (-s) (F s) else 0)):=wm l0 _ _
    _<=∑k∈Finset.range N,∑j∈Finset.range (2^k),if Φ t∈qq k j then Op (h8 k j) t else 0:=by
      refine db λ k _=>?_
      rw[map_sum]
      refine (wm l0 _ _).trans (db λ j _=>?_)
      split_ifs
      ·exact ch
      ·rw[map_zero,wu hf]
    _<=∑' k:ℕ,∑j∈Finset.range (2^k),if Φ t∈qq k j then Op (h8 k j) t else 0:=ENNReal.sum_le_tsum _
  exact m4.trans (fLF (B pz).frequently)
 have u6:=yu uj I hT um uo h4 he hp m1 ua uh;refine u6.trans_eq ?_;congr 2;refine ej ?_;filter_upwards[ha]with s R;rw[<- R,ah (h4 s) hn.le]
def vz:L2R3 →L[O] L2R3:=
 ab.toContinuousLinearMap.compLpL 2 (Y:Me Z)
lemma xF (f:L2R3):(vz f:Q) =ᵐ[Y] λ x=>L ((f:Q) x):=
 ab.toContinuousLinearMap.coeFn_compLp' f
lemma xK {r:O} (f:L2R3):q0 r (vz f)=q0 r f:=by unfold q0 qo;congr 1;refine ej ?_;filter_upwards[xF f]with x a;rw[a,bN]
lemma xM (a:SW Z V) (b:Z):𝓕 (λ x=>L (a x)) b=L (𝓕 (a:Q) (-b)):=by rw[c4,c4,<- integral_conj];refine bq (B λ x=>?_);simp only[dM,dP,map_mul];congr 1;rw[c3,c3,<- Complex.exp_conj];congr 1;rw[inner_neg_right,neg_neg];simp only[map_mul,c0,Complex.conj_I];push_cast;ring
lemma vZ {t:O} {f g:Q} (h:D f Y) (b:MemLp f 2 Y) (d:D g Y) (a:MemLp g 2 Y) (c:∀ξ,g ξ=q5 t ξ*𝓕 f ξ):(o t (b.toLp f):Q) =ᵐ[Y] 𝓕⁻ g:=by have k:=vs h b;have j:qe t (a7 Z V (b.toLp f))=a.toLp g:=(by apply bn;filter_upwards[qw t _,k,a.coeFn_toLp]with ξ q p n;rw[q,p,n,c]);have m:o t (b.toLp f)=(a7 Z V).symm (a.toLp g):=(by rw[<- j];rfl);rw[m];exact qA d a
lemma xY {b a:Q} (c:∀ξ,a ξ=L (b (-ξ))) (x:Z):𝓕⁻ a x=L (𝓕⁻ b x):=by rw[c5,c5,<- integral_conj,<- integral_neg_eq_self (λ ξ:Z=>fC (inner O ξ x)•a ξ) Y];refine bq (B λ ξ=>?_);simp only[dM,dP,map_mul,c,neg_neg];congr 1;rw[c3,c3,<- Complex.exp_conj];congr 1;rw[inner_neg_left];simp only[map_mul,c0,Complex.conj_I];push_cast;ring
lemma xr (t:O) (a:SW Z V):vz (o t (a.toLp 2 Y))=o (-t) (vz (a.toLp 2 Y)):=by let n:Q:=λ x=>L (a x);have E:D n Y:=a.integrable.norm.mono' (bT.comp_aestronglyMeasurable a.integrable.aM) (B λ x=>(bN (a x)).le);have k:(vz (a.toLp 2 Y):Q) =ᵐ[Y] n:=(by filter_upwards[xF (a.toLp 2 Y),dH a 2 Y]with x r F;exact r.trans (ep (L) F));have j:MemLp n 2 Y:=(bl (vz (a.toLp 2 Y))).ae_eq k;have C:a.toLp 2 Y=(a.memLp 2 Y).toLp (a:Q):=(by apply bn;filter_upwards[dH a 2 Y,(a.memLp 2 Y).coeFn_toLp]with x r F;exact r.trans F.symm);have q:vz (a.toLp 2 Y)=j.toLp n:=(by apply bn;filter_upwards[k,j.coeFn_toLp]with x r F;exact r.trans F.symm);let g:Q:=λ b=>q5 t b*𝓕 (a:Q) b;let A:Q:=λ b=>q5 (-t) b*𝓕 n b;have z:((𝓕 a:SW Z V):Q)=𝓕 (a:Q):=dG a;have M:D (𝓕 (a:Q)) Y:=z ▸ (𝓕 a).integrable;have I:MemLp (𝓕 (a:Q)) 2 Y:=z ▸ (𝓕 a).memLp 2 Y;have d:∀b,‖g b‖<=‖𝓕 (a:Q) b‖:=λ b=>((nM (q5 t b) (𝓕 (a:Q) b)).trans ((ep (·*‖𝓕 (a:Q) b‖) (qg t b)).trans (dX _))).le;have f:D g Y:=M.norm.mono' ((qf t).aM.mul M.aM) (B d);have h:MemLp g 2 Y:=I.mono ((qf t).aM.mul I.aM) (B d);have v:∀s b,q5 s (-b)=q5 s b:=λ s b=>(by unfold q5;rw[norm_neg]);have c:∀b:Z,A b=L (g (-b)):=λ b=>(congrArg₂ (·*·) ((v (-t) b).symm.trans (xI t (-b)).symm) (xM a b)).trans (map_mul (L) (q5 t (-b)) (𝓕 (a:Q) (-b))).symm;have m:D A Y:=(by have r:D (λ b=>g (-b)) Y:=((Measure.measurePreserving_neg (Y:Me Z)).integrable_comp_emb (MeasurableEquiv.neg Z).measurableEmbedding).mpr f;exact (r.norm.mono' (bT.comp_aestronglyMeasurable r.aM) (B λ b=>(bN (g (-b))).le)).congr (B λ b=>(c b).symm));have p:MemLp A 2 Y:=(by have r:=h.comp_measurePreserving (Measure.measurePreserving_neg Y);exact (r.mono (bT.comp_aestronglyMeasurable r.aM) (B λ b=>(bN (g (-b))).le)).ae_eq (B λ b=>(c b).symm));have y:=vZ a.integrable (a.memLp 2 Y) f h (λ _=>rfl);have w:=vZ E j m p (λ _=>rfl);refine (ep (λ u=>vz (o t u)) C).trans ?_;refine (?_:vz (o t ((a.memLp 2 Y).toLp (a:Q)))=o (-t) (j.toLp n)).trans (ep (o (-t)) q.symm);apply bn;filter_upwards[xF (o t ((a.memLp 2 Y).toLp (a:Q))),y,w]with x r F N;exact (r.trans (ep (L) F)).trans ((xY c x).symm.trans N.symm)
lemma xJ (t:O) (f:L2R3):vz (o t f)=o (-t) (vz f):=by
 have c:DenseRange (dK O V 2 (Y:Me Z)):=sDR U;have b:Continuous (λ g:L2R3=>vz (o t g)):=vz.cn.comp (o t).cn;have a:Continuous (λ g:L2R3=>o (-t) (vz g)):=(o (-t)).cn.comp vz.cn;refine eo (c.equalizer b a ?_) f
 funext ψ
 exact xr t ψ
lemma wP {d g b c:O} (p:2<d) (m:2<g) (j:2/d+3/g=3/2) (n:2<b) (k:2<c) (h:2/b+3/c=3/2) (q:b/(b-1)<d):∃K:O,0<K/\∀(T:O),0<T->∀(F:O -> L2R3),iO F (Icc (-T) 0) Y -> (∫⁻ t in Icc (-T) 0,(q0 g (o t (∫ s in Icc t 0,o (-s) (F s))))^d)^(1/d)<=e K *(∫⁻ s in Icc (-T) 0,(q0 (c/(c-1)) (F s))^(b/(b-1)))^(1/(b/(b-1))):=by
 obtain ⟨K,C,M⟩:=vB p m j n k h q;refine ⟨K,C,λ T hT F hF_int=>?_⟩;let G:O -> L2R3:=λ x=>vz (F (-x));have r:MeasurePreserving (λ s:O=>-s) Y Y:=Measure.measurePreserving_neg Y;have w:∀a:O,-(Icc (0:O) a)=Icc (-a) 0:=λ a=>(by ext s;simp only[Set.mem_neg,Set.mem_Icc];constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith);have E:iO G (Icc 0 T) Y:=(by have y:(λ s:O=>-s) ⁻¹' Icc (-T) 0=Icc 0 T:=(by ext s;simp only[Set.mem_preimage,Set.mem_Icc];constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith);have h0:iO (λ x=>F (-x)) (Icc 0 T) Y:=(by rw[<- y];exact (r.integrableOn_comp_preimage (MeasurableEquiv.neg O).measurableEmbedding).mpr hF_int);exact vz.integrable_comp h0);have v:∀(f:O->EE) (S:Set O),∫⁻ s in (-S),f s=∫⁻ x in S,f (-x):=λ f S=>by
  have y:(λ s:O=>-s) ⁻¹' (-S)=S:=by ext s;simp
  conv_rhs=>rw[<- y]
  exact (r.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg O).measurableEmbedding f (-S)).symm
 have z:∀(f:O -> L2R3) (S:Set O),∫ s in (-S),f s=∫ x in S,f (-x):=λ f S=>by
  have y:(λ s:O=>-s) ⁻¹' (-S)=S:=by ext s;simp
  conv_rhs=>rw[<- y]
  exact (r.setIntegral_preimage_emb (MeasurableEquiv.neg O).measurableEmbedding f (-S)).symm
 rw[<- w T,v,v];have R:∫⁻ I in Icc 0 T,(q0 g (o (-I) (∫ s in Icc (-I) 0,o (-s) (F s))))^d=∫⁻ I in Icc 0 T,(q0 g (o I (∫ x in Icc 0 I,o (-x) (G x))))^d:=(by refine bg cS λ I hτ=>?_;congr 1;rw[<- xK,xJ,neg_neg];congr 2;have A:iO (λ s=>o (-s) (F s)) (Icc (-I) 0) Y:=ql (hF_int.mono_set (cZ (by linarith[hτ.2]) ch));rw[<- vz.integral_comp_comm A,<- w I,z];refine sICF cS λ x _=>?_;rw[xJ,neg_neg]);have N:∫⁻ x in Icc 0 T,(q0 (c/(c-1)) (F (-x)))^(b/(b-1))=∫⁻ x in Icc 0 T,(q0 (c/(c-1)) (G x))^(b/(b-1)):=(by refine bg cS λ x _=>?_;rw[show G x=vz (F (-x)) from rfl,xK]);rw[R,N];exact M T hT G E
lemma qS {q₁ r₁ q₂ r₂:O} (g:2<q₁) (d:2<r₁) (b:2/q₁+3/r₁=3/2) (f:2<q₂) (c:2<r₂) (a:2/q₂+3/r₂=3/2) (h:q₂/(q₂ - 1)<q₁):∃C:O,0<C/\∀(T:O),0<T->∀(F:O -> L2R3),iO F (Icc (-T) T) Y -> (∫⁻ t in Icc (-T) T,(q0 r₁ (o t (∫ s in (0:O)..t,o (-s) (F s))))^q₁)^(1/q₁)<=e C *(∫⁻ s in Icc (-T) T,(q0 (r₂/(r₂ - 1)) (F s))^(q₂/(q₂ - 1)))^(1/(q₂/(q₂ - 1))):=by
 have j:0<q₁:=l0;have n:0<r₁:=l0;have M:0<q₂ - 1:=l0;set p:O:=q₂/(q₂ - 1);set E:O:=r₂/(r₂ - 1);have N:0<p:=(by dsimp only[p];positivity);obtain ⟨m,q,r⟩:=vB g d b f c a h;obtain ⟨K,A,v⟩:=wP g d b f c a h;refine ⟨(m^q₁+K^q₁)^(1/q₁),X,λ T hT F hF_int=>?_⟩;have w:Icc (-T) T=Icc (-T) 0 ∪ Icc 0 T:=(Set.Icc_union_Icc_eq_Icc l0 hT.le).symm;have z:Y (Icc (-T) 0 ∩ Icc 0 T)=0:=by
  have R:Icc (-T) 0 ∩ Icc 0 T=({0}:Set O):=by
   ext x;simp only[d2,Set.mem_Icc,Set.mem_singleton_iff];constructor
   ·rintro ⟨⟨_,h1⟩,⟨h2,_⟩⟩;linarith
   ·rintro rfl;exact ⟨⟨l0,ch⟩,⟨ch,hT.le⟩⟩
  rw[R,c8]
 have k:∫⁻ t in Icc (-T) T,(q0 r₁ (o t (∫ s in (0:O)..t,o (-s) (F s))))^q₁<=(∫⁻ t in Icc (-T) 0,(q0 r₁ (o t (∫ s in Icc t 0,o (-s) (F s))))^q₁) +(∫⁻ t in Icc 0 T,(q0 r₁ (o t (∫ s in Icc 0 t,o (-s) (F s))))^q₁):=by
  rw[w];refine (lintegral_union_le _ _ _).trans (bJ ?_ ?_)
  ·refine bg cS (λ t ht=>?_) |>.le
   rw[intervalIntegral.integral_of_ge ht.2,map_neg,
    show -(o t (∫ s in Ioc t 0,o (-s) (F s)))=(-1:V)•(o t (∫ s in Ioc t 0,o (-s) (F s))) by simp,
    wv n,norm_neg,norm_one,aQ,dX,
    <- e1 (x:=t) (y:=0)]
  ·refine bg cS (λ t ht=>?_) |>.le
   rw[e2 ht.1,<- e1 (x:=0) (y:=t)]
 have h1:=eL (v T hT F (hF_int.mono_set (cZ ch hT.le))) j.le;rw[<- aP,cD j.ne',eR1'] at h1;have h2:=eL (r T hT F (hF_int.mono_set (cZ l0 ch))) j.le;rw[<- aP,cD j.ne',eR1'] at h2;set W:EE:=(∫⁻ s in Icc (-T) T,(q0 E (F s))^p)^(1/p);have h0:∫⁻ t in Icc (-T) 0,(q0 r₁ (o t (∫ s in Icc t 0,o (-s) (F s))))^q₁<=(e K*W)^q₁:=h1.trans (eL (mM' ch (eL (b4 (cZ ch hT.le)) X)) j.le);have S:∫⁻ t in Icc 0 T,(q0 r₁ (o t (∫ s in Icc 0 t,o (-s) (F s))))^q₁<=(e m*W)^q₁:=h2.trans (eL (mM' ch (eL (b4 (cZ l0 ch)) X)) j.le);have I:∫⁻ t in Icc (-T) T,(q0 r₁ (o t (∫ s in (0:O)..t,o (-s) (F s))))^q₁<=e (m^q₁+K^q₁)*W^q₁:=by
  calc
   ∫⁻ t in Icc (-T) T,(q0 r₁ (o t (∫ s in (0:O)..t,o (-s) (F s))))^q₁
    <= (e K*W)^q₁+(e m*W)^q₁:=k.trans (bJ h0 S)
   _=e (m^q₁+K^q₁)*W^q₁:=by
     rw[eM _ _ j.le,eM _ _ j.le,
      <- add_mul,ah A.le j.le,
      ah q.le j.le,add_comm,
      <- ag X X]
 refine (eL I X).trans_eq ?_;rw[eM _ _ X,ah X X,<- aP,cF j.ne',eR1']
end StrichartzEstimates
section WeakDuhamel
open EuclideanGeometry FourierTransform Laplacian
open scoped RealInnerProductSpace InnerProductSpace
def q4 (a:SW Z V) (b:O) (x:Z):V:=
 ∫c,fC ⟪c,x⟫_O•(q5 b c*((𝓕 a:SW Z V):Q) c)
def q8 (a:SW Z V) (j:J) (b:O) (x:Z):V:=
 ∫c,fC ⟪c,x⟫_O•(((2*π*c j:O):V)*G*q5 b c*((𝓕 a:SW Z V):Q) c)
def qB (a:SW Z V) (j:J) (b:O) (x:Z):V:=
 ∫c,fC ⟪c,x⟫_O•(((-(4*π^2*(c j)^2):O):V)*q5 b c*((𝓕 a:SW Z V):Q) c)
def qu (a:SW Z V) (b:O) (x:Z):V:=
 ∫c,fC ⟪c,x⟫_O•(((-(4*π^2*‖c‖^2):O):V)*G*q5 b c*((𝓕 a:SW Z V):Q) c)
lemma v5 (b:SW Z CC) (a:O):CD O 2 (q4 b a):=by
 let c:SW Z CC:=𝓕 b;have j:=VectorFourier.contDiff_fourierIntegral (V:=Z) (W:=Z) (E:=CC) (N:=2) (μ:=Y) (-innerSL O) (f:=λ d=>q5 a d*(c:Q) d) (λ n _=>by
  have g:D (λ d:Z=>‖d‖^n*‖(c:Q) d‖) Y:=c.integrable_pow_mul Y n;refine g.congr (B λ d=>?_);dsimp only;rw[nM,qg,dX])
 have h:VectorFourier.fourierIntegral fC Y (-innerSL O).toLinearMap₁₂ (λ d=>q5 a d*(c:Q) d)=q4 b a:=(by ext x;unfold VectorFourier.fourierIntegral q4;refine bq (B λ d=>?_);simp[c]);rwa[h] at j
lemma qH (b:SW Z V) (a:O):(o a (b.toLp 2 Y):Q) =ᵐ[Y] q4 b a:=by let c:SW Z V:=𝓕 b;have j:o a (b.toLp 2 Y)=(a7 Z V).symm (qe a (c.toLp 2 Y)):=(by show (a7 Z V).symm (qe a (a7 Z V (b.toLp 2 Y)))=_;congr 2;exact sTF b);have h:D (λ d=>q5 a d*(c:Q) d) Y:=(by refine c.integrable.norm.mono' ((qI a).aM.mul c.cn.aM) (B λ d=>by rw[nM,qg,dX]));have g:MemLp (λ d=>q5 a d*(c:Q) d) 2 Y:=(by refine (c.memLp 2 Y).mono ((qI a).aM.mul c.cn.aM) (B λ d=>by rw[nM,qg,dX]));have f:qe a (c.toLp 2 Y)=g.toLp (λ d=>q5 a d*(c:Q) d):=(by apply bn;filter_upwards[qw a (c.toLp 2 Y),dH c 2 Y,g.coeFn_toLp]with d ha hb hc;rw[ha,hb,hc]);rw[j,f];refine (qA h g).trans (B λ x=>?_);exact c5 _ _
lemma qQ (a:SW Z V):Continuous (uC (q4 a)):=by
 let c:SW Z V:=𝓕 a;refine dt (bound:=λ f=>‖(c:Q) f‖) ?_ ?_ c.integrable.norm ?_
 ·intro ⟨d,x⟩
  exact ((c2.comp (ds.inner H)).smul ((qf d).mul c.cn)).aM
 ·intro ⟨d,x⟩
  exact B λ f=>(by simp[c,dM,qi,qg])
 ·refine B λ f=>?_
  have b:Continuous (λ d:O=>q5 d f):=(by unfold q5;exact bS.comp ((bR.comp (((H.mul ds).mul H).neg)).mul H));exact (c2.comp (H.inner dr)).smul ((b.comp dq).mul H)
lemma vg (a:SW Z V) (j:J):Continuous (uC (q8 a j)):=by
 let c:SW Z V:=𝓕 a;have f:D (λ b:Z=>(2*π)*(‖b‖^1*‖(c:Q) b‖)) Y:=(c.integrable_pow_mul Y 1).const_mul (2*π);refine dt (bound:=λ b=>(2*π)*(‖b‖^1*‖(c:Q) b‖)) ?_ ?_ f ?_
 ·intro ⟨h,x⟩
  have g:Continuous (λ b:Z=>(((2*π*b j:O):V)*G)):=(bR.comp (H.mul (dD 2 _ j))).mul H;exact ((c2.comp (ds.inner H)).smul ((g.mul (qf h)).mul c.cn)).aM
 ·intro ⟨h,x⟩
  exact B λ b=>by
   simp only[dM,dP,nM,qi,bP,qg,dX,dW,bO,c6,pow_one];rw[ca two_pos,ca pi_pos];have k:|b j|<=‖b‖:=(by simpa[c6] using dB (p:=2) b j)
   calc
    2*π*|b j| * ‖((𝓕 a:SW Z V):Q) b‖
     = (2*π)*(|b j| * ‖(c:Z->V) b‖):=by dsimp only[c];ring
    _<=(2*π)*(‖b‖*‖(c:Q) b‖):=aw (ax k (P _)) X
 ·refine B λ b=>?_
  have d:Continuous (λ h:O=>q5 h b):=(by unfold q5;exact bS.comp ((bR.comp (((H.mul ds).mul H).neg)).mul H));exact (c2.comp (H.inner dr)).smul (((H.mul (d.comp dq))).mul H)
lemma vJ (a:SW Z V):Continuous (uC (qu a)):=by
 let d:SW Z V:=𝓕 a;have f:D (λ c:Z=>(4*π^2)*(‖c‖^2*‖(d:Q) c‖)) Y:=(d.integrable_pow_mul Y 2).const_mul (4*π^2);refine dt (bound:=λ c=>(4*π^2)*(‖c‖^2*‖(d:Q) c‖)) ?_ ?_ f ?_
 ·intro ⟨h,x⟩
  have g:Continuous (λ c:Z=>(((-(4*π^2*‖c‖^2):O):V)*G)):=(bR.comp ((H.mul (cN.pow 2)).neg)).mul H;exact ((c2.comp (ds.inner H)).smul ((g.mul (qf h)).mul d.cn)).aM
 ·intro ⟨h,x⟩
  exact B λ c=>(by simp only[dM,dP,nM,qi,bP,qg,dX,dW,bO,c6,abs_neg];rw[aO X,dQ])
 ·refine B λ c=>?_
  have b:Continuous (λ h:O=>q5 h c):=(by unfold q5;exact bS.comp ((bR.comp (((H.mul ds).mul H).neg)).mul H));exact (c2.comp (H.inner dr)).smul (((H.mul (b.comp dq))).mul H)
lemma wR (b:SW Z V) (a:O) (x:Z):HD (λ s=>q4 b s x) (qu b a x) a:=by
 let d:SW Z V:=𝓕 b;have k:D (λ c:Z=>(4*π^2)*(‖c‖^2*‖(d:Q) c‖)) Y:=(d.integrable_pow_mul Y 2).const_mul (4*π^2);have h:=hDI' (s:=Set.univ) Filter.univ_mem (F:=λ s c=>fC ⟪c,x⟫_O•(q5 s c*(d:Q) c)) (F':=λ s c=>fC ⟪c,x⟫_O•(((-(4*π^2*‖c‖^2):O):V)*G*q5 s c*(d:Q) c)) (bound:=λ c=>(4*π^2)*(‖c‖^2*‖(d:Q) c‖)) (B λ s=>((c2.comp (ds.inner H)).smul ((qf s).mul d.cn)).aM) (d.integrable.norm.mono' ((c2.comp (ds.inner H)).smul ((qf a).mul d.cn)).aM (B λ c=>by simp[dM,qi,qg])) (by
  have m:Continuous (λ c:Z=>(((-(4*π^2*‖c‖^2):O):V)*G)):=(bR.comp ((H.mul (cN.pow 2)).neg)).mul H;exact ((c2.comp (ds.inner H)).smul ((m.mul (qf a)).mul d.cn)).aM)
  (B λ c s _=>by simp only[dM,dP,nM,qi,bP,qg,dX,dW,bO,c6,abs_neg];rw[aO X,dQ])
  k
  (B λ c s _=>by
   have n:HD (λ r:O=>((-(4*π^2*r*‖c‖^2):O):V)*G) (((-(4*π^2*‖c‖^2):O):V)*G) s:=(by have t:HD (λ r:O=>-(4*π^2*r*‖c‖^2)) (-(4*π^2*‖c‖^2)) s:=(by have h0:HD (λ r:O=>-(4*π^2*‖c‖^2)*r) (-(4*π^2*‖c‖^2)) s:=(by simpa using (eB s).const_mul (-(4*π^2*‖c‖^2)));have p:(λ r:O=>-(4*π^2*r*‖c‖^2))=λ r=>-(4*π^2*‖c‖^2)*r:=(by ext r;ring);rwa[p]);have q:=(aa.hasFDerivAt.comp_hasDerivAt s t).mul_const G;exact q);have j:HD (λ r:O=>q5 r c) (q5 s c*(((-(4*π^2*‖c‖^2):O):V)*G)) s:=n.cexp;have q:=(j.mul_const ((d:Q) c)).const_mul (fC ⟪c,x⟫_O:V);have g:(λ r:O=>(fC ⟪c,x⟫_O:V)*(q5 r c*(d:Q) c))=(λ r:O=>fC ⟪c,x⟫_O•(q5 r c*(d:Q) c)):=(by ext r;simp[dM]);have f:(fC ⟪c,x⟫_O:V) *(q5 s c*(((-(4*π^2*‖c‖^2):O):V)*G)*(d:Q) c)=fC ⟪c,x⟫_O•(((-(4*π^2*‖c‖^2):O):V)*G*q5 s c*(d:Q) c):=(by simp only[dM,dP];ring);rw[<- g,<- f];exact q)
 exact h.2
lemma v8 (b:SW Z V) (j:J) (a:O) (x:Z):HD (λ s:O=>q4 b a (x+s•W j (1:O))) (q8 b j a x) 0:=by
 let d:SW Z V:=𝓕 b;have q:D (λ c:Z=>(2*π)*(‖c‖^1*‖(d:Q) c‖)) Y:=(d.integrable_pow_mul Y 1).const_mul (2*π);have m:=hDI' (x₀:=(0:O)) (s:=Set.univ) Filter.univ_mem (F:=λ s c=>fC ⟪c,x+s•W j (1:O)⟫_O•(q5 a c*(d:Q) c)) (F':=λ s c=>fC ⟪c,x+s•W j (1:O)⟫_O•(((2*π*c j:O):V)*G*q5 a c*(d:Q) c)) (bound:=λ c=>(2*π)*(‖c‖^1*‖(d:Q) c‖)) (B λ s=>((c2.comp (ds.inner H)).smul ((qf a).mul d.cn)).aM) (d.integrable.norm.mono' ((c2.comp (ds.inner H)).smul ((qf a).mul d.cn)).aM (B λ c=>by simp[dM,qi,qg])) (by
  have t:Continuous (λ c:Z=>(((2*π*c j:O):V)*G)):=(bR.comp (H.mul (dD 2 _ j))).mul H;exact ((c2.comp (ds.inner H)).smul ((t.mul (qf a)).mul d.cn)).aM)
  (B λ c s _=>by
   simp only[dM,dP,nM,qi,bP,qg,dX,dW,bO,c6,pow_one];rw[ca two_pos,ca pi_pos];have z:|c j|<=‖c‖:=(by simpa[c6] using dB (p:=2) c j)
   calc
    2*π*|c j| * ‖(d:Q) c‖
     = (2*π)*(|c j| * ‖(d:Q) c‖):=R0
    _<=(2*π)*(‖c‖*‖(d:Q) c‖):=aw (ax z (P _)) X)
  q
  (B λ c s _=>by
   have k:∀r:O,⟪c,x+r•W j (1:O)⟫_O=⟪c,x⟫_O+r*c j:=λ r=>(by rw[inner_add_right,inner_smul_right,EuclideanSpace.inner_single_right];simp);have f:∀r:O,(fC ⟪c,x+r•W j (1:O)⟫_O:V)=cE (2*π*G*((⟪c,x⟫_O+r*c j:O):V)):=λ r=>(by rw[c3,k r];congr 1;push_cast;ring);have v:HD (λ r:O=>2*π*G*((⟪c,x⟫_O+r*c j:O):V)) (((2*π*c j:O):V)*G) s:=(by have A:HD (λ r:O=>⟪c,x⟫_O+r*c j) (c j) s:=(by simpa using ((eB s).mul_const (c j)).const_add ⟪c,x⟫_O);have w:=(aa.hasFDerivAt.comp_hasDerivAt s A).const_mul (2*π*G);have y:(2*↑π*G)*(aa (c j))=(((2*π*c j:O):V)*G):=(by rw[Complex.ofRealCLM_apply];push_cast;ring);rwa[y] at w);have n:=v.cexp.mul_const (q5 a c*(d:Q) c);have h:(λ r:O=>cE (2*π*G*((⟪c,x⟫_O+r*c j:O):V)) *(q5 a c*(d:Q) c))=(λ r:O=>fC ⟪c,x+r•W j 1⟫_O•(q5 a c*(d:Q) c)):=(by ext r;simp only[dM,dP,f r]);have g:cE (2*π*G*((⟪c,x⟫_O+s*c j:O):V)) *(((2*π*c j:O):V)*G)*(q5 a c*(d:Q) c)=fC ⟪c,x+s•W j 1⟫_O•(((2*π*c j:O):V)*G*q5 a c*(d:Q) c):=(by simp only[dM,dP,f s];ring);rw[<- h,<- g];exact n)
 have w:=m.2;simp only[cG,dU] at w;exact w
lemma wb (b:SW Z V) (j:J) (a:O) (x:Z):HD (λ s:O=>q8 b j a (x+s•W j (1:O))) (qB b j a x) 0:=by
 let d:SW Z V:=𝓕 b;have w:D (λ c:Z=>(4*π^2)*(‖c‖^2*‖(d:Q) c‖)) Y:=(d.integrable_pow_mul Y 2).const_mul (4*π^2);have t:=hDI' (x₀:=(0:O)) (s:=Set.univ) Filter.univ_mem (F:=λ s c=>fC ⟪c,x+s•W j (1:O)⟫_O•(((2*π*c j:O):V)*G*q5 a c*(d:Q) c)) (F':=λ s c=>fC ⟪c,x+s•W j (1:O)⟫_O•(((-(4*π^2*(c j)^2):O):V)*q5 a c*(d:Q) c)) (bound:=λ c=>(4*π^2)*(‖c‖^2*‖(d:Q) c‖)) (B λ s=>by
  have g:Continuous (λ c:Z=>(((2*π*c j:O):V)*G)):=(bR.comp (H.mul (dD 2 _ j))).mul H;exact ((c2.comp (ds.inner H)).smul ((g.mul (qf a)).mul d.cn)).aM)
  (by
   have q:D (λ c:Z=>(2*π)*(‖c‖^1*‖(d:Q) c‖)) Y:=(d.integrable_pow_mul Y 1).const_mul (2*π);have g:Continuous (λ c:Z=>(((2*π*c j:O):V)*G)):=(bR.comp (H.mul (dD 2 _ j))).mul H;refine q.mono' ((c2.comp (ds.inner H)).smul ((g.mul (qf a)).mul d.cn)).aM (B λ c=>by
    simp only[dM,dP,nM,qi,bP,qg,dX,dW,bO,c6,pow_one];rw[ca two_pos,ca pi_pos];have n:|c j|<=‖c‖:=(by simpa[c6] using dB (p:=2) c j)
    calc
     2*π*|c j| * ‖(d:Q) c‖
      = (2*π)*(|c j| * ‖(d:Q) c‖):=R0
     _<=(2*π)*(‖c‖*‖(d:Q) c‖):=aw (ax n (P _)) X))
  (by
   have g:Continuous (λ c:Z=>(((-(4*π^2*(c j)^2):O):V))):=bR.comp ((H.mul ((dD 2 _ j).pow 2)).neg);exact ((c2.comp (ds.inner H)).smul ((g.mul (qf a)).mul d.cn)).aM)
  (B λ c s _=>by simp only[dM,dP,nM,qi,qg,dX,dW,bO,c6,abs_neg];rw[aO X,dQ];have n:(c j)^2<=‖c‖^2:=(by have E:|c j|<=‖c‖:=(by simpa[c6] using dB (p:=2) c j);nlinarith[cc (c j),cb (c j),P c]);exact aw (ax n (P _)) X)
  w
  (B λ c s _=>by
   have m:∀r:O,⟪c,x+r•W j (1:O)⟫_O=⟪c,x⟫_O+r*c j:=λ r=>(by rw[inner_add_right,inner_smul_right,EuclideanSpace.inner_single_right];simp);have f:∀r:O,(fC ⟪c,x+r•W j (1:O)⟫_O:V)=cE (2*π*G*((⟪c,x⟫_O+r*c j:O):V)):=λ r=>(by rw[c3,m r];congr 1;push_cast;ring);have y:HD (λ r:O=>2*π*G*((⟪c,x⟫_O+r*c j:O):V)) (((2*π*c j:O):V)*G) s:=(by have E:HD (λ r:O=>⟪c,x⟫_O+r*c j) (c j) s:=(by simpa using ((eB s).mul_const (c j)).const_add ⟪c,x⟫_O);have z:=(aa.hasFDerivAt.comp_hasDerivAt s E).const_mul (2*π*G);have A:(2*↑π*G)*(aa (c j))=(((2*π*c j:O):V)*G):=(by rw[Complex.ofRealCLM_apply];push_cast;ring);rwa[A] at z);have v:=y.cexp.mul_const ((((2*π*c j:O):V)*G)*q5 a c*(d:Q) c);have k:(λ r:O=>cE (2*π*G*((⟪c,x⟫_O+r*c j:O):V)) *((((2*π*c j:O):V)*G)*q5 a c*(d:Q) c))=(λ r:O=>fC ⟪c,x+r•W j 1⟫_O•(((2*π*c j:O):V)*G*q5 a c*(d:Q) c)):=(by ext r;simp only[dM,dP,f r]);have h:cE (2*π*G*((⟪c,x⟫_O+s*c j:O):V)) *(((2*π*c j:O):V)*G) *((((2*π*c j:O):V)*G)*q5 a c*(d:Q) c)=fC ⟪c,x+s•W j 1⟫_O•(((-(4*π^2*(c j)^2):O):V)*q5 a c*(d:Q) c):=by
    simp only[dM,dP,f s];have C:G*G=-1:=Complex.I_mul_I;push_cast
    calc
     cE (2*π*G*(↑⟪c,x⟫_O+↑s*↑(c j))) *(2*↑π*↑(c j)*G)*(2*↑π*↑(c j)*G*q5 a c*d c)
      = cE (2*π*G*(↑⟪c,x⟫_O+↑s*↑(c j))) *(4*↑π^2*↑(c j)^2*(G*G)*q5 a c*d c):=R0
     _=cE (2*π*G*(↑⟪c,x⟫_O+↑s*↑(c j))) *(-(4*↑π^2*↑(c j)^2)*q5 a c*d c):=by rw[C];ring
   rw[<- k,<- h];exact v)
 have z:=t.2;simp only[cG,dU] at z;exact z
lemma wg (b:SW Z V) (a:O) (x:Z):qu b a x=G*∑j:J,qB b j a x:=by
 let d:SW Z V:=𝓕 b;have h:∀j:J,D (λ c:Z=>fC ⟪c,x⟫_O•(((-(4*π^2*(c j)^2):O):V)*q5 a c*(d:Q) c)) Y:=(by intro j;have k:D (λ c:Z=>(4*π^2)*(‖c‖^2*‖(d:Q) c‖)) Y:=(d.integrable_pow_mul Y 2).const_mul (4*π^2);have m:Continuous (λ c:Z=>(((-(4*π^2*(c j)^2):O):V))):=bR.comp ((H.mul ((dD 2 _ j).pow 2)).neg);refine k.mono' ((c2.comp (ds.inner H)).smul ((m.mul (qf a)).mul d.cn)).aM (B λ c=>by simp only[dM,dP,nM,qi,qg,dX,dW,bO,c6,abs_neg];rw[aO X,dQ];have n:(c j)^2<=‖c‖^2:=(by have h1:|c j|<=‖c‖:=(by simpa[c6] using dB (p:=2) c j);nlinarith[cc (c j),cb (c j),P c]);exact aw (ax n (P _)) X))
 unfold qu qB;rw[<- bF _ λ j _=>h j,<- bz];refine bq (B λ c=>?_);have f:∑j:J,(c j)^2=‖c‖^2:=(by rw[EuclideanSpace.norm_sq_eq];refine dc rfl λ j _=>?_;rw[c6,cc]);simp only[dM,dP,de];have g:(∑j:J,(((-(4*π^2*(c j)^2):O):V)))=(((-(4*π^2*‖c‖^2):O):V)):=(by rw[<- Complex.ofReal_sum];congr 1;rw[<- f,Finset.sum_neg_distrib,<- de])
 calc
  (fC ⟪c,x⟫_O:V)*(((-(4*π^2*‖c‖^2):O):V)*G*q5 a c*(d:Q) c)
   = G*((fC ⟪c,x⟫_O:V)*(∑j:J,(((-(4*π^2*(c j)^2):O):V))) *q5 a c*(d:Z->V) c):=by rw[g];ring
  _=∑j:J,G*((fC ⟪c,x⟫_O:V)*(((-(4*π^2*(c j)^2):O):V) *q5 a c*(d:Q) c)):=by
    rw[de,dh,dh,de]
    refine dc rfl λ j _=>R0
lemma vr (a:SW Z V) (b:O):D (λ x:Z=>‖q4 a b x‖^2) Y/\∫ x:Z,‖q4 a b x‖^2=‖a.toLp 2 Y‖^2:=by have d:=qH a b;have c:MemLp (q4 a b) 2 Y:=(bl _).ae_eq d;refine ⟨c.norm.integrable_sq,?_⟩;have h:∫⁻ x,e (‖q4 a b x‖^2)=∫⁻ x,e (‖(a.toLp 2 Y:Q) x‖^2):=(by have f:=wo b (bl (a.toLp 2 Y));rw[qW b (bl _),Lp.toLp_coeFn] at f;rw[<- f];refine ej ?_;filter_upwards[d]with x j;rw[j]);have f:∫⁻ x,e (‖(a.toLp 2 Y:Q) x‖^2)=e (‖a.toLp 2 Y‖^2):=(by have g:eLpNorm (a.toLp 2 Y:Q) 2 Y=(∫⁻ x,e (‖(a.toLp 2 Y:Q) x‖^2))^(1/2:O):=(by rw[bi U U];simp only[aT];congr 1;refine b5 λ x=>?_;rw[<- aU,ah,rpow_two]);rw[bm,ar toReal_nonneg,ap (bo _),g,<- aR,<- aP];norm_num);rw[f,<- av c.norm.integrable_sq (B λ _=>sN _)] at h;exact (ENNReal.ofReal_eq_ofReal_iff (iN λ _=>sN _) (sN _)).mp h
lemma x8 (a:SW Z V) (j:J):∃M:O,0<=M/\∀τ:O,D (λ x:Z=>‖q8 a j τ x‖^2) Y/\∫ x:Z,‖q8 a j τ x‖^2=M:=by
 let d:SW Z V:=𝓕 a;let m:Q:=λ b=>(((2*π*b j:O):V)*G)*(d:Q) b;have f:Continuous m:=((bR.comp (H.mul (dD 2 _ j))).mul H).mul d.cn;have s:D m Y:=by
  have q:D (λ b:Z=>(2*π)*(‖b‖^1*‖(d:Q) b‖)) Y:=(d.integrable_pow_mul Y 1).const_mul (2*π);refine q.mono' f.aM (oF λ b=>?_);dsimp only[m];simp only[nM,bP,dW,bO,c6,pow_one];rw[ca two_pos,ca pi_pos];have y:|b j|<=‖b‖:=by simpa[c6] using dB (p:=2) b j
  calc
   2*π*|b j| * ‖(d:Q) b‖
    = (2*π)*(|b j| * ‖(d:Q) b‖):=R0
   _<=(2*π)*(‖b‖*‖(d:Q) b‖):=aw (ax y (P _)) X
 have g:MemLp m 2 Y:=by
  rw[bk f.aM];obtain ⟨C,N⟩:=d.decay' 0 0;set B:=max C 0;have q:D (λ b:Z=>(4*π^2*B)*(‖b‖^2*‖(d:Q) b‖)) Y:=(d.integrable_pow_mul Y 2).const_mul (4*π^2*B);refine q.mono' (f.norm.pow 2).aM (oF λ b=>?_);rw[rNN' (sN _)];dsimp only[m];simp only[nM,bP,dW,bO,c6,mP];rw[ca two_pos,ca pi_pos,cc];have R:‖(d:Q) b‖<=B:=(by have F:=N b;simp only[pow_zero,dX,norm_iteratedFDeriv_zero] at F;exact F.trans (cm _ _));have y:(b j)^2<=‖b‖^2:=(by have E:|b j|<=‖b‖:=(by simpa[c6] using dB (p:=2) b j);nlinarith[cc (b j),cb (b j),P b]);have z:(b j)^2*‖(d:Q) b‖^2<=B*(‖b‖^2*‖(d:Q) b‖):=by
   calc
    (b j)^2*‖(d:Q) b‖^2
     = (b j)^2*‖(d:Q) b‖*‖(d:Q) b‖:=R0
    _<=‖b‖^2*‖(d:Q) b‖*B:=bK (ax y (P _)) R (P _) X
    _=B*(‖b‖^2*‖(d:Q) b‖):=R0
  calc
   2^2*π^2*(b j)^2*‖(d:Q) b‖^2
    = 4*π^2*((b j)^2*‖(d:Q) b‖^2):=R0
   _<=4*π^2*(B*(‖b‖^2*‖(d:Q) b‖)):=aw z X
   _=4*π^2*B*(‖b‖^2*‖(d:Q) b‖):=R0
 refine ⟨‖g.toLp m‖^2,sN _,λ r=>?_⟩;let h:Q:=λ b=>q5 r b*m b;have n:D h Y:=s.norm.mono' ((qI r).aM.mul f.aM) (oF λ b=>by dsimp only[h];rw[nM,qg,dX]);have c:MemLp h 2 Y:=g.mono ((qI r).aM.mul f.aM) (oF λ b=>by dsimp only[h];rw[nM,qg,dX]);have A:(((a7 Z V).symm (c.toLp h):L2R3):Q) =ᵐ[Y] q8 a j r:=(by refine (qA n c).trans (oF λ x=>?_);rw[c5];unfold q8;refine bq (oF λ b=>?_);dsimp only[h,m];congr 1;ring);have v:MemLp (q8 a j r) 2 Y:=(bl _).ae_eq A;refine ⟨v.norm.integrable_sq,?_⟩;have k:‖(a7 Z V).symm (c.toLp h)‖=‖g.toLp m‖:=(by rw[(a7 Z V).symm.norm_map];have w:c.toLp h=qe r (g.toLp m):=(by apply bn;filter_upwards[c.coeFn_toLp,qw r (g.toLp m),g.coeFn_toLp]with b E T S;rw[E,T,S]);rw[w,(qe r).norm_map]);have E:∫⁻ x,e (‖q8 a j r x‖^2)=e (‖g.toLp m‖^2):=(by rw[<- k];have t:∫⁻ x,e (‖q8 a j r x‖^2)=∫⁻ x,e (‖(((a7 Z V).symm (c.toLp h):L2R3):Q) x‖^2):=(by refine ej ?_;filter_upwards[A]with x F;rw[F]);rw[t];have I:eLpNorm (((a7 Z V).symm (c.toLp h):L2R3):Q) 2 Y=(∫⁻ x,e (‖(((a7 Z V).symm (c.toLp h):L2R3):Q) x‖^2))^(1/2:O):=(by rw[bi U U];simp only[aT];congr 1;refine b5 λ x=>?_;rw[<- aU,ah,rpow_two]);rw[bm,ar toReal_nonneg,ap (bo _),I,<- aR,<- aP];norm_num);rw[<- av v.norm.integrable_sq (oF λ _=>sN _)] at E;exact (ENNReal.ofReal_eq_ofReal_iff (iN λ _=>sN _) (sN _)).mp E
lemma w5 {u:Q} (a:CD O 2 u) (x:Z):Δ u x=∑j:J,deriv (λ s:O=>deriv (λ r:O=>u ((x+s•W j 1) +r•W j 1)) 0) 0:=by have f:=eo (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (J) O)) x;rw[f];refine dc rfl λ j _=>?_;rw[EuclideanSpace.basisFun_apply];set v:Z:=W j 1;rw[iteratedFDeriv_two_apply];have k:∀y:Z,deriv (λ r:O=>u (y+r•v)) 0=fderiv O u y v:=λ y=>(by have b:HD (λ r:O=>y+r•v) v 0:=(by simpa using (eB (0:O)).smul_const v |>.const_add y);have h:HasFDerivAt u (fderiv O u y) (y+(0:O)•v):=(by rw[cG,dU];exact (a.df U y).hasFDerivAt);exact (h.comp_hasDerivAt 0 b).deriv);simp_rw[k];have c:CD O 1 (fderiv O u):=a.fderiv_right (m:=1) U;have b:HD (λ s:O=>x+s•v) v 0:=(by simpa using (eB (0:O)).smul_const v |>.const_add x);have g:HasFDerivAt (λ y:Z=>fderiv O u y v) ((ContinuousLinearMap.apply O V v).comp (fderiv O (fderiv O u) x)) (x+(0:O)•v):=(by rw[cG,dU];exact (ContinuousLinearMap.apply O V v).hasFDerivAt.comp x (c.df (by simp) x).hasFDerivAt);have d:HD (λ s:O=>fderiv O u (x+s•v) v) (fderiv O (fderiv O u) x v v) 0:=(by simpa[eF] using g.comp_hasDerivAt 0 b);exact d.deriv.symm
lemma qb {F:Type*} [a9 F] [NormedSpace O F] {f:Z->F} (a:HC f) (v:Z):HC (λ x=>fderiv O f x v):=
 (a.fderiv O).comp_left (g:=λ L:Z →L[O] F=>L v) rfl
lemma qn {F:Type*} [a9 F] [NormedSpace O F] {f:Z->F} (a:CD O 2 f) (v:Z):CD O 1 (λ x=>fderiv O f x v):=
 (a.fderiv_right (m:=1) U).clm_apply dC
lemma yt {g u:Q} (h:CD O 2 g) (d:HC g) (f:CD O 2 u) (j:J) (c:Z):∫ t:O,g (c+t•W j (1:O)) *fderiv O (λ y=>fderiv O u y (W j (1:O))) (c+t•W j (1:O)) (W j (1:O))=∫ t:O,fderiv O (λ y=>fderiv O g y (W j (1:O))) (c+t•W j (1:O)) (W j (1:O)) *u (c+t•W j (1:O)):=by
 set v:Z:=W j (1:O);let dg:Q:=λ y=>fderiv O g y v;let h3:Q:=λ y=>fderiv O dg y v;let du:Q:=λ y=>fderiv O u y v;let h6:Q:=λ y=>fderiv O du y v;have z:CD O 1 dg:=qn h v;have x:CD O 1 du:=qn f v;have q:Continuous dg:=z.cn;have F:Continuous h3:=(z.continuous_fderiv (by simp)).clm_apply H;have p:Continuous du:=x.cn;have C:Continuous h6:=(x.continuous_fderiv (by simp)).clm_apply H;have w:HC dg:=qb d v;have E:HC h3:=qb w v;let a:O->V:=λ t=>g (c+t•v);let a':O->V:=λ t=>dg (c+t•v);let h4:O->V:=λ t=>h3 (c+t•v);let b:O->V:=λ t=>u (c+t•v);let b':O->V:=λ t=>du (c+t•v);let h7:O->V:=λ t=>h6 (c+t•v);have n:∀t:O,HD (λ s:O=>c+s•v) v t:=λ t=>(by simpa using (eB t).smul_const v |>.const_add c);have T:∀t,HD a (a' t) t:=λ t=>(h.df U _).hasFDerivAt.comp_hasDerivAt t (n t);have N:∀t,HD a' (h4 t) t:=λ t=>(z.df (by simp) _).hasFDerivAt.comp_hasDerivAt t (n t);have S:∀t,HD b (b' t) t:=λ t=>(f.df U _).hasFDerivAt.comp_hasDerivAt t (n t);have M:∀t,HD b' (h7 t) t:=λ t=>(x.df (by simp) _).hasFDerivAt.comp_hasDerivAt t (n t);have m:∀{φ:Q},HC φ->HC (λ t:O=>φ (c+t•v)):=by
  intro φ h8;obtain ⟨R,hR⟩:=h8.isBounded.subset_closedBall (0:Z);refine eA (ez (a:=-(max R 0+‖c‖)) (b:=max R 0+‖c‖)) ?_;intro t ht;have h5:c+t•v∈tsupport φ:=subset_tsupport φ ht;have h9:‖c+t•v‖<=R:=by simpa[d3,d5] using hR h5
  have ha:|t|<=‖c+t•v‖+‖c‖:=by
   have h1:|t|=‖t•v‖:=(by rw[dO,c6,PiLp.norm_single,norm_one,dW])
   calc
    |t|=‖t•v‖:=h1
    _=‖(c+t•v)-c‖:=by congr 1;abel
    _<=‖c+t•v‖+‖c‖:=bM (c+t•v) c
  exact abs_le.mp (by linarith[cm R 0])
 have k:Continuous (λ t:O=>c+t•v):=H.add (ds.smul H);have A:HC a:=m d;have r:HC a':=m w;have I:HC h4:=m E;have h2:∫ t:O,a t*h7 t=- ∫ t:O,a' t*b' t:=iMD' (λ t _=>T t) (λ t _=>M t) (((h.cn.comp k).mul (C.comp k)).iC A.mul_right) (((q.comp k).mul (p.comp k)).iC r.mul_right) (((h.cn.comp k).mul (p.comp k)).iC A.mul_right);have h0:∫ t:O,a' t*b' t=- ∫ t:O,h4 t*b t:=iMD' (λ t _=>N t) (λ t _=>S t) (((q.comp k).mul (p.comp k)).iC r.mul_right) (((F.comp k).mul (f.cn.comp k)).iC I.mul_right) (((q.comp k).mul (f.cn.comp k)).iC r.mul_right);rw[h2,h0,neg_neg]
lemma y6 {g u:Q} (c:CD O 2 g) (a:HC g) (b:CD O 2 u) (j:J):∫ x:Z,g x *deriv (λ s:O=>deriv (λ r:O=>u ((x+s•W j 1) +r•W j 1)) 0) 0=∫ x:Z,deriv (λ s:O=>deriv (λ r:O=>g ((x+s•W j 1) +r•W j 1)) 0) 0*u x:=by
 set v:Z:=W j (1:O);have S:∀(f:Q),CD O 1 f->∀y:Z,deriv (λ r:O=>f (y+r•v)) 0=fderiv O f y v:=λ f hf y=>(by have N:HD (λ r:O=>y+r•v) v 0:=(by simpa using (eB (0:O)).smul_const v |>.const_add y);have T:HasFDerivAt f (fderiv O f y) (y+(0:O)•v):=(by rw[cG,dU];exact (hf.df (by simp) y).hasFDerivAt);exact (T.comp_hasDerivAt 0 N).deriv);have R:∀(f:Q),CD O 2 f->∀y:Z,deriv (λ s:O=>deriv (λ r:O=>f ((y+s•v)+r•v)) 0) 0=fderiv O (λ z=>fderiv O f z v) y v:=λ f hf y=>(by simp_rw[S f (hf.of_le U)];exact S (λ z=>fderiv O f z v) (qn hf v) y);simp_rw[R u b,R g c];have M:CD O 1 (λ y=>fderiv O g y v):=qn c v;have I:CD O 1 (λ y=>fderiv O u y v):=qn b v;have q:Continuous (λ y:Z=>fderiv O (λ z=>fderiv O g z v) y v):=(M.continuous_fderiv (by simp)).clm_apply H;have m:Continuous (λ y:Z=>fderiv O (λ z=>fderiv O u z v) y v):=(I.continuous_fderiv (by simp)).clm_apply H;have n:HC (λ y:Z=>fderiv O (λ z=>fderiv O g z v) y v):=qb (qb a v) v;have C:D (λ x:Z=>g x*fderiv O (λ z=>fderiv O u z v) x v) Y:=(c.cn.mul m).iC (a.mul_right);have A:D (λ x:Z=>fderiv O (λ z=>fderiv O g z v) x v*u x) Y:=(q.mul b.cn).iC (n.mul_right);let d:Z ≃ᵐ O × (Fin 2->O):=(MeasurableEquiv.toLp 2 (J->O)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:J=>O) j);have E:MeasurePreserving d (Y:Me Z) ((Y:Me O).prod Y):=(eVP (J)).trans (volume_preserving_piFinSuccAbove (λ _:J=>O) j);have h:∀(F:Q),D F Y -> ∫ x:Z,F x=∫ y:Fin 2->O,∫ t:O,F (d.symm (t,y)):=λ F hF=>(by rw[<- E.symm.integral_comp d.symm.measurableEmbedding F];have h0:D (λ p:O × (Fin 2->O)=>F (d.symm p)) (volume.prod Y):=(E.symm.integrable_comp_emb d.symm.measurableEmbedding).mpr hF;rw[integral_prod_symm _ h0]);rw[h _ C,h _ A];refine bq (B λ y=>?_);have w:∀t:O,d.symm (t,y)=d.symm (0,y)+t•v:=λ t=>by
  ext i;dsimp only[d,MeasurableEquiv.trans_symm,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_symm,MeasurableEquiv.coe_toLp,MeasurableEquiv.piFinSuccAbove_symm_apply];simp only[WithLp.ofLp_add,WithLp.ofLp_smul,dx,dA,dP]
  by_cases hij:i=j
  ·subst hij;simp[v]
  ·obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij
   simp[v,Fin.succAbove_ne]
 have hL:∫ t:O,g (d.symm (t,y))*fderiv O (λ z=>fderiv O u z v) (d.symm (t,y)) v=∫ t:O,g (d.symm (0,y)+t•v)*fderiv O (λ z=>fderiv O u z v) (d.symm (0,y)+t•v) v:=bq (B λ t=>by dsimp only;rw[w t]);have hR:∫ t:O,fderiv O (λ z=>fderiv O g z v) (d.symm (t,y)) v*u (d.symm (t,y))=∫ t:O,fderiv O (λ z=>fderiv O g z v) (d.symm (0,y)+t•v) v*u (d.symm (0,y)+t•v):=bq (B λ t=>by dsimp only;rw[w t]);dsimp only;rw[hL,hR];exact yt c a b j (d.symm (0,y))
def qh:ContDiffBump (0:Z) where
 rIn:=1
 rOut:=2
 rIn_pos:=eG
 rIn_lt_rOut:=U
def q2 (R:O) (x:Z):O:=
 qh (R⁻¹•x)
lemma qd (R:O):CD O 2 (q2 R):=
 (qh.contDiff (n:=2)).comp (dI.const_smul R⁻¹)
lemma qx (R:O) (x:Z):0<=q2 R x:=qh.nonneg
lemma qy (R:O) (x:Z):q2 R x<=1:=qh.le_one
lemma qF {R:O} (a:0<R) {x:Z} (b:‖x‖<=R):q2 R x=1:=by apply qh.one_of_mem_closedBall;simp only[qh,d3,d5,dO,c6,abs_inv,ca a,inv_mul_le_iff₀ a,dW];exact b
lemma qv {R:O} (a:0<R) {x:Z} (hx:2*R<=‖x‖):q2 R x=0:=by apply qh.zero_of_le_dist;simp only[qh,d5,dO,c6,abs_inv,ca a,le_inv_mul_iff₀ a];linarith
lemma qE {R:O} (a:0<R):HC (q2 R):=by
 refine eA (ey (0:Z) (2*R)) ?_;intro x b;simp only[d3,d5]
 by_contra hgt;push Not at hgt
 exact b (qv a hgt.le)
lemma va {R:O} (b:0<R) (j:J) {x:Z} (a:‖x‖<R\/2*R<‖x‖):deriv (λ s:O=>q2 R (x+s•W j (1:O))) 0=0/\deriv (λ s:O=>deriv (λ r:O=>q2 R ((x+s•W j (1:O)) +r•W j (1:O))) 0) 0=0:=by
 set v:Z:=W j (1:O);have g:∃c:O,q2 R =ᶠ[𝓝 x] λ _=>c:=by
  rcases a with k | m
  ·refine ⟨1,fEM ((Metric.isOpen_ball (x:=(0:Z)) (ε:=R)).mem_nhds (by simpa[Metric.mem_ball,d5] using k)) λ y h=>?_⟩
   exact qF b (by rw[Metric.mem_ball,d5] at h;exact h.le)
  ·refine ⟨0,fEM ((Metric.isClosed_closedBall (x:=(0:Z)) (ε:=2*R)).isOpen_compl.mem_nhds (by simp[d3,d5,not_le.mpr m])) λ y h=>?_⟩
   exact qv b (by simp[d3,d5] at h;linarith)
 obtain ⟨c,n⟩:=g;have f:∀ᶠ y in 𝓝 x,deriv (λ s:O=>q2 R (y+s•v)) 0=0:=(by filter_upwards[n.eventually_nhds]with y h;have q:(λ s:O=>q2 R (y+s•v)) =ᶠ[𝓝 (0:O)] λ _=>c:=(by have d:Tendsto (λ s:O=>y+s•v) (𝓝 (0:O)) (𝓝 (y+(0:O)•v)):=(H.add (ds.smul H)).continuousAt;rw[cG,dU] at d;exact d.eventually h);rw[q.deriv_eq,deriv_const]);refine ⟨f.self_of_nhds,?_⟩;have p:(λ s:O=>deriv (λ r:O=>q2 R ((x+s•v)+r•v)) 0) =ᶠ[𝓝 (0:O)] λ _=>0:=(by have d:Tendsto (λ s:O=>x+s•v) (𝓝 (0:O)) (𝓝 (x+(0:O)•v)):=(H.add (ds.smul H)).continuousAt;rw[cG,dU] at d;exact d.eventually f);rw[p.deriv_eq,deriv_const]
lemma xD:∃M:O,0<M/\∀(R:O),0<R->∀(j:J) (x:Z),(‖x‖<R\/2*R<‖x‖ -> deriv (λ s:O=>q2 R (x+s•W j (1:O))) 0=0/\deriv (λ s:O=>deriv (λ r:O=>q2 R ((x+s•W j (1:O)) +r•W j (1:O))) 0) 0=0)/\|deriv (λ s:O=>q2 R (x+s•W j (1:O))) 0|<=M/R/\|deriv (λ s:O=>deriv (λ r:O=>q2 R ((x+s•W j (1:O)) +r•W j (1:O))) 0) 0|<=M/R^2:=by
 have a:CD O 2 qh:=qh.contDiff (n:=2);have C:∀j:J,∃M:O,∀y:Z,|fderiv O qh y (W j (1:O))|<=M:=(by intro j;have F:Continuous (λ y:Z=>fderiv O qh y (W j (1:O))):=(qn a (W j (1:O))).cn;have c:HC (λ y:Z=>fderiv O qh y (W j (1:O))):=qb qh.hasCompactSupport _;obtain ⟨M,I⟩:=c.exists_bound_of_continuous F;exact ⟨M,λ y=>by simpa[c6] using I y⟩)
 have A:∀j:J,∃M:O,∀y:Z,
   |fderiv O (λ z=>fderiv O qh z (W j (1:O))) y (W j (1:O))|<=M:=by
  intro j;set v:Z:=W j (1:O);have b:CD O 1 (λ z=>fderiv O qh z v):=qn a v;have F:Continuous (λ y:Z=>fderiv O (λ z=>fderiv O qh z v) y v):=(b.continuous_fderiv (by simp)).clm_apply H;have c:HC (λ y:Z=>fderiv O (λ z=>fderiv O qh z v) y v):=qb (qb qh.hasCompactSupport v) v;obtain ⟨M,I⟩:=c.exists_bound_of_continuous F;exact ⟨M,λ y=>by simpa[c6] using I y⟩
 choose M1 hM1 using C;choose M2 hM2 using A;set M:O:=max 1 (fU.sup' ⟨0,f1 0⟩ λ j:J=>max (M1 j) (M2 j));have m:0<M:=lT eG (cm _ _);have q:∀j:J,M1 j<=M:=λ j=>(cm _ _).trans ((Finset.le_sup' (λ k:J=>max (M1 k) (M2 k)) (f1 j)).trans (co _ _));have p:∀j:J,M2 j<=M:=λ j=>(co _ _).trans ((Finset.le_sup' (λ k:J=>max (M1 k) (M2 k)) (f1 j)).trans (co _ _));refine ⟨M,m,λ R hR j x=>?_⟩;set v:Z:=W j (1:O);have g:∀y:Z,deriv (λ s:O=>q2 R (y+s•v)) 0=R⁻¹*fderiv O qh (R⁻¹•y) v:=λ y=>(by have d:HD (λ s:O=>R⁻¹•(y+s•v)) (R⁻¹•v) 0:=(by have N:HD (λ s:O=>y+s•v) v 0:=(by simpa using (eB (0:O)).smul_const v |>.const_add y);exact N.const_smul R⁻¹);have E:HasFDerivAt qh (fderiv O qh (R⁻¹•y)) (R⁻¹•(y+(0:O)•v)):=(by rw[cG,dU];exact (a.df U _).hasFDerivAt);have f:=E.comp_hasDerivAt 0 d;change deriv (qh ∘ λ s:O=>R⁻¹•(y+s•v)) 0=_;rw[f.deriv,map_smul,dP]);have h:deriv (λ s:O=>deriv (λ r:O=>q2 R ((x+s•v)+r•v)) 0) 0=R⁻¹*R⁻¹*fderiv O (λ z=>fderiv O qh z v) (R⁻¹•x) v:=(by simp_rw[g];have d:HD (λ s:O=>R⁻¹•(x+s•v)) (R⁻¹•v) 0:=(by have N:HD (λ s:O=>x+s•v) v 0:=(by simpa using (eB (0:O)).smul_const v |>.const_add x);exact N.const_smul R⁻¹);have b:CD O 1 (λ z=>fderiv O qh z v):=qn a v;have w:HasFDerivAt (λ z:Z=>fderiv O qh z v) (fderiv O (λ z=>fderiv O qh z v) (R⁻¹•x)) (R⁻¹•(x+(0:O)•v)):=(by rw[cG,dU];exact (b.df (by simp) _).hasFDerivAt);have f:=(w.comp_hasDerivAt 0 d).const_mul R⁻¹;have t:R⁻¹*(fderiv O (λ z=>fderiv O qh z v) (R⁻¹•x) (R⁻¹•v))=R⁻¹*R⁻¹*fderiv O (λ z=>fderiv O qh z v) (R⁻¹•x) v:=(by rw[map_smul,dP];ring);rw[<- t];exact f.deriv);refine ⟨λ hor=>va hR j hor,?_,?_⟩
 ·rw[g x,cd,abs_inv,ca hR,inv_mul_eq_div]
  exact cx ((hM1 j _).trans (q j)) hR.le
 ·rw[h,cd,cd,abs_inv,ca hR,<- sq,inv_pow,inv_mul_eq_div]
  exact cx ((hM2 j _).trans (p j)) (sN R)
lemma wp {l:O} (s:LS l) {t:O} (a:t∈Icc (-l) l):MemLp (s.u t) 2 Y:=by obtain ⟨f,b⟩:=s.schwartz t a;rw[b];exact f.memLp 2 Y
lemma qR {l:O} (s:LS l) {t:O} (a:t∈Icc (-l) l):MemLp (λ x=>‖s.u t x‖^4*s.u t x) 2 Y:=by
 obtain ⟨f,d⟩:=s.schwartz t a;rw[d];obtain ⟨C,h⟩:=f.decay' 0 0;set M:=max C 0;have g:∀x,‖(f:Q) x‖<=M:=λ x=>(by have c:=h x;simp only[pow_zero,dX,norm_iteratedFDeriv_zero] at c;exact c.trans (cm _ _));have b:MemLp (λ x:Z=>(M^4:O)•(f:Q) x) 2 Y:=(f.memLp 2 Y).const_smul (M^4);refine b.mono ?_ (B λ x=>?_)
 ·exact (((bR.comp f.cn.norm).pow 4).mul f.cn).aM
 ·rw[nM,nP,bO,rNN' (P _),dO,rNN' X]
  exact ax (ay (P _) (g x) 4) (P _)
open Classical in
def qJ {l:O} (s:LS l) (t:O):L2R3:=
 if h:MemLp (s.u t) 2 Y then h.toLp (s.u t) else 0
open Classical in
def qc {l:O} (s:LS l) (t:O):L2R3:=
 if h:MemLp (λ x=>‖s.u t x‖^4*s.u t x) 2 Y then h.toLp (λ x=>‖s.u t x‖^4*s.u t x) else 0
lemma qX {l:O} (s:LS l) {t:O} (a:t∈Icc (-l) l):(qJ s t:Q) =ᵐ[Y] s.u t:=by have h:=wp s a;simp only[qJ,dif_pos h];exact h.coeFn_toLp
lemma wB {l:O} (s:LS l) {t:O} (a:t∈Icc (-l) l):(qc s t:Q) =ᵐ[Y] λ x=>‖s.u t x‖^4*s.u t x:=by have h:=qR s a;simp only[qc,dif_pos h];exact h.coeFn_toLp
lemma y3 {l:O} (s:LS l) {t:O} (a:t∈Icc (-l) l):‖qc s t‖^2=∫ x:Z,‖s.u t x‖^10:=by
 have h:=qR s a;have d:=wB s a;have b:∀x:Z,‖(‖s.u t x‖^4:V)*s.u t x‖^2=‖s.u t x‖^10:=λ x=>(by rw[nM,nP,bO,rNN' (P _)];ring);have c:D (λ x:Z=>‖s.u t x‖^10) Y:=h.norm.integrable_sq.congr (B λ x=>by dsimp only;exact b x);have f:eLpNorm (qc s t:Q) 2 Y=(∫⁻ x:Z,e (‖s.u t x‖^10))^(1/2:O):=(by rw[bj d,bi U U];simp only[aT];congr 1;refine b5 λ x=>?_;rw[<- aU,ah,rpow_two,b]);rw[bm,<- toReal_pow,f,<- aR,<- aP,
  show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
  <- av c (B λ _=>X),
  toReal_ofReal (iN λ _=>X)]
open Classical in
lemma qC {l:O} (s:LS l):iO (qc s) (Icc (-l) l) Y:=by
 have r:CO (uC s.u) (Icc (-l) l ×ˢ univ):=s.smooth.cO;let p:ℕ->O->Q:=λ n a x=>((q2 ((n:O)+1) x:O):V)*(‖s.u a x‖^4*s.u a x);have g:∀n:ℕ,∀a∈Icc (-l) l,MemLp (p n a) 2 Y:=λ n a c=>by
  refine (qR s c).mono ?_ (oF λ x=>?_)
  ·have F:Continuous (s.u a):=by
    obtain ⟨f,hf⟩:=s.schwartz a c;rw[hf];exact f.cn
   exact ((bR.comp (qd ((n:O)+1)).cn).mul (((bR.comp F.norm).pow 4).mul F)).aM
  ·dsimp only[p]
   rw[nM,bO,rNN' (qx _ _)];exact cw (P _) (qy _ _)
 let d:ℕ->O -> L2R3:=λ n a=>if h:MemLp (p n a) 2 Y then h.toLp (p n a) else 0;have v:∀n:ℕ,CO (d n) (Icc (-l) l):=by
  intro n;set R:O:=(n:O)+1;have hR:0<R:=X;have T:IsCompact (Icc (-l) l ×ˢ cB (0:Z) (2*R)):=ez.prod (ey _ _);obtain ⟨B,hB⟩:=T.exists_bound_of_continuousOn (r.mono (Set.prod_mono_right (Set.subset_univ _)));set B0:=max B 0;have h9:∀a∈Icc (-l) l,∀x∈cB (0:Z) (2*R),‖s.u a x‖<=B0:=λ a c x hx=>(hB (a,x) ⟨c,hx⟩).trans (cm _ _);have t:D (λ x:Z=>if ‖x‖<=2*R then (1:O) else 0) Y:=(by have h8:(λ x:Z=>if ‖x‖<=2*R then (1:O) else 0)=(cB (0:Z) (2*R)).indicator (λ _=>(1:O)):=(by ext x;simp[Set.indicator,d3,d5]);rw[h8];exact (bG cV).mpr (bx (hs:=measure_closedBall_lt_top.ne)))
  intro b j;rw[ContinuousWithinAt,eu];have S:∀a∈Icc (-l) l,‖d n a-d n b‖^2=∫ x:Z,‖p n a x-p n b x‖^2:=λ a c=>by
   have C:=g n a c;have M:=g n b j;have A:((d n a-d n b:L2R3):Q) =ᵐ[Y] λ x=>p n a x-p n b x:=(by simp only[d,dif_pos C,dif_pos M];filter_upwards[ei (C.toLp (p n a)) (M.toLp (p n b)),C.coeFn_toLp,M.coeFn_toLp]with x ha hb hc;rw[ha,dy,hb,hc]);have y:=(bl (d n a-d n b)).ae_eq A;have h2:eLpNorm ((d n a-d n b:L2R3):Q) 2 Y=(∫⁻ x:Z,e (‖p n a x-p n b x‖^2))^(1/2:O):=(by rw[bj A,bi U U];simp only[aT];congr 1;refine b5 λ x=>?_;rw[<- aU,ah,rpow_two]);rw[bm,<- toReal_pow,h2,<- aR,<- aP,
    show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
    <- av y.norm.integrable_sq (oF λ _=>sN _),
    toReal_ofReal (iN λ _=>sN _)]
  have m:Tendsto (λ a=>∫ x:Z,‖p n a x-p n b x‖^2) (𝓝[Icc (-l) l] b) (𝓝 0):=by
   have M:(0:O)=∫ _x:Z,(0:O):=(by simp);rw[M];refine tIF (λ x=>(2*B0^5)^2*if ‖x‖<=2*R then (1:O) else 0) (ex λ a c=>(((g n a c).aM.sub (g n b j).aM).norm.pow 2)) (ex λ a c=>oF λ x=>by
     rw[rNN' (sN _)]
     by_cases hx:‖x‖<=2*R
     ·rw[cH hx,dW]
      have h5:x∈cB (0:Z) (2*R):=(by simpa[d3,d5]);have E:‖p n a x-p n b x‖<=2*B0^5:=by
       have w:∀σ∈Icc (-l) l,‖p n σ x‖<=B0^5:=λ σ hσ=>by
        dsimp only[p];rw[nM,nM,nP,bO,bO,rNN' (qx _ _),rNN' (P _)]
        calc
         q2 R x*(‖s.u σ x‖^4*‖s.u σ x‖)
          <= 1*(B0^4*B0):=bK (qy _ _) (bK (ay (P _) (h9 σ hσ x h5) 4) (h9 σ hσ x h5) (P _) X) X zero_le_one
         _=B0^5:=R0
       exact (bM _ _).trans (by linarith[w a c,w b j])
      exact ay (P _) E 2
     ·rw[cJ hx,dZ]
      have h4:q2 ((n:O)+1) x=0:=qv hR (le_of_not_ge hx);simp[p,h4])
    (t.const_mul _)
    (oF λ x=>by
     have I:CO (λ a=>s.u a x) (Icc (-l) l):=r.comp (continuousOn_id.prodMk continuousOn_const) (λ a c=>⟨c,Set.mem_univ x⟩);have h3:CO (λ a=>p n a x) (Icc (-l) l):=
      continuousOn_const.mul (((bR.cC I.norm).pow 4).mul I)
     have C:=((h3 b j).tendsto.sub (es (x:=p n b x))).norm.pow 2;simpa using C)
  have k:=(aL.tendsto 0).comp m;rw[aK] at k;refine k.congr' (ex λ a c=>?_);dsimp only[Function.comp_apply];rw[<- S a c,aJ (P _)]
 have q:∀a∈Icc (-l) l,Tendsto (λ n=>d n a) atTop (𝓝 (qc s a)):=by
  intro a c;rw[eu];have S:∀n:ℕ,‖d n a-qc s a‖^2=∫ x:Z,(1-q2 ((n:O)+1) x)^2*‖s.u a x‖^10:=λ n=>by
   have C:=g n a c;have h2:=qR s c;have A:((d n a-qc s a:L2R3):Q) =ᵐ[Y] λ x=>((q2 ((n:O)+1) x-1:O):V)*(‖s.u a x‖^4*s.u a x):=(by simp only[d,dif_pos C,qc,dif_pos h2];filter_upwards[ei (C.toLp (p n a)) (h2.toLp (λ x=>‖s.u a x‖^4*s.u a x)),C.coeFn_toLp,h2.coeFn_toLp]with x ha hb hc;rw[ha,dy,hb,hc];dsimp only[p];push_cast;ring);have y:=(bl (d n a-qc s a)).ae_eq A;have w:∀x:Z,‖((q2 ((n:O)+1) x-1:O):V)*(‖s.u a x‖^4*s.u a x)‖^2=(1-q2 ((n:O)+1) x)^2*‖s.u a x‖^10:=λ x=>(by rw[nM,nM,nP,bO,bO,c6,rNN' (P _),mP,cc];ring);have h7:D (λ x:Z=>(1-q2 ((n:O)+1) x)^2*‖s.u a x‖^10) Y:=y.norm.integrable_sq.congr (oF λ x=>by dsimp only;exact w x);have he:eLpNorm ((d n a-qc s a:L2R3):Q) 2 Y=(∫⁻ x:Z,e ((1-q2 ((n:O)+1) x)^2*‖s.u a x‖^10))^(1/2:O):=(by rw[bj A,bi U U];simp only[aT];congr 1;refine b5 λ x=>?_;rw[<- aU,ah,rpow_two,w]);rw[bm,<- toReal_pow,he,<- aR,<- aP,
    show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
    <- av h7 (oF λ _=>X),
    toReal_ofReal (iN λ _=>X)]
  have z:D (λ x:Z=>‖s.u a x‖^10) Y:=(by have h:=(qR s c).norm.integrable_sq;refine h.congr (oF λ x=>?_);dsimp only;rw[nM,nP,bO,rNN' (P _)];ring);have m:Tendsto (λ n:ℕ=>∫ x:Z,(1-q2 ((n:O)+1) x)^2*‖s.u a x‖^10) atTop (𝓝 0):=by
   have M:(0:O)=∫ _x:Z,(0:O):=(by simp);rw[M];refine ev (λ x=>‖s.u a x‖^10) (λ n=>by
     obtain ⟨f,hf⟩:=s.schwartz a c;rw[hf];exact (((H.sub (qd _).cn).pow 2).mul (f.cn.norm.pow 10)).aM)
    z
    (λ n=>oF λ x=>by rw[rNN' X];have h6:(1-q2 ((n:O)+1) x)^2<=1:=(by have M:=qx ((n:O)+1) x;have C:=qy ((n:O)+1) x;nlinarith);exact cw X h6)
    (oF λ x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine es.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have E:‖x‖<=(n:O)+1:=(by have:(N:O)<=(n:O):=(by exact_mod_cast hn);linarith);dsimp only;rw[qF X E];ring)
  have k:=(aL.tendsto 0).comp m;rw[aK] at k;refine k.congr λ n=>?_;dsimp only[Function.comp_apply];rw[<- S n,aJ (P _)]
 have hm:AS (qc s) (vR (Icc (-l) l)):=aestronglyMeasurable_of_tendsto_ae atTop (λ n=>(v n).aM cS) (d9 cS q);have z:iO (λ a=>1+∫ x:Z,‖s.u a x‖^10) (Icc (-l) l) Y:=(bx (hs:=measure_Icc_lt_top.ne)).add s.L10_loc;refine z.mono' hm (d9 cS λ a c=>?_);have hd:=y3 s c;have E:‖qc s a‖<=1+‖qc s a‖^2:=(by nlinarith[sN (‖qc s a‖-1)]);linarith
abbrev vE:Prop:=
  ∀l > (0:O),∀s:LS l,∀t∈Icc (-l) l,NLSCritical.energy (s.u t)=NLSCritical.energy (s.u 0)
lemma yg (a:vE) {l:O} (s:LS l):∃M6:O,0<=M6/\∀τ∈Icc (-l) l,∫ x:Z,‖s.u τ x‖^6<=M6:=by
 by_cases hl:0<l
 · have d:0<=NLSCritical.energy (s.u 0):=iN λ _=>aD (mN U (di λ _ _=>sN _)) X
   refine ⟨6*NLSCritical.energy (s.u 0),X,λ c hτ=>?_⟩;obtain ⟨f,n⟩:=s.schwartz c hτ;have h:=a l hl s c hτ;have m:(1/6:O)*∫ x:Z,‖(f:Q) x‖^6<=NLSCritical.energy (f:Q):=(by unfold NLSCritical.energy;have j:D (λ x:Z=>‖(f:Q) x‖^6) Y:=(f.memLp 6 Y).integrable_norm_pow U;have g:∀k:J,D (λ x:Z=>‖fderiv O (f:Q) x (W k 1)‖^2) Y:=λ k=>((dL O Z V (W k 1) (dJ O Z V f)).memLp 2 Y).norm.integrable_sq;rw[<- bz];refine br (j.const_mul _) (((bE _ λ k _=>g k).const_mul _).add (j.const_mul _)) λ x=>?_;have hk:0<=(1/2:O)*∑k:J,‖fderiv O (f:Q) x (W k 1)‖^2:=mN U (di λ _ _=>sN _);linarith);rw[n] at h ⊢;linarith
 · refine ⟨∫ x:Z,‖s.u 0 x‖^6,iN λ _=>X,λ c hτ=>?_⟩
   have b:c=0:=(by linarith[hτ.1,hτ.2]);rw[b]
lemma qG (a:SW Z V) (b:O):Continuous (q4 a b):=by have h:q4 a b=uC (q4 a) ∘ Prod.mk b:=rfl;rw[h];exact (qQ a).comp (Continuous.prodMk_right b)
lemma vx (a:SW Z V) (j:J) (b:O):Continuous (q8 a j b):=by have h:q8 a j b=uC (q8 a j) ∘ Prod.mk b:=rfl;rw[h];exact (vg a j).comp (Continuous.prodMk_right b)
lemma wy (a:SW Z V) (b:O):Continuous (qu a b):=by have h:qu a b=uC (qu a) ∘ Prod.mk b:=rfl;rw[h];exact (vJ a).comp (Continuous.prodMk_right b)
def qK (R:O) (j:J) (x:Z):O:=
 deriv (λ a:O=>q2 R (x+a•W j (1:O))) 0
def vj (R:O) (j:J) (x:Z):O:=
 deriv (λ a:O=>qK R j (x+a•W j (1:O))) 0
lemma x4 (R:O) (j:J) (x:Z):qK R j x=fderiv O (q2 R) x (W j (1:O)):=by set v:Z:=W j (1:O);have b:HD (λ a:O=>x+a•v) v 0:=(by simpa using (eB (0:O)).smul_const v |>.const_add x);have c:HasFDerivAt (q2 R) (fderiv O (q2 R) x) (x+(0:O)•v):=(by rw[cG,dU];exact ((qd R).df U x).hasFDerivAt);exact (c.comp_hasDerivAt 0 b).deriv
lemma vK (R:O) (j:J):CD O 1 (qK R j):=by have a:qK R j=λ x=>fderiv O (q2 R) x (W j (1:O)):=funext (x4 R j);rw[a];exact qn (qd R) _
lemma wL (R:O) (j:J):Continuous (qK R j):=
 (vK R j).cn
lemma x3 (R:O) (j:J) (x:Z):vj R j x=fderiv O (qK R j) x (W j (1:O)):=by set v:Z:=W j (1:O);have b:HD (λ a:O=>x+a•v) v 0:=(by simpa using (eB (0:O)).smul_const v |>.const_add x);have c:HasFDerivAt (qK R j) (fderiv O (qK R j) x) (x+(0:O)•v):=(by rw[cG,dU];exact ((vK R j).df (by simp) x).hasFDerivAt);exact (c.comp_hasDerivAt 0 b).deriv
lemma wK (R:O) (j:J):Continuous (vj R j):=by have a:vj R j=λ x=>fderiv O (qK R j) x (W j (1:O)):=funext (x3 R j);rw[a];exact ((vK R j).continuous_fderiv (by simp)).clm_apply H
lemma v7 {a b R:O} (f:0<R) {H:O->Q} (c:CO (uC H) (Icc a b ×ˢ univ)) (d:∀τ∈Icc a b,∀x:Z,2*R<‖x‖->H τ x=0):CO (λ τ=>∫ x:Z,H τ x) (Icc a b):=by
 have k:IsCompact (Icc a b ×ˢ cB (0:Z) (2*R)):=ez.prod (ey _ _);obtain ⟨B,q⟩:=k.exists_bound_of_continuousOn (c.mono (Set.prod_mono_right (Set.subset_univ _)));set p:=max B 0;have g:D ((cB (0:Z) (2*R)).indicator (λ _=>p)) Y:=(bG cV).mpr (bx (hs:=measure_closedBall_lt_top.ne));intro j h;refine tIF ((cB (0:Z) (2*R)).indicator (λ _=>p)) (ex λ τ hτ=>by
   have n:Continuous (H τ):=continuousOn_univ.mp (c.comp (continuousOn_const.prodMk continuousOn_id) (λ x _=>⟨hτ,Set.mem_univ x⟩));exact n.aM)
  (ex λ τ hτ=>oF λ x=>by
   by_cases hx:x∈cB (0:Z) (2*R)
   ·rw[iM hx]
    exact (q (τ,x) ⟨hτ,hx⟩).trans (cm _ _)
   ·rw[en hx]
    have m:2*R<‖x‖:=(by simpa[d3,d5,not_le] using hx);rw[d τ hτ x m,nZ])
  g
  (oF λ x=>by
   have n:CO (λ τ=>H τ x) (Icc a b):=c.comp (continuousOn_id.prodMk continuousOn_const) (λ τ hτ=>⟨hτ,Set.mem_univ x⟩);exact (n j h).tendsto)
lemma wA {R:O} (hR:0<R) {g u:Q} (c:AS g Y) (b:AS u Y) (a:D (λ x:Z=>‖u x‖^6) Y):∫⁻ x in {x:Z | R<=‖x‖/\‖x‖<=2*R},e (‖g x‖*‖u x‖)<=(∫⁻ x in {x:Z | R<=‖x‖},e (‖g x‖^2))^(1/2:O) *e ((∫ x:Z,‖u x‖^6)^(1/6:O)) *e (2*R)*(Y (mB (0:Z) 1))^(1/3:O):=by
 let A:Set Z:={x:Z | R<=‖x‖/\‖x‖<=2*R};have n:A ⊆ {x:Z | R<=‖x‖}:=λ _ hx=>hx.1;have m:A ⊆ cB (0:Z) (2*R):=λ _ hx=>(by simpa[d3,d5] using hx.2);have k:Y A<=e ((2*R)^3)*Y (mB (0:Z) 1):=(by refine (measure_mono m).trans ?_;rw[Measure.addHaar_closedBall Y (0:Z) X,finrank_euclideanSpace_fin]);have t:∫⁻ x in A,e (‖g x‖*‖u x‖)<=(∫⁻ x in A,e (‖g x‖^2))^(1/2:O) *(∫⁻ x in A,e (‖u x‖^2))^(1/2:O):=by
  have d:HG 2 2:=(by constructor <;> norm_num);have s:=aY (vR A) d (c.norm.aE.ennreal_ofReal.mono_measure mRL) (b.norm.aE.ennreal_ofReal.mono_measure mRL);refine (b7 λ x=>?_).trans (s.trans ?_)
  ·rw[af (P _)];rfl
  ·refine mM' ?_ ?_
   ·refine eL (b7 λ x=>?_) U
    rw[ah,rpow_two]
   ·refine eL (b7 λ x=>?_) U
    rw[ah,rpow_two]
 have q:∫⁻ x in A,e (‖u x‖^2)<=(∫⁻ x in A,e (‖u x‖^6))^(1/3:O)*(Y A)^(2/3:O):=(by have d:HG 3 (3/2):=(by constructor <;> norm_num);have s:=aY (vR A) d (f:=λ x=>e (‖u x‖^2)) (g:=λ _=>(1:EE)) ((b.norm.pow 2).aE.ennreal_ofReal.mono_measure mRL) aemeasurable_const;simp only[Pi.mul_apply,dW,ENNReal.one_rpow,lintegral_const,cY,Measure.restrict_apply,Set.univ_inter] at s;refine s.trans ?_;refine mM' ?_ U;refine eL (b7 λ x=>?_) U;rw[ah (sN _) U];exact ai (by rw[show (3:O)=(3:ℕ) by norm_num,rpow_natCast];ring_nf;exact ch))
 have p:∫⁻ x in A,e (‖u x‖^6)<=e (∫ x:Z,‖u x‖^6):=(by rw[av a (B λ _=>X)];exact bh A _);have j:(∫⁻ x in A,e (‖u x‖^2))^(1/2:O)<=e ((∫ x:Z,‖u x‖^6)^(1/6:O)) *e (2*R)*(Y (mB (0:Z) 1))^(1/3:O):=by
  have h:=eL q (U: (0:O)<=1/2);rw[eM _ _,<- aP,<- aP,
   show (1/3:O)*(1/2)=1/6 by norm_num,
   show (2/3:O)*(1/2)=1/3 by norm_num] at h
  refine h.trans ?_;have s:(∫⁻ x in A,e (‖u x‖^6))^(1/6:O)<=e ((∫ x:Z,‖u x‖^6)^(1/6:O)):=(by rw[<- ah (iN λ _=>X) U];exact eL p U);have v:(Y A)^(1/3:O)<=e (2*R)*(Y (mB (0:Z) 1))^(1/3:O):=by
   refine (eL k (U: (0:O)<=1/3)).trans_eq ?_;rw[eM _ _,ah,<- rpow_natCast (2*R) 3,<- rpow_mul X,
    show (3:ℕ)*(1/3:O)=1 by norm_num,rpow_one]
  rw[dQ];exact mM' s v
 have r:(∫⁻ x in A,e (‖g x‖^2))^(1/2:O)<=(∫⁻ x in {x:Z | R<=‖x‖},e (‖g x‖^2))^(1/2:O):=eL (b4 n) U
 calc
  ∫⁻ x in A,e (‖g x‖*‖u x‖)
   <= (∫⁻ x in A,e (‖g x‖^2))^(1/2:O) *(∫⁻ x in A,e (‖u x‖^2))^(1/2:O):=t
  _<=(∫⁻ x in {x:Z | R<=‖x‖},e (‖g x‖^2))^(1/2:O) *(e ((∫ x:Z,‖u x‖^6)^(1/6:O)) *e (2*R)*(Y (mB (0:Z) 1))^(1/3:O)):=mM' r j
  _=(∫⁻ x in {x:Z | R<=‖x‖},e (‖g x‖^2))^(1/2:O) *e ((∫ x:Z,‖u x‖^6)^(1/6:O)) *e (2*R)*(Y (mB (0:Z) 1))^(1/3:O):=R0
def vt {l:O} (s:LS l) (b:SW Z V) (t R a:O):V:=
 ∫ x:Z,(q2 R x:V)*L (q4 b (a-t) x)*s.u a x
def vy {l:O} (s:LS l) (b:SW Z V) (t R a:O):V:=
 ∑j:J,∫ x:Z,((vj R j x:V)*L (q4 b (a-t) x) +2*(qK R j x:V)*L (q8 b j (a-t) x))*s.u a x
def wk {l:O} (s:LS l) (b:SW Z V) (t R a:O):V:=
 ∫ x:Z,(q2 R x:V)*L (q4 b (a-t) x)*(‖s.u a x‖^4*s.u a x)
lemma xN {l:O} (s:LS l) (a:SW Z V) (t:O) {R:O} (b:0<R):CO (vt s a t R) (Icc (-l) l):=by
 have d:Continuous (λ p:O × Z=>q4 a (p.1-t) p.2):=(qQ a).comp ((dq.sub cC).prodMk dr);refine v7 b (H:=λ c x=>(q2 R x:V)*L (q4 a (c-t) x)*s.u c x) ?_ ?_
 ·exact (((bR.comp ((qd R).cn.comp dr)).mul (bT.comp d)).cO).mul s.smooth.cO
 ·intro c _ x f;rw[qv b f.le,c1,dY,dY]
lemma ws {l:O} (s:LS l) (a:SW Z V) (t:O) {R:O} (b:0<R):CO (wk s a t R) (Icc (-l) l):=by
 have f:Continuous (λ p:O × Z=>q4 a (p.1-t) p.2):=(qQ a).comp ((dq.sub cC).prodMk dr);have c:=s.smooth.cO;refine v7 b (H:=λ d x=>(q2 R x:V)*L (q4 a (d-t) x)*(‖s.u d x‖^4*s.u d x)) ?_ ?_
 ·exact (((bR.comp ((qd R).cn.comp dr)).mul (bT.comp f)).cO).mul (((bR.cC c.norm).pow 4).mul c)
 ·intro d _ x g;rw[qv b g.le,c1,dY,dY]
lemma w9 {l:O} (s:LS l) (a:SW Z V) (t:O) {R:O} (b:0<R):CO (vy s a t R) (Icc (-l) l):=by
 have d:Continuous (λ p:O × Z=>q4 a (p.1-t) p.2):=(qQ a).comp ((dq.sub cC).prodMk dr);refine dv _ λ j _=>?_;have f:Continuous (λ p:O × Z=>q8 a j (p.1-t) p.2):=(vg a j).comp ((dq.sub cC).prodMk dr);refine v7 b (H:=λ c x=>((vj R j x:V)*L (q4 a (c-t) x) +2*(qK R j x:V)*L (q8 a j (c-t) x))*s.u c x) ?_ ?_
 ·exact ((((bR.comp ((wK R j).comp dr)).mul (bT.comp d)).add ((cC.mul (bR.comp ((wL R j).comp dr))).mul (bT.comp f))).cO).mul s.smooth.cO
 ·intro c _ x h
  have g:=va b j (Or.inr h);change qK R j x=0/\vj R j x=0 at g;rw[g.1,g.2];simp
lemma x0 {l:O} (s:LS l) (b:SW Z V) (t:O) {R:O} (d:0<R) {a:O} (c:a∈Ioo (-l) l):HD (vt s b t R) (∫ x:Z,(q2 R x:V) *(L (qu b (a-t) x)*s.u a x +L (q4 b (a-t) x)*deriv (s.u · x) a)) a:=by
 have w:a∈Icc (-l) l:=d0 c;set M:O:=min (a-(-l)) (l-a)/2;have y:0<M:=by
  dsimp only[M];have N:0<a-(-l):=by linarith[c.1]
  have h2:0<l-a:=(by linarith[c.2]);linarith[cv N h2]
 have j:Icc (a-M) (a+M) ⊆ Ioo (-l) l:=λ k hσ=>(by have N:M<=(a-(-l))/2:=cx (ct _ _) U;have h2:M<=(l-a)/2:=cx (cu _ _) U;exact ⟨by linarith[hσ.1,c.1],by linarith[hσ.2,c.2]⟩);have g:mB a M ⊆ Icc (a-M) (a+M):=λ k hσ=>(by rw[Metric.mem_ball,Real.dist_eq,abs_lt] at hσ;exact ⟨l0,l0⟩);have h:IsOpen (Ioo (-l) l ×ˢ (Set.univ:Set Z)):=isOpen_Ioo.prod isOpen_univ;have m:a5 O 2 (uC s.u) (Ioo (-l) l ×ˢ univ):=(s.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).mono (Set.prod_mono_left d0);have v:CO (λ p:O × Z=>fderiv O (uC s.u) p (1,0)) (Ioo (-l) l ×ˢ univ):=(by have ha:a5 O 1 (uC s.u) (Ioo (-l) l ×ˢ univ):=m.of_le U;have N:CO (fderiv O (uC s.u)) (Ioo (-l) l ×ˢ univ):=(ha.continuousOn_fderivWithin h.uniqueDiffOn (by simp)).congr λ p hp=>(fderivWithin_of_isOpen h hp).symm;exact N.clm_apply continuousOn_const);have n:∀k∈Ioo (-l) l,∀x:Z,HD (λ r:O=>s.u r x) (fderiv O (uC s.u) (k,x) (1,0)) k:=λ k hσ x=>(by have h7:DA O (uC s.u) (k,x):=(m.differentiableOn U).differentiableAt (h.mem_nhds ⟨hσ,Set.mem_univ x⟩);exact h7.hasFDerivAt.comp_hasDerivAt k ((eB k).prodMk (hasDerivAt_const k x)));let K:Set (O × Z):=Icc (a-M) (a+M) ×ˢ cB (0:Z) (2*R);have q:IsCompact K:=ez.prod (ey _ _);have C:K ⊆ Ioo (-l) l ×ˢ univ:=Set.prod_mono j (Set.subset_univ _);obtain ⟨Bu,hh⟩:=q.exists_bound_of_continuousOn (m.cO.mono C);obtain ⟨hj,hc⟩:=q.exists_bound_of_continuousOn (v.mono C);have E:Continuous (λ p:O × Z=>q4 b (p.1-t) p.2):=(qQ b).comp ((dq.sub H).prodMk dr);have z:Continuous (λ p:O × Z=>qu b (p.1-t) p.2):=(vJ b).comp ((dq.sub H).prodMk dr);obtain ⟨hi,hb⟩:=q.exists_bound_of_continuousOn E.cO;obtain ⟨hd,h8⟩:=q.exists_bound_of_continuousOn z.cO;set M0:O:=max hd 0*max Bu 0+max hi 0*max hj 0;have I:D ((cB (0:Z) (2*R)).indicator (λ _=>M0)) Y:=(bG cV).mpr (bx (hs:=measure_closedBall_lt_top.ne));have A:=hDI' (x₀:=a) (s:=mB a M) (Metric.ball_mem_nhds a y) (F:=λ k x=>(q2 R x:V)*L (q4 b (k-t) x)*s.u k x) (F':=λ k x=>(q2 R x:V) *(L (qu b (k-t) x)*s.u k x +L (q4 b (k-t) x)*fderiv O (uC s.u) (k,x) (1,0))) (bound:=(cB (0:Z) (2*R)).indicator (λ _=>M0)) (fEM (Metric.ball_mem_nhds a y) λ k hσ=>by
   have h0:k∈Icc (-l) l:=d0 (j (g hσ));obtain ⟨f,hf⟩:=s.schwartz k h0;rw[hf];have N:Continuous (q4 b (k-t)):=qG b (k-t);exact (((bR.comp (qd R).cn).mul (bT.comp N)).mul f.cn).aM)
  (by
   obtain ⟨f,hf⟩:=s.schwartz a w;rw[hf];have N:Continuous (q4 b (a-t)):=qG b (a-t);exact (((bR.comp (qd R).cn).mul (bT.comp N)).mul f.cn).iC ((((qE d).comp_left c1).mul_right).mul_right))
  (by
   have N:Continuous (q4 b (a-t)):=qG b (a-t);have h2:Continuous (qu b (a-t)):=wy b (a-t);have h3:Continuous (λ x=>s.u a x):=(by obtain ⟨f,hf⟩:=s.schwartz a w;rw[hf];exact f.cn);have h4:Continuous (λ x=>fderiv O (uC s.u) (a,x) (1,0)):=
    continuous_iff_continuousAt.mpr λ x=>(v.continuousAt (h.mem_nhds ⟨c,Set.mem_univ x⟩)).comp (H.prodMk ds).continuousAt
   exact ((bR.comp (qd R).cn).mul (((bT.comp h2).mul h3).add ((bT.comp N).mul h4))).aM)
  (B λ x k hσ=>by
   by_cases hx:x∈cB (0:Z) (2*R)
   ·rw[iM hx]
    have h5:(k,x)∈K:=⟨g hσ,hx⟩;rw[nM,bO,rNN' (qx R x)];refine (cw (P _) (qy R x)).trans ((bL _ _).trans ?_);rw[nM,nM,bN,bN];exact bJ (bK ((h8 (k,x) h5).trans (cm _ _)) ((hh (k,x) h5).trans (cm _ _)) (P _) (co _ _)) (bK ((hb (k,x) h5).trans (cm _ _)) ((hc (k,x) h5).trans (cm _ _)) (P _) (co _ _))
   ·rw[en hx]
    have he:2*R<=‖x‖:=(by have:¬ ‖x‖<=2*R:=(by simpa[d3,d5] using hx);linarith);rw[qv d he,c1,dY,nZ])
  I
  (B λ x k hσ=>by
   have T:k∈Ioo (-l) l:=j (g hσ);have S:HD (λ r:O=>L (q4 b (r-t) x)) (L (qu b (k-t) x)) k:=(by have h9:HD (λ r:O=>r-t) 1 k:=(eB k).sub_const t;have N:HD (λ r:O=>q4 b (r-t) x) (qu b (k-t) x) k:=(by simpa[eF] using (wR b (k-t) x).scomp k h9);simpa[eF] using ab.hasFDerivAt.comp_hasDerivAt k N);have h6:=(S.mul (n k T x)).const_mul (q2 R x:V);exact h6.congr_of_eventuallyEq (B λ r=>by simp[Pi.mul_apply,dQ]))
 have hg:(∫ x:Z,(q2 R x:V) *(L (qu b (a-t) x)*s.u a x +L (q4 b (a-t) x)*fderiv O (uC s.u) (a,x) (1,0)))=∫ x:Z,(q2 R x:V) *(L (qu b (a-t) x)*s.u a x +L (q4 b (a-t) x)*deriv (s.u · x) a):=bq (B λ x=>by dsimp only;rw[(n a c x).deriv])
 rw[<- hg];exact A.2
lemma y7 {l:O} (s:LS l) (d:SW Z V) (t:O) {R:O} (k:0<R) {c:O} (h:c∈Icc (-l) l):(∫ x:Z,(q2 R x:V) *(L (qu d (c-t) x)*s.u c x +L (q4 d (c-t) x)*deriv (s.u · x) c))=G*vy s d t R c-G*wk s d t R c:=by
 obtain ⟨f,hf⟩:=s.schwartz c h;have q:CD O 2 (s.u c):=by rw[hf];exact f.smooth 2
 have n:Continuous (s.u c):=q.cn;let g:Q:=λ x=>(q2 R x:V)*L (q4 d (c-t) x);have w:CD O 2 g:=(aa.contDiff.comp (qd R)).mul (ab.contDiff.comp (v5 d (c-t)));have r:HC g:=((qE k).comp_left c1).mul_right;have he:∀x:Z,deriv (s.u · x) c=G*Δ (s.u c) x-G*(‖s.u c x‖^4*s.u c x):=λ x=>by
  have ha:=ep (λ z:V=>-G*z) (s.solution c h x);simp only[mul_add,<- dQ,neg_mul,Complex.I_mul_I,neg_neg,dX] at ha
  linear_combination ha
 have h8:∀x:Z,L (qu d (c-t) x)=-G*∑j:J,L (qB d j (c-t) x):=λ x=>(by rw[wg,map_mul,Complex.conj_I,map_sum]);have F:∀x:Z,(q2 R x:V) *(L (qu d (c-t) x)*s.u c x +L (q4 d (c-t) x)*deriv (s.u · x) c)=G*(∑j:J,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a•W j (1:O)) +b•W j (1:O))) 0) 0-(q2 R x:V)*L (qB d j (c-t) x)*s.u c x))-G*((q2 R x:V)*L (q4 d (c-t) x) *(‖s.u c x‖^4*s.u c x)):=λ x=>by
  rw[he x,h8 x,w5 q x];have h4:(q2 R x:V)*(-G*∑j:J,L (qB d j (c-t) x))*s.u c x +(q2 R x:V)*L (q4 d (c-t) x) *(G*∑j:J,deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a•W j (1:O)) +b•W j (1:O))) 0) 0)=G*∑j:J,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a•W j (1:O)) +b•W j (1:O))) 0) 0-(q2 R x:V)*L (qB d j (c-t) x)*s.u c x):=(by simp only[g,de,dh,Finset.sum_sub_distrib,mul_sub];rw[<- Finset.sum_add_distrib,<- Finset.sum_sub_distrib];refine dc rfl λ j _=>R0)
  linear_combination h4
 have hg:∀j:J,Continuous (λ x=>qB d j (c-t) x):=λ j=>by
  let h9:SW Z V:=𝓕 d;have hh:D (λ M:Z=>(4*π^2)*(‖M‖^2*‖(h9:Q) M‖)) Y:=(h9.integrable_pow_mul Y 2).const_mul (4*π^2);refine dt (bound:=λ M=>(4*π^2)*(‖M‖^2*‖(h9:Q) M‖)) ?_ ?_ hh ?_
  ·intro x
   have hi:Continuous (λ M:Z=>(((-(4*π^2*(M j)^2):O):V))):=bR.comp ((H.mul ((dD 2 _ j).pow 2)).neg);exact ((c2.comp (ds.inner H)).smul ((hi.mul (qf (c-t))).mul h9.cn)).aM
  ·intro x
   exact B λ M=>(by simp only[dM,dP,nM,qi,qg,dX,dW,bO,c6,abs_neg];rw[aO X,dQ];have hk:(M j)^2<=‖M‖^2:=(by have h1:|M j|<=‖M‖:=(by simpa[c6] using dB (p:=2) M j);nlinarith[cc (M j),cb (M j),P M]);exact aw (ax hk (P _)) X)
  ·exact B λ M=>(c2.comp (H.inner ds)).smul H
 have T:∀(f0:Q),CD O 2 f0->∀(j:J) (x:Z),deriv (λ a:O=>deriv (λ b:O=>f0 ((x+a•W j (1:O)) +b•W j (1:O))) 0) 0=fderiv O (λ y=>fderiv O f0 y (W j (1:O))) x (W j (1:O)):=λ f0 hf0 j x=>(by set v:Z:=W j (1:O);have hl:∀y:Z,deriv (λ b:O=>f0 (y+b•v)) 0=fderiv O f0 y v:=λ y=>(by have m:HD (λ b:O=>y+b•v) v 0:=(by simpa using (eB (0:O)).smul_const v |>.const_add y);have N:HasFDerivAt f0 (fderiv O f0 y) (y+(0:O)•v):=(by rw[cG,dU];exact (hf0.df U y).hasFDerivAt);exact (N.comp_hasDerivAt 0 m).deriv);simp_rw[hl];have m:HD (λ a:O=>x+a•v) v 0:=(by simpa using (eB (0:O)).smul_const v |>.const_add x);have hj:=qn hf0 v;have N:HasFDerivAt (λ y=>fderiv O f0 y v) (fderiv O (λ y=>fderiv O f0 y v) x) (x+(0:O)•v):=(by rw[cG,dU];exact (hj.df (by simp) x).hasFDerivAt);exact (N.comp_hasDerivAt 0 m).deriv);have I:∀j:J,D (λ x:Z=>g x*deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a•W j (1:O)) +b•W j (1:O))) 0) 0) Y:=λ j=>(by simp_rw[T (s.u c) q j];exact (w.cn.mul (((qn q _).continuous_fderiv (by simp)).clm_apply H)).iC r.mul_right);have A:∀j:J,D (λ x:Z=>(q2 R x:V)*L (qB d j (c-t) x)*s.u c x) Y:=λ j=>(((bR.comp (qd R).cn).mul (bT.comp (hg j))).mul n).iC ((((qE k).comp_left c1).mul_right).mul_right);have h7:D (λ x:Z=>(q2 R x:V)*L (q4 d (c-t) x)*(‖s.u c x‖^4*s.u c x)) Y:=(w.cn.mul (((bR.comp n.norm).pow 4).mul n)).iC r.mul_right;have h2:D (λ x:Z=>∑j:J,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a•W j (1:O)) +b•W j (1:O))) 0) 0-(q2 R x:V)*L (qB d j (c-t) x)*s.u c x)) Y:=bE _ λ j _=>(I j).sub (A j);rw[bq (B F),bB (h2.const_mul G) (h7.const_mul G),bz,bz];have h0:∫ x:Z,∑j:J,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a•W j (1:O)) +b•W j (1:O))) 0) 0-(q2 R x:V)*L (qB d j (c-t) x)*s.u c x)=∑j:J,∫ x:Z,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a•W j (1:O)) +b•W j (1:O))) 0) 0-(q2 R x:V)*L (qB d j (c-t) x)*s.u c x):=bF fU λ j _=>(I j).sub (A j);rw[h0];congr 2;refine dc rfl λ j _=>?_;rw[bB (I j) (A j),y6 w r q j];set v:Z:=W j (1:O);have S:∀y:Z,HD (λ b:O=>(q2 R (y+b•v):V)) ((qK R j y:O):V) 0:=λ y=>(by have m:HD (λ b:O=>y+b•v) v 0:=(by simpa using (eB (0:O)).smul_const v |>.const_add y);have N:HasFDerivAt (q2 R) (fderiv O (q2 R) y) (y+(0:O)•v):=(by rw[cG,dU];exact ((qd R).df U y).hasFDerivAt);have C:=N.comp_hasDerivAt 0 m;have hd:fderiv O (q2 R) y v=qK R j y:=(x4 R j y).symm;rw[hd] at C;exact aa.hasFDerivAt.comp_hasDerivAt 0 C);have hc:∀y:Z,deriv (λ b:O=>g (y+b•v)) 0=(qK R j y:V)*L (q4 d (c-t) y) +(q2 R y:V)*L (q8 d j (c-t) y):=λ y=>(by have E:HD (λ b:O=>L (q4 d (c-t) (y+b•v))) (L (q8 d j (c-t) y)) 0:=ab.hasFDerivAt.comp_hasDerivAt 0 (v8 d j (c-t) y);have hd:=((S y).mul E).deriv;change deriv (λ b:O=>g (y+b•v)) 0=_ at hd;simpa only[cG,dU] using hd);have hb:∀x:Z,deriv (λ a:O=>deriv (λ b:O=>g ((x+a•v)+b•v)) 0) 0=(vj R j x:V)*L (q4 d (c-t) x) +2*(qK R j x:V)*L (q8 d j (c-t) x) +(q2 R x:V)*L (qB d j (c-t) x):=λ x=>(by simp_rw[hc];have h5:HD (λ a:O=>(qK R j (x+a•v):V)) (vj R j x:V) 0:=(by have m:HD (λ a:O=>x+a•v) v 0:=(by simpa using (eB (0:O)).smul_const v |>.const_add x);have N:HasFDerivAt (qK R j) (fderiv O (qK R j) x) (x+(0:O)•v):=(by rw[cG,dU];exact ((vK R j).df (by simp) x).hasFDerivAt);have C:=N.comp_hasDerivAt 0 m;have hd:fderiv O (qK R j) x v=vj R j x:=(x3 R j x).symm;rw[hd] at C;exact aa.hasFDerivAt.comp_hasDerivAt 0 C);have E:HD (λ a:O=>L (q4 d (c-t) (x+a•v))) (L (q8 d j (c-t) x)) 0:=ab.hasFDerivAt.comp_hasDerivAt 0 (v8 d j (c-t) x);have h6:HD (λ a:O=>L (q8 d j (c-t) (x+a•v))) (L (qB d j (c-t) x)) 0:=ab.hasFDerivAt.comp_hasDerivAt 0 (wb d j (c-t) x);have hd:=((h5.mul E).add ((S x).mul h6)).deriv;change deriv (λ a:O=>(qK R j (x+a•v):V)*L (q4 d (c-t) (x+a•v)) +(q2 R (x+a•v):V)*L (q8 d j (c-t) (x+a•v))) 0=_ at hd;rw[hd];simp only[cG,dU];ring);have h3:D (λ x:Z=>deriv (λ a:O=>deriv (λ b:O=>g ((x+a•v)+b•v)) 0) 0*s.u c x) Y:=(by dsimp only[v];simp_rw[T g w j];exact ((((qn w _).continuous_fderiv (by simp)).clm_apply H).mul n).iC ((qb (qb r _) _).mul_right));rw[<- bB h3 (A j)];refine bq (B λ x=>?_);dsimp only;rw[hb x];ring
lemma yc {l:O} (s:LS l) (a:SW Z V) {t:O} (b:t∈Icc (-l) l) {R:O} (c:0<R):vt s a t R t-vt s a t R 0=G*(∫ τ in (0:O)..t,vy s a t R τ)-G*(∫ τ in (0:O)..t,wk s a t R τ):=by
 have f:(0:O)∈Icc (-l) l:=⟨by linarith[b.1,b.2],by linarith[b.1,b.2]⟩;have h:=xN s a t c;have d:IntervalIntegrable (vy s a t R) Y 0 t:=((w9 s a t c).mono (d1 f b)).intervalIntegrable;have g:IntervalIntegrable (wk s a t R) Y 0 t:=((ws s a t c).mono (d1 f b)).intervalIntegrable;have k:∀j∈Ioo (-l) l,HD (vt s a t R) (G*vy s a t R j-G*wk s a t R j) j:=λ j hτ=>(by rw[<- y7 s a t c (d0 hτ)];exact x0 s a t c hτ);have n:∫ j in (0:O)..t,(G*vy s a t R j-G*wk s a t R j)=vt s a t R t-vt s a t R 0:=by
  rcases cl 0 t with m | m
  ·exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le m (h.mono (cZ f.1 b.2)) (λ j hτ=>k j ⟨by linarith[hτ.1,b.1,b.2],by linarith[hτ.2,b.2]⟩) ((d.const_mul G).sub (g.const_mul G))
  ·rw[intervalIntegral.integral_symm]
   have p:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le m (h.mono (cZ b.1 f.2)) (λ j hτ=>k j ⟨by linarith[hτ.1,b.1],by linarith[hτ.2,b.1,b.2]⟩) (((d.const_mul G).sub (g.const_mul G)).symm);rw[p];ring
 rw[<- n,intervalIntegral.integral_sub (d.const_mul G) (g.const_mul G),e7,e7]
lemma xg {l:O} (s:LS l) (b:SW Z V) (t:O) {a:O} (c:a∈Icc (-l) l):Tendsto (λ n:ℕ=>vt s b t ((n:O)+1) a) atTop (𝓝 (inner V (o (a-t) (b.toLp 2 Y)) (qJ s a))):=by
 unfold vt;have d:inner V (o (a-t) (b.toLp 2 Y)) (qJ s a)=∫ x:Z,L (q4 b (a-t) x)*s.u a x:=(by rw[bp];refine bq ?_;filter_upwards[qH b (a-t),qX s c]with x j m;rw[j,m,dF,dR]);rw[d];have g:D (λ x:Z=>‖q4 b (a-t) x‖*‖s.u a x‖) Y:=((bl (o (a-t) (b.toLp 2 Y))).ae_eq (qH b (a-t))).norm.integrable_mul (wp s c).norm;refine ev (λ x=>‖q4 b (a-t) x‖*‖s.u a x‖) (λ n=>by
  obtain ⟨f,k⟩:=s.schwartz a c;rw[k];have j:Continuous (q4 b (a-t)):=qG b (a-t);exact (((bR.comp (qd ((n:O)+1)).cn).mul (bT.comp j)).mul f.cn).aM)
  g
  (λ n=>B λ x=>by rw[nM,nM,bO,rNN' (qx _ _),bN];exact ax (cw (P _) (qy _ _)) (P _))
  (B λ x=>by
   obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine es.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have h:‖x‖<=(n:O)+1:=(by have:(N:O)<=(n:O):=(by exact_mod_cast hn);linarith);dsimp only;rw[qF X h,Complex.ofReal_one,dX])
lemma yd {l:O} (s:LS l) (a:SW Z V) {t:O} (b:t∈Icc (-l) l):Tendsto (λ n:ℕ=>∫ τ in (0:O)..t,wk s a t ((n:O)+1) τ) atTop (𝓝 (inner V (a.toLp 2 Y) (o t (∫ τ in (0:O)..t,o (-τ) (qc s τ))))):=by
 have g:(0:O)∈Icc (-l) l:=⟨by linarith[b.1,b.2],by linarith[b.1,b.2]⟩;have m:IntervalIntegrable (λ c=>o (-c) (qc s c)) Y 0 t:=((ql (qC s)).mono_set (d1 g b)).intervalIntegrable;have q:inner V (a.toLp 2 Y) (o t (∫ c in (0:O)..t,o (-c) (qc s c)))=∫ c in (0:O)..t,inner V (o (c-t) (a.toLp 2 Y)) (qc s c):=(by have y:inner V (a.toLp 2 Y) (o t (∫ c in (0:O)..t,o (-c) (qc s c)))=innerSL V (o (-t) (a.toLp 2 Y)) (∫ c in (0:O)..t,o (-c) (qc s c)):=(by dsimp only[innerSL_apply_apply];rw[vQ,neg_neg]);rw[y,<- (innerSL V (o (-t) (a.toLp 2 Y))).intervalIntegral_comp_comm m];refine e4 λ c _=>?_;dsimp only[innerSL_apply_apply];rw[<- vQ c,vh,(R0:c+-t=c-t)]);rw[q];have p:iO (λ c=>‖a.toLp 2 Y‖*‖qc s c‖) (Icc (-l) l) Y:=(qC s).norm.const_mul ‖a.toLp 2 Y‖;refine e9 (λ c=>‖a.toLp 2 Y‖*‖qc s c‖) (B λ n=>((ws s a t (X: (0:O)<(n:O)+1)).mono (Set.uIoc_subset_uIcc.trans (d1 g b))).aM measurableSet_uIoc) (B λ n=>B λ c hτ=>by
  have d:c∈Icc (-l) l:=d1 g b (Set.uIoc_subset_uIcc hτ);have j:MemLp (q4 a (c-t)) 2 Y:=(bl _).ae_eq (qH a (c-t));have k:MemLp (λ x=>‖s.u c x‖^4*s.u c x) 2 Y:=qR s d;have y:‖wk s a t ((n:O)+1) c‖<=∫ x:Z,‖q4 a (c-t) x‖*‖‖s.u c x‖^4*s.u c x‖:=(by refine (bu _).trans (bt (B λ _=>P _) (j.norm.integrable_mul k.norm) (B λ x=>by dsimp only;rw[nM,nM,bO,rNN' (qx _ _),bN];exact ax (cw (P _) (qy _ _)) (P _))))
  have C:∫ x:Z,‖q4 a (c-t) x‖*‖‖s.u c x‖^4*s.u c x‖<=‖a.toLp 2 Y‖*‖qc s c‖:=(by have w:HG 2 2:=(by constructor <;> norm_num);have h:=MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg w (B λ _=>P _) (B λ _=>P _) (by rw[ENNReal.ofReal_ofNat];exact j.norm) (by rw[ENNReal.ofReal_ofNat];exact k.norm);simp only[rpow_two] at h;refine h.trans_eq ?_;rw[(vr a (c-t)).2];have r:∫ x:Z,‖(‖s.u c x‖^4:V)*s.u c x‖^2=‖qc s c‖^2:=(by rw[y3 s d];refine bq (B λ x=>?_);dsimp only;rw[nM,nP,bO,rNN' (P _)];ring);rw[r,<- rpow_natCast ‖a.toLp 2 Y‖ 2,<- rpow_natCast ‖qc s c‖ 2,<- rpow_mul (P _),<- rpow_mul (P _)];norm_num);exact y.trans C)
  (p.mono_set (d1 g b)).intervalIntegrable
  (B λ c hτ=>by
   unfold wk;have d:c∈Icc (-l) l:=d1 g b (Set.uIoc_subset_uIcc hτ);have v:inner V (o (c-t) (a.toLp 2 Y)) (qc s c)=∫ x:Z,L (q4 a (c-t) x)*(‖s.u c x‖^4*s.u c x):=(by rw[bp];refine bq ?_;filter_upwards[qH a (c-t),wB s d]with x y F;rw[y,F,dF,dR]);rw[v];have z:D (λ x:Z=>‖q4 a (c-t) x‖*‖‖s.u c x‖^4*s.u c x‖) Y:=((bl (o (c-t) (a.toLp 2 Y))).ae_eq (qH a (c-t))).norm.integrable_mul (qR s d).norm;refine ev _ (λ n=>by
    obtain ⟨f,E⟩:=s.schwartz c d;rw[E];have y:Continuous (q4 a (c-t)):=qG a (c-t);exact (((bR.comp (qd ((n:O)+1)).cn).mul (bT.comp y)).mul (((bR.comp f.cn.norm).pow 4).mul f.cn)).aM)
    z
    (λ n=>B λ x=>by rw[nM,nM,bO,rNN' (qx _ _),bN];exact ax (cw (P _) (qy _ _)) (P _))
    (B λ x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine es.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have A:‖x‖<=(n:O)+1:=(by have:(N:O)<=(n:O):=(by exact_mod_cast hn);linarith);dsimp only;rw[qF X A,Complex.ofReal_one,dX]))
lemma wT {l:O} (s:LS l) (c:SW Z V) (t:O) {M k:O} (n:0<M) (q:0<=k) (r:∀b∈Icc (-l) l,∫ x:Z,‖s.u b x‖^6<=k) (d:∀(R:O),0<R->∀(j:J) (x:Z),(‖x‖<R\/2*R<‖x‖->qK R j x=0/\vj R j x=0)/\|qK R j x|<=M/R/\|vj R j x|<=M/R^2) (g:∀(j:J) (v:O),D (λ x:Z=>‖q8 c j v x‖^2) Y) {R:O} (h:0<R) {b:O} (m:b∈Icc (-l) l):‖vy s c t R b‖<=∑j:J,(2*M/R*‖c.toLp 2 Y‖*k^(1/6:O) *((Y (mB (0:Z) 1))^(1/3:O)).toReal +4*M*(∫ x in {x:Z | R<=‖x‖},‖q8 c j (b-t) x‖^2)^(1/2:O) *k^(1/6:O)*((Y (mB (0:Z) 1))^(1/3:O)).toReal):=by
 set E:O:=((Y (mB (0:Z) 1))^(1/3:O)).toReal;have w:(Y (mB (0:Z) 1))^(1/3:O)≠⊤:=aV U measure_ball_lt_top.ne;have hb:0<=E:=toReal_nonneg;refine (norm_sum_le _ _).trans (db λ j _=>?_);obtain ⟨f,hf⟩:=s.schwartz b m;have N:AS (s.u b) Y:=(by rw[hf];exact f.cn.aM);have z:D (λ x:Z=>‖s.u b x‖^6) Y:=(by rw[hf];exact (f.memLp 6 Y).integrable_norm_pow U);have I:AS (q4 c (b-t)) Y:=(qG c (b-t)).aM;have h7:AS (q8 c j (b-t)) Y:=(vx c j (b-t)).aM;let A:Set Z:={x:Z | R<=‖x‖/\‖x‖<=2*R};have hg:Ms A:=(cW mC cN.measurable).inter (cW cN.measurable mC);have h1:e ‖∫ x:Z,((vj R j x:V)*L (q4 c (b-t) x) +2*(qK R j x:V)*L (q8 c j (b-t) x))*s.u b x‖<=e (M/R^2)*(∫⁻ x in A,e (‖q4 c (b-t) x‖*‖s.u b x‖)) +e (2*M/R)*(∫⁻ x in A,e (‖q8 c j (b-t) x‖*‖s.u b x‖)):=by
  have F:D (λ x:Z=>((vj R j x:V)*L (q4 c (b-t) x) +2*(qK R j x:V)*L (q8 c j (b-t) x))*s.u b x) Y:=by
   have hc:Continuous (λ x:Z=>((vj R j x:V)*L (q4 c (b-t) x) +2*(qK R j x:V)*L (q8 c j (b-t) x))*s.u b x):=(by have h6:Continuous (q4 c (b-t)):=qG c (b-t);have h8:Continuous (q8 c j (b-t)):=vx c j (b-t);have hd:Continuous (s.u b):=(by rw[hf];exact f.cn);exact (((bR.comp (wK R j)).mul (bT.comp h6)).add ((H.mul (bR.comp (wL R j))).mul (bT.comp h8))).mul hd);refine hc.iC (eA (ey (0:Z) (2*R)) λ x hx=>?_)
   by_contra hnot
   have hk:2*R<‖x‖:=(by simpa[d3,d5,not_le] using hnot);have h0:=(d R h j x).1 (Or.inr hk);exact hx (by dsimp only;rw[h0.1,h0.2];simp)
  refine (ai (bu _)).trans ?_;have hj:AM (λ a:Z=>e (M/R^2) *e (‖q4 c (b-t) a‖*‖s.u b a‖)) (vR A):=aemeasurable_const.mul ((I.norm.mul N.norm).aE.ennreal_ofReal.mono_measure mRL);rw[av F.norm (B λ _=>P _),<- b2 _ _ am,<- b2 _ _ am,<- eH hj,<- b9 hg];refine b7 λ x=>?_
  by_cases hx:x∈A
  ·rw[iM hx]
   have he:=d R h j x;have hh:‖((vj R j x:V)*L (q4 c (b-t) x) +2*(qK R j x:V)*L (q8 c j (b-t) x))*s.u b x‖<=(M/R^2)*(‖q4 c (b-t) x‖*‖s.u b x‖) +(2*M/R)*(‖q8 c j (b-t) x‖*‖s.u b x‖):=by
    rw[nM];refine (ax (bL _ _) (P _)).trans ?_;rw[add_mul,nM,nM,nM,bO,bO,bN,bN,c6,c6,Complex.norm_ofNat];refine bJ ?_ ?_
    ·rw[dQ];exact ax he.2.2 X
    ·have h2:2*|qK R j x|<=2*M/R:=by
      have:=aw he.2.1 (U: (0:O)<=2);linarith[show 2*(M/R)=2*M/R by ring]
     rw[dQ (2*|qK R j x|)];exact ax h2 X
   refine (ai hh).trans_eq ?_;rw[ag,af (p:=M/R^2) X,af (p:=2*M/R) X]
  ·rw[en hx]
   have hi:‖x‖<R\/2*R<‖x‖:=(by simp only[A,d7,not_and_or,not_le] at hx;exact hx);have h0:=(d R h j x).1 hi;rw[h0.1,h0.2];simp
 have h9:=wA h I N z;have ha:=wA h h7 N z;have C:e ((∫ x:Z,‖s.u b x‖^6)^(1/6:O))<=e (k^(1/6:O)):=ai (rpow_le_rpow (iN λ _=>X) (r b m) U);have S:(∫⁻ x in {x:Z | R<=‖x‖},e (‖q4 c (b-t) x‖^2))^(1/2:O)<=e ‖c.toLp 2 Y‖:=(by have h2:∫⁻ x in {x:Z | R<=‖x‖},e (‖q4 c (b-t) x‖^2)<=e (‖c.toLp 2 Y‖^2):=(by rw[<- (vr c (b-t)).2,av (vr c (b-t)).1 (B λ _=>sN _)];exact bh _ _);refine (eL h2 (U: (0:O)<=1/2)).trans_eq ?_;rw[ah (sN _) U,<- rpow_natCast ‖c.toLp 2 Y‖ 2,<- rpow_mul (P _)];norm_num);have h4:(∫⁻ x in {x:Z | R<=‖x‖},e (‖q8 c j (b-t) x‖^2))^(1/2:O)=e ((∫ x in {x:Z | R<=‖x‖},‖q8 c j (b-t) x‖^2)^(1/2:O)):=(by rw[<- av (g j (b-t)).iO (B λ _=>sN _),ah (iN λ _=>sN _) U]);have y:(Y (mB (0:Z) 1))^(1/3:O)=e E:=(ap w).symm;have h3:e (M/R^2)*(∫⁻ x in A,e (‖q4 c (b-t) x‖*‖s.u b x‖))<=e (2*M/R*‖c.toLp 2 Y‖*k^(1/6:O)*E):=(by refine (mM' ch h9).trans ?_;rw[y];refine (mM' ch (mM' (mM' (mM' S C) ch) ch)).trans_eq ?_;rw[<- af X,<- af X,<- af X,<- af X];congr 1;field_simp[h.ne']);have T:e (2*M/R)*(∫⁻ x in A,e (‖q8 c j (b-t) x‖*‖s.u b x‖))<=e (4*M*(∫ x in {x:Z | R<=‖x‖},‖q8 c j (b-t) x‖^2)^(1/2:O) *k^(1/6:O)*E):=(by refine (mM' ch ha).trans ?_;rw[y,h4];refine (mM' ch (mM' (mM' (mM' ch C) ch) ch)).trans_eq ?_;rw[<- af X,<- af X,<- af X,<- af X];congr 1;field_simp[h.ne'];ring);have h5:=h1.trans (bJ h3 T);rw[<- ag X X] at h5;exact (ofReal_le_ofReal_iff X).mp h5
lemma y0 (b:vE) {l:O} (s:LS l) (a:SW Z V) {t:O} (c:t∈Icc (-l) l):Tendsto (λ n:ℕ=>∫ τ in (0:O)..t,vy s a t ((n:O)+1) τ) atTop (𝓝 0):=by
 have m:(0:O)∈Icc (-l) l:=⟨by linarith[c.1,c.2],by linarith[c.1,c.2]⟩;obtain ⟨M,A,y⟩:=xD;obtain ⟨v,C,h4⟩:=yg b s;choose MD1 hMD1_nn hMD1 using λ j:J=>x8 a j;set d:O:=((Y (mB (0:Z) 1))^(1/3:O)).toReal;have I:0<=d:=toReal_nonneg;set f:O:=fU.sup' ⟨0,f1 0⟩ λ j:J=>Real.sqrt (MD1 j);set w:O:=3*(2*M*‖a.toLp 2 Y‖+4*M*f)*v^(1/6:O)*d;have R:∀(n:ℕ) (g:O),g∈Icc (-l) l -> ‖vy s a t ((n:O)+1) g‖<=∑j:J,(2*M/((n:O)+1)*‖a.toLp 2 Y‖*v^(1/6:O)*d +4*M*(∫ x in {x:Z | (n:O)+1<=‖x‖},‖q8 a j (g-t) x‖^2)^(1/2:O) *v^(1/6:O)*d):=λ n g hτ=>wT s a t A C h4 y (λ j σ=>(hMD1 j σ).1) X hτ;have h0:(0:V)=∫ h6 in (0:O)..t,(0:V):=(by simp);rw[h0];refine e9 (λ _=>w) (B λ n=>((w9 s a t (X: (0:O)<(n:O)+1)).mono (Set.uIoc_subset_uIcc.trans (d1 m c))).aM measurableSet_uIoc) (B λ n=>B λ g hτ=>by
  have h:g∈Icc (-l) l:=d1 m c (Set.uIoc_subset_uIcc hτ);refine (R n g h).trans ?_;have z:(1:O)<=(n:O)+1:=(by linarith[cg (α:=O) n]);have r:∑j:J,(2*M/((n:O)+1)*‖a.toLp 2 Y‖*v^(1/6:O)*d +4*M*(∫ x in {x:Z | (n:O)+1<=‖x‖},‖q8 a j (g-t) x‖^2)^(1/2:O) *v^(1/6:O)*d)<=∑_j:J,((2*M*‖a.toLp 2 Y‖+4*M*f)*v^(1/6:O)*d):=(by refine db λ j _=>?_;have h1:2*M/((n:O)+1)<=2*M:=div_le_self X z;have h2:(∫ x in {x:Z | (n:O)+1<=‖x‖},‖q8 a j (g-t) x‖^2)^(1/2:O)<=f:=(by have h3:∫ x in {x:Z | (n:O)+1<=‖x‖},‖q8 a j (g-t) x‖^2<=MD1 j:=(by rw[<- (hMD1 j (g-t)).2];exact setIntegral_le_integral (hMD1 j (g-t)).1 (B λ _=>sN _));have S:=rpow_le_rpow (iN λ _=>sN _) h3 (U: (0:O)<=1/2);rw[<- rSR (MD1 j)] at S;exact S.trans (Finset.le_sup' (λ k:J=>Real.sqrt (MD1 k)) (f1 j)));have hA:2*M/((n:O)+1)*‖a.toLp 2 Y‖<=2*M*‖a.toLp 2 Y‖:=ax h1 (P _);have hB:4*M*(∫ x in {x:Z | (n:O)+1<=‖x‖},‖q8 a j (g-t) x‖^2)^(1/2:O)<=4*M*f:=aw h2 X;have hC:0<=v^(1/6:O)*d:=X;nlinarith);exact r.trans_eq (by simp[w];ring))
  intervalIntegrable_const
  (B λ g hτ=>by
   have h:g∈Icc (-l) l:=d1 m c (Set.uIoc_subset_uIcc hτ);rw[tendsto_zero_iff_norm_tendsto_zero];refine squeeze_zero (λ _=>P _) (λ n=>R n g h) ?_;have E:(0:O)=∑_j:J,(0:O):=(by simp);rw[E];refine tendsto_finsetSum _ λ j _=>?_;have h1:Tendsto (λ n:ℕ=>2*M/((n:O)+1)*‖a.toLp 2 Y‖*v^(1/6:O)*d) atTop (𝓝 0):=(by have p:=ew.const_mul (2*M*‖a.toLp 2 Y‖*v^(1/6:O)*d);rw[dZ] at p;exact p.congr λ n=>R0);have F:Tendsto (λ n:ℕ=>∫ x in {x:Z | (n:O)+1<=‖x‖},‖q8 a j (g-t) x‖^2) atTop (𝓝 0):=by
    have h5:(0:O)=∫ _x:Z,(0:O):=(by simp);rw[h5];have q:(λ n:ℕ=>∫ x in {x:Z | (n:O)+1<=‖x‖},‖q8 a j (g-t) x‖^2)=λ n:ℕ=>∫ x:Z,({x:Z | (n:O)+1<=‖x‖}).indicator (λ x=>‖q8 a j (g-t) x‖^2) x:=(by ext n;rw[bH (cW mC cN.measurable)]);rw[q];refine ev (λ x=>‖q8 a j (g-t) x‖^2) (λ n=>(hMD1 j (g-t)).1.aM.indicator (cW mC cN.measurable)) (hMD1 j (g-t)).1 (λ n=>B λ x=>by
     rw[rNN' (Set.indicator_nonneg (λ _ _=>sN _) _)];exact Set.indicator_le_self' (λ _ _=>sN _) x)
     (B λ x=>by
      obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine es.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have T:‖x‖<(n:O)+1:=(by have:(N:O)<=(n:O):=(by exact_mod_cast hn);linarith);dsimp only;exact (en (by simp[not_le.mpr T]) _).symm)
   have h2:Tendsto (λ n:ℕ=>4*M *(∫ x in {x:Z | (n:O)+1<=‖x‖},‖q8 a j (g-t) x‖^2)^(1/2:O) *v^(1/6:O)*d) atTop (𝓝 0):=by
    have S:Tendsto (λ n:ℕ=>(∫ x in {x:Z | (n:O)+1<=‖x‖},‖q8 a j (g-t) x‖^2)^(1/2:O)) atTop (𝓝 0):=(by have:=(aL.tendsto 0).comp F;rw[aK] at this;exact this.congr λ n=>by dsimp only[Function.comp_apply];rw[rSR])
    have p:=S.const_mul (4*M*v^(1/6:O)*d);rw[dZ] at p;exact p.congr λ n=>R0
   simpa using h1.add h2)
lemma yx (b:vE) {l:O} (s:LS l) (a:SW Z V) {t:O} (c:t∈Icc (-l) l):inner V (a.toLp 2 Y) (qJ s t)=inner V (a.toLp 2 Y) (o t (qJ s 0)-G•o t (∫ τ in (0:O)..t,o (-τ) (qc s τ))):=by
 have g:(0:O)∈Icc (-l) l:=⟨by linarith[c.1,c.2],by linarith[c.1,c.2]⟩;have f:Tendsto (λ n:ℕ=>vt s a t ((n:O)+1) t-vt s a t ((n:O)+1) 0) atTop (𝓝 (inner V (a.toLp 2 Y) (qJ s t)-inner V (a.toLp 2 Y) (o t (qJ s 0)))):=(by have h:=xg s a t c;have m:=xg s a t g;rw[e0,yv] at h;rw[zero_sub,vQ,neg_neg] at m;exact h.sub m);have d:Tendsto (λ n:ℕ=>vt s a t ((n:O)+1) t-vt s a t ((n:O)+1) 0) atTop (𝓝 (-G*inner V (a.toLp 2 Y) (o t (∫ k in (0:O)..t,o (-k) (qc s k))))):=(by have h:=((y0 b s a c).const_mul G).sub ((yd s a c).const_mul G);simp only[dZ,zero_sub,<- neg_mul] at h;exact h.congr λ n=>(yc s a c X).symm);have j:=et f d;rw[inner_sub_right,inner_smul_right]
 linear_combination j
lemma y8 (a:vE) {l:O} (s:LS l) {t:O} (b:t∈Icc (-l) l):qJ s t=o t (qJ s 0)-G•o t (∫ τ in (0:O)..t,o (-τ) (qc s τ)):=by
 set d:L2R3:=o t (qJ s 0)-G•o t (∫ j in (0:O)..t,o (-j) (qc s j))
 suffices h0:qJ s t-d=0 from sub_eq_zero.mp h0
 rw[<- inner_self_eq_zero (𝕜:=V)];have f:DenseRange (dK O V 2 (Y:Me Z)):=sDR U;have c:∀h:SW Z V,inner V (h.toLp 2 Y) (qJ s t-d)=0:=λ h=>(by rw[inner_sub_right,yx a s h b,e0]);have g:Continuous (λ v:L2R3=>inner V v (qJ s t-d)):=ds.inner H;exact eo (f.equalizer g H (funext c)) (qJ s t-d)
end WeakDuhamel
section DifferenceQuotientBootstrap
open scoped FourierTransform InnerProductSpace
lemma vU {s:Set O} {P:O -> L2R3} (a:CO P s):CO (λ τ=>o τ (P τ)) s:=by change CO ((λ p:O × L2R3=>o p.1 p.2) ∘ λ b=>(b,P b)) s;exact wW.cC (continuousOn_id.prodMk a)
def qO (v:Z):L2R3 →ₗᵢ[V] L2R3 where
 toFun:=Lp.compMeasurePreserving (·+v) (ee Y v)
 map_add' f g:=(Lp.compMeasurePreserving (·+v) (ee Y v)).map_add f g
 map_smul' c f:=(by apply bn;have n:=Lp.coeFn_compMeasurePreserving (c•f) (ee Y v);have m:=ek c (Lp.compMeasurePreserving (·+v) (ee Y v) f);have k:=(ee Y v).quasiMeasurePreserving.ae_eq_comp (ek c f);have j:=Lp.coeFn_compMeasurePreserving f (ee Y v);filter_upwards[n,m,k,j]with x h d b a;rw[RingHom.id_apply,h,d,eE,dA,a];exact b)
 norm_map' f:=Lp.norm_compMeasurePreserving f (ee Y v)
lemma xe (v:Z) (f:L2R3):((qO v f:L2R3):Q) =ᵐ[Y] λ x=>(f:Q) (x+v):=
 Lp.coeFn_compMeasurePreserving f (ee Y v)
lemma vM (v:Z) {f:L2R3} {g:Q} (a:(f:Q) =ᵐ[Y] g):((qO v f:L2R3):Q) =ᵐ[Y] λ x=>g (x+v):=by have h:=xe v f;have d:=(ee Y v).quasiMeasurePreserving.ae_eq_comp a;filter_upwards[h,d]with x c b;rw[c];exact b
lemma x7 (v:Z) (t:O) (f:L2R3):qO v (o t f)=o t (qO v f):=by
 have c:∀b:SW Z V,qO v (o t (b.toLp 2 Y))=o t (qO v (b.toLp 2 Y)):=by
  intro b;let k:SW Z V:=𝓕 b;let g:Q:=λ x=>(b:Q) (x+v);have M:D g Y:=(ee Y v).integrable_comp_of_integrable b.integrable;have s:MemLp g 2 Y:=(b.memLp 2 Y).comp_measurePreserving (ee Y v);have p:qO v (b.toLp 2 Y)=s.toLp g:=(by apply bn;filter_upwards[vM v (dH b 2 Y),s.coeFn_toLp]with x F I;rw[F,I]);have z:∀a:Z,𝓕 g a=fC ⟪v,a⟫_O•(k:Q) a:=λ a=>(by rw[c4];have q:∫ x:Z,fC (-⟪x,a⟫_O)•(b:Q) (x+v)=∫ y:Z,fC (-⟪y-v,a⟫_O)•(b:Q) y:=(by have h:=integral_add_right_eq_self (μ:=(Y:Me Z)) (λ y:Z=>fC (-⟪y-v,a⟫_O)•(b:Q) y) v;rw[<- h];refine bq (B λ x=>?_);simp only[add_sub_cancel_right]);rw[q];have n:∀y:Z,fC (-⟪y-v,a⟫_O)•(b:Q) y=(fC ⟪v,a⟫_O:V)*(fC (-⟪y,a⟫_O)•(b:Q) y):=λ y=>(by rw[inner_sub_left,neg_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,mul_smul,dM,dP]);simp_rw[n];rw[bz,dM,dP];exact ep ((fC ⟪v,a⟫_O:V)*·) (c4 (b:Q) a).symm);let j:Q:=λ a=>q5 t a*(fC ⟪v,a⟫_O•(k:Q) a);have C:D j Y:=by
   refine k.integrable.norm.mono' ?_ (B λ a=>?_)
   ·exact ((qf t).mul ((c2.comp (H.inner ds)).smul k.cn)).aM
   ·dsimp only[j];simp[dM,qg,qi]
  have d:MemLp j 2 Y:=by
   refine (k.memLp 2 Y).mono ?_ (B λ a=>?_)
   ·exact ((qf t).mul ((c2.comp (H.inner ds)).smul k.cn)).aM
   ·dsimp only[j];simp[dM,qg,qi]
  have m:qe t (a7 Z V (qO v (b.toLp 2 Y)))=d.toLp j:=(by apply bn;rw[p];filter_upwards[qw t (a7 Z V (s.toLp g)),vs M s,d.coeFn_toLp]with a F I h3;rw[F,I,z a,h3]);apply bn;have A:((qO v (o t (b.toLp 2 Y)):L2R3):Q) =ᵐ[Y] λ x=>q4 b t (x+v):=vM v (qH b t);have r:((o t (qO v (b.toLp 2 Y)):L2R3):Q) =ᵐ[Y] λ x=>q4 b t (x+v):=(by have F:o t (qO v (b.toLp 2 Y))=(a7 Z V).symm (d.toLp j):=(by show (a7 Z V).symm (qe t (a7 Z V (qO v (b.toLp 2 Y))))=_;rw[m]);rw[F];refine (qA C d).trans (B λ x=>?_);rw[c5];unfold q4;refine bq (B λ a=>?_);dsimp only[j];have E:fC ⟪a,x+v⟫_O=fC ⟪x,a⟫_O*fC ⟪v,a⟫_O:=(by rw[inner_add_right,c9 a x,c9 a v,AddChar.map_add_eq_mul]);rw[E,c9 a x];simp only[dM,dP,Circle.coe_mul,k];ring);filter_upwards[A,r]with x F I;rw[F,I]
 have w:DenseRange (dK O V 2 (Y:Me Z)):=sDR U;exact eo (w.equalizer ((qO v).cn.comp (o t).cn) ((o t).cn.comp (qO v).cn) (funext c)) f
def q1 (j:J) (h:O):L2R3 →L[V] L2R3:=
 ((h⁻¹:O):V)•((qO (h•W j (1:O))).toContinuousLinearMap-ContinuousLinearMap.id V L2R3)
lemma qM (j:J) (h t:O) (f:L2R3):q1 j h (o t f)=o t (q1 j h f):=by simp only[q1,FunLike.coe_smul,FunLike.coe_sub,dA,dy,LinearIsometry.coe_toContinuousLinearMap,ContinuousLinearMap.id_apply,map_smul,cK,x7]
lemma yj (j:J) (h:O) (f:L2R3):((q1 j h f:L2R3):Q) =ᵐ[Y] λ x=>((h⁻¹:O):V)*((f:Q) (x+h•W j (1:O))-(f:Q) x):=by set v:Z:=h•W j (1:O);have k:=ek ((h⁻¹:O):V) (qO v f-f);have g:=ei (qO v f) f;have d:=xe v f;filter_upwards[k,g,d]with x c b a;rw[q1,FunLike.coe_smul,FunLike.coe_sub,dA,dy,LinearIsometry.coe_toContinuousLinearMap,ContinuousLinearMap.id_apply];rw[c,dA,dP,b,dy,a]
lemma qs (j:J) (h:O) {f:L2R3} {g:Q} (a:(f:Q) =ᵐ[Y] g):((q1 j h f:L2R3):Q) =ᵐ[Y] λ x=>((h⁻¹:O):V)*(g (x+h•W j (1:O))-g x):=by have m:=yj j h f;have k:=(ee Y (h•W j (1:O))).quasiMeasurePreserving.ae_eq_comp a;filter_upwards[m,a,k]with x d c b;rw[d,c];exact ep (λ z=>((h⁻¹:O):V)*(z-g x)) b
lemma qU (a:vE) {l:O} (s:LS l) (b:0<l):CO (qJ s) (Icc (-l) l):=by have f:(0:O)∈uIcc (-l) l:=(by rw[Set.uIcc_of_le K];exact ⟨K,b.le⟩);have d:IntervalIntegrable (λ c=>o (-c) (qc s c)) Y (-l) l:=(by rw[eb K];exact ql (qC s));let P:O -> L2R3:=λ c=>∫ k in (0:O)..c,o (-k) (qc s k);have g:CO P (Icc (-l) l):=(by have h:=ea d f;rwa[Set.uIcc_of_le K] at h);have m:CO (λ c=>o c (P c)) (Icc (-l) l):=vU g;have j:CO (λ c=>o c (qJ s 0)-G•o c (P c)) (Icc (-l) l):=(qm (qJ s 0)).cO.sub (m.const_smul G);exact j.congr λ c hτ=>y8 a s hτ
lemma vT (f:SW Z V) (j:J) {h:O} (a:0<h):‖q1 j h (f.toLp 2 Y)‖^2<=∫ x:Z,‖fderiv O (f:Q) x (W j (1:O))‖^2:=by
 set v:Z:=W j (1:O);let g:Q:=λ y=>fderiv O (f:Q) y v;have s:∃gS:SW Z V,(gS:Q)=g:=⟨dL O Z V v (dJ O Z V f),rfl⟩;obtain ⟨gS,R⟩:=s;have c:Continuous g:=(by rw[<- R];exact gS.cn);have k:D (λ y:Z=>‖g y‖^2) Y:=(by rw[<- R];exact (gS.memLp 2 Y).norm.integrable_sq);have p:∀x:Z,‖((h⁻¹:O):V)*((f:Q) (x+h•v)-(f:Q) x)‖^2<=h⁻¹*∫ b in Ioc (0:O) h,‖g (x+b•v)‖^2:=λ x=>by
  have S:(f:Q) (x+h•v)-(f:Q) x=∫ b in (0:O)..h,g (x+b•v):=(by have T:∀b∈uIcc (0:O) h,HD (λ r:O=>(f:Q) (x+r•v)) (g (x+b•v)) b:=λ b _=>(by have z:HD (λ r:O=>x+r•v) v b:=(by simpa using (eB b).smul_const v |>.const_add x);exact (f.differentiableAt (x:=x+b•v)).hasFDerivAt.comp_hasDerivAt b z);have N:IntervalIntegrable (λ b:O=>g (x+b•v)) Y 0 h:=(c.comp (H.add (ds.smul H))).intervalIntegrable 0 h;have F:=e8 T N;simpa only[cG,dU] using F.symm);rw[S,e2 a.le,nM,bO,rNN' (inv_nonneg.mpr a.le)];have h3:(∫ b in Ioc (0:O) h,‖g (x+b•v)‖)^2<=(∫ b in Ioc (0:O) h,‖g (x+b•v)‖^2)*h:=by
   have hc:Continuous (λ b:O=>‖g (x+b•v)‖):=c.norm.comp (H.add (ds.smul H));have C:iO (λ b:O=>‖g (x+b•v)‖) (Ioc (0:O) h) Y:=hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self;have A:iO (λ b:O=>‖g (x+b•v)‖^2) (Ioc (0:O) h) Y:=(hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self;have E:HG 2 2:=(by constructor <;> norm_num);have F:=aY (vR (Ioc (0:O) h)) E (f:=λ b:O=>e ‖g (x+b•v)‖) (g:=λ _=>(1:EE)) (hc.measurable.ennreal_ofReal.aemeasurable) aemeasurable_const;simp only[Pi.mul_apply,dW,ENNReal.one_rpow,lintegral_const,Measure.restrict_apply cY,Set.univ_inter,Real.volume_Ioc,cQ,dX] at F;have w:=eL F (U: (0:O)<=2);rw[eM _ _,<- aP,<- aP,
    show (1/2:O)*2=1 by norm_num,eR1',eR1'] at w
   have M:(∫⁻ b in Ioc (0:O) h,e ‖g (x+b•v)‖)^(2:O)=e ((∫ b in Ioc (0:O) h,‖g (x+b•v)‖)^2):=(by rw[<- av C (B λ _=>P _),ah (iN λ _=>P _) U,rpow_two]);have I:(∫⁻ b in Ioc (0:O) h,e ‖g (x+b•v)‖^(2:O))*e h=e ((∫ b in Ioc (0:O) h,‖g (x+b•v)‖^2)*h):=(by have h2:∫⁻ b in Ioc (0:O) h,e ‖g (x+b•v)‖^(2:O)=e (∫ b in Ioc (0:O) h,‖g (x+b•v)‖^2):=(by rw[av A (B λ _=>sN _)];refine b5 λ b=>?_;rw[ah,rpow_two]);rw[h2,af (iN λ _=>sN _)]);rw[M,I] at w;exact (ofReal_le_ofReal_iff X).mp w
  have m:‖∫ b in Ioc (0:O) h,g (x+b•v)‖^2<=(∫ b in Ioc (0:O) h,‖g (x+b•v)‖)^2:=ay (P _) (bu _) 2;rw[mP]
  calc
   (h⁻¹)^2*‖∫ b in Ioc (0:O) h,g (x+b•v)‖^2
    <= (h⁻¹)^2*((∫ b in Ioc (0:O) h,‖g (x+b•v)‖^2)*h):=aw (m.trans h3) (sN _)
   _=h⁻¹*∫ b in Ioc (0:O) h,‖g (x+b•v)‖^2:=by field_simp[a.ne']
 have t:e (‖q1 j h (f.toLp 2 Y)‖^2)=∫⁻ x:Z,e (‖((h⁻¹:O):V)*((f:Q) (x+h•v)-(f:Q) x)‖^2):=(by have h4:=qs j h (dH f 2 Y);have h0:eLpNorm ((q1 j h (f.toLp 2 Y):L2R3):Q) 2 Y=(∫⁻ x:Z,e (‖((h⁻¹:O):V)*((f:Q) (x+h•v)-(f:Q) x)‖^2))^(1/2:O):=(by rw[bj h4,bi U U];simp only[aT];congr 1;refine b5 λ x=>?_;rw[<- aU,ah,rpow_two]);rw[bm,ar toReal_nonneg,ap (bo _),h0,<- aR,<- aP];norm_num);have d:∫⁻ x:Z,e (‖((h⁻¹:O):V)*((f:Q) (x+h•v)-(f:Q) x)‖^2)<=e (∫ x:Z,‖g x‖^2):=(by have F:∀x:Z,e (‖((h⁻¹:O):V)*((f:Q) (x+h•v)-(f:Q) x)‖^2)<=e h⁻¹*∫⁻ b in Ioc (0:O) h,e (‖g (x+b•v)‖^2):=λ x=>(by refine (ai (p x)).trans_eq ?_;have n:iO (λ b:O=>‖g (x+b•v)‖^2) (Ioc (0:O) h) Y:=(by have hc:Continuous (λ b:O=>‖g (x+b•v)‖^2):=(c.norm.pow 2).comp (H.add (ds.smul H));exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self);rw[af (inv_nonneg.mpr a.le),av n (B λ _=>sN _)]);refine (b7 F).trans ?_;rw[b2 _ _ am];have hm:AM (uC λ(x:Z) (b:O)=>e (‖g (x+b•v)‖^2)) (volume.prod (vR (Ioc (0:O) h))):=(al.comp ((c.norm.pow 2).comp (dq.add (dr.smul H)))).measurable.aE;rw[ba hm];have q:∀b:O,∫⁻ x:Z,e (‖g (x+b•v)‖^2)=e (∫ x:Z,‖g x‖^2):=λ b=>(by rw[av k (B λ _=>sN _)];exact lintegral_add_right_eq_self (λ y=>e (‖g y‖^2)) (b•v));simp_rw[q];rw[lintegral_const,Measure.restrict_apply cY,Set.univ_inter,Real.volume_Ioc,cQ,<- af (iN λ _=>sN _),<- af (inv_nonneg.mpr a.le)];refine ai ?_;have:h⁻¹*((∫ x:Z,‖g x‖^2)*h)=∫ x:Z,‖g x‖^2:=(by field_simp[a.ne']);exact this.le);rw[<- t] at d;exact (ofReal_le_ofReal_iff (iN λ _=>sN _)).mp d
lemma xc {l:O} (s:LS l) {T:O} (k:0<T) (c:T<=l) (j:J) {h:O} (d:0<h):(∫⁻ τ in Icc (-T) T,(q0 (30/11) (q1 j h (qJ s τ)))^(5:O))^(1/5:O)<⊤:=by
 obtain ⟨v,hv⟩:=s.C0H1;obtain ⟨Mv,hk⟩:=ez.exists_bound_of_continuousOn (v.cn.norm.cO (s:=Icc (-l) l));set M:O:=max Mv 0;have h4:0<=M:=co _ _;have F:∀n∈Icc (-T) T,‖q1 j h (qJ s n)‖<=M:=λ n hτ=>by
  have p:n∈Icc (-l) l:=cZ K c hτ;obtain ⟨f,hf⟩:=s.schwartz n p;have h6:qJ s n=f.toLp 2 Y:=(by apply bn;filter_upwards[qX s p,dH f 2 Y]with x z h2;rw[z,hf,h2]);rw[h6];have hl:=vT f j d;have ha:∫ x:Z,‖fderiv O (f:Q) x (W j (1:O))‖^2<=M^2:=by
   have h5:∫ x:Z,‖(v n:Z->(Z →L[O] V)) x‖^2=‖v n‖^2:=by
    have h2:eLpNorm (v n:Z->(Z →L[O] V)) 2 Y=(∫⁻ x:Z,e (‖(v n:Z->(Z →L[O] V)) x‖^2))^(1/2:O):=(by rw[bi U U];simp only[aT];congr 1;refine b5 λ x=>?_;rw[<- aU,ah,rpow_two]);rw[bm,<- toReal_pow,h2,<- aR,<- aP,
     show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
     <- av (bl (v n)).norm.integrable_sq (B λ _=>sN _),
     toReal_ofReal (iN λ _=>sN _)]
   have he:∀ᵐ x:Z,‖fderiv O (f:Q) x (W j (1:O))‖^2<=‖(v n:Z->(Z →L[O] V)) x‖^2:=by
    filter_upwards[hv n p]with x hx;rw[hf] at hx;rw[hx];have z:‖(v n:Z->(Z →L[O] V)) x (W j (1:O))‖<=‖(v n:Z->(Z →L[O] V)) x‖:=by
     calc
      ‖(v n:Z->(Z →L[O] V)) x (W j (1:O))‖
       <= ‖(v n:Z->(Z →L[O] V)) x‖*‖W j (1:O)‖:=cON _ _
      _=‖(v n:Z->(Z →L[O] V)) x‖:=by rw[PiLp.norm_single,norm_one,dW]
    exact ay (P _) z 2
   have z:∫ x:Z,‖fderiv O (f:Q) x (W j (1:O))‖^2<=∫ x:Z,‖(v n:Z->(Z →L[O] V)) x‖^2:=bs ((dL O Z V (W j (1:O)) (dJ O Z V f)).memLp 2 Y).norm.integrable_sq (bl (v n)).norm.integrable_sq he;rw[h5] at z;have N:‖v n‖<=M:=(by have h:=hk n p;rw[rNN' (P _)] at h;exact h.trans (cm _ _));exact z.trans (ay (P _) N 2)
  nlinarith[P (q1 j h (f.toLp 2 Y))]
 have t:∀n∈Icc (-T) T,(q0 (30/11) (q1 j h (qJ s n)))^(5:O)<=e ((2*(2/h)^10)^(1/6:O)*M^(10/3:O)*(1+∫ x:Z,‖s.u n x‖^10)):=λ n hτ=>by
  have p:n∈Icc (-l) l:=cZ K c hτ;set w:L2R3:=q1 j h (qJ s n);have hb:HG (11/1) (11/10):=(by constructor <;> norm_num);have S:qo (30/11) w<=(qo 10 w)^(1/11:O)*(qo 2 w)^(10/11:O):=by
   unfold qo;have z:=aY Y hb (f:=λ x=>e (‖(w:Q) x‖^(10/11:O))) (g:=λ x=>e (‖(w:Q) x‖^(20/11:O))) (((lA w).norm.aE.pC _).ennreal_ofReal) (((lA w).norm.aE.pC _).ennreal_ofReal);refine (b7 λ x=>?_).trans (z.trans ?_)
   ·rw[Pi.mul_apply,<- af (c7 (P _) _)]
    refine ai ?_
    by_cases hz:‖(w:Q) x‖=0
    ·rw[hz,aN U,aN U,dY]
    ·rw[<- rpow_add (cj (P _) (Ne.symm hz))];norm_num
   ·refine mM' ?_ ?_
    ·rw[show (1:O)/(11/1)=1/11 by norm_num]
     refine eL (b7 λ x=>?_) U;rw[ah (c7 (P _) _) (U: (0:O)<=11/1),<- rpow_mul (P _)];norm_num
    ·rw[show (1:O)/(11/10)=10/11 by norm_num]
     refine eL (b7 λ x=>?_) U;rw[ah (c7 (P _) _) (U: (0:O)<=11/10),<- rpow_mul (P _)];norm_num
  have h8:(q0 (30/11) w)^(5:O)<=(qo 10 w)^(1/6:O)*(qo 2 w)^(5/3:O):=by
   unfold q0;rw[<- aP,show (1/(30/11:O))*5=11/6 by norm_num]
   refine (eL S (U: (0:O)<=11/6)).trans_eq ?_;rw[eM _ _,<- aP,<- aP];norm_num
  have h0:qo 2 w<=e (M^2):=(by have hg:qo 2 w=e (‖w‖^2):=(by have h2:eLpNorm (w:Q) 2 Y=(qo 2 w)^(1/2:O):=(by rw[bi U U];simp only[aT];congr 1;refine b5 λ x=>?_;rw[<- aU,ah]);rw[bm,ar toReal_nonneg,ap (bo _),h2,<- aR,<- aP];norm_num);rw[hg];exact ai (ay (P _) (F n hτ) 2));have I:qo 10 w<=e (2*(2/h)^10*∫ x:Z,‖s.u n x‖^10):=by
   have r:D (λ x:Z=>‖s.u n x‖^10) Y:=(by obtain ⟨f,hf⟩:=s.schwartz n p;rw[hf];exact (f.memLp 10 Y).integrable_norm_pow U);have hj:=qs j h (qX s p);rw[v0 hj];set m:Z:=h•W j (1:O);have h7:∀x:Z,e (‖((h⁻¹:O):V)*(s.u n (x+m)-s.u n x)‖^(10:O))<=e ((2/h)^10)*e (‖s.u n (x+m)‖^10) +e ((2/h)^10)*e (‖s.u n x‖^10):=λ x=>by
    rw[<- af X,<- af X,<- ag X X];refine ai ?_;rw[show (10:O)=(10:ℕ) by norm_num,rpow_natCast,nM,bO,rNN' (inv_nonneg.mpr d.le),mP]
    have hd:‖s.u n (x+m)-s.u n x‖^10<=2^10*(‖s.u n (x+m)‖^10+‖s.u n x‖^10):=by
     set a:=‖s.u n (x+m)‖;set b:=‖s.u n x‖;have z:‖s.u n (x+m)-s.u n x‖<=a+b:=bM _ _;have h2:(a+b)^10<=2^10*(a^10+b^10):=by
      rcases cl a b with hn | hm
      ·calc (a+b)^10<=(2*b)^10:=ay X K 10
        _=2^10*b^10:=R0
        _<=2^10*(a^10+b^10):=by nlinarith[ce (P (s.u n (x+m))) 10]
      ·calc (a+b)^10<=(2*a)^10:=ay X K 10
        _=2^10*a^10:=R0
        _<=2^10*(a^10+b^10):=by nlinarith[ce (P (s.u n x)) 10]
     exact (ay (P _) z 10).trans h2
    calc
     (h⁻¹)^10*‖s.u n (x+m)-s.u n x‖^10
      <= (h⁻¹)^10*(2^10*(‖s.u n (x+m)‖^10+‖s.u n x‖^10)):=aw hd X
     _=(2/h)^10*‖s.u n (x+m)‖^10+(2/h)^10*‖s.u n x‖^10:=(by rw[div_pow,inv_pow];ring)
   have hc:AM (λ a:Z=>e ((2/h)^10)*e (‖s.u n (a+m)‖^10)) Y:=aemeasurable_const.mul ((r.aM.comp_measurePreserving (ee Y m)).aE).ennreal_ofReal;refine (b7 h7).trans ?_;rw[eH hc,b2 _ _ am,b2 _ _ am];have h3:∫⁻ x:Z,e (‖s.u n (x+m)‖^10)=∫⁻ x:Z,e (‖s.u n x‖^10):=lintegral_add_right_eq_self (λ y=>e (‖s.u n y‖^10)) m;rw[h3,<- av r (B λ _=>X),<- two_mul,<- dQ];have R:(2:EE)*e ((2/h)^10)*e (∫ x:Z,‖s.u n x‖^10)=e (2*(2/h)^10*∫ x:Z,‖s.u n x‖^10):=by
    calc
     (2:EE)*e ((2/h)^10)*e (∫ x:Z,‖s.u n x‖^10)
      = e 2*e ((2/h)^10)*e (∫ x:Z,‖s.u n x‖^10):=(by simp only[ENNReal.ofReal_ofNat])
     _=e (2*(2/h)^10*∫ x:Z,‖s.u n x‖^10):=(by rw[<- af U,<- af X])
   exact ck R
  have q:0<=∫ x:Z,‖s.u n x‖^10:=iN λ _=>X;have A:(∫ x:Z,‖s.u n x‖^10)^(1/6:O)<=1+∫ x:Z,‖s.u n x‖^10:=by
   rcases cl (∫ x:Z,‖s.u n x‖^10) 1 with h9 | hi
   ·have z:(∫ x:Z,‖s.u n x‖^10)^(1/6:O)<=1^(1/6:O):=rpow_le_rpow q h9 U
    rw[Real.one_rpow] at z;linarith
   ·have z:(∫ x:Z,‖s.u n x‖^10)^(1/6:O)<=(∫ x:Z,‖s.u n x‖^10)^(1:O):=Real.rpow_le_rpow_of_exponent_le hi U
    rw[rpow_one] at z;linarith
  refine h8.trans ((mM' (eL I U) (eL h0 U)).trans ?_);rw[ah,ah (sN _) U,<- af X];refine ai ?_;rw[mul_rpow X q,<- rpow_natCast M 2,<- rpow_mul h4,
   show (2:ℕ)*(5/3:O)=10/3 by norm_num]
  calc
   (2*(2/h)^10)^(1/6:O)*(∫ x:Z,‖s.u n x‖^10)^(1/6:O)*M^(10/3:O)
    = (2*(2/h)^10)^(1/6:O)*M^(10/3:O)*(∫ x:Z,‖s.u n x‖^10)^(1/6:O):=R0
   _<=(2*(2/h)^10)^(1/6:O)*M^(10/3:O)*(1+∫ x:Z,‖s.u n x‖^10):=aw A X
 have E:iO (λ n=>(2*(2/h)^10)^(1/6:O)*M^(10/3:O) *(1+∫ x:Z,‖s.u n x‖^10)) (Icc (-T) T) Y:=(((bx (hs:=measure_Icc_lt_top.ne)).add (s.L10_loc.mono_set (cZ K c))).const_mul _);have C:∫⁻ n in Icc (-T) T,(q0 (30/11) (q1 j h (qJ s n)))^(5:O)<⊤:=(by have h9:∫⁻ n in Icc (-T) T,(q0 (30/11) (q1 j h (qJ s n)))^(5:O)<=∫⁻ n in Icc (-T) T,e ((2*(2/h)^10)^(1/6:O)*M^(10/3:O) *(1+∫ x:Z,‖s.u n x‖^10)):=bf cS (B λ n hτ=>t n hτ);refine ci h9 ?_;rw[<- av E (B λ _=>X)];exact ofReal_lt_top);exact ENNReal.rpow_lt_top_of_nonneg U C.ne
lemma ym (z w:V):‖(‖z‖^4:V)*z-(‖w‖^4:V)*w‖<=5*(‖z‖^4+‖w‖^4)*‖z-w‖:=by
 have c:(‖z‖^4:V)*z-(‖w‖^4:V)*w=(‖z‖^4:V)*(z-w)+(((‖z‖^4-‖w‖^4:O):V))*w:=(by push_cast;ring);rw[c];refine (bL _ _).trans ?_;rw[nM,nM,nP,bO,bO,rNN' (P _),c6];have g:‖z‖^4-‖w‖^4=(‖z‖-‖w‖)*(‖z‖^3+‖z‖^2*‖w‖+‖z‖*‖w‖^2+‖w‖^3):=R0;rw[g,cd,aO (a:=‖z‖^3+‖z‖^2*‖w‖+‖z‖*‖w‖^2+‖w‖^3) X];have d:|‖z‖-‖w‖|<=‖z-w‖:=abs_norm_sub_norm_le z w;have p:(‖z‖^3+‖z‖^2*‖w‖+‖z‖*‖w‖^2+‖w‖^3)*‖w‖<=4*(‖z‖^4+‖w‖^4):=by
  set a:=‖z‖;set b:=‖w‖;have m:0<=a:=P _;have h:0<=b:=P _;rcases cl a b with j | f
  ·have s:a^3*b<=b^4:=by nlinarith[sN a,sN b,ay m j 3]
   have r:a^2*b^2<=b^4:=(by nlinarith[sN a,sN b,ay m j 2]);have q:a*b^3<=b^4:=(by nlinarith[ce h 3]);nlinarith[ce m 4]
  ·have s:a^3*b<=a^4:=by nlinarith[ce m 3]
   have r:a^2*b^2<=a^4:=(by nlinarith[sN a,sN b,ay h f 2]);have q:a*b^3<=a^4:=(by nlinarith[sN a,sN b,ay h f 3]);have n:b^4<=a^4:=ay h f 4;nlinarith[ce h 4]
 have k:|‖z‖-‖w‖| * (‖z‖^3+‖z‖^2*‖w‖+‖z‖*‖w‖^2+‖w‖^3)*‖w‖<=4*(‖z‖^4+‖w‖^4)*‖z-w‖:=by
  calc
   |‖z‖-‖w‖| * (‖z‖^3+‖z‖^2*‖w‖+‖z‖*‖w‖^2+‖w‖^3)*‖w‖
    = |‖z‖-‖w‖| * ((‖z‖^3+‖z‖^2*‖w‖+‖z‖*‖w‖^2+‖w‖^3)*‖w‖):=R0
   _<=‖z-w‖*(4*(‖z‖^4+‖w‖^4)):=bK d p X (P _)
   _=4*(‖z‖^4+‖w‖^4)*‖z-w‖:=R0
 nlinarith[ce (P w) 4,P (z-w)]
lemma qT {l:O} (s:LS l) {b:O} (c:b∈Icc (-l) l) (w:L2R3) (a:Z):(∫⁻ x:Z,(e (5*‖s.u b (x+a)‖^4)*e ‖(w:Q) x‖)^(30/23:O))^(23/30:O)<=e (5*(∫ x:Z,‖s.u b x‖^10)^(2/5:O))*q0 (30/11) w:=by
 have g:D (λ x:Z=>‖s.u b x‖^10) Y:=(by obtain ⟨f,r⟩:=s.schwartz b c;rw[r];exact (f.memLp 10 Y).integrable_norm_pow U);have h:Continuous (s.u b):=(by obtain ⟨f,r⟩:=s.schwartz b c;rw[r];exact f.cn);have k:HG (23/12) (23/11):=(by constructor <;> norm_num);have p:AM (λ x:Z=>(e (5*‖s.u b (x+a)‖^4))^(30/23:O)) Y:=(by have t:Continuous (λ x:Z=>(e (5*‖s.u b (x+a)‖^4))^(30/23:O)):=aW.comp (al.comp (H.mul ((h.comp (ds.add H)).norm.pow 4)));exact t.measurable.aE);have n:AM (λ x:Z=>(e ‖(w:Q) x‖)^(30/23:O)) Y:=((lA w).norm.aE.ennreal_ofReal).pC _;have v:=aY Y k p n;have d:∫⁻ x:Z,(e (5*‖s.u b (x+a)‖^4)*e ‖(w:Q) x‖)^(30/23:O)<=(∫⁻ x:Z,((e (5*‖s.u b (x+a)‖^4))^(30/23:O))^(23/12:O))^(12/23:O) *(∫⁻ x:Z,((e ‖(w:Q) x‖)^(30/23:O))^(23/11:O))^(11/23:O):=by
  refine (b7 λ x=>?_).trans (v.trans_eq ?_)
  ·rw[eM _ _];rfl
  ·norm_num
 have j:=eL d (U: (0:O)<=23/30);rw[eM _ _,<- aP,<- aP,
  show (12/23:O)*(23/30)=2/5 by norm_num,
  show (11/23:O)*(23/30)=11/30 by norm_num] at j
 refine j.trans_eq ?_;congr 1
 ·have q:(∫⁻ x:Z,((e (5*‖s.u b (x+a)‖^4))^(30/23:O))^(23/12:O))=e (5^(5/2:O))*e (∫ x:Z,‖s.u b x‖^10):=by
   have m:∀x:Z,((e (5*‖s.u b (x+a)‖^4))^(30/23:O))^(23/12:O)=e (5^(5/2:O))*e (‖s.u b (x+a)‖^10):=λ x=>(by rw[<- aP,show (30/23:O)*(23/12)=5/2 by norm_num,ah,mul_rpow U X,<- rpow_natCast ‖s.u b (x+a)‖ 4,<- rpow_mul (P _),show (4:ℕ)*(5/2:O)=(10:ℕ) by norm_num,rpow_natCast,af])
   simp_rw[m];rw[b2 _ _ am];congr 1;rw[av g (B λ _=>X)];exact lintegral_add_right_eq_self (λ y=>e (‖s.u b y‖^10)) a
  rw[q,eM _ _,ah,ah (iN λ _=>X) U,<- rpow_mul U,show (5/2:O)*(2/5)=1 by norm_num,rpow_one,<- af U]
 ·unfold q0 qo
  rw[show (1:O)/(30/11)=11/30 by norm_num]
  congr 1;refine b5 λ x=>?_;rw[<- aP,show (30/23:O)*(23/11)=30/11 by norm_num,ah]
lemma x1 {l:O} (s:LS l) {a:O} (b:a∈Icc (-l) l) (j:J) {h:O} (c:0<h):q0 (30/23) (q1 j h (qc s a))<=e (10*(∫ x:Z,‖s.u a x‖^10)^(2/5:O)) *q0 (30/11) (q1 j h (qJ s a)):=by
 set v:Z:=h•W j (1:O);set w:L2R3:=q1 j h (qJ s a);have d:Continuous (s.u a):=(by obtain ⟨f,A⟩:=s.schwartz a b;rw[A];exact f.cn);have p:∀ᵐ x:Z,e ‖((q1 j h (qc s a):L2R3):Q) x‖<=e (5*‖s.u a (x+v)‖^4)*e ‖(w:Q) x‖ +e (5*‖s.u a x‖^4)*e ‖(w:Q) x‖:=by
  filter_upwards[qs j h (wB s b),qs j h (qX s b)]with x t h2;rw[t,h2,<- af X,<- af X,<- ag X X];refine ai ?_;rw[nM,nM,bO,rNN' (inv_nonneg.mpr c.le)];have z:=ym (s.u a (x+v)) (s.u a x)
  calc
   h⁻¹*‖(‖s.u a (x+v)‖^4:V)*s.u a (x+v)-(‖s.u a x‖^4:V)*s.u a x‖
    <= h⁻¹*(5*(‖s.u a (x+v)‖^4+‖s.u a x‖^4)*‖s.u a (x+v)-s.u a x‖):=aw z (inv_nonneg.mpr c.le)
   _=5*‖s.u a (x+v)‖^4*(h⁻¹*‖s.u a (x+v)-s.u a x‖) +5*‖s.u a x‖^4*(h⁻¹*‖s.u a (x+v)-s.u a x‖):=R0
 have k:q0 (30/23) (q1 j h (qc s a))<=(∫⁻ x:Z,(e (5*‖s.u a (x+v)‖^4)*e ‖(w:Q) x‖)^(30/23:O))^(23/30:O) +(∫⁻ x:Z,(e (5*‖s.u a x‖^4)*e ‖(w:Q) x‖)^(30/23:O))^(23/30:O):=by
  have t:q0 (30/23) (q1 j h (qc s a))<=(∫⁻ x:Z,(e (5*‖s.u a (x+v)‖^4)*e ‖(w:Q) x‖ +e (5*‖s.u a x‖^4)*e ‖(w:Q) x‖)^(30/23:O))^(23/30:O):=by
   unfold q0 qo;rw[show (1:O)/(30/23)=23/30 by norm_num]
   refine eL (b8 ?_) U;filter_upwards[p]with x y;rw[<- ah (P _) U];exact eL y U
  have g:AM (λ x:Z=>e ‖(w:Q) x‖) Y:=(lA w).norm.aE.ennreal_ofReal;have r:AM (λ x:Z=>e (5*‖s.u a (x+v)‖^4)*e ‖(w:Q) x‖) Y:=((al.comp (H.mul ((d.comp (ds.add H)).norm.pow 4))).measurable.aE).mul g;have q:AM (λ x:Z=>e (5*‖s.u a x‖^4)*e ‖(w:Q) x‖) Y:=((al.comp (H.mul (d.norm.pow 4))).measurable.aE).mul g;have n:=aZ r q (U: (1:O)<=30/23);rw[show (1:O)/(30/23)=23/30 by norm_num] at n
  exact t.trans n
 have m:(∫⁻ x:Z,(e (5*‖s.u a x‖^4)*e ‖(w:Q) x‖)^(30/23:O))^(23/30:O)=(∫⁻ x:Z,(e (5*‖s.u a (x+0)‖^4)*e ‖(w:Q) x‖)^(30/23:O))^(23/30:O):=(by simp only[dU]);refine k.trans ?_;rw[m];refine (bJ (qT s b w v) (qT s b w 0)).trans_eq ?_;rw[<- add_mul,<- ag X X];congr 2;ring
lemma yo (g:vE) {l:O} (s:LS l) {c t:O} (d:c∈Icc (-l) l) (j:t∈Icc (-l) l):qJ s t=o (t-c) (qJ s c)-G•o (t-c) (∫ σ in (0:O)..(t-c),o (-σ) (qc s (c+σ))):=by
 have M:=y8 g s j;have I:=congr_arg (o (t-c)) (y8 g s d);simp only[cK,map_smul,vh,cM] at I;have n:iO (λ m=>o (-m) (qc s m)) (Icc (-l) l) Y:=ql (qC s);have A:(0:O)∈Icc (-l) l:=⟨by linarith[j.1,j.2],by linarith[j.1,j.2]⟩;have r:∀a b:O,a∈Icc (-l) l->b∈Icc (-l) l -> IntervalIntegrable (λ m=>o (-m) (qc s m)) Y a b:=λ a b ha hb=>by
  rcases cl a b with E | C
  ·exact (eb E).mpr (n.mono_set (cZ ha.1 hb.2))
  ·exact ((eb C).mpr (n.mono_set (cZ hb.1 ha.2))).symm
 have z:=e6 (r 0 c A d) (r c t d j);have p:(∫ m in (0:O)..t,o (-m) (qc s m))-(∫ m in (0:O)..c,o (-m) (qc s m))=∫ m in c..t,o (-m) (qc s m):=(eq_sub_of_add_eq' z).symm;have x:∫ m in c..t,o (-m) (qc s m)=o (-c) (∫ k in (0:O)..(t-c),o (-k) (qc s (c+k))):=by
  have w:=intervalIntegral.integral_comp_add_left (f:=λ m=>o (-m) (qc s m)) c (a:=0) (b:=t-c);rw[dU,cL] at w;rw[<- w];have y:=(o (-c)).toContinuousLinearMap.intervalIntegral_comp_comm (a:=0) (b:=t-c) (f:=λ k=>o (-k) (qc s (c+k))) (by
    have q:IntervalIntegrable (λ k=>o (-(c+k)) (qc s (c+k))) Y 0 (t-c):=(by have h:=(r c t d j).comp_add_left c;simpa only[e0] using h);have F:IntervalIntegrable (λ k=>o c (o (-(c+k)) (qc s (c+k)))) Y 0 (t-c):=⟨(o c).toContinuousLinearMap.integrable_comp q.1,(o c).toContinuousLinearMap.integrable_comp q.2⟩;have v:(λ k=>o c (o (-(c+k)) (qc s (c+k))))=λ k=>o (-k) (qc s (c+k)):=(by ext k;rw[vh,show c+-(c+k)=-k by ring]);rwa[v] at F)
  change _=(o (-c)).toContinuousLinearMap _;rw[<- y];refine e4 λ k _=>?_;change o (-(c+k)) (qc s (c+k))=o (-c) (o (-k) (qc s (c+k)));rw[vh];congr 1;ring
 calc
  qJ s t
   = o (t-c) (qJ s c)+(qJ s t-o (t-c) (qJ s c)):=by abel
  _=o (t-c) (qJ s c)-G•o t ((∫ m in (0:O)..t,o (-m) (qc s m))-(∫ m in (0:O)..c,o (-m) (qc s m))):=(by rw[M,I,cK,smul_sub];abel)
  _=o (t-c) (qJ s c)-G•o (t-c) (∫ k in (0:O)..(t-c),o (-k) (qc s (c+k))):=(by rw[p,x,vh,(R0:t+-c=t-c)])
def y4 {l:O} (s:LS l) (a t:O):L2R3:=
 qJ s t-o (t-a) (qJ s a)
lemma vm (c:vE) {l:O} (s:LS l) {a t:O} (b:a∈Icc (-l) l) (d:t∈Icc (-l) l) (j:J) (h:O):q1 j h (y4 s a t)=-(G•o (t-a) (∫ σ in (0:O)..(t-a),o (-σ) (q1 j h (qc s (a+σ))))):=by
 unfold y4;have A:=yo c s b d;have p:qJ s t-o (t-a) (qJ s a)=-(G•o (t-a) (∫ f in (0:O)..(t-a),o (-f) (qc s (a+f)))):=(by rw[A];abel);rw[p,map_neg,map_smul,qM];congr 2;have y:(0:O)∈Icc (-l) l:=⟨by linarith[d.1,d.2],by linarith[d.1,d.2]⟩;have g:iO (λ n=>o (-n) (qc s n)) (Icc (-l) l) Y:=ql (qC s);have r:IntervalIntegrable (λ n=>o (-n) (qc s n)) Y a t:=by
  rcases cl a t with w | v
  ·exact (eb w).mpr (g.mono_set (cZ b.1 d.2))
  ·exact ((eb v).mpr (g.mono_set (cZ d.1 b.2))).symm
 have m:IntervalIntegrable (λ f=>o (-f) (qc s (a+f))) Y 0 (t-a):=(by have q:IntervalIntegrable (λ f=>o (-(a+f)) (qc s (a+f))) Y 0 (t-a):=(by have z:=r.comp_add_left a;simpa only[e0] using z);have x:IntervalIntegrable (λ f=>o a (o (-(a+f)) (qc s (a+f)))) Y 0 (t-a):=⟨(o a).toContinuousLinearMap.integrable_comp q.1,(o a).toContinuousLinearMap.integrable_comp q.2⟩;have k:(λ f=>o a (o (-(a+f)) (qc s (a+f))))=λ f=>o (-f) (qc s (a+f)):=(by ext f;rw[vh,show a+-(a+f)=-f by ring]);rwa[k] at x)
 congr 1;rw[<- (q1 j h).intervalIntegral_comp_comm m];refine e4 λ f _=>qM j h (-f) _
def qa {l:O} (s:LS l) (a T:O):O:=
 ∫ b in Icc a T,∫ x:Z,‖s.u b x‖^10
lemma vp (c:vE) {l:O} (s:LS l) {a T:O} (b:-l<=a) (d:a<T) (k:T<=l) (j:J) {h:O} (m:0<h):(∫⁻ τ in Icc a T,(q0 (30/23) (q1 j h (qc s τ)))^(5/3:O))^(3/5:O)<=e (10*(qa s a T)^(2/5:O)) *(∫⁻ τ in Icc a T,(q0 (30/11) (q1 j h (qJ s τ)))^(5:O))^(1/5:O):=by
 have M:0<l:=K;have q:Icc a T ⊆ Icc (-l) l:=cZ b k;have p:iO (λ n=>∫ x:Z,‖s.u n x‖^10) (Icc a T) Y:=s.L10_loc.mono_set q;have v:AM (λ n=>(q0 (30/11) (q1 j h (qJ s n)))^(5/3:O)) (vR (Icc a T)):=(by have E:CO (λ n=>q1 j h (qJ s n)) (Icc a T):=(q1 j h).cn.cC ((qU c s M).mono q);have A:AS (λ n=>q1 j h (qJ s n)) (vR (Icc a T)):=E.aM cS;have C:Mb (λ n=>(q0 (30/11) (A.mk _ n))^(5/3:O)):=(qp (r:=30/11) U A.stronglyMeasurable_mk).pC _;exact C.aE.congr (by filter_upwards[A.ae_eq_mk]with n y;rw[<- y]));have R:∫⁻ n in Icc a T,(q0 (30/23) (q1 j h (qc s n)))^(5/3:O)<=e (10^(5/3:O)) *∫⁻ n in Icc a T,e ((∫ x:Z,‖s.u n x‖^10)^(2/3:O)) *(q0 (30/11) (q1 j h (qJ s n)))^(5/3:O):=by
  rw[<- b2 _ _ am];refine bf cS (B λ n y=>?_);have I:=eL (x1 s (q y) j m) (U: (0:O)<=5/3);refine I.trans_eq ?_;rw[eM _ _,ah,mul_rpow U (c7 (iN λ _=>X) _),<- rpow_mul (iN λ _=>X),
   show (2/5:O)*(5/3)=2/3 by norm_num,
   af,dQ]
 have F:HG (3/2) 3:=(by constructor <;> norm_num);have z:=aY (vR (Icc a T)) F (f:=λ n=>e ((∫ x:Z,‖s.u n x‖^10)^(2/3:O))) (g:=λ n=>(q0 (30/11) (q1 j h (qJ s n)))^(5/3:O)) ((p.aM.aE.pC _).ennreal_ofReal) v;have N:∫⁻ n in Icc a T,(q0 (30/23) (q1 j h (qc s n)))^(5/3:O)<=e (10^(5/3:O)) *((e (qa s a T))^(2/3:O) *(∫⁻ n in Icc a T,(q0 (30/11) (q1 j h (qJ s n)))^(5:O))^(1/3:O)):=by
  refine R.trans (mM' ch (z.trans_eq ?_));congr 1
  ·rw[show (1:O)/(3/2)=2/3 by norm_num]
   congr 1;have w:∫⁻ n in Icc a T,e ((∫ x:Z,‖s.u n x‖^10)^(2/3:O))^(3/2:O)=∫⁻ n in Icc a T,e (∫ x:Z,‖s.u n x‖^10):=(by refine b5 λ n=>?_;rw[ah (c7 (iN λ _=>X) _) U,<- rpow_mul (iN λ _=>X),show (2/3:O)*(3/2)=1 by norm_num,rpow_one])
   rw[w,<- av p (B λ _=>iN λ _=>X)];rfl
  ·congr 1
   refine b5 λ n=>?_;rw[<- aP,show (5/3:O)*3=5 by norm_num]
 have t:0<=qa s a T:=iN λ _=>iN λ _=>X;refine (eL N (U: (0:O)<=3/5)).trans_eq ?_;rw[eM _ _,eM _ _,ah,<- rpow_mul U,show (5/3:O)*(3/5)=1 by norm_num,rpow_one,<- aP,<- aP,
  show (2/3:O)*(3/5)=2/5 by norm_num,
  show (1/3:O)*(3/5)=1/5 by norm_num,
  ah t U,
  <- dQ,<- af U]
lemma qN (c D:O) (f:O->EE):∫⁻ τ in Icc c (c+D),f τ=∫⁻ σ in Icc 0 D,f (c+σ):=by have g:=ed (Y:Me O) c;have d:(λ h=>c+h) ⁻¹' Icc c (c+D)=Icc 0 D:=(by ext h;simp only[d6,mem_Icc];constructor <;> intro ⟨a,b⟩ <;> constructor <;> linarith);rw[<- d,<- g.setLIntegral_comp_preimage_emb (ec c)]
lemma vC (m:vE) {d f:O} {v:O} (q:0<d) (n:0<f) (p:∀(D:O),0<D->∀(F:O -> L2R3),iO F (Icc (-D) D) Y -> (∫⁻ σ in Icc (-D) D,(q0 f (o σ (∫ r in (0:O)..σ,o (-r) (F r))))^d)^(1/d)<=e v*(∫⁻ r in Icc (-D) D,(q0 (30/23) (F r))^(5/3:O))^(3/5:O)) {l:O} (s:LS l) {c T:O} (g:-l<=c) (k:c<T) (t:T<=l) (j:J) (h:O):(∫⁻ τ in Icc c T,(q0 f (q1 j h (y4 s c τ)))^d)^(1/d)<=e v*(∫⁻ τ in Icc c T,(q0 (30/23) (q1 j h (qc s τ)))^(5/3:O))^(3/5:O):=by
 set D:O:=T-c;have hD:0<D:=sub_pos.mpr k;have N:c+D=T:=cL c T;let F:O -> L2R3:=(Icc 0 D).indicator (λ σ=>q1 j h (qc s (c+σ)));have A:iO F (Icc (-D) D) Y:=(by have h6:Icc c T ⊆ Icc (-l) l:=cZ g t;have h1:iO (λ τ=>q1 j h (qc s τ)) (Icc c T) Y:=(show iO (λ τ=>q1 j h (qc s τ)) (Icc (-l) l) Y from (q1 j h).integrable_comp (qC s)).mono_set h6;have h2:iO (λ σ=>q1 j h (qc s (c+σ))) (Icc 0 D) Y:=(by have hb:=ed (Y:Me O) c;have h8:(λ σ=>c+σ) ⁻¹' Icc c T=Icc 0 D:=(by ext σ;simp only[d6,mem_Icc,D];constructor <;> intro ⟨a,b⟩ <;> constructor <;> linarith);rw[<- h8];exact (hb.integrableOn_comp_preimage (ec c)).mpr h1);exact ((bG cS).mpr h2).iO);have z:=p D hD F A;have ha:∫⁻ τ in Icc c T,(q0 f (q1 j h (y4 s c τ)))^d<=∫⁻ σ in Icc (-D) D,(q0 f (o σ (∫ r in (0:O)..σ,o (-r) (F r))))^d:=by
  rw[<- N,qN];refine (bf cS (B λ σ hσ=>?_)).trans (b4 (cZ K ch));have h5:c+σ∈Icc (-l) l:=⟨by linarith[hσ.1],by linarith[hσ.2]⟩;have w:c∈Icc (-l) l:=⟨g,K⟩;rw[vm m s w h5 j h,cP];have y:-(G•o σ (∫ r in (0:O)..σ,o (-r) (q1 j h (qc s (c+r)))))=(-G)•o σ (∫ r in (0:O)..σ,o (-r) (q1 j h (qc s (c+r)))):=by simp
  rw[y,wv n,norm_neg,bP,show e 1=1 from aQ,dX];have M:∫ r in (0:O)..σ,o (-r) (q1 j h (qc s (c+r)))=∫ r in (0:O)..σ,o (-r) (F r):=(by refine e4 λ r I=>?_;rw[uIcc_of_le hσ.1] at I;have S:r∈Icc 0 D:=⟨I.1,I.2.trans hσ.2⟩;simp only[F,indicator_of_mem S]);rw[M]
 have h7:∫⁻ r in Icc (-D) D,(q0 (30/23) (F r))^(5/3:O)=∫⁻ τ in Icc c T,(q0 (30/23) (q1 j h (qc s τ)))^(5/3:O):=(by rw[<- N,qN];have R:Icc (-D) D=Ico (-D) 0 ∪ Icc 0 D:=(Ico_union_Icc_eq_Icc K hD.le).symm;have h3:Disjoint (Ico (-D) 0) (Icc 0 D):=disjoint_left.mpr λ x h1 h2=>not_lt.mpr h2.1 h1.2;rw[R,lintegral_union cS h3];have h0:∫⁻ r in Ico (-D) 0,(q0 (30/23) (F r))^(5/3:O)=0:=(by have E:Ico (-D) 0 ⊆ Icc (-D) D:=λ r I=>⟨I.1,I.2.le.trans hD.le⟩;have C:=(A.mono_set E).aM;have h4:AM (λ r=>(q0 (30/23) (F r))^(5/3:O)) (vR (Ico (-D) 0)):=((qp (r:=30/23) U C.stronglyMeasurable_mk).pC (5/3:O)).aE.congr (by filter_upwards[C.ae_eq_mk]with r I;rw[<- I]);rw[bb h4];filter_upwards[d8 measurableSet_Ico]with r I;have h9:r∉Icc 0 D:=λ hm=>not_lt.mpr hm.1 I.2;simp only[dz,F,indicator_of_notMem h9];have hc:q0 (30/23) (0:L2R3)=0:=(by unfold q0 qo;have:∫⁻ x:Z,e (‖((0:L2R3):Q) x‖^(30/23:O))=0:=(by rw[bb ((lA _).norm.aE.pC _ |>.ennreal_ofReal)];filter_upwards[Lp.coeFn_zero V 2 (Y:Me Z)]with x hx;simp only[dz,hx,nZ,aN (U: (30/23:O)≠0),an]);rw[this,er U]);rw[hc,er U]);rw[h0,dV];refine bg cS λ r I=>?_;simp only[F,indicator_of_mem I]);rw[h7] at z;exact (eL ha X).trans z
lemma vN (d:vE) {q₁ r₁ n m C:O} (z:0<q₁) (w:0<r₁) (k:0<n) (g:0 < m) (q:0<C) (A:∀(D:O),0<D->∀(f:L2R3),(∫⁻ σ in Icc (-D) D,(q0 (30/11) (o σ f))^(5:O))^(1/5:O)<=e n*e ‖f‖) (y:∀(D:O),0<D->∀(F:O -> L2R3),iO F (Icc (-D) D) vl -> (∫⁻ σ in Icc (-D) D,(q0 (30/11) (o σ (∫ r in (0:O)..σ,o (-r) (F r))))^(5:O))^(1/5:O)<=e m*(∫⁻ r in Icc (-D) D,(q0 (30/23) (F r))^(5/3:O))^(3/5:O)) (x:∀(D:O),0<D->∀(F:O -> L2R3),iO F (Icc (-D) D) vl -> (∫⁻ σ in Icc (-D) D,(q0 r₁ (o σ (∫ r in (0:O)..σ,o (-r) (F r))))^q₁)^(1/q₁)<=e C*(∫⁻ r in Icc (-D) D,(q0 (30/23) (F r))^(5/3:O))^(3/5:O)) {l:O} (s:LS l) {a T:O} (b:-l<=a) (c:a<T) (t:T<=l) (v:qa s a T<=(1/(20*m))^(5/2:O)) (j:J) {h:O} (E:0<h) (p:‖q1 j h (qJ s a)‖<=(2*NLSCritical.energy (s.u a))^(1/2:O)):(∫⁻ τ in Icc a T,(q0 r₁ (q1 j h (y4 s a τ)))^q₁)^(1/q₁)<=e (20*C*n*(2*NLSCritical.energy (s.u a))^(1/2:O)*(qa s a T)^(2/5:O)):=by
 have hl:0<l:=K;have h7:0<=NLSCritical.energy (s.u a):=iN λ _=>aD (mN U (di λ _ _=>sN _)) p0;set δ:O:=(1/(20*m))^(5/2:O);set D:O:=T-a;have hD:0<D:=sub_pos.mpr c;set X:EE:=(∫⁻ I in Icc a T,(q0 (30/11) (q1 j h (qJ s I)))^(5:O))^(1/5:O);set Y:EE:=(∫⁻ I in Icc a T,(q0 (30/23) (q1 j h (qc s I)))^(5/3:O))^(3/5:O);have M:X<⊤:=ci (eL (b4 (cZ b t)) U) (xc s hl ch j E);have S:Y<=e (10*(qa s a T)^(2/5:O))*X:=vp d s b c t j E;have h5:0<=qa s a T:=iN λ _=>iN λ _=>p0;have h8:Y<=e (10*δ^(2/5:O))*X:=S.trans (mM' (ai (aw (rpow_le_rpow h5 v U) U)) ch);have h6:10*m*δ^(2/5:O)=1/2:=by
  dsimp only[δ];rw[<- rpow_mul p0,show (5/2:O)*(2/5)=1 by norm_num,rpow_one]
  field_simp[g.ne'];ring
 have h3:X<=(∫⁻ I in Icc a T,(q0 (30/11) (o (I-a) (q1 j h (qJ s a))))^(5:O))^(1/5:O) +(∫⁻ I in Icc a T,(q0 (30/11) (q1 j h (y4 s a I)))^(5:O))^(1/5:O):=(by have hd:∀I:O,q0 (30/11) (q1 j h (qJ s I))<=q0 (30/11) (o (I-a) (q1 j h (qJ s a))) +q0 (30/11) (q1 j h (y4 s a I)):=λ I=>(by have hg:q1 j h (qJ s I)=o (I-a) (q1 j h (qJ s a))+q1 j h (y4 s a I):=(by unfold y4;rw[cK,qM];abel);rw[hg];exact vn U _ _);have hf:AM (λ I=>q0 (30/11) (o (I-a) (q1 j h (qJ s a)))) (vR (Icc a T)):=(qp U ((qm _).comp (ds.sub H)).stronglyMeasurable).aE;have he:AM (λ I=>q0 (30/11) (q1 j h (y4 s a I))) (vR (Icc a T)):=(by have hc:CO (λ I=>q1 j h (y4 s a I)) (Icc a T):=(q1 j h).cn.cC (((qU d s hl).mono (cZ b t)).sub ((qm _).comp (ds.sub H)).cO);have h9:AS (λ I=>q1 j h (y4 s a I)) (vR (Icc a T)):=hc.aM cS;exact (qp (r:=30/11) U h9.stronglyMeasurable_mk).aE.congr (by filter_upwards[h9.ae_eq_mk]with I ha;rw[<- ha]));exact (eL (bf cS (B λ I _=>eL (hd I) U)) U).trans (aZ hf he U));have R:(∫⁻ I in Icc a T,(q0 (30/11) (o (I-a) (q1 j h (qJ s a))))^(5:O))^(1/5:O)<=e (n*(2*NLSCritical.energy (s.u a))^(1/2:O)):=(by have hb:∫⁻ I in Icc a T,(q0 (30/11) (o (I-a) (q1 j h (qJ s a))))^(5:O)<=∫⁻ σ in Icc (-D) D,(q0 (30/11) (o σ (q1 j h (qJ s a))))^(5:O):=(by rw[<- cL a T,qN];simp only[cP];exact b4 (cZ K ch));refine ((eL hb U).trans (A D hD _)).trans ?_;rw[<- af k.le];exact ai (aw p k.le));have N:(∫⁻ I in Icc a T,(q0 (30/11) (q1 j h (y4 s a I)))^(5:O))^(1/5:O)<=e (1/2)*X:=by
  refine (vC d U U y s b c t j h).trans ?_;refine (mM' ch h8).trans ?_;rw[<- dQ,<- af g.le,
   show m*(10*δ^(2/5:O))=10*m*δ^(2/5:O) by ring,h6]
 have h4:X<=e (n*(2*NLSCritical.energy (s.u a))^(1/2:O))+e (1/2)*X:=h3.trans (bJ R N);have h1:X<=e (2*n*(2*NLSCritical.energy (s.u a))^(1/2:O)):=(by have h0:e (n*(2*NLSCritical.energy (s.u a))^(1/2:O))+e (1/2)*X≠⊤:=ENNReal.add_ne_top.mpr ⟨am,ENNReal.mul_ne_top am M.ne⟩;have h2:=eTm h0 h4;rw[ENNReal.toReal_add am (ENNReal.mul_ne_top am M.ne),toReal_mul,toReal_ofReal p0,toReal_ofReal U] at h2;rw[<- ap M.ne];exact ai K);refine (vC d z w x s b c t j h).trans ?_;refine (mM' ch (S.trans (mM' ch h1))).trans ?_;rw[<- dQ,<- af q.le,<- af p0];refine ai (ck ?_);ring
def vL {l:O} (s:LS l) (a:O) (b:SW Z V) (c:O) (x:Z):V:=
 s.u c x-q4 b (c-a) x
lemma wD (g:vE) {l:O} (s:LS l) {b T:O} (d:-l<=b) (q:b<T) (t:T<=l) (c:SW Z V) (k:s.u b=c) (j:J) {B:O} (p:0<=B) (m:∀{h:O},0<h -> (∫⁻ τ in Icc b T,(q0 (30/13) (q1 j h (y4 s b τ)))^(10:O))^(1/10:O)<=e B):∫⁻ τ in Icc b T,(∫⁻ x:Z,e (‖fderiv O (vL s b c τ) x (W j 1)‖^(30/13:O)))^(13/3:O)<=e (B^10):=by
 have hl:0<l:=K;have M:Icc b T ⊆ Icc (-l) l:=cZ d t;have C:b∈Icc (-l) l:=⟨d,K⟩;have ha:qJ s b=c.toLp 2 Y:=(by apply bn;filter_upwards[qX s C,dH c 2 Y]with x h1 h2;rw[h1,k,h2]);have h0:∀τ∈Icc b T,((y4 s b τ:L2R3):Q) =ᵐ[Y] vL s b c τ:=λ τ E=>(by unfold y4 vL;filter_upwards[ei (qJ s τ) (o (τ - b) (qJ s b)),qX s (M E),ha ▸ qH c (τ - b)]with x h1 h2 h3;simp only[dy] at h1;rw[h1,h2,h3]);let w:ℕ->O:=λ n=>1/((n:O)+1);have y:∀n:ℕ,0<w n:=λ n=>(by dsimp only[w];positivity);have v:Tendsto w atTop (𝓝[>] 0):=tNW _ ew (oF λ n=>y n);have h4:∀τ∈Icc b T,(∫⁻ x:Z,e (‖fderiv O (vL s b c τ) x (W j 1)‖^(30/13:O)))^(13/3:O)<=atTop.liminf (λ n:ℕ=>(q0 (30/13) (q1 j (w n) (y4 s b τ)))^(10:O)):=(by intro τ E;obtain ⟨f,hf⟩:=s.schwartz τ (M E);have A:CD O 1 (vL s b c τ):=(by unfold vL;rw[hf];exact (f.smooth 1).sub ((v5 c (τ - b)).of_le U));have F:∫⁻ x:Z,e (‖fderiv O (vL s b c τ) x (W j 1)‖^(30/13:O))<=atTop.liminf (λ n:ℕ=>qo (30/13) (q1 j (w n) (y4 s b τ))):=(by have h6:∀n:ℕ,qo (30/13) (q1 j (w n) (y4 s b τ))=∫⁻ x:Z,e (‖(((w n)⁻¹:O):V)*(vL s b c τ (x+w n•W j 1)-vL s b c τ x)‖^(30/13:O)):=λ n=>v0 (qs j (w n) (h0 τ E));simp_rw[h6];have R:∀x:Z,e (‖fderiv O (vL s b c τ) x (W j 1)‖^(30/13:O))=atTop.liminf (λ n:ℕ=>e (‖(((w n)⁻¹:O):V)*(vL s b c τ (x+w n•W j 1)-vL s b c τ x)‖^(30/13:O))):=λ x=>(by have h9:HD (λ r:O=>vL s b c τ (x+r•W j 1)) (fderiv O (vL s b c τ) x (W j 1)) 0:=(by have h5:HD (λ r:O=>x+r•W j 1) (W j 1) 0:=(by simpa using (eB (0:O)).smul_const (W j 1) |>.const_add x);have hb:HasFDerivAt (vL s b c τ) (fderiv O (vL s b c τ) x) (x+(0:O)•W j 1):=(by rw[cG,dU];exact (A.df one_ne_zero x).hasFDerivAt);exact hb.comp_hasDerivAt 0 h5);have S:Tendsto (λ n:ℕ=>(((w n)⁻¹:O):V)*(vL s b c τ (x+w n•W j 1)-vL s b c τ x)) atTop (𝓝 (fderiv O (vL s b c τ) x (W j 1))):=(by refine (h9.tendsto_slope_zero_right.comp v).congr λ n=>?_;simp only[eE,dV,cG,dU,bQ]);have hc:Continuous (λ z:V=>e (‖z‖^(30/13:O))):=al.comp (cN.rpow_const λ _=>Or.inr U);exact ((hc.tendsto _).comp S).liminf_eq.symm);simp_rw[R];refine bd λ n=>?_;exact (al.comp (((H.mul ((A.cn.comp (ds.add H)).sub A.cn)).norm).rpow_const λ _=>Or.inr U)).measurable);refine (eL F (U: (0:O)<=13/3)).trans_eq ?_;have hc:Continuous (λ a:EE=>a^(13/3:O)):=aW;rw[mML (f:=λ a:EE=>a^(13/3:O)) (λ _ _ hab=>eL hab U) _ hc.continuousAt];congr 1;ext n;unfold q0;rw[<- aP];norm_num);have N:∀n:ℕ,AM (λ τ=>(q0 (30/13) (q1 j (w n) (y4 s b τ)))^(10:O)) (vR (Icc b T)):=λ n=>(by have h7:CO (λ τ=>q1 j (w n) (y4 s b τ)) (Icc b T):=(q1 j (w n)).cn.cC (((qU g s hl).mono M).sub ((qm _).comp (ds.sub H)).cO);have h8:AS (λ τ=>q1 j (w n) (y4 s b τ)) (vR (Icc b T)):=h7.aM cS;exact ((qp (r:=30/13) U h8.stronglyMeasurable_mk).pC (10:O)).aE.congr (by filter_upwards[h8.ae_eq_mk]with τ E;rw[<- E]));have I:∫⁻ τ in Icc b T,(∫⁻ x:Z,e (‖fderiv O (vL s b c τ) x (W j 1)‖^(30/13:O)))^(13/3:O)<=atTop.liminf (λ n:ℕ=>∫⁻ τ in Icc b T,(q0 (30/13) (q1 j (w n) (y4 s b τ)))^(10:O)):=(bf cS (oF h4)).trans (lintegral_liminf_le' N);refine I.trans (fLF (oF λ n=>?_).frequently);have h1:=eL (m (y n)) (U: (0:O)<=10);rw[<- aP,show (1/10:O)*10=1 by norm_num,eR1',ah p U,show (10:O)=(10:ℕ) by norm_num,rpow_natCast] at h1
 exact h1
lemma w6 (a:SW Z V) (j:J) (b:O) (x:Z):fderiv O (q4 a b) x (W j 1)=q8 a j b x:=by have c:HD (λ r:O=>x+r•W j 1) (W j 1) 0:=(by simpa using (eB (0:O)).smul_const (W j 1) |>.const_add x);have f:HasFDerivAt (q4 a b) (fderiv O (q4 a b) x) (x+(0:O)•W j 1):=(by rw[cG,dU];exact ((v5 a b).df U x).hasFDerivAt);have d:HD (λ r:O=>q4 a b (x+r•W j 1)) (fderiv O (q4 a b) x (W j 1)) 0:=(by simpa only[eF] using f.comp_hasDerivAt 0 c);exact d.unique (v8 a j b x)
lemma wJ (a:SW Z V) (b:O) (x:Z):q4 a b x=FourierTransform.fourierInv (λ ξ=>cE ((-(4*pI^2*b*‖ξ‖^2):O)*G) *FourierTransform.fourier (a:Q) ξ) x:=by rw[c5];unfold q4 q5;refine bq (B λ ξ=>?_);rfl
open scoped Laplacian ContDiff
lemma xH {l:O} (s:LS l) {b:O} (d:b∈Icc (-l) l) (a:SW Z V) (c:s.u b=a) (j:J) {h:O} (g:0<h):‖q1 j h (qJ s b)‖<=(2*NLSCritical.energy (s.u b))^(1/2:O):=by
 have n:∫ x:Z,‖fderiv O (a:Q) x (W j 1)‖^2<=2*NLSCritical.energy (s.u b):=(by unfold NLSCritical.energy;rw[c];have m:∀k:J,D (λ x:Z=>‖fderiv O (a:Q) x (W k 1)‖^2) Y:=λ k=>((dL O Z V (W k 1) (dJ O Z V a)).memLp 2 Y).norm.integrable_sq;have p:D (λ x:Z=>(1/2:O)*(∑k:J,‖fderiv O (a:Q) x (W k 1)‖^2) +(1/6:O)*‖(a:Q) x‖^6) Y:=((bE _ λ k _=>m k).const_mul _).add (((a.memLp 6 Y).integrable_norm_pow U).const_mul _);have w:(1/2:O)*∫ x:Z,‖fderiv O (a:Q) x (W j 1)‖^2<=∫ x:Z,((1/2:O)*(∑k:J,‖fderiv O (a:Q) x (W k 1)‖^2)+(1/6:O)*‖(a:Q) x‖^6):=(by rw[<- bz];refine br ((m j).const_mul _) p λ x=>?_;have t:=dd (f:=λ k:J=>‖fderiv O (a:Q) x (W k 1)‖^2) (λ _ _=>sN _) (f1 j);have h6:0<=(1/6:O)*‖(a:Q) x‖^6:=X;linarith);linarith);have q:qJ s b=a.toLp 2 Y:=(by apply bn;filter_upwards[qX s d,dH a 2 Y]with x z y;rw[z,c,y]);rw[q];have r:=(vT a j g).trans n;have v:=rpow_le_rpow (sN _) r (U: (0:O)<=1/2);rwa[<- rpow_natCast ‖q1 j h (a.toLp 2 Y)‖ 2,<- rpow_mul (P _),
  show (2:ℕ)*(1/2:O)=1 by norm_num,rpow_one] at v
lemma v6 {l:O} (s:LS l) {a b:O} (c:a<=b):qa s a b=∫ τ in a..b,∫ x:Z,‖s.u τ x‖^10:=by unfold qa;rw[e2 c,e1]
lemma vV {l:O} (s:LS l) {a b:O} (f:-l<=a) (c:a<=b) (d:b<=l):CO (λ t=>qa s a t) (Icc a b):=by have j:iO (λ h=>∫ x:Z,‖s.u h x‖^10) (Icc a b) Y:=s.L10_loc.mono_set (cZ f d);have g:CO (λ t=>∫ h in a..t,∫ x:Z,‖s.u h x‖^10) (Icc a b):=(by simpa[uIcc_of_le c] using intervalIntegral.continuousOn_primitive_interval (a:=a) (b:=b) (by rwa[uIcc_of_le c]));exact g.congr λ t ht=>v6 s ht.1
lemma xU {l:O} (s:LS l) {a c b:O} (h:-l<=a) (f:a<=c) (d:c<=b) (g:b<=l):qa s a b=qa s a c+qa s c b:=by rw[v6 s (f.trans d),v6 s f,v6 s d];have m:IntervalIntegrable (λ j=>∫ x:Z,‖s.u j x‖^10) Y a c:=(by rw[eb f];exact s.L10_loc.mono_set (cZ h (d.trans g)));have k:IntervalIntegrable (λ j=>∫ x:Z,‖s.u j x‖^10) Y c b:=(by rw[eb d];exact s.L10_loc.mono_set (cZ (h.trans f) g));exact (e6 m k).symm
open scoped ContDiff in
lemma xa:HT (λ r:O=>cE ((r:V)*G)):=by
 have b:CD O ∞ (λ r:O=>cE ((r:V)*G)):=Complex.contDiff_exp.comp (aa.contDiff.mul dC);refine ⟨b,λ n=>⟨0,1,λ r=>?_⟩⟩;rw[pow_zero,dW,norm_iteratedFDeriv_eq_norm_iteratedDeriv];have a:∀k:ℕ,iteratedDeriv k (λ s:O=>cE ((s:V)*G))=λ s:O=>G^k*cE ((s:V)*G):=by
  intro k;induction k with
  | zero=>ext s;simp
  | succ k ih=>
   ext s;rw[iteratedDeriv_succ,ih];have c:HD (λ x:O=>G^k*cE ((x:V)*G)) (G^k*(cE ((s:V)*G)*G)) s:=(by have d:HD (λ x:O=>cE ((x:V)*G)) (cE ((s:V)*G)*G) s:=(by simpa[dX] using ((aa.hasDerivAt (x:=s)).mul_const G).cexp);exact d.const_mul (G^k));rw[c.deriv];ring
 rw[a n,nM,nP,bP,one_pow,dX,Complex.norm_exp_ofReal_mul_I]
lemma v1 (t:O):HT (q5 t):=by have a:∀j:J,HT (λ b:Z=>b j):=λ j=>(EuclideanSpace.proj j).hasTemperateGrowth;have c:HT (λ b:Z=>‖b‖^2):=(by have f:(λ b:Z=>‖b‖^2)=λ b=>∑j:J,b j*b j:=(by ext b;rw[EuclideanSpace.norm_sq_eq];refine dc rfl λ j _=>?_;rw[c6,cc,sq]);rw[f];exact Function.HasTemperateGrowth.sum λ j _=>(a j).mul (a j));have d:HT (λ b:Z=>-(4*π^2*t*‖b‖^2)):=((Function.HasTemperateGrowth.const (4*π^2*t)).mul c).neg;exact xa.comp d
lemma ve (a:SW Z V) (t:O):∃ψ:SW Z V,∀z:Z,(ψ:Q) z=q4 a t z:=by let b:SW Z V:=SchwartzMap.smulLeftCLM V (q5 t) (FourierTransform.fourier a);refine ⟨FourierTransform.fourierInv b,λ z=>?_⟩;rw[sFI,wJ];have d:(b:Q)=λ c=>q5 t c*FourierTransform.fourier (a:Q) c:=(by ext c;dsimp only[b];rw[sSL (v1 t) (FourierTransform.fourier a) c,dP,dG]);rw[d];rfl
end DifferenceQuotientBootstrap
end
end H3N
namespace H4E
noncomputable section
open OMA.CA
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
def e3 (j:J):Z:=W j (1:O)
def pd (j:J) (f:Z->O) (x:Z):O:=fderiv O f x (e3 j)
def q9 (j:J) (f:Q) (x:Z):V:=fderiv O f x (e3 j)
lemma yp (j:J):‖e3 j‖=1:=by simp[e3,PiLp.norm_single]
lemma qb {F:Type*} [a9 F] [NormedSpace O F] {f:Z->F} (a:HC f) (v:Z):HC (λ x=>fderiv O f x v):=
 (a.fderiv O).comp_left (g:=λ L:Z →L[O] F=>L v) rfl
lemma q6 {F:Type*} [a9 F] [NormedSpace O F] {f:Z->F} (a:CD O ∞ f) (v:Z):CD O ∞ (λ x=>fderiv O f x v):=
 (a.fderiv_right (m:=∞) (by simp)).clm_apply dC
lemma yy (j:J) {f:Q} {x:Z} (a:DA O f x):pd j (λ y=>(f y).re) x=(q9 j f x).re:=by have h:HasFDerivAt (λ y=>(f y).re) (ac.comp (fderiv O f x)) x:=ac.hasFDerivAt.comp x a.hasFDerivAt;change fderiv O (λ y=>(f y).re) x (e3 j)=(fderiv O f x (e3 j)).re;rw[h.fderiv];rfl
lemma yz (j:J) {f:Q} {x:Z} (a:DA O f x):pd j (λ y=>(f y).im) x=(q9 j f x).im:=by have h:HasFDerivAt (λ y=>(f y).im) (ad.comp (fderiv O f x)) x:=ad.hasFDerivAt.comp x a.hasFDerivAt;change fderiv O (λ y=>(f y).im) x (e3 j)=(fderiv O f x (e3 j)).im;rw[h.fderiv];rfl
lemma wh (j:J) {a:Z->O} {f:Q} {x:Z} (c:DA O a x) (b:DA O f x):q9 j (λ y=>(a y:V)*f y) x=(pd j a x:V)*f x+(a x:V)*q9 j f x:=by have d:HasFDerivAt (λ y=>(a y:V)) (aa.comp (fderiv O a x)) x:=aa.hasFDerivAt.comp x c.hasFDerivAt;have h:HasFDerivAt (λ y=>(a y:V)*f y) ((a x:V)•fderiv O f x+f x•(aa.comp (fderiv O a x))) x:=d.mul b.hasFDerivAt;change fderiv O (λ y=>(a y:V)*f y) x (e3 j)=_;rw[h.fderiv];simp only[add_apply,smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,dP];change (a x:V)*q9 j f x+f x*(pd j a x:V)=_;ring
lemma xQ {u:Q} (a:CD O 2 u) (x:Z):Δ u x=∑j:J,q9 j (q9 j u) x:=by have d:=eo (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (J) O)) x;rw[d];refine dc rfl λ j _=>?_;rw[EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply];have b:CD O 1 (fderiv O u):=a.fderiv_right (m:=1) U;have c:fderiv O (λ y=>fderiv O u y (e3 j)) x=(ContinuousLinearMap.apply O V (e3 j)).comp (fderiv O (fderiv O u) x):=((ContinuousLinearMap.apply O V (e3 j)).hasFDerivAt.comp x (b.df (by simp) x).hasFDerivAt).fderiv;change fderiv O (fderiv O u) x (e3 j) (e3 j)=fderiv O (λ y=>fderiv O u y (e3 j)) x (e3 j);rw[c];rfl
lemma yw {g f:Z->O} (h:CD O 1 g) (d:HC g) (k:CD O 1 f) (j:J) (c:Z):∫ s:O,g (c+s•e3 j)*pd j f (c+s•e3 j)=- ∫ s:O,pd j g (c+s•e3 j)*f (c+s•e3 j):=by
 have v:Continuous (pd j g):=(h.continuous_fderiv (by simp)).clm_apply H;have w:Continuous (pd j f):=(k.continuous_fderiv (by simp)).clm_apply H;have t:HC (pd j g):=qb d (e3 j);have p:∀s:O,HD (λ r:O=>c+r•e3 j) (e3 j) s:=λ s=>(by simpa using (eB s).smul_const (e3 j) |>.const_add c);have m:Continuous (λ s:O=>c+s•e3 j):=H.add (ds.smul H);have n:∀{y:Z->O},HC y -> HC (λ s:O=>y (c+s•e3 j)):=by
  intro y A;obtain ⟨R,I⟩:=A.isBounded.subset_closedBall (0:Z);refine eA (ez (a:=-(max R 0+‖c‖)) (b:=max R 0+‖c‖)) ?_;intro s F;have z:c+s•e3 j∈tsupport y:=subset_tsupport y F;have C:‖c+s•e3 j‖<=R:=(by simpa[d3,d5] using I z);have E:|s|<=‖c+s•e3 j‖+‖c‖:=by
   have M:|s|=‖s•e3 j‖:=by rw[dO,c6,yp,dW]
   calc
    |s|=‖s•e3 j‖:=M
    _=‖(c+s•e3 j)-c‖:=by congr 1;abel
    _<=‖c+s•e3 j‖+‖c‖:=bM _ _
  exact abs_le.mp (by linarith[cm R 0])
 have q:=n d;have x:=n t;exact iMD' (λ s _=>(h.df (by simp) _).hasFDerivAt.comp_hasDerivAt s (p s)) (λ s _=>(k.df (by simp) _).hasFDerivAt.comp_hasDerivAt s (p s)) (((h.cn.comp m).mul (w.comp m)).iC q.mul_right) (((v.comp m).mul (k.cn.comp m)).iC x.mul_right) (((h.cn.comp m).mul (k.cn.comp m)).iC q.mul_right)
lemma xR {g f:Z->O} (b:CD O 1 g) (a:HC g) (c:CD O 1 f) (j:J):∫ x:Z,g x*pd j f x=- ∫ x:Z,pd j g x*f x:=by
 have t:Continuous (pd j g):=(b.continuous_fderiv (by simp)).clm_apply H;have v:Continuous (pd j f):=(c.continuous_fderiv (by simp)).clm_apply H;have r:HC (pd j g):=qb a (e3 j);have q:D (λ x:Z=>g x*pd j f x) Y:=(b.cn.mul v).iC a.mul_right;have n:D (λ x:Z=>pd j g x*f x) Y:=(t.mul c.cn).iC r.mul_right;let d:Z ≃ᵐ O × (Fin 2->O):=(MeasurableEquiv.toLp 2 (J->O)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:J=>O) j);have w:MeasurePreserving d (Y:Me Z) ((Y:Me O).prod Y):=(eVP (J)).trans (volume_preserving_piFinSuccAbove (λ _:J=>O) j);have h:∀(F:Z->O),D F Y -> ∫ x:Z,F x=∫ y:Fin 2->O,∫ s:O,F (d.symm (s,y)):=λ F hF=>(by rw[<- w.symm.integral_comp d.symm.measurableEmbedding F];have z:D (λ p:O × (Fin 2->O)=>F (d.symm p)) (volume.prod Y):=(w.symm.integrable_comp_emb d.symm.measurableEmbedding).mpr hF;rw[integral_prod_symm _ z]);rw[h _ q,h _ n,<- integral_neg];refine bq (B λ y=>?_);have m:∀s:O,d.symm (s,y)=d.symm (0,y)+s•e3 j:=λ s=>by
  ext i;dsimp only[d,MeasurableEquiv.trans_symm,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_symm,MeasurableEquiv.coe_toLp,MeasurableEquiv.piFinSuccAbove_symm_apply];simp only[WithLp.ofLp_add,WithLp.ofLp_smul,dx,dA,dP]
  by_cases hij:i=j
  ·subst hij;simp[e3]
  ·obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij
   simp[e3,Fin.succAbove_ne]
 have C:∫ s:O,g (d.symm (s,y))*pd j f (d.symm (s,y))=∫ s:O,g (d.symm (0,y)+s•e3 j)*pd j f (d.symm (0,y)+s•e3 j):=bq (B λ s=>by dsimp only;rw[m s]);have A:∫ s:O,pd j g (d.symm (s,y))*f (d.symm (s,y))=∫ s:O,pd j g (d.symm (0,y)+s•e3 j)*f (d.symm (0,y)+s•e3 j):=bq (B λ s=>by dsimp only;rw[m s]);dsimp only;rw[C,A];exact yw b a c j (d.symm (0,y))
lemma wx {g f:Q} (b:CD O 1 g) (a:HC g) (c:CD O 1 f) (j:J):∫ x:Z,(g x*q9 j f x).re=- ∫ x:Z,(q9 j g x*f x).re:=by have k:CD O 1 (λ x=>(g x).re):=ac.contDiff.comp b;have m:CD O 1 (λ x=>(g x).im):=ad.contDiff.comp b;have n:CD O 1 (λ x=>(f x).re):=ac.contDiff.comp c;have p:CD O 1 (λ x=>(f x).im):=ad.contDiff.comp c;have d:HC (λ x=>(g x).re):=a.comp_left rfl;have h:HC (λ x=>(g x).im):=a.comp_left rfl;have q:Continuous (pd j (λ x=>(g x).re)):=(k.continuous_fderiv (by simp)).clm_apply H;have r:Continuous (pd j (λ x=>(g x).im)):=(m.continuous_fderiv (by simp)).clm_apply H;have s:Continuous (pd j (λ x=>(f x).re)):=(n.continuous_fderiv (by simp)).clm_apply H;have t:Continuous (pd j (λ x=>(f x).im)):=(p.continuous_fderiv (by simp)).clm_apply H;have I:=xR k d n j;have F:=xR m h p j;have A:D (λ x:Z=>(g x).re*pd j (λ y=>(f y).re) x) Y:=(k.cn.mul s).iC d.mul_right;have z:D (λ x:Z=>(g x).im*pd j (λ y=>(f y).im) x) Y:=(m.cn.mul t).iC h.mul_right;have w:D (λ x:Z=>pd j (λ y=>(g y).re) x*(f x).re) Y:=(q.mul n.cn).iC (qb d (e3 j)).mul_right;have v:D (λ x:Z=>pd j (λ y=>(g y).im) x*(f x).im) Y:=(r.mul p.cn).iC (qb h (e3 j)).mul_right;have E:(λ x:Z=>(g x*q9 j f x).re)=λ x=>(g x).re*pd j (λ y=>(f y).re) x-(g x).im*pd j (λ y=>(f y).im) x:=(by ext x;rw[bY,yy j (c.df (by simp) x),yz j (c.df (by simp) x)]);have C:(λ x:Z=>(q9 j g x*f x).re)=λ x=>pd j (λ y=>(g y).re) x*(f x).re-pd j (λ y=>(g y).im) x*(f x).im:=(by ext x;rw[bY,yy j (b.df (by simp) x),yz j (b.df (by simp) x)]);rw[E,C,bB A z,bB w v,I,F];ring
def qh:ContDiffBump (0:Z) where
 rIn:=1
 rOut:=2
 rIn_pos:=eG
 rIn_lt_rOut:=U
def q2 (R:O) (x:Z):O:=
 qh (R⁻¹•x)
lemma qd (R:O):CD O ∞ (q2 R):=
 (qh.contDiff (n:=(⊤:ℕ∞))).comp (dI.const_smul R⁻¹)
lemma qx (R:O) (x:Z):0<=q2 R x:=qh.nonneg
lemma qy (R:O) (x:Z):q2 R x<=1:=qh.le_one
lemma qF {R:O} (a:0<R) {x:Z} (b:‖x‖<=R):q2 R x=1:=by apply qh.one_of_mem_closedBall;simp only[qh,d3,d5,dO,c6,abs_inv,ca a,inv_mul_le_iff₀ a,dW];exact b
lemma qv {R:O} (a:0<R) {x:Z} (hx:2*R<=‖x‖):q2 R x=0:=by apply qh.zero_of_le_dist;simp only[qh,d5,dO,c6,abs_inv,ca a,le_inv_mul_iff₀ a];linarith
lemma qE {R:O} (a:0<R):HC (q2 R):=by
 refine eA (ey (0:Z) (2*R)) ?_;intro x b;simp only[d3,d5]
 by_contra hgt;push Not at hgt
 exact b (qv a hgt.le)
lemma yn {R:O} (j:J) (x:Z):pd j (q2 R) x=R⁻¹*pd j qh (R⁻¹•x):=by have c:HasFDerivAt (λ y:Z=>R⁻¹•y) (R⁻¹•ContinuousLinearMap.id O Z) x:=(hasFDerivAt_id x).const_smul R⁻¹;have b:HasFDerivAt qh (fderiv O qh (R⁻¹•x)) (R⁻¹•x):=((qh.contDiff (n:=(⊤:ℕ∞))).df (by simp) _).hasFDerivAt;have a:fderiv O (λ y:Z=>qh (R⁻¹•y)) x=(fderiv O qh (R⁻¹•x)).comp (R⁻¹•ContinuousLinearMap.id O Z):=(b.comp x c).fderiv;change fderiv O (λ y=>qh (R⁻¹•y)) x (e3 j)=_;rw[a];simp[pd,dP]
lemma x2:∃M:O,0<M/\∀(R:O),0<R->∀(j:J) (x:Z),|pd j (q2 R) x|<=M/R:=by
 have d:CD O ∞ qh:=qh.contDiff (n:=(⊤:ℕ∞));have f:∀j:J,∃C:O,∀y:Z,|pd j qh y|<=C:=λ j=>(by have k:=(q6 d (e3 j)).cn;have g:=qb qh.hasCompactSupport (e3 j);obtain ⟨C,m⟩:=g.exists_bound_of_continuous k;exact ⟨C,λ y=>by dsimp only[pd];simpa[c6] using m y⟩)
 choose C1 hC1 using f;let M:O:=1+∑j:J,max (C1 j) 0;have c:0<M:=(by have h1:0<=∑j:J,max (C1 j) 0:=di λ _ _=>co _ _;linarith);refine ⟨M,c,λ R hR j x=>?_⟩;have b:C1 j<=M:=(by have h:max (C1 j) 0<=∑a:J,max (C1 a) 0:=dd (λ a _=>co (C1 a) 0) (f1 j);linarith[cm (C1 j) 0]);rw[yn,cd,abs_inv,ca hR,div_eq_inv_mul];exact aw ((hC1 j _).trans b) (inv_nonneg.mpr hR.le)
lemma ww {g f:Q} (a:CD O 1 g) (c:CD O 1 f) (j:J) (b:D (λ x:Z=>‖g x‖*‖q9 j f x‖) Y) (d:D (λ x:Z=>‖q9 j g x‖*‖f x‖) Y) (k:D (λ x:Z=>‖g x‖*‖f x‖) Y):∫ x:Z,(g x*q9 j f x).re=- ∫ x:Z,(q9 j g x*f x).re:=by
 obtain ⟨M,h0,hM⟩:=x2;let m:ℕ->O:=λ n=>(n:O)+1;have q:∀n:ℕ,0 < m n:=λ n=>by dsimp only[m];positivity
 have F:∀n:ℕ,1<=m n:=λ n=>(by dsimp only[m];linarith[cg (α:=O) n]);have R:∀n:ℕ,∫ x:Z,((q2 (m n) x:V)*g x*q9 j f x).re=(- ∫ x:Z,((q2 (m n) x:V)*q9 j g x*f x).re)-(∫ x:Z,((pd j (q2 (m n)) x:V)*g x*f x).re):=λ n=>by
  have r:CD O 1 (λ x=>(q2 (m n) x:V)):=aa.contDiff.comp ((qd (m n)).of_le (by simp));have z:CD O 1 (λ x=>(q2 (m n) x:V)*g x):=r.mul a;have t:HC (λ x=>(q2 (m n) x:V)*g x):=((qE (q n)).comp_left c1).mul_right;have h5:=wx z t c j;have s:∀x:Z,(q9 j (λ y=>(q2 (m n) y:V)*g y) x*f x).re=((q2 (m n) x:V)*q9 j g x*f x).re +((pd j (q2 (m n)) x:V)*g x*f x).re:=λ x=>(by rw[wh j (((qd (m n)).df (by simp)) x) (a.df (by simp) x)];have S:((pd j (q2 (m n)) x:V)*g x +(q2 (m n) x:V)*q9 j g x)*f x=(q2 (m n) x:V)*q9 j g x*f x +(pd j (q2 (m n)) x:V)*g x*f x:=R0;rw[S,Complex.add_re]);have E:D (λ x:Z=>((q2 (m n) x:V)*q9 j g x*f x).re) Y:=by
   have hc:Continuous (λ x:Z=>((q2 (m n) x:V)*q9 j g x*f x).re):=bU.comp (((r.cn.mul ((a.continuous_fderiv (by simp)).clm_apply H)).mul c.cn));exact d.mono' hc.aM (B λ x=>by
    rw[c6]
    calc
     |((q2 (m n) x:V)*q9 j g x*f x).re|
      <= ‖(q2 (m n) x:V)*q9 j g x*f x‖:=bV _
     _=|q2 (m n) x| * ‖q9 j g x‖*‖f x‖:=(by rw[nM,nM,bO,c6])
     _<=1*‖q9 j g x‖*‖f x‖:=by
       rw[aO (qx _ _)]
       exact ax (ax (qy _ _) (P _)) (P _)
     _=‖q9 j g x‖*‖f x‖:=R0)
  have C:D (λ x:Z=>((pd j (q2 (m n)) x:V)*g x*f x).re) Y:=by
   have hc:Continuous (λ x:Z=>((pd j (q2 (m n)) x:V)*g x*f x).re):=bU.comp (((bR.comp ((q6 (qd (m n)) (e3 j)).cn)).mul a.cn).mul c.cn);exact (k.const_mul M).mono' hc.aM (B λ x=>by
    rw[c6]
    calc
     |((pd j (q2 (m n)) x:V)*g x*f x).re|
      <= ‖(pd j (q2 (m n)) x:V)*g x*f x‖:=bV _
     _=|pd j (q2 (m n)) x| * ‖g x‖*‖f x‖:=(by rw[nM,nM,bO,c6])
     _<=(M/m n)*‖g x‖*‖f x‖:=ax (ax (hM (m n) (q n) j x) (P _)) (P _)
     _<=M*(‖g x‖*‖f x‖):=by
       have h6:M/m n<=M:=div_le_self h0.le (F n)
       rw[dQ]
       exact ax h6 (mN (P _) (P _)))
  rw[h5];have h7:∫ x:Z,(q9 j (λ y=>(q2 (m n) y:V)*g y) x*f x).re=(∫ x:Z,((q2 (m n) x:V)*q9 j g x*f x).re) +(∫ x:Z,((pd j (q2 (m n)) x:V)*g x*f x).re):=(by simp_rw[s];exact bA E C);rw[h7];ring
 have p:∀x:Z,Tendsto (λ n:ℕ=>q2 (m n) x) atTop (𝓝 1):=λ x=>by
  refine es.congr' ?_;filter_upwards[eventually_ge_atTop (a8 ‖x‖)]with n hn;symm;exact qF (q n) (by
   have b:(a8 ‖x‖:O)<=(n:O):=Nat.cast_le.mpr hn;have d:‖x‖<=(a8 ‖x‖:O):=Nat.le_ceil ‖x‖;dsimp only[m];linarith)
 have I:Tendsto (λ n:ℕ=>∫ x:Z,((q2 (m n) x:V)*g x*q9 j f x).re) atTop (𝓝 (∫ x:Z,(g x*q9 j f x).re)):=by
  refine ev (λ x=>‖g x‖*‖q9 j f x‖) (λ n=>(bU.comp (((bR.comp (qd (m n)).cn).mul a.cn).mul ((c.continuous_fderiv (by simp)).clm_apply H))).aM) b (λ n=>B λ x=>by
   rw[c6]
   calc
    |((q2 (m n) x:V)*g x*q9 j f x).re|
     <= ‖(q2 (m n) x:V)*g x*q9 j f x‖:=bV _
    _=|q2 (m n) x| * ‖g x‖*‖q9 j f x‖:=(by rw[nM,nM,bO,c6])
    _<=1*‖g x‖*‖q9 j f x‖:=by
      rw[aO (qx _ _)]
      exact ax (ax (qy _ _) (P _)) (P _)
    _=‖g x‖*‖q9 j f x‖:=R0)
   (B λ x=>by
    have h:Tendsto (λ n:ℕ=>((q2 (m n) x:V)*g x*q9 j f x)) atTop (𝓝 ((1:V)*g x*q9 j f x)):=(((bR.tendsto 1).comp (p x)).mul_const (g x)).mul_const (q9 j f x);have b:Tendsto (λ n:ℕ=>((q2 (m n) x:V)*g x*q9 j f x).re) atTop (𝓝 (((1:V)*g x*q9 j f x).re)):=(bU.tendsto _).comp h;simpa only[dX] using b)
 have w:Tendsto (λ n:ℕ=>∫ x:Z,((q2 (m n) x:V)*q9 j g x*f x).re) atTop (𝓝 (∫ x:Z,(q9 j g x*f x).re)):=by
  refine ev (λ x=>‖q9 j g x‖*‖f x‖) (λ n=>(bU.comp (((bR.comp (qd (m n)).cn).mul ((a.continuous_fderiv (by simp)).clm_apply H)).mul c.cn)).aM) d (λ n=>B λ x=>by
   rw[c6]
   calc
    |((q2 (m n) x:V)*q9 j g x*f x).re|
     <= ‖(q2 (m n) x:V)*q9 j g x*f x‖:=bV _
    _=|q2 (m n) x| * ‖q9 j g x‖*‖f x‖:=(by rw[nM,nM,bO,c6])
    _<=1*‖q9 j g x‖*‖f x‖:=by
      rw[aO (qx _ _)]
      exact ax (ax (qy _ _) (P _)) (P _)
    _=‖q9 j g x‖*‖f x‖:=R0)
   (B λ x=>by
    have h:Tendsto (λ n:ℕ=>((q2 (m n) x:V)*q9 j g x*f x)) atTop (𝓝 ((1:V)*q9 j g x*f x)):=(((bR.tendsto 1).comp (p x)).mul_const (q9 j g x)).mul_const (f x);have b:Tendsto (λ n:ℕ=>((q2 (m n) x:V)*q9 j g x*f x).re) atTop (𝓝 (((1:V)*q9 j g x*f x).re)):=(bU.tendsto _).comp h;simpa only[dX] using b)
 have v:Tendsto (λ n:ℕ=>∫ x:Z,((pd j (q2 (m n)) x:V)*g x*f x).re) atTop (𝓝 0):=by
  have A:∀n:ℕ,|∫ x:Z,((pd j (q2 (m n)) x:V)*g x*f x).re|<=(M/m n)*∫ x:Z,‖g x‖*‖f x‖:=λ n=>by
   calc
    |∫ x:Z,((pd j (q2 (m n)) x:V)*g x*f x).re|
     <= ∫ x:Z,|((pd j (q2 (m n)) x:V)*g x*f x).re|:=(by simpa only[c6] using bu (λ x:Z=>((pd j (q2 (m n)) x:V)*g x*f x).re))
    _<=∫ x:Z,(M/m n)*(‖g x‖*‖f x‖):=by
      refine bt (B λ _=>cb _) (k.const_mul (M/m n)) (B λ x=>?_)
      calc
       |((pd j (q2 (m n)) x:V)*g x*f x).re|
        <= ‖(pd j (q2 (m n)) x:V)*g x*f x‖:=bV _
       _=|pd j (q2 (m n)) x| * (‖g x‖*‖f x‖):=(by rw[nM,nM,bO,c6,dQ])
       _<=(M/m n)*(‖g x‖*‖f x‖):=ax (hM (m n) (q n) j x) (mN (P _) (P _))
    _=(M/m n)*∫ x:Z,‖g x‖*‖f x‖:=bz _ _
  have N:Tendsto (λ n:ℕ=>(M/m n)*∫ x:Z,‖g x‖*‖f x‖) atTop (𝓝 0):=(by have h4:Tendsto (λ n:ℕ=>M/((n:O)+1)) atTop (𝓝 0):=es.div_atTop (tendsto_natCast_atTop_atTop.atTop_add es);simpa only[dY] using h4.mul_const (∫ x:Z,‖g x‖*‖f x‖));exact squeeze_zero_norm (λ n=>by simpa only[c6] using A n) N
 have T:Tendsto (λ n:ℕ=>(- ∫ x:Z,((q2 (m n) x:V)*q9 j g x*f x).re)-(∫ x:Z,((pd j (q2 (m n)) x:V)*g x*f x).re)) atTop (𝓝 (- ∫ x:Z,(q9 j g x*f x).re)):=(by simpa only[cQ] using w.neg.sub v);exact et I (by simpa only[<- R] using T)
lemma qk {l:O} (s:LS l) {t:O} (a:t∈Icc (-l) l):CD O ∞ (s.u t):=by have b:a5 O ∞ (uC s.u ∘ λ x:Z=>(t,x)) univ:=s.smooth.comp (dC.prodMk dI).contDiffOn (λ x _=>⟨a,mem_univ x⟩);exact contDiffOn_univ.mp b
lemma xV {l:O} (s:LS l) {t:O} (a:t∈Ioo (-l) l) (x:Z):ContDiffAt O ∞ (uC s.u) (t,x):=by have c:Icc (-l) l ×ˢ (univ:Set Z)∈𝓝 (t,x):=(by have b:IsOpen (Ioo (-l) l ×ˢ (univ:Set Z)):=isOpen_Ioo.prod isOpen_univ;exact Filter.mem_of_superset (b.mem_nhds ⟨a,mem_univ x⟩) (Set.prod_mono d0 Subset.rfl));exact (s.smooth (t,x) ⟨d0 a,mem_univ x⟩).contDiffAt c
lemma wl {l:O} (hl:0<l) {F:O × Z->V} (a:a5 O ∞ F (Icc (-l) l ×ˢ univ)) (j:J):a5 O ∞ (λ p:O × Z=>q9 j (λ y=>F (p.1,y)) p.2) (Icc (-l) l ×ˢ univ):=by have g:UniqueDiffOn O (Icc (-l) l ×ˢ (univ:Set Z)):=(uniqueDiffOn_Icc K).prod uniqueDiffOn_univ;have h:a5 O ∞ (fderivWithin O F (Icc (-l) l ×ˢ univ)) (Icc (-l) l ×ˢ univ):=a.fderivWithin g (by simp);have f:a5 O ∞ (λ p:O × Z=>fderivWithin O F (Icc (-l) l ×ˢ univ) p ((0:O),e3 j)) (Icc (-l) l ×ˢ univ):=h.clm_apply contDiffOn_const;refine f.congr λ p hp=>?_;have b:HasFDerivWithinAt (λ y:Z=>(p.1,y)) (ContinuousLinearMap.inr O O Z) univ p.2:=(hasFDerivAt_const p.1 p.2 |>.prodMk (hasFDerivAt_id p.2)).hasFDerivWithinAt;have k:HasFDerivWithinAt F (fderivWithin O F (Icc (-l) l ×ˢ univ) p) (Icc (-l) l ×ˢ univ) p:=(a.differentiableOn (by simp) p hp).hasFDerivWithinAt;have c:HasFDerivAt (λ y:Z=>F (p.1,y)) ((fderivWithin O F (Icc (-l) l ×ˢ univ) p).comp (ContinuousLinearMap.inr O O Z)) p.2:=(by rw[<- hasFDerivWithinAt_univ];have d:Set.MapsTo (λ y:Z=>(p.1,y)) univ (Icc (-l) l ×ˢ (univ:Set Z)):=λ y _=>⟨hp.1,mem_univ y⟩;exact k.comp p.2 b d);change fderiv O (λ y=>F (p.1,y)) p.2 (e3 j)=_;rw[c.fderiv];rfl
lemma wS {E:Type*} [TopologicalSpace E] [a6 E] [BorelSpace E] {j:Me E} {l:O} {K:Set E} (c:IsCompact K) (b:Ms K) (f:j K≠⊤) {F F':O->E->O} (d:CO (uC F) (Icc (-l) l ×ˢ univ)) (a:CO (uC F') (Icc (-l) l ×ˢ univ)) (g:∀t∈Icc (-l) l,∀x:E,x∉K->F t x=0/\F' t x=0) (h:∀t∈Ioo (-l) l,∀x:E,HD (λ τ=>F τ x) (F' t x) t) {t:O} (k:t∈Ioo (-l) l):HD (λ τ=>∫ x:E,F τ x ∂j) (∫ x:E,F' t x ∂j) t:=by
 let v:O:=min (t-(-l)) (l-t)/2;have y:0<v:=cf (cv (by linarith[k.1]) (by linarith[k.2])) two_pos;have m:mB t v ⊆ Ioo (-l) l:=(by intro τ n;rw[Metric.mem_ball,Real.dist_eq,abs_lt] at n;have R:v<=(t-(-l))/2:=cx (ct _ _) U;have N:v<=(l-t)/2:=cx (cu _ _) U;exact ⟨l0,l0⟩);have p:cB t v ⊆ Icc (-l) l:=(by intro τ n;rw[d3,Real.dist_eq,abs_le] at n;have R:v<=(t-(-l))/2:=cx (ct _ _) U;have N:v<=(l-t)/2:=cx (cu _ _) U;exact ⟨l0,l0⟩);have s:IsCompact (cB t v ×ˢ K):=(ey t v).prod c;obtain ⟨M,I⟩:=s.exists_bound_of_continuousOn (a.mono (Set.prod_mono p (subset_univ _)));let bound:E->O:=Set.indicator K (λ _=>max M 0);have q:D bound j:=(bx (hs:=f)).integrable_indicator b;refine (hDI' (Metric.ball_mem_nhds t y) (F:=F) (F':=F') (bound:=bound) ?_ ?_ ?_ ?_ q ?_).2
 ·refine fEM (Metric.ball_mem_nhds t y) λ τ n=>?_
  have w:Continuous (F τ):=continuousOn_univ.mp (d.comp (H.prodMk ds).cO (λ x _=>⟨d0 (m n),mem_univ x⟩));exact w.aM
 ·have w:Continuous (F t):=continuousOn_univ.mp (d.comp (H.prodMk ds).cO (λ x _=>⟨d0 k,mem_univ x⟩))
  obtain ⟨S,A⟩:=c.exists_bound_of_continuousOn w.cO;let C:E->O:=Set.indicator K (λ _=>max S 0);have z:D C j:=(bx (hs:=f)).integrable_indicator b;refine z.mono' w.aM (B λ x=>?_)
  by_cases hx:x∈K
  ·simp only[C,iM hx]
   exact (A x hx).trans (cm _ _)
  ·simp only[C,en hx,(g t (d0 k) x hx).1,nZ,le_refl]
 ·have w:Continuous (F' t):=continuousOn_univ.mp (a.comp (H.prodMk ds).cO (λ x _=>⟨d0 k,mem_univ x⟩))
  exact w.aM
 ·refine B λ x τ n=>?_
  have r:τ∈cB t v:=Metric.ball_subset_closedBall n
  by_cases hx:x∈K
  ·simp only[bound,iM hx]
   exact (I (τ,x) ⟨r,hx⟩).trans (cm _ _)
  ·simp only[bound,en hx,(g τ (p r) x hx).2,nZ,le_refl]
 ·refine B λ x τ n=>h τ (m n) x
def q7 (j:J) (f:SW Z V):SW Z V:=
 dL O Z V (e3 j) (dJ O Z V f)
lemma q3 (f:SW Z V) (k:ℕ) (hk:1<=k):D (λ x:Z=>‖f x‖^k) Y:=by
 obtain ⟨C,d⟩:=f.decay' 0 0;have c:D (λ x:Z=>‖f x‖) Y:=f.integrable.norm;refine (c.const_mul (C^(k-1))).mono' (c.aM.pow k) (B λ x=>?_);have b:‖f x‖<=C:=by change ‖f.toFun x‖<=C;simpa using d x
 rw[rNN' (ce (P _) k)];have a:‖f x‖^k=‖f x‖^(k-1)*‖f x‖:=by
  cases k with
  | zero=>omega
  | succ m=>simp[dS]
 rw[a];exact ax (ay (P _) b (k-1)) (P _)
lemma v3 (f g:SW Z V):D (λ x:Z=>‖f x‖*‖g x‖) Y:=by
 obtain ⟨C,c⟩:=f.decay' 0 0;have b:D (λ x:Z=>‖g x‖) Y:=g.integrable.norm;refine (b.const_mul C).mono' (f.cn.norm.aM.mul b.aM) (B λ x=>?_);have a:‖f x‖<=C:=by change ‖f.toFun x‖<=C;simpa using c x
 rw[rNN' (mN (P _) (P _))];exact ax a (P _)
def vP:Z ≃ᵐ O × (O × O):=
 ((MeasurableEquiv.toLp 2 (J->O)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:J=>O) 0)).trans ((MeasurableEquiv.refl O).prodCongr (MeasurableEquiv.finTwoArrow))
lemma ys:MeasurePreserving vP (Y:Me Z) ((Y:Me O).prod ((Y:Me O).prod (Y:Me O))):=
 ((eVP (J)).trans (volume_preserving_piFinSuccAbove (λ _:J=>O) 0)).trans ((MeasurePreserving.id Y).prod (volume_preserving_finTwoArrow O))
def vX (a b c:O):Z:=vP.symm (a,(b,c))
lemma qV (a b c:O):(vX a b c).ofLp 0=a/\(vX a b c).ofLp 1=b/\(vX a b c).ofLp 2=c:=by
 refine ⟨?_,?_,?_⟩
 ·change (Fin.cons a ![b,c]:J->O) 0=a;simp
 ·change (Fin.cons a ![b,c]:J->O) 1=b;simp
 ·change (Fin.cons a ![b,c]:J->O) 2=c;simp
lemma xP (a b c s:O):vX (a+s) b c=vX a b c+s•e3 0/\vX a (b+s) c=vX a b c+s•e3 1/\vX a b (c+s)=vX a b c+s•e3 2:=by
 refine ⟨?_,?_,?_⟩
 ·ext i;fin_cases i <;>
   simp[e3,(qV (a+s) b c).1,(qV (a+s) b c).2.1,(qV (a+s) b c).2.2,(qV a b c).1,(qV a b c).2.1,(qV a b c).2.2]
 ·ext i;fin_cases i <;>
   simp[e3,(qV a (b+s) c).1,(qV a (b+s) c).2.1,(qV a (b+s) c).2.2,(qV a b c).1,(qV a b c).2.1,(qV a b c).2.2]
 ·ext i;fin_cases i <;>
   simp[e3,(qV a b (c+s)).1,(qV a b (c+s)).2.1,(qV a b (c+s)).2.2,(qV a b c).1,(qV a b c).2.1,(qV a b c).2.2]
lemma vf (F:Z->EE) (d:Mb F):∫⁻ x:Z,F x=∫⁻ a:O,∫⁻ b:O,∫⁻ c:O,F (vX a b c):=by rw[<- ys.symm.lintegral_comp_emb vP.symm.measurableEmbedding F];have f:Mb (λ p:O × (O × O)=>F (vP.symm p)):=d.comp vP.symm.measurable;rw[lintegral_prod _ f.aE];refine b5 λ a=>?_;have g:Mb (λ q:O × O=>F (vP.symm (a,q))):=f.comp (mC.prodMk dn);rw[lintegral_prod _ g.aE];rfl
lemma wQ {c:Type*} [a6 c] {b:Me c} {f g:c->EE} (j:AM f b) (d:AM g b):∫⁻ x,f x^(1/2:O)*g x^(1/2:O) ∂b<=(∫⁻ x,f x ∂b)^(1/2:O)*(∫⁻ x,g x ∂b)^(1/2:O):=by have k:(2:O).HolderConjugate 2:=⟨U,U,U⟩;have h:=aY b k (j.pC (1/2:O)) (d.pC (1/2:O));have m:∀a:EE,(a^(1/2:O))^(2:O)=a:=λ a=>(by rw[<- aP];norm_num);simp_rw[m] at h;exact h
lemma xm {f d H2:O->O->EE} (j:Mb (uC f)) (h:Mb (uC d)) (g:Mb (uC H2)):(∫⁻ a:O,∫⁻ b:O,∫⁻ c:O,f b c^(1/2:O)*d a c^(1/2:O)*H2 a b^(1/2:O))<=(∫⁻ b:O,∫⁻ c:O,f b c)^(1/2:O) *(∫⁻ a:O,∫⁻ c:O,d a c)^(1/2:O) *(∫⁻ a:O,∫⁻ b:O,H2 a b)^(1/2:O):=by
 have s:∀b:O,Mb (λ c:O=>f b c):=λ b=>j.comp (mC.prodMk dn);have q:∀a:O,Mb (λ c:O=>d a c):=λ a=>h.comp (mC.prodMk dn);have t:Mb (λ b:O=>∫⁻ c:O,f b c):=j.lintegral_prod_right';have r:Mb (λ a:O=>∫⁻ c:O,d a c):=h.lintegral_prod_right';have n:∀a:O,Mb (λ b:O=>H2 a b):=λ a=>g.comp (mC.prodMk dn);have p:Mb (λ a:O=>∫⁻ b:O,H2 a b):=g.lintegral_prod_right';have w:∀a b:O,(∫⁻ c:O,f b c^(1/2:O)*d a c^(1/2:O)*H2 a b^(1/2:O))<=H2 a b^(1/2:O)*(∫⁻ c:O,f b c)^(1/2:O) *(∫⁻ c:O,d a c)^(1/2:O):=λ a b=>(by have k:Mb (λ c:O=>f b c^(1/2:O)*d a c^(1/2:O)):=((s b).pC _).mul ((q a).pC _);have x:(λ c:O=>f b c^(1/2:O)*d a c^(1/2:O)*H2 a b^(1/2:O))=λ c=>H2 a b^(1/2:O)*(f b c^(1/2:O)*d a c^(1/2:O)):=(by funext c;ring);rw[x,lCM' _ k,dQ];exact mM' ch (wQ (s b).aE (q a).aE));have v:∀a:O,(∫⁻ b:O,∫⁻ c:O,f b c^(1/2:O)*d a c^(1/2:O)*H2 a b^(1/2:O))<=(∫⁻ c:O,d a c)^(1/2:O) *(∫⁻ b:O,H2 a b)^(1/2:O) *(∫⁻ b:O,∫⁻ c:O,f b c)^(1/2:O):=λ a=>by
  have k:Mb (λ b:O=>H2 a b^(1/2:O)*(∫⁻ c:O,f b c)^(1/2:O)):=((n a).pC _).mul (t.pC _)
  calc
   (∫⁻ b:O,∫⁻ c:O,f b c^(1/2:O)*d a c^(1/2:O)*H2 a b^(1/2:O))
    <= ∫⁻ b:O,H2 a b^(1/2:O)*(∫⁻ c:O,f b c)^(1/2:O) *(∫⁻ c:O,d a c)^(1/2:O):=b7 (w a)
   _=(∫⁻ c:O,d a c)^(1/2:O) *∫⁻ b:O,H2 a b^(1/2:O)*(∫⁻ c:O,f b c)^(1/2:O):=by
     rw[<- lCM' _ k]
     refine b5 λ b=>R0
   _<=(∫⁻ c:O,d a c)^(1/2:O) *((∫⁻ b:O,H2 a b)^(1/2:O) *(∫⁻ b:O,∫⁻ c:O,f b c)^(1/2:O)):=mM' ch (wQ (n a).aE t.aE)
   _=(∫⁻ c:O,d a c)^(1/2:O) *(∫⁻ b:O,H2 a b)^(1/2:O) *(∫⁻ b:O,∫⁻ c:O,f b c)^(1/2:O):=R0
 have m:Mb (λ a:O=>(∫⁻ c:O,d a c)^(1/2:O)*(∫⁻ b:O,H2 a b)^(1/2:O)):=(r.pC _).mul (p.pC _)
 calc
  (∫⁻ a:O,∫⁻ b:O,∫⁻ c:O,f b c^(1/2:O)*d a c^(1/2:O)*H2 a b^(1/2:O))
   <= ∫⁻ a:O,(∫⁻ c:O,d a c)^(1/2:O) *(∫⁻ b:O,H2 a b)^(1/2:O) *(∫⁻ b:O,∫⁻ c:O,f b c)^(1/2:O):=b7 v
  _=(∫⁻ b:O,∫⁻ c:O,f b c)^(1/2:O) *∫⁻ a:O,(∫⁻ c:O,d a c)^(1/2:O)*(∫⁻ b:O,H2 a b)^(1/2:O):=by
    rw[<- lCM' _ m]
    refine b5 λ a=>R0
  _<=(∫⁻ b:O,∫⁻ c:O,f b c)^(1/2:O) *((∫⁻ a:O,∫⁻ c:O,d a c)^(1/2:O) *(∫⁻ a:O,∫⁻ b:O,H2 a b)^(1/2:O)):=mM' ch (wQ r.aE p.aE)
  _=(∫⁻ b:O,∫⁻ c:O,f b c)^(1/2:O) *(∫⁻ a:O,∫⁻ c:O,d a c)^(1/2:O) *(∫⁻ a:O,∫⁻ b:O,H2 a b)^(1/2:O):=R0
lemma vd {p:O} (hp:2<p) (f:SW Z V) (j:J) (x:Z):e (‖f x‖^p)<=∫⁻ s:O,e (p*‖f (x+s•e3 j)‖^(p-1)*‖q9 j f (x+s•e3 j)‖):=by
 have hc:CD O ∞ (f:Q):=f.smooth ⊤;have hb:Continuous (λ s:O=>x+s•e3 j):=H.add (ds.smul H);have F:Continuous (λ s:O=>f (x+s•e3 j)):=f.cn.comp hb;have m:Continuous (λ s:O=>q9 j f (x+s•e3 j)):=((q6 hc (e3 j)).cn).comp hb;have h:∀s:O,HD (λ r:O=>‖f (x+r•e3 j)‖^2) (2*(L (f (x+s•e3 j))*q9 j f (x+s•e3 j)).re) s:=λ s=>(by have h0:HD (λ r:O=>x+r•e3 j) (e3 j) s:=(by simpa using (eB s).smul_const (e3 j) |>.const_add x);have w:HD (λ r:O=>f (x+r•e3 j)) (q9 j f (x+s•e3 j)) s:=((hc.df (by simp) (x+s•e3 j)).hasFDerivAt).comp_hasDerivAt s h0;have h1:=((ac.hasFDerivAt.comp_hasDerivAt s w).pow 2).add ((ad.hasFDerivAt.comp_hasDerivAt s w).pow 2);have h7:(λ r:O=>‖f (x+r•e3 j)‖^2)=λ r=>(f (x+r•e3 j)).re^2+(f (x+r•e3 j)).im^2:=(by ext r;rw[<- bW,bX];ring);rw[h7];refine h1.congr_deriv ?_;simp only[eE,Complex.reCLM_apply,Complex.imCLM_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,bY,Complex.conj_re,Complex.conj_im];ring);have I:∀R:O,0<=R -> e (‖f x‖^p-‖f (x+(-R)•e3 j)‖^p)<=∫⁻ s:O,e (p*‖f (x+s•e3 j)‖^(p-1)*‖q9 j f (x+s•e3 j)‖):=by
  intro R hR;have h9:∀c:O,0<c -> (‖f x‖^2+c^2)^(p/2)-(‖f (x+(-R)•e3 j)‖^2+c^2)^(p/2)<=∫ s in Ioc (-R) 0,p*(‖f (x+s•e3 j)‖^2+c^2)^((p-1)/2)*‖q9 j f (x+s•e3 j)‖:=λ c hε=>by
   let g':O->O:=λ s=>(p/2)*(‖f (x+s•e3 j)‖^2+c^2)^(p/2-1) *(2*(L (f (x+s•e3 j))*q9 j f (x+s•e3 j)).re);have g:Continuous g':=(H.mul ((F.norm.pow 2 |>.add H).rpow_const λ _=>Or.inr K)).mul (H.mul (bU.comp ((ab.cn.comp F).mul m)));have ha:∀s:O,HD (λ r:O=>(‖f (x+r•e3 j)‖^2+c^2)^(p/2)) (g' s) s:=λ s=>(by have h6:0<‖f (x+s•e3 j)‖^2+c^2:=X;exact (((h s).add_const (c^2)).rpow_const (p:=p/2) (Or.inl h6.ne')).congr_deriv (by dsimp only[g'];ring));have h8:∫ s in (-R)..0,g' s=(‖f x‖^2+c^2)^(p/2)-(‖f (x+(-R)•e3 j)‖^2+c^2)^(p/2):=(by simpa only[cG,dU] using e8 (λ s _=>ha s) (g.intervalIntegrable (-R) 0));have a:Continuous (λ s:O=>p*(‖f (x+s•e3 j)‖^2+c^2)^((p-1)/2)*‖q9 j f (x+s•e3 j)‖):=(H.mul ((F.norm.pow 2 |>.add H).rpow_const λ _=>Or.inr K)).mul m.norm;rw[<- h8,<- e2 (K: -R<=0)];refine intervalIntegral.integral_mono_on K (g.intervalIntegrable (-R) 0) (a.intervalIntegrable (-R) 0) λ s _=>?_;dsimp only[g'];have hd:(L (f (x+s•e3 j))*q9 j f (x+s•e3 j)).re<=‖f (x+s•e3 j)‖*‖q9 j f (x+s•e3 j)‖:=by
    calc
     (L (f (x+s•e3 j))*q9 j f (x+s•e3 j)).re
      <= ‖L (f (x+s•e3 j))*q9 j f (x+s•e3 j)‖:=(le_abs_self _).trans (bV _)
     _=‖f (x+s•e3 j)‖*‖q9 j f (x+s•e3 j)‖:=by rw[nM,bN]
   have S:‖f (x+s•e3 j)‖<=(‖f (x+s•e3 j)‖^2+c^2)^(1/2:O):=by
    have h2:=az (sN ‖f (x+s•e3 j)‖) (lAN (sN c)) (U: (0:O)<=1/2);have h3:(‖f (x+s•e3 j)‖^2)^(1/2:O)=‖f (x+s•e3 j)‖:=by
     rw[<- aC ‖f (x+s•e3 j)‖ 2,<- aB (P _),
      show ((2:ℕ):O)*(1/2:O)=1 by norm_num,aF]
    rwa[h3] at h2
   have N:(‖f (x+s•e3 j)‖^2+c^2)^(p/2-1)*(‖f (x+s•e3 j)‖^2+c^2)^(1/2:O)=(‖f (x+s•e3 j)‖^2+c^2)^((p-1)/2):=(by rw[<- aH X];congr 1;ring);have T:0<=p/2:=K
   calc
    (p/2)*(‖f (x+s•e3 j)‖^2+c^2)^(p/2-1) *(2*(L (f (x+s•e3 j))*q9 j f (x+s•e3 j)).re)
     <= (p/2)*(‖f (x+s•e3 j)‖^2+c^2)^(p/2-1) *(2*(‖f (x+s•e3 j)‖*‖q9 j f (x+s•e3 j)‖)):=aw (aw hd U) X
    _<=(p/2)*(‖f (x+s•e3 j)‖^2+c^2)^(p/2-1) *(2*((‖f (x+s•e3 j)‖^2+c^2)^(1/2:O)*‖q9 j f (x+s•e3 j)‖)):=aw (aw (ax S (P _)) U) X
    _=p*((‖f (x+s•e3 j)‖^2+c^2)^(p/2-1) *(‖f (x+s•e3 j)‖^2+c^2)^(1/2:O))*‖q9 j f (x+s•e3 j)‖:=R0
    _=_:=by rw[N]
  let b:ℕ->O:=λ k=>1/((k:O)+1);have d:Tendsto b atTop (𝓝 0):=ew;have v:Tendsto (λ k:ℕ=>(‖f x‖^2+(b k)^2)^(p/2)-(‖f (x+(-R)•e3 j)‖^2+(b k)^2)^(p/2)) atTop (𝓝 (‖f x‖^p-‖f (x+(-R)•e3 j)‖^p)):=by
   have M:∀z:V,Tendsto (λ k:ℕ=>(‖z‖^2+(b k)^2)^(p/2)) atTop (𝓝 (‖z‖^p)):=λ z=>by
    have h1:Tendsto (λ k:ℕ=>‖z‖^2+(b k)^2) atTop (𝓝 (‖z‖^2)):=(by simpa using es.add (d.pow 2));have h2:=((Real.continuous_rpow_const (K: (0:O)<=p/2)).tendsto (‖z‖^2)).comp h1;simpa only[eF,<- aC ‖z‖ 2,<- aB (P z),
     show ((2:ℕ):O)*(p/2)=p by ring] using h2
   exact (M (f x)).sub (M (f (x+(-R)•e3 j)))
  have q:Tendsto (λ k:ℕ=>∫ s in Ioc (-R) 0,p*(‖f (x+s•e3 j)‖^2+(b k)^2)^((p-1)/2)*‖q9 j f (x+s•e3 j)‖) atTop (𝓝 (∫ s in Ioc (-R) 0,p*‖f (x+s•e3 j)‖^(p-1)*‖q9 j f (x+s•e3 j)‖)):=by
   refine MeasureTheory.tendsto_integral_of_dominated_convergence (bound:=λ s=>p*(‖f (x+s•e3 j)‖^2+1)^((p-1)/2)*‖q9 j f (x+s•e3 j)‖) ?_ ?_ ?_ ?_
   ·intro k
    exact ((H.mul ((F.norm.pow 2 |>.add H).rpow_const λ _=>Or.inr K)).mul m.norm).aM
   ·exact ((H.mul ((F.norm.pow 2 |>.add H).rpow_const λ _=>Or.inr K)).mul m.norm).integrableOn_Ioc
   ·intro k;refine B λ s=>?_
    have T:0<=p:=K;rw[rNN' X];have hf:(b k)^2<=1:=(by have h1:b k<=1:=(by dsimp only[b];exact div_le_one_of_le₀ (by linarith[cg (α:=O) k]) X);nlinarith[show 0<=b k by dsimp only[b];positivity])
    exact ax (aw (az X K K) T) (P _)
   ·refine B λ s=>?_
    have h1:Tendsto (λ k:ℕ=>‖f (x+s•e3 j)‖^2+(b k)^2) atTop (𝓝 (‖f (x+s•e3 j)‖^2)):=(by simpa using es.add (d.pow 2));have h2:=((Real.continuous_rpow_const (K: (0:O)<=(p-1)/2)).tendsto (‖f (x+s•e3 j)‖^2)).comp h1;have h3:=(h2.const_mul p).mul_const ‖q9 j f (x+s•e3 j)‖;simpa only[eF,<- aC ‖f (x+s•e3 j)‖ 2,<- aB (P _),
     show ((2:ℕ):O)*((p-1)/2)=p-1 by ring] using h3
  have E:‖f x‖^p-‖f (x+(-R)•e3 j)‖^p<=∫ s in Ioc (-R) 0,p*‖f (x+s•e3 j)‖^(p-1)*‖q9 j f (x+s•e3 j)‖:=le_of_tendsto_of_tendsto v q (B λ k=>h9 (b k) (by dsimp only[b];positivity));have a:Continuous (λ s:O=>p*‖f (x+s•e3 j)‖^(p-1)*‖q9 j f (x+s•e3 j)‖):=(H.mul (F.norm.rpow_const λ _=>Or.inr K)).mul m.norm;have T:0<=p:=K
  calc
   e (‖f x‖^p-‖f (x+(-R)•e3 j)‖^p)
    <= e (∫ s in Ioc (-R) 0,p*‖f (x+s•e3 j)‖^(p-1)*‖q9 j f (x+s•e3 j)‖):=ai E
   _=∫⁻ s in Ioc (-R) 0,e (p*‖f (x+s•e3 j)‖^(p-1)*‖q9 j f (x+s•e3 j)‖):=av a.integrableOn_Ioc (B λ _=>X)
   _<=∫⁻ s:O,e (p*‖f (x+s•e3 j)‖^(p-1)*‖q9 j f (x+s•e3 j)‖):=bh _ _
 have t:Tendsto (λ n:ℕ=>‖f (x+(-(n:O))•e3 j)‖) atTop (𝓝 0):=by
  obtain ⟨C,hC⟩:=f.decay' 1 0;have h4:Tendsto (λ n:ℕ=>C/((n:O)-‖x‖)) atTop (𝓝 0):=es.div_atTop (tendsto_natCast_atTop_atTop.atTop_add es);refine squeeze_zero_norm' ?_ h4;filter_upwards[eventually_ge_atTop (a8 (‖x‖+1))]with n hn;rw[rNN' (P _)];have he:‖x‖+1<=(n:O):=by linarith[Nat.le_ceil (‖x‖+1),Nat.cast_le (α:=O).mpr hn]
  have A:(n:O)-‖x‖<=‖x+(-(n:O))•e3 j‖:=by
   have h1:(n:O)=‖(-(n:O))•e3 j‖:=(by rw[dO,c6,abs_neg,aO (cg n),yp,dW]);have h2:‖(-(n:O))•e3 j‖<=‖x+(-(n:O))•e3 j‖+‖x‖:=by
    calc
     ‖(-(n:O))•e3 j‖=‖(x+(-(n:O))•e3 j)-x‖:=by congr 1;abel
     _<=‖x+(-(n:O))•e3 j‖+‖x‖:=bM _ _
   linarith
  have h5:‖x+(-(n:O))•e3 j‖*‖f (x+(-(n:O))•e3 j)‖<=C:=(by change ‖x+(-(n:O))•e3 j‖*‖f.toFun (x+(-(n:O))•e3 j)‖<=C;simpa only[pow_one,iteratedFDeriv_zero_eq_comp,eE,LinearIsometryEquiv.norm_map] using hC (x+(-(n:O))•e3 j));exact (le_div_iff₀' K).mpr ((ax A (P _)).trans h5)
 have y:Tendsto (λ n:ℕ=>e (‖f x‖^p-‖f (x+(-(n:O))•e3 j)‖^p)) atTop (𝓝 (e (‖f x‖^p))):=(by have hr:=((Real.continuous_rpow_const (K: (0:O)<=p)).tendsto 0).comp t;rw[eF,aN K] at hr;exact al.continuousAt.tendsto.comp (by simpa using es.sub hr));exact le_of_tendsto y (B λ n:ℕ=>I (n:O) (cg n))
lemma vY {p:O} (d:2<p) (f:SW Z V):(∫⁻ x:Z,e (‖f x‖^(3*p/2)))<=(∫⁻ x:Z,e (p*‖f x‖^(p-1)*‖q9 0 f x‖))^(1/2:O) *(∫⁻ x:Z,e (p*‖f x‖^(p-1)*‖q9 1 f x‖))^(1/2:O) *(∫⁻ x:Z,e (p*‖f x‖^(p-1)*‖q9 2 f x‖))^(1/2:O):=by
 have F:CD O ∞ (f:Q):=f.smooth ⊤;let G:J->Z->EE:=λ j x=>e (p*‖f x‖^(p-1)*‖q9 j f x‖);have g:∀j:J,Mb (G j):=λ j=>al.measurable.comp (((H.mul (f.cn.norm.rpow_const λ _=>Or.inr K)).mul ((q6 F (e3 j)).cn.norm)).measurable);let A:O->O->EE:=λ b c=>∫⁻ a:O,G 0 (vX a b c);let z:O->O->EE:=λ a c=>∫⁻ b:O,G 1 (vX a b c);let H2:O->O->EE:=λ a b=>∫⁻ c:O,G 2 (vX a b c);have h:Mb (λ p:O × (O × O)=>vX p.1 p.2.1 p.2.2):=vP.symm.measurable;have n:Mb (uC A):=((g 0).comp (h.comp (dm.prodMk ((dl.comp dl).prodMk (dm.comp dl))))).lintegral_prod_right';have m:Mb (uC z):=((g 1).comp (h.comp ((dl.comp dl).prodMk (dm.prodMk (dm.comp dl))))).lintegral_prod_right';have k:Mb (uC H2):=((g 2).comp (h.comp ((dl.comp dl).prodMk ((dm.comp dl).prodMk dm)))).lintegral_prod_right';have C:∀a b c:O,e (‖f (vX a b c)‖^(3*p/2))<=A b c^(1/2:O)*z a c^(1/2:O)*H2 a b^(1/2:O):=λ a b c=>by
  have N:e (‖f (vX a b c)‖^p)<=A b c:=(by refine (vd d f 0 (vX a b c)).trans_eq ?_;dsimp only[A,G];simp_rw[λ s=>(xP a b c s).1.symm];exact bc (λ r:O=>e (p*‖f (vX r b c)‖^(p-1)*‖q9 0 f (vX r b c)‖)) a);have M:e (‖f (vX a b c)‖^p)<=z a c:=(by refine (vd d f 1 (vX a b c)).trans_eq ?_;dsimp only[z,G];simp_rw[λ s=>(xP a b c s).2.1.symm];exact bc (λ r:O=>e (p*‖f (vX a r c)‖^(p-1)*‖q9 1 f (vX a r c)‖)) b);have I:e (‖f (vX a b c)‖^p)<=H2 a b:=(by refine (vd d f 2 (vX a b c)).trans_eq ?_;dsimp only[H2,G];simp_rw[λ s=>(xP a b c s).2.2.symm];exact bc (λ r:O=>e (p*‖f (vX a b r)‖^(p-1)*‖q9 2 f (vX a b r)‖)) c);have y:e (‖f (vX a b c)‖^(3*p/2))=e (‖f (vX a b c)‖^p)^(1/2:O) *e (‖f (vX a b c)‖^p)^(1/2:O) *e (‖f (vX a b c)‖^p)^(1/2:O):=by
   rw[<- aS _ _ U U,<- aS _ _ U U,
    show (1/2:O)+1/2+1/2=3/2 by norm_num,
    ah,
    <- aB (P _),show p*(3/2:O)=3*p/2 by ring]
  rw[y];exact mM' (mM' (eL N U) (eL M U)) (eL I U)
 have v:(∫⁻ b:O,∫⁻ c:O,A b c)=∫⁻ x:Z,G 0 x:=(by rw[vf (G 0) (g 0)];have E:AM (uC λ a b:O=>∫⁻ c:O,G 0 (vX a b c)) (volume.prod Y):=((g 0).comp (h.comp ((dl.comp dl).prodMk ((dm.comp dl).prodMk dm)))).lintegral_prod_right'.aE;rw[ba E];refine b5 λ b=>?_;have w:AM (uC λ a c:O=>G 0 (vX a b c)) (volume.prod Y):=((g 0).comp (h.comp (dl.prodMk (mC.prodMk dm)))).aE;exact (ba w).symm);have t:(∫⁻ a:O,∫⁻ c:O,z a c)=∫⁻ x:Z,G 1 x:=(by rw[vf (G 1) (g 1)];refine b5 λ a=>?_;have w:AM (uC λ b c:O=>G 1 (vX a b c)) (volume.prod Y):=((g 1).comp (h.comp (mC.prodMk (dl.prodMk dm)))).aE;exact (ba w).symm);have q:(∫⁻ a:O,∫⁻ b:O,H2 a b)=∫⁻ x:Z,G 2 x:=(vf (G 2) (g 2)).symm;rw[vf (λ x:Z=>e (‖f x‖^(3*p/2))) (al.measurable.comp (f.cn.norm.rpow_const λ _=>Or.inr K).measurable)];exact (b7 λ a=>b7 λ b=>b7 λ c=>C a b c).trans ((xm n m k).trans_eq (by rw[v,t,q]))
lemma xv (f:SW Z V):(∫⁻ x:Z,e (‖f x‖^6))<=(∫⁻ x:Z,e (4*‖f x‖^3*‖q9 0 f x‖))^(1/2:O) *(∫⁻ x:Z,e (4*‖f x‖^3*‖q9 1 f x‖))^(1/2:O) *(∫⁻ x:Z,e (4*‖f x‖^3*‖q9 2 f x‖))^(1/2:O):=by have h:=vY (p:=(4:O)) U f;simpa only[show (3:O)*4/2=((6:ℕ):O) by norm_num,show (4:O)-1=((3:ℕ):O) by norm_num,aC] using h
lemma xw (f:SW Z V):∫ x:Z,‖f x‖^6<=4096*(∑j:J,∫ x:Z,‖q9 j f x‖^2)^3:=by
 have R:CD O ∞ (f:Q):=f.smooth ⊤;let G:J->Z->EE:=λ j x=>e (4*‖f x‖^3*‖q9 j f x‖);have N:(∫⁻ x:Z,e (‖f x‖^6))<=(∫⁻ x:Z,G 0 x)^(1/2:O) *(∫⁻ x:Z,G 1 x)^(1/2:O) *(∫⁻ x:Z,G 2 x)^(1/2:O):=xv f;have v:∀j:J,(∫⁻ x:Z,G j x)<=e 4 *(∫⁻ x:Z,e (‖f x‖^6))^(1/2:O) *(∫⁻ x:Z,e (‖q9 j f x‖^2))^(1/2:O):=λ j=>(by have I:∀x:Z,G j x=e 4 *(e (‖f x‖^6)^(1/2:O)*e (‖q9 j f x‖^2)^(1/2:O)):=λ x=>(by dsimp only[G];rw[ah,ah,<- af X,<- af X];congr 1;have h1:(‖f x‖^6)^(1/2:O)=‖f x‖^3:=(by rw[<- aC ‖f x‖ 6,<- aB (P _),<- aC ‖f x‖ 3];congr 1;norm_num);have h2:(‖q9 j f x‖^2)^(1/2:O)=‖q9 j f x‖:=(by rw[<- aC ‖q9 j f x‖ 2,<- aB (P _)];norm_num);rw[h1,h2];ring);simp_rw[I];rw[b2 _ _ am,dQ];exact mM' ch (wQ (al.measurable.comp (f.cn.norm.pow 6).measurable).aE (al.measurable.comp ((q6 R (e3 j)).cn.norm.pow 2).measurable).aE));have t:Ig (λ x:Z=>‖f x‖^6) Y:=q3 f 6 U;have s:∀j:J,Ig (λ x:Z=>‖q9 j f x‖^2) Y:=λ j=>q3 (q7 j f) 2 U;set c:O:=∫ x:Z,‖f x‖^6;set D:J->O:=λ j=>∫ x:Z,‖q9 j f x‖^2;have b:0<=c:=iN λ _=>X;have a:∀j:J,0<=D j:=λ j=>iN λ _=>X;have q:∫⁻ x:Z,e (‖f x‖^6)=e c:=(av t (B λ _=>X)).symm;have C:∀j:J,∫⁻ x:Z,e (‖q9 j f x‖^2)=e (D j):=λ j=>(av (s j) (B λ _=>X)).symm;have d:∀j:J,(∫⁻ x:Z,G j x)^(1/2:O)<=e (2*c^(1/4:O)*D j^(1/4:O)):=λ j=>by
  have h:=eL (v j) (show (0:O)<=1/2 by norm_num)
  rw[q,C j] at h;refine h.trans (ck ?_);rw[eM _ _,eM _ _,<- aP,<- aP,
   show (1/2:O)*(1/2)=1/4 by norm_num,
   ah,
   ah b U,
   ah (a j) U,
   <- af X,<- af X]
  congr 1;have h4:(4:O)^(1/2:O)=2:=(by rw[show (4:O)=2^(2:O) by norm_num,<- aB U];norm_num)
  rw[h4]
 have n:e c<=e (8*c^(3/4:O)*(D 0^(1/4:O)*D 1^(1/4:O)*D 2^(1/4:O))):=by
  rw[<- q]
  calc
   (∫⁻ x:Z,e (‖f x‖^6))
    <= (∫⁻ x:Z,G 0 x)^(1/2:O) *(∫⁻ x:Z,G 1 x)^(1/2:O) *(∫⁻ x:Z,G 2 x)^(1/2:O):=N
   _<=e (2*c^(1/4:O)*D 0^(1/4:O)) *e (2*c^(1/4:O)*D 1^(1/4:O)) *e (2*c^(1/4:O)*D 2^(1/4:O)):=mM' (mM' (d 0) (d 1)) (d 2)
   _=_:=by
     rw[<- af X,<- af X]
     congr 1
     have M:c^(1/4:O)*c^(1/4:O)*c^(1/4:O)=c^(3/4:O):=by
      rcases eq_or_lt_of_le b with h0 | m
      ·rw[<- h0];norm_num
      ·rw[<- aH m,<- aH m];norm_num
     calc
      2*c^(1/4:O)*D 0^(1/4:O) *(2*c^(1/4:O)*D 1^(1/4:O)) *(2*c^(1/4:O)*D 2^(1/4:O))
       = 8*(c^(1/4:O)*c^(1/4:O)*c^(1/4:O)) *(D 0^(1/4:O)*D 1^(1/4:O)*D 2^(1/4:O)):=R0
      _=_:=by rw[M]
 have z:c<=8*c^(3/4:O)*(D 0^(1/4:O)*D 1^(1/4:O)*D 2^(1/4:O)):=(by have h:=eTm am n;rwa[aq b,aq X] at h);have g:c<=4096*(D 0*D 1*D 2):=by
  rcases eq_or_lt_of_le b with h0 | m
  ·rw[<- h0];positivity
  ·have T:c^(1/4:O)<=8*(D 0^(1/4:O)*D 1^(1/4:O)*D 2^(1/4:O)):=by
    have E:c^(1/4:O)*c^(3/4:O)=c:=(by rw[<- aH m];norm_num);have F:0<c^(3/4:O):=aI m _;nlinarith[z,E]
   have w:=ay X T 4;have k:∀y:O,0<=y->(y^(1/4:O))^4=y:=λ y hy=>(by rw[<- aC (y^(1/4:O)) 4,<- aB hy];norm_num)
   calc
    c=(c^(1/4:O))^4:=(k c b).symm
    _<=(8*(D 0^(1/4:O)*D 1^(1/4:O)*D 2^(1/4:O)))^4:=w
    _=4096*((D 0^(1/4:O))^4*(D 1^(1/4:O))^4*(D 2^(1/4:O))^4):=R0
    _=4096*(D 0*D 1*D 2):=(by rw[k (D 0) (a 0),k (D 1) (a 1),k (D 2) (a 2)])
 set S:O:=∑j:J,D j;have p:∀j:J,D j<=S:=λ j=>dd (λ i _=>a i) (f1 j);have r:D 0*D 1*D 2<=S^3:=by
  have A:0<=S:=di λ i _=>a i
  calc
   D 0*D 1*D 2<=S*S*S:=bK (bK (p 0) (p 1) (a 1) A) (p 2) (a 2) X
   _=S^3:=R0
 exact g.trans (aw r U)
lemma qD {F:Type*} [a9 F] (g:Lp F 2 (Y:Me Z)):∫ x:Z,‖g x‖^2=‖g‖^2:=by have c:D (λ x:Z=>‖g x‖^2) Y:=(bk (lA g)).mp (bl g);have b:∫⁻ x:Z,e (‖g x‖^2)=e (∫ x:Z,‖g x‖^2):=(av c (B λ _=>X)).symm;have d:eLpNorm g 2 Y=(∫⁻ x:Z,e (‖g x‖^2))^(1/2:O):=(by rw[eLpNorm_eq_lintegral_rpow_enorm U U];congr 1;refine b5 λ x=>?_;rw[aT,<- aU (g x),ah,rP2]);have a:‖g‖=(∫ x:Z,‖g x‖^2)^(1/2:O):=(by rw[bm,d,b,ah (iN λ _=>sN _) U,aq X]);rw[a,<- aC _ 2,<- aB (iN λ _=>sN _)];norm_num
lemma wf {a b:O} (ha:0<=a) (hb:0<=b):a^5*b<=(5/6)*a^6+(1/6)*b^6:=by have c:(5/6)*a^6+(1/6)*b^6-a^5*b=(1/6)*(b-a)^2*(b^4+2*b^3*a+3*b^2*a^2+4*b*a^3+5*a^4):=R0;have d:0<=(1/6)*(b-a)^2 *(b^4+2*b^3*a+3*b^2*a^2+4*b*a^3+5*a^4):=p0;linarith
lemma we {a b c:O} (ha:0<=a) (hb:0<=b) (d:0<c):a^5*b<=(5/6)*c^6*a^6+(1/6)*c^(-30:ℤ)*b^6:=by have h:=wf (a:=c*a) (b:=c⁻¹^5*b) X X;have k:(c*a)^5*(c⁻¹^5*b)=a^5*b:=(by have j:c≠0:=d.ne';field_simp);have g:(c*a)^6=c^6*a^6:=R0;have f:(c⁻¹^5*b)^6=c^(-30:ℤ)*b^6:=(by rw[mP,<- pow_mul,inv_pow,zpow_neg,show (30:ℤ)=((30:ℕ):ℤ) from rfl,zpow_natCast]);rw[k,g,f] at h;linarith
lemma xS (z w:V):|‖z‖^6-‖w‖^6|<=1500*‖w‖^5*‖z-w‖+1500*‖z-w‖^6:=by
 set a:O:=‖z‖;set b:O:=‖w‖;set d:O:=‖z-w‖;have t:0<=a:=P z;have m:0<=b:=P w;have h:0<=d:=P (z-w);have j:|a-b|<=d:=abs_norm_sub_norm_le z w;have n:a<=b+d:=(by linarith[(abs_le.mp j).2]);have g:a^6-b^6=(a-b)*(a^5+a^4*b+a^3*b^2+a^2*b^3+a*b^4+b^5):=R0;have c:0<=a^5+a^4*b+a^3*b^2+a^2*b^3+a*b^4+b^5:=p0;have f:a^5+a^4*b+a^3*b^2+a^2*b^3+a*b^4+b^5<=6*(2*b+d)^5:=(by have x:a^5+a^4*b+a^3*b^2+a^2*b^3+a*b^4+b^5<=6*(a+b)^5:=(by have p:6*(a+b)^5-(a^5+a^4*b+a^3*b^2+a^2*b^3+a*b^4+b^5)=5*a^5+29*a^4*b+59*a^3*b^2+59*a^2*b^3+29*a*b^4+5*b^5:=R0;have q:0<=5*a^5+29*a^4*b+59*a^3*b^2+59*a^2*b^3 +29*a*b^4+5*b^5:=X;linarith);have v:(a+b)^5<=(2*b+d)^5:=ay X K 5;linarith);have k:(2*b+d)^5<=243*(b^5+d^5):=by
  rcases cl b d with s | r
  ·calc
    (2*b+d)^5<=(3*d)^5:=ay X K 5
    _=243*d^5:=R0
    _<=243*(b^5+d^5):=by nlinarith[ce m 5]
  ·calc
    (2*b+d)^5<=(3*b)^5:=ay X K 5
    _=243*b^5:=R0
    _<=243*(b^5+d^5):=by nlinarith[ce h 5]
 rw[g,cd,aO c]
 calc
  |a-b| * (a^5+a^4*b+a^3*b^2+a^2*b^3+a*b^4+b^5)
   <= d*(6*(2*b+d)^5):=bK j f c h
  _<=d*(6*(243*(b^5+d^5))):=aw (aw k U) h
  _=1458*b^5*d+1458*d^6:=R0
  _<=1500*b^5*d+1500*d^6:=by
    have x:0<=b^5*d:=X
    have v:0<=d^6:=X
    linarith
lemma xO (z w:V):‖((‖z‖^4:O):V)*z-((‖w‖^4:O):V)*w‖<=450*‖w‖^4*‖z-w‖+450*‖z-w‖^5:=by
 set a:O:=‖z‖;set b:O:=‖w‖;set d:O:=‖z-w‖;have x:0<=a:=P z;have m:0<=b:=P w;have h:0<=d:=P (z-w);have n:|a-b|<=d:=abs_norm_sub_norm_le z w;have v:a<=b+d:=(by linarith[(abs_le.mp n).2]);have c:((‖z‖^4:O):V)*z-((‖w‖^4:O):V)*w=((‖z‖^4:O):V)*(z-w)+(((‖z‖^4-‖w‖^4:O):V)*w):=(by push_cast;ring);rw[c];have j:=bL (((a^4:O):V)*(z-w)) ((((a^4-b^4:O):V)*w));have N:‖((a^4:O):V)*(z-w)‖=a^4*d:=(by rw[nM,bO,rNN' X]);have I:‖(((a^4-b^4:O):V)*w)‖=|a^4-b^4| * b:=(by rw[nM,bO,c6]);have f:|a^4-b^4|<=4*(2*b+d)^3*d:=by
  have t:a^4-b^4=(a-b)*(a^3+a^2*b+a*b^2+b^3):=R0;have k:0<=a^3+a^2*b+a*b^2+b^3:=X;have s:a^3+a^2*b+a*b^2+b^3<=4*(2*b+d)^3:=(by have r:a^3+a^2*b+a*b^2+b^3<=4*(a+b)^3:=(by have y:4*(a+b)^3-(a^3+a^2*b+a*b^2+b^3)=3*a^3+11*a^2*b+11*a*b^2+3*b^3:=R0;have hp:0<=3*a^3+11*a^2*b+11*a*b^2+3*b^3:=X;linarith);have q:(a+b)^3<=(2*b+d)^3:=ay X K 3;linarith);rw[t,cd,aO k]
  calc
   |a-b| * (a^3+a^2*b+a*b^2+b^3)
    <= d*(4*(2*b+d)^3):=bK n s k h
   _=4*(2*b+d)^3*d:=R0
 have g:a^4+4*(2*b+d)^3*b<=450*(b^4+d^4):=by
  have M:a^4<=(2*b+d)^4:=ay x K 4;have F:4*(2*b+d)^3*b<=4*(2*b+d)^4:=by
   have h3:(2*b+d)^3*b<=(2*b+d)^3*(2*b+d):=aw K X
   calc
    4*(2*b+d)^3*b=4*((2*b+d)^3*b):=R0
    _<=4*((2*b+d)^3*(2*b+d)):=K
    _=4*(2*b+d)^4:=R0
  have E:(2*b+d)^4<=81*(b^4+d^4):=by
   rcases cl b d with C | A
   ·calc
     (2*b+d)^4<=(3*d)^4:=ay X K 4
     _=81*d^4:=R0
     _<=81*(b^4+d^4):=by nlinarith[ce m 4]
   ·calc
     (2*b+d)^4<=(3*b)^4:=ay X K 4
     _=81*b^4:=R0
     _<=81*(b^4+d^4):=by nlinarith[ce h 4]
  have p:0<=b^4+d^4:=X;linarith
 calc
  ‖((a^4:O):V)*(z-w)+(((a^4-b^4:O):V)*w)‖
   <= a^4*d+|a^4-b^4| * b:=by rw[<- N,<- I];exact j
  _<=a^4*d+4*(2*b+d)^3*d*b:=bJ ch (ax f m)
  _=(a^4+4*(2*b+d)^3*b)*d:=R0
  _<=(450*(b^4+d^4))*d:=ax g h
  _=450*b^4*d+450*d^5:=R0
lemma wG {l:O} (s:LS l) {v:C(O,Z →₂[Y] (Z →L[O] V))} (f:∀t∈Icc (-l) l,∀ᵐ x,fderiv O (s.u t) x=v t x) {b a:O} (d:b∈Icc (-l) l) (c:a∈Icc (-l) l) (j:J):∫ x:Z,‖q9 j (s.u b) x-q9 j (s.u a) x‖^2<=‖v b-v a‖^2:=by
 obtain ⟨h,q⟩:=s.schwartz b d;obtain ⟨g,p⟩:=s.schwartz a c;have m:D (λ x:Z=>‖q9 j (s.u b) x-q9 j (s.u a) x‖^2) Y:=(by have r:(λ x:Z=>q9 j (s.u b) x-q9 j (s.u a) x)=λ x=>(q7 j (h-g)) x:=(by ext x;have n:(λ y:Z=>(h-g) y)=λ y=>s.u b y-s.u a y:=(by ext y;change h y-g y=s.u b y-s.u a y;rw[q,p]);change q9 j (s.u b) x-q9 j (s.u a) x=fderiv O (λ y=>(h-g) y) x (e3 j);rw[n];have I:=(qk s d).df (by simp) x;have F:=(qk s c).df (by simp) x;rw[eC I F];rfl);have w:(λ x:Z=>‖q9 j (s.u b) x-q9 j (s.u a) x‖^2)=λ x=>‖(q7 j (h-g)) x‖^2:=(by ext x;rw[eo r x]);rw[w];exact q3 (q7 j (h-g)) 2 U);have k:D (λ x:Z=>‖(v b-v a) x‖^2) Y:=(bk (lA (v b-v a))).mp (bl (v b-v a));rw[<- qD (v b-v a)];refine bs m k ?_;filter_upwards[f b d,f a c,ei (v b) (v a)]with x A z n;have E:‖q9 j (s.u b) x-q9 j (s.u a) x‖<=‖(v b-v a) x‖:=by
  have r:q9 j (s.u b) x-q9 j (s.u a) x=((v b-v a) x) (e3 j):=(by dsimp only[q9];rw[A,z,n,dy,ContinuousLinearMap.sub_apply]);rw[r]
  calc
   ‖((v b-v a) x) (e3 j)‖<=‖(v b-v a) x‖*‖e3 j‖:=cON _ _
   _=‖(v b-v a) x‖:=by rw[yp,dW]
 exact ay (P _) E 2
lemma wz {l:O} (s:LS l) {v:C(O,Z →₂[Y] (Z →L[O] V))} (b:∀t∈Icc (-l) l,∀ᵐ x,fderiv O (s.u t) x=v t x) {t:O} (a:t∈Icc (-l) l) (j:J):∫ x:Z,‖q9 j (s.u t) x‖^2<=‖v t‖^2:=by
 obtain ⟨f,m⟩:=s.schwartz t a;have d:D (λ x:Z=>‖q9 j (s.u t) x‖^2) Y:=(by have h:q9 j (s.u t)=q7 j f:=(by ext x;rw[m];rfl);rw[h];exact q3 (q7 j f) 2 U);have c:D (λ x:Z=>‖(v t) x‖^2) Y:=(bk (lA (v t))).mp (bl (v t));rw[<- qD (v t)];refine bs d c ?_;filter_upwards[b t a]with x k;have g:‖q9 j (s.u t) x‖<=‖v t x‖:=by
  dsimp only[q9];rw[k]
  calc
   ‖(v t x) (e3 j)‖<=‖v t x‖*‖e3 j‖:=cON _ _
   _=‖v t x‖:=by rw[yp,dW]
 exact ay (P _) g 2
lemma xh {l:O} (s:LS l) {v:C(O,Z →₂[Y] (Z →L[O] V))} (f:∀t∈Icc (-l) l,∀ᵐ x,fderiv O (s.u t) x=v t x) {b a:O} (d:b∈Icc (-l) l) (c:a∈Icc (-l) l):∫ x:Z,‖s.u b x-s.u a x‖^6<=4096*(3*‖v b-v a‖^2)^3:=by
 obtain ⟨h,r⟩:=s.schwartz b d;obtain ⟨g,q⟩:=s.schwartz a c;have n:=xw (h-g);have p:∀x:Z,(h-g) x=s.u b x-s.u a x:=λ x=>(by change h x-g x=s.u b x-s.u a x;rw[r,q]);have m:∀j:J,∀x:Z,q9 j (⇑(h-g)) x=q9 j (s.u b) x-q9 j (s.u a) x:=λ j x=>(by have w:(⇑(h-g):Q)=λ y=>s.u b y-s.u a y:=funext p;change fderiv O (⇑(h-g)) x (e3 j)=_;rw[w,eC ((qk s d).df (by simp) x) ((qk s c).df (by simp) x)];rfl);have A:(∫ x:Z,‖(h-g) x‖^6)=∫ x:Z,‖s.u b x-s.u a x‖^6:=bq (B λ x=>by dsimp only;rw[p x]);have z:(∑j:J,∫ x:Z,‖q9 j (⇑(h-g)) x‖^2)=∑j:J,∫ x:Z,‖q9 j (s.u b) x-q9 j (s.u a) x‖^2:=dc rfl λ j _=>bq (B λ x=>by dsimp only;rw[m j x]);rw[A,z] at n;have k:(∑j:J,∫ x:Z,‖q9 j (s.u b) x-q9 j (s.u a) x‖^2)<=3*‖v b-v a‖^2:=by
  calc
   (∑j:J,∫ x:Z,‖q9 j (s.u b) x-q9 j (s.u a) x‖^2)
    <= ∑_j:J,‖v b-v a‖^2:=db λ j _=>wG s f d c j
   _=3*‖v b-v a‖^2:=by simp
 exact n.trans (aw (ay (di λ _ _=>iN λ _=>sN _) k 3) U)
lemma ye {f g:Q} (k:D (λ x:Z=>‖f x‖^2) Y) (h:D (λ x:Z=>‖g x‖^2) Y) (j:D (λ x:Z=>‖f x-g x‖^2) Y) {c:O} (m:0<c):|(∫ x:Z,‖f x‖^2)-(∫ x:Z,‖g x‖^2)|<=c*(∫ x:Z,‖g x‖^2)+(1+1/c)*(∫ x:Z,‖f x-g x‖^2):=by
 rw[<- bB k h]
 calc
  |∫ x:Z,(‖f x‖^2-‖g x‖^2)|
   <= ∫ x:Z,|‖f x‖^2-‖g x‖^2|:=(by simpa only[c6] using bu (λ x:Z=>‖f x‖^2-‖g x‖^2))
  _<=∫ x:Z,(c*‖g x‖^2+(1+1/c)*‖f x-g x‖^2):=by
    refine bt (B λ _=>cb _) ((h.const_mul c).add (j.const_mul (1+1/c))) (B λ x=>?_)
    set a:=‖f x‖
    set b:=‖g x‖
    set d:=‖f x-g x‖
    have n:|a-b|<=d:=abs_norm_sub_norm_le _ _
    have q:a<=b+d:=(by linarith[(abs_le.mp n).2]);have s:|a^2-b^2|<=2*b*d+d^2:=by
     rw[show a^2-b^2=(a-b)*(a+b) by ring,cd,aO (X: 0<=a+b)]
     calc
      |a-b| * (a+b)<=d*(2*b+d):=bK n K X (P _)
      _=2*b*d+d^2:=R0
    have p:2*b*d<=c*b^2+(1/c)*d^2:=(by have h0:0<=(c*b-d)^2/c:=dN (sN _) m.le;have r:c*b^2+(1/c)*d^2-2*b*d=(c*b-d)^2/c:=(by field_simp;ring);linarith);linarith
  _=c*(∫ x:Z,‖g x‖^2)+(1+1/c)*(∫ x:Z,‖f x-g x‖^2):=(by rw[bA (h.const_mul c) (j.const_mul (1+1/c)),bz,bz])
set_option maxHeartbeats 400000 in
lemma x5 {l:O} (s:LS l) (j:J):CO (λ t:O=>∫ x:Z,‖q9 j (s.u t) x‖^2) (Icc (-l) l):=by
 obtain ⟨v,hv⟩:=s.C0H1;intro a g;rw[d4];intro ε h5;obtain ⟨b,F⟩:=s.schwartz a g;have z:D (λ x:Z=>‖q9 j (s.u a) x‖^2) Y:=(by have I:q9 j (s.u a)=q7 j b:=(by ext x;rw[F];rfl);rw[I];exact q3 (q7 j b) 2 U);set d:O:=‖v a‖;have r:0<=d:=P _;have C:=Metric.continuousAt_iff.mp (v.cn.continuousAt (x:=a));set r0:O:=min 1 (ε/(2*(2*d+2)));have E:0<r0:=cv eG (cf h5 X);obtain ⟨hb,w,h6⟩:=C r0 E;refine ⟨hb,w,λ t ht hdist=>?_⟩;have h7:‖v t-v a‖<r0:=(by simpa[cR] using h6 hdist);have m:‖v t-v a‖<=1:=h7.le.trans (ct _ _);have A:‖v t-v a‖<=ε/(2*(2*d+2)):=h7.le.trans (cu _ _);obtain ⟨f,hf⟩:=s.schwartz t ht;have M:D (λ x:Z=>‖q9 j (s.u t) x‖^2) Y:=(by have I:q9 j (s.u t)=q7 j f:=(by ext x;rw[hf];rfl);rw[I];exact q3 (q7 j f) 2 U);have N:=wG s hv ht g j;have ha:=wz s hv g j;have k:D (λ x:Z=>‖q9 j (s.u t) x-q9 j (s.u a) x‖^2) Y:=(by have I:(λ x:Z=>‖q9 j (s.u t) x-q9 j (s.u a) x‖^2)=λ x=>‖(q7 j (f-b)) x‖^2:=(by ext x;have h8:(λ y:Z=>(f-b) y)=λ y=>s.u t y-s.u a y:=(by ext y;change f y-b y=s.u t y-s.u a y;rw[hf,F]);have hp:q9 j (s.u t) x-q9 j (s.u a) x=(q7 j (f-b)) x:=(by change q9 j (s.u t) x-q9 j (s.u a) x=fderiv O (λ y=>(f-b) y) x (e3 j);rw[h8,eC ((qk s ht).df (by simp) x) ((qk s g).df (by simp) x)];rfl);rw[hp]);rw[I];exact q3 (q7 j (f-b)) 2 U);rw[Real.dist_eq];set S:O:=|(∫ x:Z,‖q9 j (s.u t) x‖^2)-(∫ x:Z,‖q9 j (s.u a) x‖^2)|
 have h3:∀c:O,0<c->S<=c*d^2+(1+1/c)*‖v t-v a‖^2:=λ c hc=>(ye M z k hc).trans (bJ (aw ha hc.le) (aw N X));have p:S<=(2*d+2)*‖v t-v a‖:=by
  by_cases h0:‖v t-v a‖=0
  ·have R:∀c:O,0<c->S<=c*d^2:=λ c hc=>by
    have h:=h3 c hc;rw[h0] at h;nlinarith
   have h4:S=0:=by
    by_contra h9
    have q:0<S:=cj (cb _) (Ne.symm h9);have h1:=R (S/(2*(d^2+1))) (cf q X);have hd:S/(2*(d^2+1))*d^2<S:=(by rw[div_mul_eq_mul_div,cA X];nlinarith);linarith
   rw[h4];positivity
  ·have q:0<‖v t-v a‖:=cj (P _) (Ne.symm h0)
   by_cases hK0:d=0
   ·have h:=h3 1 eG
    rw[hK0] at h;nlinarith[m,r]
   ·have n:0<d:=cj r (Ne.symm hK0)
    have h:=h3 (‖v t-v a‖/d) (cf q n);have T:(‖v t-v a‖/d)*d^2 +(1+1/(‖v t-v a‖/d))*‖v t-v a‖^2=2*d*‖v t-v a‖+‖v t-v a‖^2:=(by have h1:‖v t-v a‖≠0:=q.ne';have h2:d≠0:=n.ne';field_simp;ring);rw[T] at h;nlinarith[m]
 calc
  S<=(2*d+2)*‖v t-v a‖:=p
  _<=(2*d+2)*(ε/(2*(2*d+2))):=aw A X
  _=ε/2:=by
    have h9:(2*d+2:O)≠0:=X
    field_simp
  _<ε:=half_lt_self h5
lemma xE {l:O} (s:LS l):CO (λ t:O=>∫ x:Z,‖s.u t x‖^6) (Icc (-l) l):=by
 obtain ⟨v,hv⟩:=s.C0H1;intro a z;rw[d4];intro n F;obtain ⟨m,E⟩:=s.schwartz a z;have g:D (λ x:Z=>‖s.u a x‖^6) Y:=(by rw[E];exact q3 m 6 U);set N:O:=∫ x:Z,‖s.u a x‖^6;have h0:0<=N:=iN λ _=>X;set A:O:=1500*(N+1);have I:0<A:=by dsimp only[A];positivity
 set b:O:=min 1 ((n/(3*A))^(1/6:O));have d:0<b:=cv eG (aI (cf F X) _);have j:b^6<=n/(3*A):=by
  calc
   b^6<=((n/(3*A))^(1/6:O))^6:=ay d.le (cu _ _) 6
   _=n/(3*A):=(by rw[<- aC _ 6,<- aB (cf F X).le];norm_num)
 set c:O:=1500*((1/6)*b^(-30:ℤ)+1)*(4096*27);have k:0<c:=(by dsimp only[c];positivity);have w:=Metric.continuousAt_iff.mp (v.cn.continuousAt (x:=a));set r0:O:=(n/(3*c))^(1/6:O);have C:0<r0:=aI (cf F X) _;obtain ⟨h3,p,R⟩:=w r0 C;refine ⟨h3,p,λ t ht hdist=>?_⟩;have h4:‖v t-v a‖<r0:=(by simpa[cR] using R hdist);have q:‖v t-v a‖^6<n/(3*c):=by
  calc
   ‖v t-v a‖^6<r0^6:=pow_lt_pow_left₀ h4 (P _) U
   _=n/(3*c):=(by rw[<- aC _ 6,<- aB (cf F X).le];norm_num)
 obtain ⟨f,hf⟩:=s.schwartz t ht;have y:D (λ x:Z=>‖s.u t x‖^6) Y:=(by rw[hf];exact q3 f 6 U);have h:D (λ x:Z=>‖s.u t x-s.u a x‖^6) Y:=(by have h5:(λ x:Z=>‖s.u t x-s.u a x‖^6)=λ x=>‖(f-m) x‖^6:=(by ext x;change ‖s.u t x-s.u a x‖^6=‖f x-m x‖^6;rw[hf,E]);rw[h5];exact q3 (f-m) 6 U);rw[Real.dist_eq,<- bB y g];have r:D (λ x:Z=>1500*((5/6)*b^6*‖s.u a x‖^6+((1/6)*b^(-30:ℤ)+1)*‖s.u t x-s.u a x‖^6)) Y:=((g.const_mul _).add (h.const_mul _)).const_mul 1500;have T:|∫ x:Z,(‖s.u t x‖^6-‖s.u a x‖^6)|<=1500*((5/6)*b^6*N+((1/6)*b^(-30:ℤ)+1)*∫ x:Z,‖s.u t x-s.u a x‖^6):=by
  calc
   |∫ x:Z,(‖s.u t x‖^6-‖s.u a x‖^6)|
    <= ∫ x:Z,|‖s.u t x‖^6-‖s.u a x‖^6|:=(by simpa only[c6] using bu (λ x:Z=>‖s.u t x‖^6-‖s.u a x‖^6))
   _<=∫ x:Z,1500*((5/6)*b^6*‖s.u a x‖^6 +((1/6)*b^(-30:ℤ)+1)*‖s.u t x-s.u a x‖^6):=by
     refine bt (B λ _=>cb _) r (B λ x=>?_)
     have h1:=xS (s.u t x) (s.u a x)
     have h2:=we (P (s.u a x)) (P (s.u t x-s.u a x)) d
     linarith
   _=1500*((5/6)*b^6*N +((1/6)*b^(-30:ℤ)+1)*∫ x:Z,‖s.u t x-s.u a x‖^6):=(by rw[bz,bA (g.const_mul _) (h.const_mul _),bz,bz])
 have h1:1500*((5/6)*b^6*N)<=n/3:=by
  calc
   1500*((5/6)*b^6*N)
    <= A*b^6:=by dsimp only[A];nlinarith[ce d.le 6]
   _<=A*(n/(3*A)):=aw j I.le
   _=n/3:=by field_simp
 have h2:1500*(((1/6)*b^(-30:ℤ)+1)*∫ x:Z,‖s.u t x-s.u a x‖^6)<n/3:=by
  have S:∫ x:Z,‖s.u t x-s.u a x‖^6<=4096*27*‖v t-v a‖^6:=by
   calc
    ∫ x:Z,‖s.u t x-s.u a x‖^6
     <= 4096*(3*‖v t-v a‖^2)^3:=xh s hv ht z
    _=4096*27*‖v t-v a‖^6:=R0
  calc
   1500*(((1/6)*b^(-30:ℤ)+1)*∫ x:Z,‖s.u t x-s.u a x‖^6)
    <= c*‖v t-v a‖^6:=by
     have M:(1500:O)*(((1/6)*b^(-30:ℤ)+1) *(4096*27*‖v t-v a‖^6))=c*‖v t-v a‖^6:=(by dsimp only[c];ring)
     rw[<- M]
     exact aw (aw S X) U
   _<c*(n/(3*c)):=mul_lt_mul_of_pos_left q k
   _=n/3:=by field_simp
 linarith
lemma y1 {l:O} (s:LS l):CO (λ t:O=>NLSCritical.energy (s.u t)) (Icc (-l) l):=by have c:CO (λ t:O=>(1/2)*(∑j:J,∫ x:Z,‖q9 j (s.u t) x‖^2) +(1/6)*(∫ x:Z,‖s.u t x‖^6)) (Icc (-l) l):=(continuousOn_const.mul (dv fU λ j _=>x5 s j)).add (continuousOn_const.mul (xE s));refine c.congr λ t ht=>?_;obtain ⟨f,g⟩:=s.schwartz t ht;have a:∀j:J,D (λ x:Z=>‖q9 j (s.u t) x‖^2) Y:=λ j=>(by have d:q9 j (s.u t)=q7 j f:=(by ext x;rw[g];rfl);rw[d];exact q3 (q7 j f) 2 U);have b:D (λ x:Z=>‖s.u t x‖^6) Y:=(by rw[g];exact q3 f 6 U);unfold NLSCritical.energy;change ∫ x:Z,(1/2)*(∑j:J,‖q9 j (s.u t) x‖^2)+(1/6)*‖s.u t x‖^6=_;rw[bA ((bE _ λ j _=>a j).const_mul _) (b.const_mul _),bz,bz,bF _ λ j _=>a j]
lemma w1 {l:O} (s:LS l) {a:Q} (d:Continuous a) (b:D (λ x:Z=>‖a x‖^2) Y) (j:J):CO (λ t:O=>∫ x:Z,(a x*q9 j (s.u t) x).re) (Icc (-l) l):=by
 obtain ⟨v,hv⟩:=s.C0H1;intro g q;rw[d4];intro S h4;set z:O:=∫ x:Z,‖a x‖^2;have h8:0<=z:=iN λ _=>sN _;have A:=Metric.continuousAt_iff.mp (v.cn.continuousAt (x:=g));set T:O:=S/(Real.sqrt (z+1)+1);have C:0<T:=cf h4 X;obtain ⟨h9,w,h5⟩:=A T C;refine ⟨h9,w,λ t ht hdist=>?_⟩;have ha:‖v t-v g‖<T:=by simpa[cR] using h5 hdist
 have m:∀F∈Icc (-l) l,D (λ x:Z=>(a x*q9 j (s.u F) x).re) Y:=by
  intro F h3;obtain ⟨f,hf⟩:=s.schwartz F h3;have R:D (λ x:Z=>‖q9 j (s.u F) x‖^2) Y:=(by have N:q9 j (s.u F)=q7 j f:=(by ext x;rw[hf];rfl);rw[N];exact q3 (q7 j f) 2 U);have hc:Continuous (λ x:Z=>(a x*q9 j (s.u F) x).re):=bU.comp (d.mul ((q6 (qk s h3) (e3 j)).cn));refine ((b.const_mul (1/2)).add (R.const_mul (1/2))).mono' hc.aM (B λ x=>?_);rw[c6]
  calc
   |(a x*q9 j (s.u F) x).re|
    <= ‖a x‖*‖q9 j (s.u F) x‖:=(by rw[<- nM];exact bV _)
   _<=(1/2)*‖a x‖^2+(1/2)*‖q9 j (s.u F) x‖^2:=(by nlinarith[sN (‖a x‖-‖q9 j (s.u F) x‖)])
 rw[Real.dist_eq,<- bB (m t ht) (m g q)];have n:D (λ x:Z=>‖q9 j (s.u t) x-q9 j (s.u g) x‖^2) Y:=(by obtain ⟨f,hf⟩:=s.schwartz t ht;obtain ⟨p,M⟩:=s.schwartz g q;have N:(λ x:Z=>‖q9 j (s.u t) x-q9 j (s.u g) x‖^2)=λ x=>‖(q7 j (f-p)) x‖^2:=(by ext x;have h7:(λ y:Z=>(f-p) y)=λ y=>s.u t y-s.u g y:=(by ext y;change f y-p y=s.u t y-s.u g y;rw[hf,M]);have hp:q9 j (s.u t) x-q9 j (s.u g) x=(q7 j (f-p)) x:=(by change q9 j (s.u t) x-q9 j (s.u g) x=fderiv O (λ y=>(f-p) y) x (e3 j);rw[h7,eC ((qk s ht).df (by simp) x) ((qk s q).df (by simp) x)];rfl);rw[hp]);rw[N];exact q3 (q7 j (f-p)) 2 U);have E:∀c:O,0<c ->
   |∫ x:Z,((a x*q9 j (s.u t) x).re-(a x*q9 j (s.u g) x).re)|<=(c/2)*z+(1/(2*c))*‖v t-v g‖^2:=λ c hc=>by
  calc
   |∫ x:Z,((a x*q9 j (s.u t) x).re-(a x*q9 j (s.u g) x).re)|
    <= ∫ x:Z,|(a x*(q9 j (s.u t) x-q9 j (s.u g) x)).re|:=by
     have hb:∀x:Z,(a x*q9 j (s.u t) x).re-(a x*q9 j (s.u g) x).re=(a x*(q9 j (s.u t) x-q9 j (s.u g) x)).re:=λ x=>(by rw[mul_sub,bZ])
     simp_rw[hb]
     simpa only[c6] using bu (λ x:Z=>(a x*(q9 j (s.u t) x-q9 j (s.u g) x)).re)
   _<=∫ x:Z,((c/2)*‖a x‖^2+(1/(2*c))*‖q9 j (s.u t) x-q9 j (s.u g) x‖^2):=by
     refine bt (B λ _=>cb _) ((b.const_mul (c/2)).add (n.const_mul (1/(2*c)))) (B λ x=>?_)
     have h1:|(a x*(q9 j (s.u t) x-q9 j (s.u g) x)).re|<=‖a x‖*‖q9 j (s.u t) x-q9 j (s.u g) x‖:=(by rw[<- nM];exact bV _)
     have h2:0<=(c*‖a x‖-‖q9 j (s.u t) x-q9 j (s.u g) x‖)^2/(2*c):=dN (sN _) X
     have hh:(c/2)*‖a x‖^2+(1/(2*c))*‖q9 j (s.u t) x-q9 j (s.u g) x‖^2-‖a x‖*‖q9 j (s.u t) x-q9 j (s.u g) x‖=(c*‖a x‖-‖q9 j (s.u t) x-q9 j (s.u g) x‖)^2/(2*c):=(by field_simp;ring)
     linarith
   _=(c/2)*z+(1/(2*c))*∫ x:Z,‖q9 j (s.u t) x-q9 j (s.u g) x‖^2:=(by rw[bA (b.const_mul _) (n.const_mul _),bz,bz])
   _<=(c/2)*z+(1/(2*c))*‖v t-v g‖^2:=bJ ch (aw (wG s hv ht q j) X)
 set r:O:=Real.sqrt (z+1);have k:0<r:=Real.sqrt_pos.mpr X
 by_cases h0:‖v t-v g‖=0
 ·have hd:∀c:O,0<c ->
    |∫ x:Z,((a x*q9 j (s.u t) x).re-(a x*q9 j (s.u g) x).re)|<=(c/2)*z:=λ c hc=>by
   simpa[h0] using E c hc
  have h:=hd (S/(z+1)) (cf h4 X)
  calc
   |∫ x:Z,((a x*q9 j (s.u t) x).re-(a x*q9 j (s.u g) x).re)|
    <= (S/(z+1)/2)*z:=h
   _<S:=by
     rw[div_div,div_mul_eq_mul_div,cA X]
     nlinarith
 ·have I:0<‖v t-v g‖:=cj (P _) (Ne.symm h0)
  have h:=E (‖v t-v g‖/r) (cf I k);have hi:r^2=z+1:=Real.sq_sqrt X;have h6:(‖v t-v g‖/r/2)*z+(1/(2*(‖v t-v g‖/r)))*‖v t-v g‖^2<=r*‖v t-v g‖:=(by have h1:(‖v t-v g‖/r/2)*z<=(‖v t-v g‖/r/2)*r^2:=(by refine aw K X);have h2:(‖v t-v g‖/r/2)*r^2 +(1/(2*(‖v t-v g‖/r)))*‖v t-v g‖^2=r*‖v t-v g‖:=(by have hg:r≠0:=k.ne';have he:‖v t-v g‖≠0:=I.ne';field_simp;ring);linarith)
  calc
   |∫ x:Z,((a x*q9 j (s.u t) x).re-(a x*q9 j (s.u g) x).re)|
    <= r*‖v t-v g‖:=h.trans h6
   _<r*T:=mul_lt_mul_of_pos_left ha k
   _<=S:=by
     dsimp only[T]
     rw[mul_div_assoc',cz X]
     nlinarith
lemma xW (p b d c:O) (j:0<=p) (m:0<=b) (k:0<=d) (f:0<c) (g:c<=1):450*(p*b^4*d+p*d^5)<=450*((5/6)*c^6*(p^6+b^6)+(1/6)*c^6*p^6 +((1/3)*c^(-30:ℤ)+(5/6)*c^(-6:ℤ))*d^6):=by
 have n:p*b^4<=p^5+b^5:=by
  rcases cl p b with t | v
  ·have y:p*b^4<=b^5:=by
    calc
     p*b^4<=b*b^4:=ax t X
     _=b^5:=R0
   linarith[ce j 5]
  ·have y:p*b^4<=p^5:=by
    calc
     p*b^4<=p*p^4:=aw (ay m v 4) j
     _=p^5:=R0
   linarith[ce m 5]
 have s:p*b^4*d<=(5/6)*c^6*(p^6+b^6)+(1/3)*c^(-30:ℤ)*d^6:=(by have y:=we j k f;have h2:=we m k f;have h3:p*b^4*d<=p^5*d+b^5*d:=(by nlinarith[ax n k]);linarith);have r:p*d^5<=(1/6)*c^6*p^6+(5/6)*c^(-6:ℤ)*d^6:=(by have h:=wf (a:=c⁻¹*d) (b:=c^5*p) X X;have C:(c⁻¹*d)^5*(c^5*p)=p*d^5:=(by have z:c≠0:=f.ne';field_simp);have w:(c⁻¹*d)^6=c^(-6:ℤ)*d^6:=(by rw[mP,inv_pow,zpow_neg,show (6:ℤ)=((6:ℕ):ℤ) from rfl,zpow_natCast]);have A:(c^5*p)^6<=c^6*p^6:=(by have x:c^30<=c^6:=pow_le_pow_of_le_one f.le g U;have q:(c^5*p)^6=c^30*p^6:=R0;rw[q];exact ax x X);rw[C,w] at h;linarith);linarith
lemma w8 {l:O} (s:LS l) {a:Q} (c:Continuous a) (b:D (λ x:Z=>‖a x‖^6) Y):CO (λ t:O=>∫ x:Z,(a x*(((‖s.u t x‖^4:O):V)*s.u t x)).re) (Icc (-l) l):=by
 obtain ⟨v,hv⟩:=s.C0H1;intro d w;rw[d4];intro E h0;obtain ⟨C,S⟩:=s.schwartz d w;have m:D (λ x:Z=>‖s.u d x‖^6) Y:=(by rw[S];exact q3 C 6 U);set P6:O:=∫ x:Z,‖a x‖^6;set I0:O:=∫ x:Z,‖s.u d x‖^6;have he:0<=P6:=iN λ _=>X;have hg:0<=I0:=iN λ _=>X;set A:O:=450*((5/6)*(P6+I0)+(1/6)*P6+1);have h5:0<A:=by dsimp only[A];positivity
 set g:O:=min 1 ((E/(2*A))^(1/6:O));have j:0<g:=cv eG (aI (cf h0 X) _);have r:g^6<=E/(2*A):=by
  calc
   g^6<=((E/(2*A))^(1/6:O))^6:=ay j.le (cu _ _) 6
   _=E/(2*A):=(by rw[<- aC _ 6,<- aB (cf h0 X).le];norm_num)
 set k:O:=450*((1/3)*g^(-30:ℤ)+(5/6)*g^(-6:ℤ)+1)*(4096*27);have M:0<k:=(by dsimp only[k];positivity);have N:=Metric.continuousAt_iff.mp (v.cn.continuousAt (x:=d));set r0:O:=(E/(3*k))^(1/6:O);have R:0<r0:=aI (cf h0 X) _;obtain ⟨hh,F,h9⟩:=N r0 R;refine ⟨hh,F,λ t ht hdist=>?_⟩;have hi:‖v t-v d‖<r0:=(by simpa[cR] using h9 hdist);have I:‖v t-v d‖^6<E/(3*k):=by
  calc
   ‖v t-v d‖^6<r0^6:=pow_lt_pow_left₀ hi (P _) U
   _=E/(3*k):=(by rw[<- aC _ 6,<- aB (cf h0 X).le];norm_num)
 have p:∀n∈Icc (-l) l,D (λ x:Z=>(a x*(((‖s.u n x‖^4:O):V)*s.u n x)).re) Y:=by
  intro n h6;obtain ⟨f,hf⟩:=s.schwartz n h6;have h7:D (λ x:Z=>‖s.u n x‖^6) Y:=(by rw[hf];exact q3 f 6 U);have hc:Continuous (λ x:Z=>(a x*(((‖s.u n x‖^4:O):V)*s.u n x)).re):=bU.comp (c.mul ((bR.comp ((qk s h6).cn.norm.pow 4)).mul (qk s h6).cn));refine ((b.const_mul (1/6)).add (h7.const_mul (5/6))).mono' hc.aM (B λ x=>?_);rw[c6]
  calc
   |(a x*(((‖s.u n x‖^4:O):V)*s.u n x)).re|
    <= ‖a x‖*‖s.u n x‖^5:=by
     calc
      |(a x*(((‖s.u n x‖^4:O):V)*s.u n x)).re|
       <= ‖a x*(((‖s.u n x‖^4:O):V)*s.u n x)‖:=bV _
      _=‖a x‖*‖s.u n x‖^5:=(by rw[nM,nM,bO,rNN' X];ring)
   _<=(1/6)*‖a x‖^6+(5/6)*‖s.u n x‖^6:=(by have h:=wf (P (s.u n x)) (P (a x));linarith)
 obtain ⟨f,hf⟩:=s.schwartz t ht;have q:D (λ x:Z=>‖s.u t x-s.u d x‖^6) Y:=(by have hk:(λ x:Z=>‖s.u t x-s.u d x‖^6)=λ x=>‖(f-C) x‖^6:=(by ext x;change ‖s.u t x-s.u d x‖^6=‖f x-C x‖^6;rw[hf,S]);rw[hk];exact q3 (f-C) 6 U);rw[Real.dist_eq,<- bB (p t ht) (p d w)];have z:D (λ x:Z=>(5/6)*g^6*(‖a x‖^6+‖s.u d x‖^6)) Y:=(b.add m).const_mul _;have y:D (λ x:Z=>(1/6)*g^6*‖a x‖^6) Y:=b.const_mul _;have T:D (λ x:Z=>((1/3)*g^(-30:ℤ)+(5/6)*g^(-6:ℤ))*‖s.u t x-s.u d x‖^6) Y:=q.const_mul _;have hd:D (λ x:Z=>450*((5/6)*g^6*(‖a x‖^6+‖s.u d x‖^6) +(1/6)*g^6*‖a x‖^6 +((1/3)*g^(-30:ℤ)+(5/6)*g^(-6:ℤ))*‖s.u t x-s.u d x‖^6)) Y:=((z.add y).add T).const_mul 450;have hb:|∫ x:Z,((a x*(((‖s.u t x‖^4:O):V)*s.u t x)).re-(a x*(((‖s.u d x‖^4:O):V)*s.u d x)).re)|<=450*((5/6)*g^6*(P6+I0)+(1/6)*g^6*P6 +((1/3)*g^(-30:ℤ)+(5/6)*g^(-6:ℤ))*∫ x:Z,‖s.u t x-s.u d x‖^6):=by
  calc
   |∫ x:Z,((a x*(((‖s.u t x‖^4:O):V)*s.u t x)).re-(a x*(((‖s.u d x‖^4:O):V)*s.u d x)).re)|
    <= ∫ x:Z,|(a x*((((‖s.u t x‖^4:O):V)*s.u t x)-(((‖s.u d x‖^4:O):V)*s.u d x))).re|:=by
     have hj:∀x:Z,(a x*(((‖s.u t x‖^4:O):V)*s.u t x)).re-(a x*(((‖s.u d x‖^4:O):V)*s.u d x)).re=(a x*((((‖s.u t x‖^4:O):V)*s.u t x)-(((‖s.u d x‖^4:O):V)*s.u d x))).re:=λ x=>(by rw[mul_sub,bZ])
     simp_rw[hj]
     simpa only[c6] using bu (λ x:Z=>(a x*((((‖s.u t x‖^4:O):V)*s.u t x)-(((‖s.u d x‖^4:O):V)*s.u d x))).re)
   _<=∫ x:Z,450*((5/6)*g^6*(‖a x‖^6+‖s.u d x‖^6) +(1/6)*g^6*‖a x‖^6 +((1/3)*g^(-30:ℤ)+(5/6)*g^(-6:ℤ))*‖s.u t x-s.u d x‖^6):=by
     refine bt (B λ _=>cb _) hd (B λ x=>?_)
     have h3:|(a x*((((‖s.u t x‖^4:O):V)*s.u t x)-(((‖s.u d x‖^4:O):V)*s.u d x))).re|<=450*(‖a x‖*‖s.u d x‖^4*‖s.u t x-s.u d x‖ +‖a x‖*‖s.u t x-s.u d x‖^5):=by
      calc
       |(a x*((((‖s.u t x‖^4:O):V)*s.u t x)-(((‖s.u d x‖^4:O):V)*s.u d x))).re|
        <= ‖a x‖*‖(((‖s.u t x‖^4:O):V)*s.u t x)-(((‖s.u d x‖^4:O):V)*s.u d x)‖:=(by rw[<- nM];exact bV _)
       _<=‖a x‖*(450*‖s.u d x‖^4*‖s.u t x-s.u d x‖ +450*‖s.u t x-s.u d x‖^5):=aw (xO (s.u t x) (s.u d x)) (P _)
       _=_:=R0
     exact h3.trans (xW ‖a x‖ ‖s.u d x‖ ‖s.u t x-s.u d x‖ g (P _) (P _) (P _) j (ct _ _))
   _=_:=(by have h4:D (λ x:Z=>(5/6)*g^6*(‖a x‖^6+‖s.u d x‖^6)+(1/6)*g^6*‖a x‖^6) Y:=z.add y;rw[bz,bA h4 T,bA z y,bz,bz,bz,bA b m])
 have h1:450*((5/6)*g^6*(P6+I0)+(1/6)*g^6*P6)<=E/2:=by
  calc
   450*((5/6)*g^6*(P6+I0)+(1/6)*g^6*P6)
    = 450*((5/6)*(P6+I0)+(1/6)*P6)*g^6:=R0
   _<=A*g^6:=by dsimp only[A];nlinarith[ce j.le 6]
   _<=A*(E/(2*A)):=aw r h5.le
   _=E/2:=by field_simp
 have h2:450*(((1/3)*g^(-30:ℤ)+(5/6)*g^(-6:ℤ)) *∫ x:Z,‖s.u t x-s.u d x‖^6)<E/3:=by
  have ha:∫ x:Z,‖s.u t x-s.u d x‖^6<=4096*27*‖v t-v d‖^6:=by
   calc
    ∫ x:Z,‖s.u t x-s.u d x‖^6
     <= 4096*(3*‖v t-v d‖^2)^3:=xh s hv ht w
    _=4096*27*‖v t-v d‖^6:=R0
  calc
   450*(((1/3)*g^(-30:ℤ)+(5/6)*g^(-6:ℤ)) *∫ x:Z,‖s.u t x-s.u d x‖^6)
    <= k*‖v t-v d‖^6:=by
     have h8:450*((1/3)*g^(-30:ℤ)+(5/6)*g^(-6:ℤ))*(4096*27)<=k:=(by dsimp only[k];linarith)
     calc
      450*(((1/3)*g^(-30:ℤ)+(5/6)*g^(-6:ℤ)) *∫ x:Z,‖s.u t x-s.u d x‖^6)
       <= 450*(((1/3)*g^(-30:ℤ)+(5/6)*g^(-6:ℤ)) *(4096*27*‖v t-v d‖^6)):=aw (aw ha X) U
      _=(450*((1/3)*g^(-30:ℤ)+(5/6)*g^(-6:ℤ))*(4096*27)) *‖v t-v d‖^6:=R0
      _<=k*‖v t-v d‖^6:=ax h8 X
   _<k*(E/(3*k)):=mul_lt_mul_of_pos_left I M
   _=E/3:=by field_simp
 linarith
lemma xd {l:O} (g:0<l) (s:LS l) {a:Q} (d:CD O ∞ a) {R:O} (c:0<R) {b:O} (f:b∈Ioo (-l) l):HD (λ σ=>∫ x:Z,((q2 R x:V)*a x*s.u σ x).re) ((- ∑j:J,∫ x:Z,(G*q9 j (λ y=>(q2 R y:V)*a y) x *q9 j (s.u b) x).re) - ∫ x:Z,(G*((q2 R x:V)*a x) *(((‖s.u b x‖^4:O):V)*s.u b x)).re) b:=by
 have q:a5 O ∞ (uC s.u) (Icc (-l) l ×ˢ univ):=s.smooth;have T:∀j:J,a5 O ∞ (λ p:O × Z=>q9 j (s.u p.1) p.2) (Icc (-l) l ×ˢ univ):=λ j=>wl g q j;have M:∀j:J,a5 O ∞ (λ p:O × Z=>q9 j (q9 j (s.u p.1)) p.2) (Icc (-l) l ×ˢ univ):=λ j=>wl g (T j) j;have h:CD O ∞ (λ y:Z=>(q2 R y:V)*a y):=(aa.contDiff.comp (qd R)).mul d;have k:HC (λ y:Z=>(q2 R y:V)*a y):=((qE c).comp_left c1).mul_right;let F:O->Z->O:=λ m x=>((q2 R x:V)*a x*s.u m x).re;let F':O->Z->O:=λ m x=>((q2 R x:V)*a x *(G*(∑j:J,q9 j (q9 j (s.u m)) x)-G*(((‖s.u m x‖^4:O):V)*s.u m x))).re;have A:Continuous (λ p:O × Z=>(q2 R p.2:V)*a p.2):=h.cn.comp dr;have hj:CO (uC F) (Icc (-l) l ×ˢ univ):=(by have h8:uC F=λ p:O × Z=>((q2 R p.2:V)*a p.2*s.u p.1 p.2).re:=(by funext ⟨m,x⟩;rfl);rw[h8];exact bU.cC (A.cO.mul q.cO));have h9:CO (uC F') (Icc (-l) l ×ˢ univ):=(by have h8:uC F'=λ p:O × Z=>((q2 R p.2:V)*a p.2 *(G*(∑j:J,q9 j (q9 j (s.u p.1)) p.2)-G*(((‖s.u p.1 p.2‖^4:O):V)*s.u p.1 p.2))).re:=(by funext ⟨m,x⟩;rfl);rw[h8];have S:CO (λ p:O × Z=>∑j:J,q9 j (q9 j (s.u p.1)) p.2) (Icc (-l) l ×ˢ univ):=dv fU λ j _=>(M j).cO;have h4:CO (λ p:O × Z=>(((‖s.u p.1 p.2‖^4:O):V)*s.u p.1 p.2)) (Icc (-l) l ×ˢ univ):=(bR.cC ((q.cO.norm).pow 4)).mul q.cO;exact bU.cC (A.cO.mul ((continuousOn_const.mul S).sub (continuousOn_const.mul h4))));have w:∀m∈Ioo (-l) l,∀x:Z,HD (λ r=>F r x) (F' m x) m:=(by intro m h2 x;have hm:=xV s h2 x;have ha:HD (λ r=>s.u r x) (deriv (s.u · x) m) m:=(by have h5:HD (λ r:O=>(r,x)) ((1:O),(0:Z)) m:=(eB m).prodMk (hasDerivAt_const m x);exact (((hm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt m h5).differentiableAt).hasDerivAt);have hb:=s.solution m (d0 h2) x;have hh:deriv (s.u · x) m=G*(∑j:J,q9 j (q9 j (s.u m)) x)-G*(((‖s.u m x‖^4:O):V)*s.u m x):=(by have he:G*deriv (s.u · x) m=(((‖s.u m x‖^4:O):V)*s.u m x) - Δ (s.u m) x:=(by have:=eq_sub_of_add_eq hb;simpa using this);have h1:(-G)*(G*deriv (s.u · x) m)=(-G)*((((‖s.u m x‖^4:O):V)*s.u m x) - Δ (s.u m) x):=ep _ he;rw[<- dQ] at h1;simp only[neg_mul,Complex.I_mul_I,neg_neg,dX] at h1;have hk:CD O 2 (s.u m):=(qk s (d0 h2)).of_le (WithTop.coe_le_coe.mpr le_top);rw[h1,xQ hk x];ring);have hi:=ac.hasFDerivAt.comp_hasDerivAt m (ha.const_mul ((q2 R x:V)*a x));rw[hh] at hi;exact hi);have hg:(Y:Me Z) (cB (0:Z) (2*R))≠⊤:=measure_closedBall_lt_top.ne;have h0:HD (λ m=>∫ x:Z,F m x) (∫ x:Z,F' b x) b:=wS (ey (0:Z) (2*R)) cV hg hj h9 (λ m _ x hx=>by
    rw[d3,d5,not_le] at hx;have hz:=qv c hx.le;exact ⟨by simp[F,hz],by simp[F',hz]⟩)
   w f
 have E:∫ x:Z,F' b x=(- ∑j:J,∫ x:Z,(G*q9 j (λ y=>(q2 R y:V)*a y) x *q9 j (s.u b) x).re) - ∫ x:Z,(G*((q2 R x:V)*a x) *(((‖s.u b x‖^4:O):V)*s.u b x)).re:=(by have z:=qk s (d0 f);have n:∀j:J,D (λ x:Z=>(G*((q2 R x:V)*a x)*q9 j (q9 j (s.u b)) x).re) Y:=λ j=>(by have hc:Continuous (λ x:Z=>(G*((q2 R x:V)*a x)*q9 j (q9 j (s.u b)) x).re):=bU.comp ((H.mul h.cn).mul (q6 (q6 z (e3 j)) (e3 j)).cn);have t:HC (λ x:Z=>(G*((q2 R x:V)*a x)*q9 j (q9 j (s.u b)) x).re):=((k.mul_left).mul_right).comp_left rfl;exact hc.iC t);have C:D (λ x:Z=>(G*((q2 R x:V)*a x)*(((‖s.u b x‖^4:O):V)*s.u b x)).re) Y:=(by have hc:Continuous (λ x:Z=>(G*((q2 R x:V)*a x)*(((‖s.u b x‖^4:O):V)*s.u b x)).re):=bU.comp ((H.mul h.cn).mul ((bR.comp (z.cn.norm.pow 4)).mul z.cn));have t:HC (λ x:Z=>(G*((q2 R x:V)*a x)*(((‖s.u b x‖^4:O):V)*s.u b x)).re):=((k.mul_left).mul_right).comp_left rfl;exact hc.iC t);have N:(λ x:Z=>F' b x)=λ x=>(∑j:J,(G*((q2 R x:V)*a x)*q9 j (q9 j (s.u b)) x).re)-(G*((q2 R x:V)*a x)*(((‖s.u b x‖^4:O):V)*s.u b x)).re:=(by ext x;dsimp only[F'];have h3:(q2 R x:V)*a x *(G*(∑j:J,q9 j (q9 j (s.u b)) x)-G*(((‖s.u b x‖^4:O):V)*s.u b x))=(∑j:J,G*((q2 R x:V)*a x)*q9 j (q9 j (s.u b)) x)-G*((q2 R x:V)*a x)*(((‖s.u b x‖^4:O):V)*s.u b x):=(by rw[mul_sub,<- dQ,dR ((q2 R x:V)*a x) G,de];congr 1;ring);rw[h3,bZ,Complex.re_sum]);rw[N,bB (bE _ λ j _=>n j) C,bF _ λ j _=>n j];have hf:∀j:J,∫ x:Z,(G*((q2 R x:V)*a x)*q9 j (q9 j (s.u b)) x).re=- ∫ x:Z,(G*q9 j (λ y=>(q2 R y:V)*a y) x *q9 j (s.u b) x).re:=λ j=>(by have h6:CD O 1 (λ y:Z=>G*((q2 R y:V)*a y)):=(dC.mul h).of_le (by simp);have I:HC (λ y:Z=>G*((q2 R y:V)*a y)):=k.mul_left;have h7:CD O 1 (q9 j (s.u b)):=(q6 z (e3 j)).of_le (by simp);have h1:=wx h6 I h7 j;have v:∀x:Z,q9 j (λ y:Z=>G*((q2 R y:V)*a y)) x=G*q9 j (λ y:Z=>(q2 R y:V)*a y) x:=λ x=>(by have hd:=(h.df (by simp) x).hasFDerivAt.const_mul G;change fderiv O (λ y:Z=>G*((q2 R y:V)*a y)) x (e3 j)=_;rw[hd.fderiv];rfl);simpa only[v] using h1);simp_rw[hf,Finset.sum_neg_distrib]);rwa[E] at h0
lemma wU {l:O} (s:LS l) {a:Q} (b:CD O ∞ a) {R:O} (c:0<R):CO (λ τ=>(- ∑j:J,∫ x:Z,(G*q9 j (λ y=>(q2 R y:V)*a y) x *q9 j (s.u τ) x).re) - ∫ x:Z,(G*((q2 R x:V)*a x) *(((‖s.u τ x‖^4:O):V)*s.u τ x)).re) (Icc (-l) l):=by have h:CD O ∞ (λ y:Z=>(q2 R y:V)*a y):=(aa.contDiff.comp (qd R)).mul b;have d:HC (λ y:Z=>(q2 R y:V)*a y):=((qE c).comp_left c1).mul_right;have A:CO (λ v=>- ∑j:J,∫ x:Z,(G*q9 j (λ y=>(q2 R y:V)*a y) x *q9 j (s.u v) x).re) (Icc (-l) l):=(by refine (dv fU λ j _=>?_).neg;have k:Continuous (λ x:Z=>G*q9 j (λ y=>(q2 R y:V)*a y) x):=H.mul (q6 h (e3 j)).cn;have f:HC (λ x:Z=>G*q9 j (λ y=>(q2 R y:V)*a y) x):=(qb d (e3 j)).mul_left;have q:Continuous (λ x:Z=>‖G*q9 j (λ y=>(q2 R y:V)*a y) x‖^2):=(cN.pow 2).comp k;have p:HC (λ x:Z=>‖G*q9 j (λ y=>(q2 R y:V)*a y) x‖^2):=f.comp_left (g:=λ z:V=>‖z‖^2) (by simp);have t:D (λ x:Z=>‖G*q9 j (λ y=>(q2 R y:V)*a y) x‖^2) Y:=q.iC p;exact w1 s k t j);have w:CO (λ v=>∫ x:Z,(G*((q2 R x:V)*a x) *(((‖s.u v x‖^4:O):V)*s.u v x)).re) (Icc (-l) l):=(by have k:Continuous (λ x:Z=>G*((q2 R x:V)*a x)):=H.mul h.cn;have f:HC (λ x:Z=>G*((q2 R x:V)*a x)):=d.mul_left;have n:Continuous (λ x:Z=>‖G*((q2 R x:V)*a x)‖^6):=(cN.pow 6).comp k;have m:HC (λ x:Z=>‖G*((q2 R x:V)*a x)‖^6):=f.comp_left (g:=λ z:V=>‖z‖^6) (by simp);have r:D (λ x:Z=>‖G*((q2 R x:V)*a x)‖^6) Y:=n.iC m;exact w8 s k r);exact A.sub w
lemma xs {l:O} (p:0<l) (s:LS l) {a:Q} (c:CD O ∞ a) (g:D (λ x:Z=>‖a x‖^2) Y) (m:D (λ x:Z=>‖a x‖^6) Y) (k:∀j:J,D (λ x:Z=>‖q9 j a x‖^2) Y) {b:O} (d:b∈Ioo (-l) l):HD (λ τ:O=>∫ x:Z,(a x*s.u τ x).re) ((- ∑j:J,∫ x:Z,(G*q9 j a x*q9 j (s.u b) x).re) - ∫ x:Z,(G*a x*(((‖s.u b x‖^4:O):V)*s.u b x)).re) b:=by
 obtain ⟨v,hv⟩:=s.C0H1;obtain ⟨w,T,hx⟩:=x2;obtain ⟨Kv,pj⟩:=ez.exists_bound_of_continuousOn v.cn.cO;set K1:O:=max Kv 0;have pf:0<=K1:=co _ _;have p2:∀r∈Icc (-l) l,‖v r‖<=K1:=λ r A=>(pj r A).trans (cm _ _);let h:O->O:=λ r=>(- ∑j:J,∫ x:Z,(G*q9 j a x*q9 j (s.u r) x).re) - ∫ x:Z,(G*a x*(((‖s.u r x‖^4:O):V)*s.u r x)).re;have M:CO h (Icc (-l) l):=(by have h1:CO (λ r=>- ∑j:J,∫ x:Z,(G*q9 j a x*q9 j (s.u r) x).re) (Icc (-l) l):=(by refine (dv fU λ j _=>?_).neg;have h8:Continuous (λ x:Z=>G*q9 j a x):=H.mul (q6 c (e3 j)).cn;have p6:D (λ x:Z=>‖G*q9 j a x‖^2) Y:=(by simpa[nM] using k j);exact w1 s h8 p6 j);have h2:CO (λ r=>∫ x:Z,(G*a x*(((‖s.u r x‖^4:O):V)*s.u r x)).re) (Icc (-l) l):=(by have h8:Continuous (λ x:Z=>G*a x):=H.mul c.cn;have p5:D (λ x:Z=>‖G*a x‖^6) Y:=(by simpa[nM] using m);exact w8 s h8 p5);exact h1.sub h2);let gR:O->O->O:=λ R r=>∫ x:Z,((q2 R x:V)*a x*s.u r x).re;let hR:O->O->O:=λ R r=>(- ∑j:J,∫ x:Z,(G*q9 j (λ y=>(q2 R y:V)*a y) x *q9 j (s.u r) x).re) - ∫ x:Z,(G*((q2 R x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)).re;have he:∀R:O,1<=R->∀r∈Ioo (-l) l,HD (gR R) (hR R r) r:=λ R hR1 _ A=>xd p s c K A;have S:∀R:O,1<=R -> CO (hR R) (Icc (-l) l):=λ R hR1=>wU s c K;have hw:∀C∈Ioo (-l) l,(∫ x:Z,(a x*s.u C x).re)-(∫ x:Z,(a x*s.u b x).re)=∫ r in b..C,h r:=by
  intro C h9;let q:ℕ->O:=λ n=>(n:O)+1;have h3:∀n:ℕ,0<q n:=λ n=>by dsimp only[q];positivity
  have N:∀n:ℕ,1<=q n:=λ n=>(by dsimp only[q];linarith[cg (α:=O) n]);have z:uIcc b C ⊆ Ioo (-l) l:=λ r A=>⟨lT (cv d.1 h9.1) A.1,ci A.2 (max_lt d.2 h9.2)⟩;have p8:∀n:ℕ,gR (q n) C-gR (q n) b=∫ r in b..C,hR (q n) r:=λ n=>(by symm;exact e8 (λ r A=>he (q n) (N n) r (z A)) ((S (q n) (N n)).mono (z.trans d0)).intervalIntegrable);have I:∀x:Z,Tendsto (λ n:ℕ=>q2 (q n) x) atTop (𝓝 1):=λ x=>by
   refine es.congr' ?_;filter_upwards[eventually_ge_atTop (a8 ‖x‖)]with n hn;symm;exact qF (h3 n) (by
    have h1:(a8 ‖x‖:O)<=(n:O):=Nat.cast_le.mpr hn;have h2:‖x‖<=(a8 ‖x‖:O):=Nat.le_ceil ‖x‖;dsimp only[q];linarith)
  have h0:∀j:J,∀x:Z,Tendsto (λ n:ℕ=>pd j (q2 (q n)) x) atTop (𝓝 0):=λ j x=>(by have p1:Tendsto (λ n:ℕ=>w/((n:O)+1)) atTop (𝓝 0):=es.div_atTop (tendsto_natCast_atTop_atTop.atTop_add es);exact squeeze_zero_norm (λ n=>by simpa[c6] using hx (q n) (h3 n) j x) p1)
  have hj:∀t∈Icc (-l) l,Tendsto (λ n:ℕ=>gR (q n) t) atTop (𝓝 (∫ x:Z,(a x*s.u t x).re)):=λ t ht=>by
   obtain ⟨f,hf⟩:=s.schwartz t ht;have pg:D (λ x:Z=>‖s.u t x‖^2) Y:=(by rw[hf];exact q3 f 2 U);refine ev (λ x=>(1/2)*‖a x‖^2+(1/2)*‖s.u t x‖^2) (λ n=>(bU.comp (((bR.comp (qd (q n)).cn).mul c.cn).mul (qk s ht).cn)).aM) ((g.const_mul _).add (pg.const_mul _)) (λ n=>B λ x=>by
     rw[c6]
     calc
      |((q2 (q n) x:V)*a x*s.u t x).re|
       <= ‖(q2 (q n) x:V)*a x*s.u t x‖:=bV _
      _=q2 (q n) x*(‖a x‖*‖s.u t x‖):=(by rw[nM,nM,bO,rNN' (qx _ _),dQ])
      _<=1*(‖a x‖*‖s.u t x‖):=ax (qy _ _) X
      _<=(1/2)*‖a x‖^2+(1/2)*‖s.u t x‖^2:=by nlinarith[sN (‖a x‖-‖s.u t x‖)])
    (B λ x=>by
     have h1:Tendsto (λ n:ℕ=>((q2 (q n) x:V)*a x*s.u t x)) atTop (𝓝 ((1:V)*a x*s.u t x)):=(((bR.tendsto 1).comp (I x)).mul_const (a x)).mul_const (s.u t x);have h2:Tendsto (λ n:ℕ=>((q2 (q n) x:V)*a x*s.u t x).re) atTop (𝓝 (((1:V)*a x*s.u t x).re)):=(bU.tendsto _).comp h1;simpa only[dX] using h2)
  have hc:∀r∈Icc (-l) l,Tendsto (λ n:ℕ=>hR (q n) r) atTop (𝓝 (h r)):=by
   intro r A;obtain ⟨f,hf⟩:=s.schwartz r A;have hk:∀j:J,D (λ x:Z=>‖q9 j (s.u r) x‖^2) Y:=λ j=>(by have p3:q9 j (s.u r)=q7 j f:=(by ext x;rw[hf];rfl);rw[p3];exact q3 (q7 j f) 2 U);have hi:D (λ x:Z=>‖s.u r x‖^10) Y:=(by rw[hf];exact q3 f 10 U);have hd:∀j:J,Tendsto (λ n:ℕ=>∫ x:Z,(G *q9 j (λ y=>(q2 (q n) y:V)*a y) x*q9 j (s.u r) x).re) atTop (𝓝 (∫ x:Z,(G*q9 j a x*q9 j (s.u r) x).re)):=λ j=>by
    have p9:D (λ x:Z=>w^2*‖a x‖^2+‖q9 j a x‖^2+(1/2)*‖q9 j (s.u r) x‖^2) Y:=((g.const_mul (w^2)).add (k j)).add ((hk j).const_mul (1/2));refine ev _ (λ n=>?_) p9 (λ n=>?_) ?_
    ·have h6:CD O ∞ (λ y:Z=>(q2 (q n) y:V)*a y):=(aa.contDiff.comp (qd (q n))).mul c
     exact (bU.comp ((H.mul (q6 h6 (e3 j)).cn).mul (q6 (qk s A) (e3 j)).cn)).aM
    ·refine B λ x=>?_
     rw[wh j ((qd (q n)).df (by simp) x) (c.df (by simp) x),c6];have E:‖(pd j (q2 (q n)) x:V)*a x +(q2 (q n) x:V)*q9 j a x‖<=w*‖a x‖+‖q9 j a x‖:=by
      calc
       ‖(pd j (q2 (q n)) x:V)*a x+(q2 (q n) x:V)*q9 j a x‖
        <= ‖(pd j (q2 (q n)) x:V)*a x‖+‖(q2 (q n) x:V)*q9 j a x‖:=bL _ _
       _=|pd j (q2 (q n)) x| * ‖a x‖+q2 (q n) x*‖q9 j a x‖:=(by rw[nM,nM,bO,bO,c6,rNN' (qx _ _)])
       _<=(w/q n)*‖a x‖+1*‖q9 j a x‖:=bJ (ax (hx (q n) (h3 n) j x) (P _)) (ax (qy _ _) (P _))
       _<=w*‖a x‖+‖q9 j a x‖:=by
         have pa:w/q n<=w:=div_le_self T.le (N n)
         nlinarith[P (a x)]
     have p7:|(G*((pd j (q2 (q n)) x:V)*a x +(q2 (q n) x:V)*q9 j a x)*q9 j (s.u r) x).re|<=(w*‖a x‖+‖q9 j a x‖)*‖q9 j (s.u r) x‖:=by
      calc
       |(G*((pd j (q2 (q n)) x:V)*a x +(q2 (q n) x:V)*q9 j a x)*q9 j (s.u r) x).re|
        <= ‖G*((pd j (q2 (q n)) x:V)*a x +(q2 (q n) x:V)*q9 j a x)*q9 j (s.u r) x‖:=bV _
       _=‖(pd j (q2 (q n)) x:V)*a x +(q2 (q n) x:V)*q9 j a x‖*‖q9 j (s.u r) x‖:=(by rw[nM,nM,bP,dX])
       _<=(w*‖a x‖+‖q9 j a x‖)*‖q9 j (s.u r) x‖:=ax E (P _)
     have pl:(w*‖a x‖+‖q9 j a x‖)*‖q9 j (s.u r) x‖<=w^2*‖a x‖^2+‖q9 j a x‖^2+(1/2)*‖q9 j (s.u r) x‖^2:=(by nlinarith[sN (w*‖a x‖+‖q9 j a x‖-‖q9 j (s.u r) x‖),sN (w*‖a x‖-‖q9 j a x‖)]);linarith
    ·refine B λ x=>?_
     have ph:∀n:ℕ,q9 j (λ y=>(q2 (q n) y:V)*a y) x=(pd j (q2 (q n)) x:V)*a x+(q2 (q n) x:V)*q9 j a x:=λ n=>wh j ((qd (q n)).df (by simp) x) (c.df (by simp) x);simp_rw[ph];have h1:Tendsto (λ n:ℕ=>(pd j (q2 (q n)) x:V)*a x+(q2 (q n) x:V)*q9 j a x) atTop (𝓝 (q9 j a x)):=(by have ha:=((bR.tendsto 0).comp (h0 j x)).mul_const (a x);have hb:=((bR.tendsto 1).comp (I x)).mul_const (q9 j a x);simpa using ha.add hb);exact (bU.tendsto _).comp ((h1.const_mul G).mul_const (q9 j (s.u r) x))
   have hu: Tendsto (λ n:ℕ=>∫ x:Z,(G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)).re) atTop (𝓝 (∫ x:Z,(G*a x*(((‖s.u r x‖^4:O):V)*s.u r x)).re)):=by
    refine ev (λ x=>(1/2)*‖a x‖^2+(1/2)*‖s.u r x‖^10) (λ n=>(bU.comp ((H.mul ((bR.comp (qd (q n)).cn).mul c.cn)).mul ((bR.comp ((qk s A).cn.norm.pow 4)).mul (qk s A).cn))).aM) ((g.const_mul _).add (hi.const_mul _)) (λ n=>B λ x=>by
      rw[c6]
      calc
       |(G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)).re|
        <= ‖G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)‖:=bV _
       _=q2 (q n) x*(‖a x‖*‖s.u r x‖^5):=(by rw[nM,nM,bP,dX,nM,nM,bO,bO,rNN' (qx _ _),rNN' (X: 0<=‖s.u r x‖^4)];ring)
       _<=1*(‖a x‖*‖s.u r x‖^5):=ax (qy _ _) X
       _<=(1/2)*‖a x‖^2+(1/2)*‖s.u r x‖^10:=by
         have h:=sN (‖a x‖-‖s.u r x‖^5)
         have hp:(‖s.u r x‖^5)^2=‖s.u r x‖^10:=R0
         nlinarith)
     (B λ x=>by
      have h1:Tendsto (λ n:ℕ=>G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)) atTop (𝓝 (G*((1:V)*a x)*(((‖s.u r x‖^4:O):V)*s.u r x))):=((((bR.tendsto 1).comp (I x)).mul_const (a x)).const_mul G).mul_const ((((‖s.u r x‖^4:O):V)*s.u r x));have h2:Tendsto (λ n:ℕ=>(G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)).re) atTop (𝓝 ((G*((1:V)*a x)*(((‖s.u r x‖^4:O):V)*s.u r x)).re)):=(bU.tendsto _).comp h1;simpa only[dX] using h2)
   exact (tendsto_finset_sum fU λ j _=>hd j).neg.sub hu
  set pc:O:=(∑j:J,(w^2*(∫ x:Z,‖a x‖^2)+(∫ x:Z,‖q9 j a x‖^2) +(1/2)*K1^2))+(1/2)*(∫ x:Z,‖a x‖^2);let h4:O->O:=λ r=>pc+(1/2)*(∫ x:Z,‖s.u r x‖^10);have h7:IntervalIntegrable h4 Y b C:=(by have hs:uIoc b C ⊆ Icc (-l) l:=uIoc_subset_uIcc.trans (z.trans d0);have pb:IntervalIntegrable (λ r=>∫ x:Z,‖s.u r x‖^10) Y b C:=(by rw[intervalIntegrable_iff];exact s.L10_loc.mono_set hs);exact intervalIntegrable_const.add (pb.const_mul (1/2)));have hh:∀n:ℕ,∀r∈Icc (-l) l,‖hR (q n) r‖<=h4 r:=by
   intro n r A;obtain ⟨f,hf⟩:=s.schwartz r A;have hk:∀j:J,D (λ x:Z=>‖q9 j (s.u r) x‖^2) Y:=λ j=>(by have p3:q9 j (s.u r)=q7 j f:=(by ext x;rw[hf];rfl);rw[p3];exact q3 (q7 j f) 2 U);have hi:D (λ x:Z=>‖s.u r x‖^10) Y:=(by rw[hf];exact q3 f 10 U);have hq:∀j:J,
     |∫ x:Z,(G*q9 j (λ y=>(q2 (q n) y:V)*a y) x *q9 j (s.u r) x).re|<=w^2*(∫ x:Z,‖a x‖^2)+(∫ x:Z,‖q9 j a x‖^2)+(1/2)*K1^2:=λ j=>by
    have hy:D (λ x:Z=>w^2*‖a x‖^2+‖q9 j a x‖^2+(1/2)*‖q9 j (s.u r) x‖^2) Y:=((g.const_mul (w^2)).add (k j)).add ((hk j).const_mul (1/2))
    calc
     |∫ x:Z,(G*q9 j (λ y=>(q2 (q n) y:V)*a y) x *q9 j (s.u r) x).re|
      <= ∫ x:Z,|(G*q9 j (λ y=>(q2 (q n) y:V)*a y) x *q9 j (s.u r) x).re|:=(by simpa only[c6] using bu (λ x:Z=>(G*q9 j (λ y=>(q2 (q n) y:V)*a y) x *q9 j (s.u r) x).re))
     _<=∫ x:Z,(w^2*‖a x‖^2+‖q9 j a x‖^2+(1/2)*‖q9 j (s.u r) x‖^2):=by
       refine bt (B λ _=>cb _) hy (B λ x=>?_)
       dsimp only
       rw[wh j ((qd (q n)).df (by simp) x) (c.df (by simp) x)]
       have E:‖(pd j (q2 (q n)) x:V)*a x +(q2 (q n) x:V)*q9 j a x‖<=w*‖a x‖+‖q9 j a x‖:=by
        calc
         ‖(pd j (q2 (q n)) x:V)*a x+(q2 (q n) x:V)*q9 j a x‖
          <= ‖(pd j (q2 (q n)) x:V)*a x‖+‖(q2 (q n) x:V)*q9 j a x‖:=bL _ _
         _=|pd j (q2 (q n)) x| * ‖a x‖+q2 (q n) x*‖q9 j a x‖:=(by rw[nM,nM,bO,bO,c6,rNN' (qx _ _)])
         _<=(w/q n)*‖a x‖+1*‖q9 j a x‖:=bJ (ax (hx (q n) (h3 n) j x) (P _)) (ax (qy _ _) (P _))
         _<=w*‖a x‖+‖q9 j a x‖:=by
           have pa:w/q n<=w:=div_le_self T.le (N n)
           nlinarith[P (a x)]
       have p7:|(G*((pd j (q2 (q n)) x:V)*a x +(q2 (q n) x:V)*q9 j a x)*q9 j (s.u r) x).re|<=(w*‖a x‖+‖q9 j a x‖)*‖q9 j (s.u r) x‖:=by
        calc
         |(G*((pd j (q2 (q n)) x:V)*a x +(q2 (q n) x:V)*q9 j a x)*q9 j (s.u r) x).re|
          <= ‖G*((pd j (q2 (q n)) x:V)*a x +(q2 (q n) x:V)*q9 j a x)*q9 j (s.u r) x‖:=bV _
         _=‖(pd j (q2 (q n)) x:V)*a x +(q2 (q n) x:V)*q9 j a x‖*‖q9 j (s.u r) x‖:=(by rw[nM,nM,bP,dX])
         _<=(w*‖a x‖+‖q9 j a x‖)*‖q9 j (s.u r) x‖:=ax E (P _)
       nlinarith[sN (w*‖a x‖+‖q9 j a x‖-‖q9 j (s.u r) x‖),sN (w*‖a x‖-‖q9 j a x‖)]
     _=w^2*(∫ x:Z,‖a x‖^2)+(∫ x:Z,‖q9 j a x‖^2) +(1/2)*(∫ x:Z,‖q9 j (s.u r) x‖^2):=(by have p4:D (λ x:Z=>w^2*‖a x‖^2+‖q9 j a x‖^2) Y:=(g.const_mul (w^2)).add (k j);rw[bA p4 ((hk j).const_mul (1/2)),bA (g.const_mul (w^2)) (k j),bz,bz])
     _<=w^2*(∫ x:Z,‖a x‖^2)+(∫ x:Z,‖q9 j a x‖^2)+(1/2)*K1^2:=(by have h1:=wz s hv A j;have h2:‖v r‖^2<=K1^2:=ay (P _) (p2 r A) 2;linarith)
   have pe:
     |∫ x:Z,(G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)).re|<=(1/2)*(∫ x:Z,‖a x‖^2)+(1/2)*(∫ x:Z,‖s.u r x‖^10):=by
    calc
     |∫ x:Z,(G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)).re|
      <= ∫ x:Z,|(G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)).re|:=(by simpa only[c6] using bu (λ x:Z=>(G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)).re))
     _<=∫ x:Z,((1/2)*‖a x‖^2+(1/2)*‖s.u r x‖^10):=by
       refine bt (B λ _=>cb _) ((g.const_mul _).add (hi.const_mul _)) (B λ x=>?_)
       calc
        |(G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)).re|
         <= ‖G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)‖:=bV _
        _=q2 (q n) x*(‖a x‖*‖s.u r x‖^5):=(by rw[nM,nM,bP,dX,nM,nM,bO,bO,rNN' (qx _ _),rNN' (X: 0<=‖s.u r x‖^4)];ring)
        _<=1*(‖a x‖*‖s.u r x‖^5):=ax (qy _ _) X
        _<=(1/2)*‖a x‖^2+(1/2)*‖s.u r x‖^10:=by
          have h:=sN (‖a x‖-‖s.u r x‖^5)
          have hp:(‖s.u r x‖^5)^2=‖s.u r x‖^10:=R0
          nlinarith
     _=(1/2)*(∫ x:Z,‖a x‖^2)+(1/2)*(∫ x:Z,‖s.u r x‖^10):=(by rw[bA (g.const_mul _) (hi.const_mul _),bz,bz])
   rw[c6];dsimp only[hR,h4,pc]
   calc
    |(- ∑j:J,∫ x:Z,(G*q9 j (λ y=>(q2 (q n) y:V)*a y) x *q9 j (s.u r) x).re) - ∫ x:Z,(G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)).re|
     <= |∑j:J,∫ x:Z,(G*q9 j (λ y=>(q2 (q n) y:V)*a y) x *q9 j (s.u r) x).re| +
      |∫ x:Z,(G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)).re|:=by
      have:=abs_sub (- ∑j:J,∫ x:Z,(G*q9 j (λ y=>(q2 (q n) y:V)*a y) x *q9 j (s.u r) x).re) (∫ x:Z,(G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)).re)
      simpa only[abs_neg] using this
    _<=(∑j:J,|∫ x:Z,(G*q9 j (λ y=>(q2 (q n) y:V)*a y) x *q9 j (s.u r) x).re|) +
      |∫ x:Z,(G*((q2 (q n) x:V)*a x) *(((‖s.u r x‖^4:O):V)*s.u r x)).re|:=
      bJ (Finset.abs_sum_le_sum_abs _ _) ch
    _<=(∑j:J,(w^2*(∫ x:Z,‖a x‖^2)+(∫ x:Z,‖q9 j a x‖^2) +(1/2)*K1^2))+(1/2)*(∫ x:Z,‖a x‖^2) +(1/2)*(∫ x:Z,‖s.u r x‖^10):=by
      have pk:=db λ j (_:j∈fU)=>hq j
      linarith
  have ho:Tendsto (λ n:ℕ=>∫ r in b..C,hR (q n) r) atTop (𝓝 (∫ r in b..C,h r)):=by
   refine e9 h4 ?_ ?_ h7 ?_
   ·exact B λ n=>(((S (q n) (N n)).mono (uIoc_subset_uIcc.trans (z.trans d0))).aM measurableSet_uIoc)
   ·exact B λ n=>B λ r A=>hh n r (z (uIoc_subset_uIcc A) |> d0)
   ·exact B λ r A=>hc r (z (uIoc_subset_uIcc A) |> d0)
  have hg:Tendsto (λ n:ℕ=>gR (q n) C-gR (q n) b) atTop (𝓝 ((∫ x:Z,(a x*s.u C x).re)-(∫ x:Z,(a x*s.u b x).re))):=(hj C (d0 h9)).sub (hj b (d0 d));exact et hg (by simpa only[p8] using ho)
 have F:Ioo (-l) l∈𝓝 b:=isOpen_Ioo.mem_nhds d;have h5:HD (λ t=>∫ r in b..t,h r) (h b) b:=(by have hr:ContinuousAt h b:=(M b (d0 d)).continuousAt (Filter.mem_of_superset F d0);have hm:∀ᶠ t in 𝓝 b,IntervalIntegrable h Y b t:=(by filter_upwards[F]with t ht;have hs:uIcc b t ⊆ Icc (-l) l:=λ r A=>⟨(lT (cv d.1 ht.1) A.1).le,(ci A.2 (max_lt d.2 ht.2)).le⟩;exact (M.mono hs).intervalIntegrable);exact intervalIntegral.integral_hasDerivAt_right (hm.self_of_nhds) ((M.mono d0).stronglyMeasurableAtFilter isOpen_Ioo b d) hr);have hz:(λ t=>∫ x:Z,(a x*s.u t x).re) =ᶠ[𝓝 b] λ t=>(∫ r in b..t,h r)+(∫ x:Z,(a x*s.u b x).re):=(by filter_upwards[F]with t ht;linarith[hw t ht]);exact (h5.add_const (∫ x:Z,(a x*s.u b x).re)).congr_of_eventuallyEq hz
lemma xp {l:O} (n:0<l) (s:LS l) {c:O} (d:c∈Ioo (-l) l):∃g:O->O,HD g 0 c/\∀t₁∈Icc (-l) l,g t₁ - g c<=NLSCritical.energy (s.u t₁)-NLSCritical.energy (s.u c):=by
 obtain ⟨q,A⟩:=s.schwartz c (d0 d);have p:CD O ∞ (s.u c):=qk s (d0 d);let t:Q:=λ x=>(((‖s.u c x‖^4:O):V)*L (s.u c x))-L (∑j:J,q9 j (q9 j (s.u c)) x);have C:CD O ∞ t:=by
  have ho:CD O ∞ (λ x:Z=>‖s.u c x‖^4):=by
   have h1:CD O ∞ (λ x:Z=>(s.u c x).re^2+(s.u c x).im^2):=((ac.contDiff.comp p).pow 2).add ((ad.contDiff.comp p).pow 2);have h4:(λ x:Z=>‖s.u c x‖^4)=λ x=>((s.u c x).re^2+(s.u c x).im^2)^2:=by
    ext x;have u5:‖s.u c x‖^2=(s.u c x).re^2+(s.u c x).im^2:=(by rw[<- bW,bX];ring)
    calc
     ‖s.u c x‖^4=(‖s.u c x‖^2)^2:=R0
     _=_:=by rw[u5]
   rw[h4];exact h1.pow 2
  have ul:CD O ∞ (λ x:Z=>((‖s.u c x‖^4:O):V)*L (s.u c x)):=(aa.contDiff.comp ho).mul (ab.contDiff.comp p);have ug:CD O ∞ (λ x:Z=>L (∑j:J,q9 j (q9 j (s.u c)) x)):=ab.contDiff.comp (ContDiff.sum λ j _=>q6 (q6 p (e3 j)) (e3 j));exact ul.sub ug
 have I:∀j:J,q9 j (q9 j (s.u c))=q7 j (q7 j q):=λ j=>by
  ext x;have h1:q9 j (s.u c)=q7 j q:=by ext y;rw[A];rfl
  change q9 j (q9 j (s.u c)) x=q9 j (q7 j q) x;rw[h1]
 have ps:∀j k:J,q9 k (q9 j (q9 j (s.u c)))=q7 k (q7 j (q7 j q)):=λ j k=>(by ext x;change q9 k (q9 j (q9 j (s.u c))) x=q9 k (q7 j (q7 j q)) x;rw[I j]);have r:∀m:ℕ,1<=m->D (λ x:Z=>‖t x‖^m) Y:=λ m hm=>by
  have h8:D (λ x:Z=>‖s.u c x‖^(5*m)) Y:=(by rw[A];exact q3 q (5*m) (by omega));have ph:∀j:J,D (λ x:Z=>‖q9 j (q9 j (s.u c)) x‖^m) Y:=λ j=>(by rw[I j];exact q3 (q7 j (q7 j q)) m hm);have hn:D (λ x:Z=>(4:O)^m*(‖s.u c x‖^(5*m)+∑j:J,‖q9 j (q9 j (s.u c)) x‖^m)) Y:=(h8.add (bE _ λ j _=>ph j)).const_mul ((4:O)^m);refine hn.mono' (C.cn.norm.pow m).aM (B λ x=>?_);rw[rNN' (ce (P _) m)];have ur:‖t x‖<=‖s.u c x‖^5+∑j:J,‖q9 j (q9 j (s.u c)) x‖:=by
   dsimp only[t]
   calc
    ‖(((‖s.u c x‖^4:O):V)*L (s.u c x))-L (∑j:J,q9 j (q9 j (s.u c)) x)‖
     <= ‖(((‖s.u c x‖^4:O):V)*L (s.u c x))‖ +‖L (∑j:J,q9 j (q9 j (s.u c)) x)‖:=bM _ _
    _=‖s.u c x‖^5+‖∑j:J,q9 j (q9 j (s.u c)) x‖:=(by rw[nM,bO,rNN' X,bN,bN];ring)
    _<=‖s.u c x‖^5+∑j:J,‖q9 j (q9 j (s.u c)) x‖:=bJ ch (norm_sum_le _ _)
  have ud:∃a∈({‖s.u c x‖^5,‖q9 0 (q9 0 (s.u c)) x‖,‖q9 1 (q9 1 (s.u c)) x‖,‖q9 2 (q9 2 (s.u c)) x‖}:Finset O),‖t x‖<=4*a:=(by set s4:Finset O:={‖s.u c x‖^5,‖q9 0 (q9 0 (s.u c)) x‖,‖q9 1 (q9 1 (s.u c)) x‖,‖q9 2 (q9 2 (s.u c)) x‖};have um:s4.Nonempty:=(by simp[s4]);obtain ⟨a,M,h5⟩:=s4.exists_max_image id um;refine ⟨a,M,?_⟩;have h0:‖s.u c x‖^5<=a:=h5 _ (by simp[s4]);have h1:‖q9 0 (q9 0 (s.u c)) x‖<=a:=h5 _ (by simp[s4]);have h2:‖q9 1 (q9 1 (s.u c)) x‖<=a:=h5 _ (by simp[s4]);have h3:‖q9 2 (q9 2 (s.u c)) x‖<=a:=h5 _ (by simp[s4]);have hj:∑j:J,‖q9 j (q9 j (s.u c)) x‖=‖q9 0 (q9 0 (s.u c)) x‖+‖q9 1 (q9 1 (s.u c)) x‖+‖q9 2 (q9 2 (s.u c)) x‖:=(by simp[Fin.sum_univ_three]);linarith);obtain ⟨a,M,u6⟩:=ud;have up:0<=a:=(by simp only[Finset.mem_insert,Finset.mem_singleton] at M;rcases M with rfl | rfl | rfl | rfl <;> positivity);have pt:a^m<=‖s.u c x‖^(5*m)+∑j:J,‖q9 j (q9 j (s.u c)) x‖^m:=by
   have hj:∑j:J,‖q9 j (q9 j (s.u c)) x‖^m=‖q9 0 (q9 0 (s.u c)) x‖^m+‖q9 1 (q9 1 (s.u c)) x‖^m +‖q9 2 (q9 2 (s.u c)) x‖^m:=(by simp[Fin.sum_univ_three]);rw[hj];simp only[Finset.mem_insert,Finset.mem_singleton] at M;rcases M with rfl | rfl | rfl | rfl
   ·rw[<- pow_mul];linarith[ce (P (q9 0 (q9 0 (s.u c)) x)) m,ce (P (q9 1 (q9 1 (s.u c)) x)) m,ce (P (q9 2 (q9 2 (s.u c)) x)) m]
   ·linarith[ce (P (s.u c x)) (5*m),ce (P (q9 1 (q9 1 (s.u c)) x)) m,ce (P (q9 2 (q9 2 (s.u c)) x)) m]
   ·linarith[ce (P (s.u c x)) (5*m),ce (P (q9 0 (q9 0 (s.u c)) x)) m,ce (P (q9 2 (q9 2 (s.u c)) x)) m]
   ·linarith[ce (P (s.u c x)) (5*m),ce (P (q9 0 (q9 0 (s.u c)) x)) m,ce (P (q9 1 (q9 1 (s.u c)) x)) m]
  calc
   ‖t x‖^m<=(4*a)^m:=ay (P _) u6 m
   _=4^m*a^m:=mP 4 a m
   _<=4^m*(‖s.u c x‖^(5*m)+∑j:J,‖q9 j (q9 j (s.u c)) x‖^m):=aw pt X
 have pc:∀k:J,D (λ x:Z=>‖q9 k t x‖^2) Y:=λ k=>by
  have pr:∀x:Z,q9 k (λ y:Z=>((‖s.u c y‖^4:O):V)*L (s.u c y)) x=((4*‖s.u c x‖^2*(L (s.u c x)*q9 k (s.u c) x).re:O):V) *L (s.u c x) +((‖s.u c x‖^4:O):V)*L (q9 k (s.u c) x):=λ x=>(by have p2:=(p.df (by simp) x).hasFDerivAt;have u2:=ac.hasFDerivAt.comp x p2;have un:=ad.hasFDerivAt.comp x p2;have pn:HasFDerivAt (λ y:Z=>‖s.u c y‖^2) ((2*(s.u c x).re)•(ac.comp (fderiv O (s.u c) x)) +(2*(s.u c x).im)•(ad.comp (fderiv O (s.u c) x))) x:=(by have h1:HasFDerivAt (λ y:Z=>(s.u c y).re^2+(s.u c y).im^2) ((2•(s.u c x).re^(2-1))•(ac.comp (fderiv O (s.u c) x)) +(2•(s.u c x).im^(2-1))•(ad.comp (fderiv O (s.u c) x))) x:=(u2.pow 2).add (un.pow 2);have pb:(λ y:Z=>‖s.u c y‖^2)=λ y=>(s.u c y).re^2+(s.u c y).im^2:=(by ext y;rw[<- bW,bX];ring);rw[pb];convert h1 using 1;ext v;simp[two_smul];ring);have p8:HasFDerivAt (λ y:Z=>‖s.u c y‖^4) ((2*‖s.u c x‖^2)•((2*(s.u c x).re)•(ac.comp (fderiv O (s.u c) x)) +(2*(s.u c x).im)•(ad.comp (fderiv O (s.u c) x)))) x:=(by have h1:HasFDerivAt (λ y:Z=>(‖s.u c y‖^2)^2) ((2•(‖s.u c x‖^2)^(2-1))•((2*(s.u c x).re)•(ac.comp (fderiv O (s.u c) x)) +(2*(s.u c x).im)•(ad.comp (fderiv O (s.u c) x)))) x:=pn.pow 2;have pb:(λ y:Z=>‖s.u c y‖^4)=λ y=>(‖s.u c y‖^2)^2:=(by ext y;ring);rw[pb];convert h1 using 1;ext v;simp[two_smul];ring);have pj:HasFDerivAt (λ y:Z=>L (s.u c y)) (ab.toContinuousLinearMap.comp (fderiv O (s.u c) x)) x:=ab.hasFDerivAt.comp x p2;have u3:HasFDerivAt (λ y:Z=>((‖s.u c y‖^4:O):V)*L (s.u c y)) (((‖s.u c x‖^4:O):V)•(ab.toContinuousLinearMap.comp (fderiv O (s.u c) x)) +L (s.u c x)•(aa.comp ((2*‖s.u c x‖^2)•((2*(s.u c x).re)•(ac.comp (fderiv O (s.u c) x)) +(2*(s.u c x).im)•(ad.comp (fderiv O (s.u c) x)))))) x:=(aa.hasFDerivAt.comp x p8).mul pj;change fderiv O _ x (e3 k)=_;rw[u3.fderiv];simp only[add_apply,smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.reCLM_apply,Complex.imCLM_apply,ContinuousLinearMap.coe_coe,Complex.conjCLE_apply,dP];have po:(2*‖s.u c x‖^2) *(2*(s.u c x).re*(q9 k (s.u c) x).re+2*(s.u c x).im*(q9 k (s.u c) x).im)=4*‖s.u c x‖^2*(L (s.u c x)*q9 k (s.u c) x).re:=(by simp[bY,Complex.conj_re,Complex.conj_im];ring);change ((‖s.u c x‖^4:O):V)*starRingEnd V (q9 k (s.u c) x) +L (s.u c x)*(((2*‖s.u c x‖^2) *(2*(s.u c x).re*(q9 k (s.u c) x).re+2*(s.u c x).im*(q9 k (s.u c) x).im):O):V)=_;rw[po];ring);have p9:∀x:Z,q9 k (λ y:Z=>L (∑j:J,q9 j (q9 j (s.u c)) y)) x=L (∑j:J,q9 k (q9 j (q9 j (s.u c))) x):=λ x=>(by have pm:HasFDerivAt (λ y:Z=>∑j:J,q9 j (q9 j (s.u c)) y) (∑j:J,fderiv O (q9 j (q9 j (s.u c))) x) x:=HasFDerivAt.fun_sum λ j _=>((q6 (q6 p (e3 j)) (e3 j)).df (by simp) x).hasFDerivAt;have u8:HasFDerivAt (λ y:Z=>L (∑j:J,q9 j (q9 j (s.u c)) y)) (ab.toContinuousLinearMap.comp (∑j:J,fderiv O (q9 j (q9 j (s.u c))) x)) x:=ab.hasFDerivAt.comp x pm;change fderiv O _ x (e3 k)=_;rw[u8.fderiv];simp only[ContinuousLinearMap.comp_apply,sum_apply,ContinuousLinearMap.coe_coe,Complex.conjCLE_apply];rfl);have pq:∀x:Z,‖q9 k t x‖<=5*‖s.u c x‖^4*‖q9 k (s.u c) x‖+∑j:J,‖q9 k (q9 j (q9 j (s.u c))) x‖:=λ x=>by
   have h1:DA O (λ y:Z=>((‖s.u c y‖^4:O):V)*L (s.u c y)) x:=by
    have ho:CD O ∞ (λ y:Z=>‖s.u c y‖^4):=by
     have hc:CD O ∞ (λ y:Z=>(s.u c y).re^2+(s.u c y).im^2):=((ac.contDiff.comp p).pow 2).add ((ad.contDiff.comp p).pow 2);have h4:(λ y:Z=>‖s.u c y‖^4)=λ y=>((s.u c y).re^2+(s.u c y).im^2)^2:=by
      ext y;have u5:‖s.u c y‖^2=(s.u c y).re^2+(s.u c y).im^2:=(by rw[<- bW,bX];ring)
      calc
       ‖s.u c y‖^4=(‖s.u c y‖^2)^2:=R0
       _=_:=by rw[u5]
     rw[h4];exact hc.pow 2
    exact ((aa.contDiff.comp ho).mul (ab.contDiff.comp p)).df (by simp) x
   have h2:DA O (λ y:Z=>L (∑j:J,q9 j (q9 j (s.u c)) y)) x:=(ab.contDiff.comp (ContDiff.sum λ j _=>q6 (q6 p (e3 j)) (e3 j))).df (by simp) x;have ub:q9 k t x=q9 k (λ y:Z=>((‖s.u c y‖^4:O):V)*L (s.u c y)) x-q9 k (λ y:Z=>L (∑j:J,q9 j (q9 j (s.u c)) y)) x:=(by change fderiv O (λ y:Z=>((‖s.u c y‖^4:O):V)*starRingEnd V (s.u c y)-L (∑j:J,q9 j (q9 j (s.u c)) y)) x (e3 k)=_;rw[eC h1 h2];rfl);rw[ub,pr x,p9 x]
   calc
    ‖((4*‖s.u c x‖^2*(L (s.u c x)*q9 k (s.u c) x).re:O):V) *L (s.u c x) +((‖s.u c x‖^4:O):V)*L (q9 k (s.u c) x)-L (∑j:J,q9 k (q9 j (q9 j (s.u c))) x)‖
     <= ‖((4*‖s.u c x‖^2*(L (s.u c x)*q9 k (s.u c) x).re:O):V) *L (s.u c x)‖ +‖((‖s.u c x‖^4:O):V)*L (q9 k (s.u c) x)‖ +‖L (∑j:J,q9 k (q9 j (q9 j (s.u c))) x)‖:=(bM _ _).trans (bJ (bL _ _) ch)
    _<=4*‖s.u c x‖^4*‖q9 k (s.u c) x‖+‖s.u c x‖^4*‖q9 k (s.u c) x‖ +∑j:J,‖q9 k (q9 j (q9 j (s.u c))) x‖:=by
      have ha:‖((4*‖s.u c x‖^2*(L (s.u c x)*q9 k (s.u c) x).re:O):V) *L (s.u c x)‖<=4*‖s.u c x‖^4*‖q9 k (s.u c) x‖:=by
       rw[nM,bO,c6,bN,cd,aO (X: 0<=4*‖s.u c x‖^2)]
       have u2:|(L (s.u c x)*q9 k (s.u c) x).re|<=‖s.u c x‖*‖q9 k (s.u c) x‖:=by
        calc
         |(L (s.u c x)*q9 k (s.u c) x).re|
          <= ‖L (s.u c x)*q9 k (s.u c) x‖:=bV _
         _=‖s.u c x‖*‖q9 k (s.u c) x‖:=by rw[nM,bN]
       calc
        4*‖s.u c x‖^2*|(L (s.u c x)*q9 k (s.u c) x).re| * ‖s.u c x‖
         <= 4*‖s.u c x‖^2*(‖s.u c x‖*‖q9 k (s.u c) x‖)*‖s.u c x‖:=ax (aw u2 X) (P _)
        _=4*‖s.u c x‖^4*‖q9 k (s.u c) x‖:=R0
      have hb:‖((‖s.u c x‖^4:O):V)*L (q9 k (s.u c) x)‖=‖s.u c x‖^4*‖q9 k (s.u c) x‖:=(by rw[nM,bO,rNN' X,bN]);have hc:‖L (∑j:J,q9 k (q9 j (q9 j (s.u c))) x)‖<=∑j:J,‖q9 k (q9 j (q9 j (s.u c))) x‖:=(by rw[bN];exact norm_sum_le _ _);linarith
    _=5*‖s.u c x‖^4*‖q9 k (s.u c) x‖+∑j:J,‖q9 k (q9 j (q9 j (s.u c))) x‖:=R0
  obtain ⟨Cf,uq⟩:=q.decay' 0 0;have hu:∀x:Z,‖s.u c x‖<=Cf:=λ x=>(by rw[A];change ‖q.toFun x‖<=Cf;simpa using uq x);have ui:0<=Cf:=(P (s.u c 0)).trans (hu 0);have pf:D (λ x:Z=>‖q9 k (s.u c) x‖^2) Y:=(by have h4:q9 k (s.u c)=q7 k q:=(by ext x;rw[A];rfl);rw[h4];exact q3 (q7 k q) 2 U);have pg:∀j:J,D (λ x:Z=>‖q9 k (q9 j (q9 j (s.u c))) x‖^2) Y:=λ j=>(by rw[ps j k];exact q3 (q7 k (q7 j (q7 j q))) 2 U);have hn:D (λ x:Z=>4*(25*Cf^8*‖q9 k (s.u c) x‖^2 +∑j:J,‖q9 k (q9 j (q9 j (s.u c))) x‖^2)) Y:=((pf.const_mul (25*Cf^8)).add (bE _ λ j _=>pg j)).const_mul 4;refine hn.mono' ((q6 C (e3 k)).cn.norm.pow 2).aM (B λ x=>?_);rw[rNN' (sN _)];have h1:=pq x;have h2:5*‖s.u c x‖^4*‖q9 k (s.u c) x‖<=5*Cf^4*‖q9 k (s.u c) x‖:=ax (aw (ay (P _) (hu x) 4) U) (P _);set a0:=5*Cf^4*‖q9 k (s.u c) x‖;set a1:=‖q9 k (q9 0 (q9 0 (s.u c))) x‖;set a2:=‖q9 k (q9 1 (q9 1 (s.u c))) x‖;set a3:=‖q9 k (q9 2 (q9 2 (s.u c))) x‖;have hj:∑j:J,‖q9 k (q9 j (q9 j (s.u c))) x‖=a1+a2+a3:=(by simp[Fin.sum_univ_three,a1,a2,a3]);have p7:∑j:J,‖q9 k (q9 j (q9 j (s.u c))) x‖^2=a1^2+a2^2+a3^2:=(by simp[Fin.sum_univ_three,a1,a2,a3]);have uf:‖q9 k t x‖<=a0+a1+a2+a3:=(by rw[hj] at h1;linarith);have uc:(a0+a1+a2+a3)^2<=4*(a0^2+a1^2+a2^2+a3^2):=(by nlinarith[sN (a0-a1),sN (a0-a2),sN (a0-a3),sN (a1-a2),sN (a1-a3),sN (a2-a3)]);have u9:a0^2=25*Cf^8*‖q9 k (s.u c) x‖^2:=(by dsimp only[a0];ring);rw[p7]
  calc
   ‖q9 k t x‖^2<=(a0+a1+a2+a3)^2:=ay (P _) uf 2
   _<=4*(a0^2+a1^2+a2^2+a3^2):=uc
   _=4*(25*Cf^8*‖q9 k (s.u c) x‖^2+(a1^2+a2^2+a3^2)):=by rw[u9];ring
 refine ⟨λ τ=>∫ x:Z,(t x*s.u τ x).re,?_,?_⟩
 ·
  have hd:=xs n s C (r 2 U) (r 6 U) pc d;have pz:(- ∑j:J,∫ x:Z,(G*q9 j t x*q9 j (s.u c) x).re) - ∫ x:Z,(G*t x*(((‖s.u c x‖^4:O):V)*s.u c x)).re=0:=by
   have hs:∀j:J,- ∫ x:Z,(G*q9 j t x*q9 j (s.u c) x).re=∫ x:Z,(G*t x*q9 j (q9 j (s.u c)) x).re:=λ j=>by
    have h6:=r 2 U;have pw:D (λ x:Z=>‖q9 j (s.u c) x‖^2) Y:=(by have h4:q9 j (s.u c)=q7 j q:=(by ext x;rw[A];rfl);rw[h4];exact q3 (q7 j q) 2 U);have h9:D (λ x:Z=>‖q9 j (q9 j (s.u c)) x‖^2) Y:=(by rw[I j];exact q3 (q7 j (q7 j q)) 2 U);have pa:∀x:Z,q9 j (λ y=>G*t y) x=G*q9 j t x:=λ x=>(by have h:=(C.df (by simp) x).hasFDerivAt.const_mul G;change fderiv O (λ y=>G*t y) x (e3 j)=_;rw[h.fderiv];rfl);have T:∀(a b:Q),Continuous a -> Continuous b -> D (λ x:Z=>‖a x‖^2) Y -> D (λ x:Z=>‖b x‖^2) Y -> D (λ x:Z=>‖a x‖*‖b x‖) Y:=λ a b ha hb ha2 hb2=>((ha2.const_mul (1/2)).add (hb2.const_mul (1/2))).mono' (ha.norm.aM.mul hb.norm.aM) (B λ x=>by rw[rNN' (mN (P _) (P _))];dsimp only[Pi.add_apply];nlinarith[sN (‖a x‖-‖b x‖)])
    have hv:Continuous (λ x=>G*t x):=H.mul C.cn;have pk:D (λ x:Z=>‖G*t x‖^2) Y:=(by simpa[nM] using h6);have pl:Continuous (λ x=>q9 j (λ y=>G*t y) x):=(by simp_rw[pa];exact H.mul (q6 C (e3 j)).cn);have pu:D (λ x:Z=>‖q9 j (λ y=>G*t y) x‖^2) Y:=(by simp_rw[pa];simpa[nM] using pc j);have h1:=ww ((dC.mul C).of_le (by simp)) ((q6 p (e3 j)).of_le (by simp)) j (T _ _ hv (q6 (q6 p (e3 j)) (e3 j)).cn pk h9) (T _ _ pl (q6 p (e3 j)).cn pu pw) (T _ _ hv (q6 p (e3 j)).cn pk pw);simp_rw[pa] at h1;exact h1.symm
   rw[<- Finset.sum_neg_distrib];simp_rw[hs];have h7:∀j:J,D (λ x:Z=>(G*t x*q9 j (q9 j (s.u c)) x).re) Y:=λ j=>by
    have h6:=r 2 U;have h9:D (λ x:Z=>‖q9 j (q9 j (s.u c)) x‖^2) Y:=(by rw[I j];exact q3 (q7 j (q7 j q)) 2 U);have hc:Continuous (λ x:Z=>(G*t x*q9 j (q9 j (s.u c)) x).re):=bU.comp ((H.mul C.cn).mul (q6 (q6 p (e3 j)) (e3 j)).cn);exact ((h6.const_mul (1/2)).add (h9.const_mul (1/2))).mono' hc.aM (B λ x=>by
      rw[c6]
      calc
       |(G*t x*q9 j (q9 j (s.u c)) x).re|
        <= ‖G*t x*q9 j (q9 j (s.u c)) x‖:=bV _
       _=‖t x‖*‖q9 j (q9 j (s.u c)) x‖:=by rw[nM,nM,bP,dX]
       _<=(1/2)*‖t x‖^2+(1/2)*‖q9 j (q9 j (s.u c)) x‖^2:=by nlinarith[sN (‖t x‖-‖q9 j (q9 j (s.u c)) x‖)])
   have h8:D (λ x:Z=>(G*t x*(((‖s.u c x‖^4:O):V)*s.u c x)).re) Y:=by
    have h6:=r 2 U;have p4:D (λ x:Z=>‖s.u c x‖^10) Y:=(by rw[A];exact q3 q 10 U);have hc:Continuous (λ x:Z=>(G*t x*(((‖s.u c x‖^4:O):V)*s.u c x)).re):=bU.comp ((H.mul C.cn).mul ((bR.comp (p.cn.norm.pow 4)).mul p.cn));exact ((h6.const_mul (1/2)).add (p4.const_mul (1/2))).mono' hc.aM (B λ x=>by
      rw[c6]
      calc
       |(G*t x*(((‖s.u c x‖^4:O):V)*s.u c x)).re|
        <= ‖G*t x*(((‖s.u c x‖^4:O):V)*s.u c x)‖:=bV _
       _=‖t x‖*‖s.u c x‖^5:=(by rw[nM,nM,bP,dX,nM,bO,rNN' X];ring)
       _<=(1/2)*‖t x‖^2+(1/2)*‖s.u c x‖^10:=by
         have h:=sN (‖t x‖-‖s.u c x‖^5)
         have hp:(‖s.u c x‖^5)^2=‖s.u c x‖^10:=R0
         nlinarith)
   rw[<- bF _ λ j _=>h7 j,<- bB (bE _ λ j _=>h7 j) h8];have hw:∀x:Z,(∑j:J,(G*t x*q9 j (q9 j (s.u c)) x).re)-(G*t x*(((‖s.u c x‖^4:O):V)*s.u c x)).re=0:=λ x=>(by have hz:L (t x)=(((‖s.u c x‖^4:O):V)*s.u c x)-(∑j:J,q9 j (q9 j (s.u c)) x):=(by dsimp only[t];rw[cK,map_mul,c0,Complex.conj_conj,Complex.conj_conj]);have p6:(∑j:J,(G*t x*q9 j (q9 j (s.u c)) x).re)-(G*t x*(((‖s.u c x‖^4:O):V)*s.u c x)).re=((-G)*(t x*L (t x))).re:=(by rw[<- Complex.re_sum,<- de,<- bZ,<- mul_sub,hz];congr 1;ring);rw[p6,Complex.mul_conj];simp[bY]);simp_rw[hw,bC]
  rwa[pz] at hd
 ·
  intro E hi;obtain ⟨F,hq⟩:=s.schwartz E hi;have hr:CD O ∞ (s.u E):=qk s hi;have he:∀τ∈Icc (-l) l,NLSCritical.energy (s.u τ)=(1/2)*(∑j:J,∫ x:Z,‖q9 j (s.u τ) x‖^2) +(1/6)*(∫ x:Z,‖s.u τ x‖^6):=λ τ hτ=>(by obtain ⟨f,hf⟩:=s.schwartz τ hτ;have pe:∀j:J,D (λ x:Z=>‖q9 j (s.u τ) x‖^2) Y:=λ j=>(by have h4:q9 j (s.u τ)=q7 j f:=(by ext x;rw[hf];rfl);rw[h4];exact q3 (q7 j f) 2 U);have u1:D (λ x:Z=>‖s.u τ x‖^6) Y:=(by rw[hf];exact q3 f 6 U);unfold NLSCritical.energy;change ∫ x:Z,(1/2)*(∑j:J,‖q9 j (s.u τ) x‖^2)+(1/6)*‖s.u τ x‖^6=_;rw[bA ((bE _ λ j _=>pe j).const_mul _) (u1.const_mul _),bz,bz,bF _ λ j _=>pe j]);have ht:∀τ∈Icc (-l) l,D (λ x:Z=>(t x*s.u τ x).re) Y:=λ τ hτ=>by
   obtain ⟨f,hf⟩:=s.schwartz τ hτ;have uj:D (λ x:Z=>‖s.u τ x‖^2) Y:=(by rw[hf];exact q3 f 2 U);have h6:=r 2 U;have hc:Continuous (λ x:Z=>(t x*s.u τ x).re):=bU.comp (C.cn.mul (qk s hτ).cn);exact ((h6.const_mul (1/2)).add (uj.const_mul (1/2))).mono' hc.aM (B λ x=>by
     rw[c6]
     calc
      |(t x*s.u τ x).re|<=‖t x‖*‖s.u τ x‖:=(by rw[<- nM];exact bV _)
      _<=(1/2)*‖t x‖^2+(1/2)*‖s.u τ x‖^2:=by nlinarith[sN (‖t x‖-‖s.u τ x‖)])
  let w:Q:=λ x=>s.u E x-s.u c x;have S:w=λ x=>(F-q) x:=(by ext x;dsimp only[w];change s.u E x-s.u c x=F x-q x;rw[hq,A]);have hh:CD O ∞ w:=hr.sub p;have N:D (λ x:Z=>((((‖s.u c x‖^4:O):V)*L (s.u c x))*w x).re) Y:=by
   have p4:D (λ x:Z=>‖s.u c x‖^10) Y:=(by rw[A];exact q3 q 10 U);have u0:D (λ x:Z=>‖w x‖^2) Y:=(by rw[S];exact q3 (F-q) 2 U);have hc:Continuous (λ x:Z=>((((‖s.u c x‖^4:O):V)*L (s.u c x))*w x).re):=bU.comp (((bR.comp (p.cn.norm.pow 4)).mul (ab.cn.comp p.cn)).mul hh.cn);exact ((p4.const_mul (1/2)).add (u0.const_mul (1/2))).mono' hc.aM (B λ x=>by
     rw[c6]
     calc
      |((((‖s.u c x‖^4:O):V)*L (s.u c x))*w x).re|
       <= ‖(((‖s.u c x‖^4:O):V)*L (s.u c x))*w x‖:=bV _
      _=‖s.u c x‖^5*‖w x‖:=(by rw[nM,nM,bO,rNN' X,bN];ring)
      _<=(1/2)*‖s.u c x‖^10+(1/2)*‖w x‖^2:=by
        have h:=sN (‖s.u c x‖^5-‖w x‖)
        have hp:(‖s.u c x‖^5)^2=‖s.u c x‖^10:=R0
        nlinarith)
  have R:∀j:J,D (λ x:Z=>(L (q9 j (q9 j (s.u c)) x)*w x).re) Y:=λ j=>by
   have h9:D (λ x:Z=>‖q9 j (q9 j (s.u c)) x‖^2) Y:=(by rw[I j];exact q3 (q7 j (q7 j q)) 2 U);have u0:D (λ x:Z=>‖w x‖^2) Y:=(by rw[S];exact q3 (F-q) 2 U);have hc:Continuous (λ x:Z=>(L (q9 j (q9 j (s.u c)) x)*w x).re):=bU.comp ((ab.cn.comp (q6 (q6 p (e3 j)) (e3 j)).cn).mul hh.cn);exact ((h9.const_mul (1/2)).add (u0.const_mul (1/2))).mono' hc.aM (B λ x=>by
     rw[c6]
     calc
      |(L (q9 j (q9 j (s.u c)) x)*w x).re|
       <= ‖q9 j (q9 j (s.u c)) x‖*‖w x‖:=by
        calc
         |(L (q9 j (q9 j (s.u c)) x)*w x).re|
          <= ‖L (q9 j (q9 j (s.u c)) x)*w x‖:=bV _
         _=‖q9 j (q9 j (s.u c)) x‖*‖w x‖:=by rw[nM,bN]
      _<=(1/2)*‖q9 j (q9 j (s.u c)) x‖^2+(1/2)*‖w x‖^2:=by nlinarith[sN (‖q9 j (q9 j (s.u c)) x‖-‖w x‖)])
  have hx:∀j:J,- ∫ x:Z,(L (q9 j (q9 j (s.u c)) x)*w x).re=∫ x:Z,(L (q9 j (s.u c) x)*q9 j w x).re:=λ j=>(by have hg:∀x:Z,q9 j (λ y=>L (q9 j (s.u c) y)) x=L (q9 j (q9 j (s.u c)) x):=λ x=>(by have h:HasFDerivAt (λ y=>L (q9 j (s.u c) y)) (ab.toContinuousLinearMap.comp (fderiv O (q9 j (s.u c)) x)) x:=ab.hasFDerivAt.comp x (((q6 p (e3 j)).df (by simp) x).hasFDerivAt);change fderiv O _ x (e3 j)=_;rw[h.fderiv];rfl);have h1:D (λ x:Z=>‖L (q9 j (s.u c) x)‖*‖q9 j w x‖) Y:=(by have ha:q9 j (s.u c)=q7 j q:=(by ext x;rw[A];rfl);have hb:q9 j w=q7 j (F-q):=(by ext x;rw[S];rfl);simp_rw[bN,ha,hb];exact v3 (q7 j q) (q7 j (F-q)));have h2:D (λ x:Z=>‖q9 j (λ y=>L (q9 j (s.u c) y)) x‖*‖w x‖) Y:=(by simp_rw[hg,bN,I j,S];exact v3 (q7 j (q7 j q)) (F-q));have h3:D (λ x:Z=>‖L (q9 j (s.u c) x)‖*‖w x‖) Y:=(by have ha:q9 j (s.u c)=q7 j q:=(by ext x;rw[A];rfl);simp_rw[bN,ha,S];exact v3 (q7 j q) (F-q));have p1:CD O 1 (λ y:Z=>L (q9 j (s.u c) y)):=(ab.contDiff.comp (q6 p (e3 j))).of_le (by simp);have hs:=ww p1 (hh.of_le (by simp)) j h1 h2 h3;simp_rw[hg] at hs;exact hs.symm);have hk: (∫ x:Z,(t x*s.u E x).re)-(∫ x:Z,(t x*s.u c x).re)=(∑j:J,∫ x:Z,(L (q9 j (s.u c) x)*q9 j w x).re) +∫ x:Z,((((‖s.u c x‖^4:O):V)*L (s.u c x))*w x).re:=(by rw[<- bB (ht E hi) (ht c (d0 d))];have uk:(λ x:Z=>(t x*s.u E x).re-(t x*s.u c x).re)=λ x=>((((‖s.u c x‖^4:O):V)*L (s.u c x))*w x).re - ∑j:J,(L (q9 j (q9 j (s.u c)) x)*w x).re:=(by ext x;rw[<- bZ,<- mul_sub];dsimp only[t,w];rw[sub_mul,bZ,map_sum,dh,Complex.re_sum]);rw[uk,bB N (bE _ λ j _=>R j),bF _ λ j _=>R j];have ua:- ∑j:J,∫ x:Z,(L (q9 j (q9 j (s.u c)) x)*w x).re=∑j:J,∫ x:Z,(L (q9 j (s.u c) x)*q9 j w x).re:=(by rw[<- Finset.sum_neg_distrib];exact dc rfl λ j _=>hx j);linarith);have u7:(∑j:J,∫ x:Z,(L (q9 j (s.u c) x)*q9 j w x).re)<=(1/2)*(∑j:J,∫ x:Z,‖q9 j (s.u E) x‖^2)-(1/2)*(∑j:J,∫ x:Z,‖q9 j (s.u c) x‖^2):=by
   rw[<- mul_sub,<- Finset.sum_sub_distrib,de];refine db λ j _=>?_;have px:D (λ x:Z=>‖q9 j (s.u E) x‖^2) Y:=(by have h4:q9 j (s.u E)=q7 j F:=(by ext x;rw[hq];rfl);rw[h4];exact q3 (q7 j F) 2 U);have py:D (λ x:Z=>‖q9 j (s.u c) x‖^2) Y:=(by have h4:q9 j (s.u c)=q7 j q:=(by ext x;rw[A];rfl);rw[h4];exact q3 (q7 j q) 2 U);have ue:D (λ x:Z=>(L (q9 j (s.u c) x)*q9 j w x).re) Y:=by
    have ha:q9 j (s.u c)=q7 j q:=(by ext x;rw[A];rfl);have hb:q9 j w=q7 j (F-q):=(by ext x;rw[S];rfl);have hc:Continuous (λ x:Z=>(L (q9 j (s.u c) x)*q9 j w x).re):=bU.comp ((ab.cn.comp (q6 p (e3 j)).cn).mul (q6 hh (e3 j)).cn);have hn:D (λ x:Z=>‖q7 j q x‖*‖q7 j (F-q) x‖) Y:=v3 (q7 j q) (q7 j (F-q));exact hn.mono' hc.aM (B λ x=>by
     rw[c6,<- ha,<- hb]
     calc
      |(L (q9 j (s.u c) x)*q9 j w x).re|
       <= ‖L (q9 j (s.u c) x)*q9 j w x‖:=bV _
      _=‖q9 j (s.u c) x‖*‖q9 j w x‖:=by rw[nM,bN])
   rw[<- bB px py,<- bz];refine br ue ((px.sub py).const_mul (1/2)) λ x=>?_;have pp:q9 j w x=q9 j (s.u E) x-q9 j (s.u c) x:=(by dsimp only[q9,w];rw[eC (hr.df (by simp) x) (p.df (by simp) x)];rfl);rw[pp];set a:=q9 j (s.u E) x;set b:=q9 j (s.u c) x;have pv:∀z:V,‖z‖^2=z.re^2+z.im^2:=λ z=>(by rw[<- bW,bX];ring);rw[pv a,pv b];simp only[bY,bZ,Complex.sub_im,Complex.conj_re,Complex.conj_im];nlinarith[sN (a.re-b.re),sN (a.im-b.im)]
  have u4:(∫ x:Z,((((‖s.u c x‖^4:O):V)*L (s.u c x))*w x).re)<=(1/6)*(∫ x:Z,‖s.u E x‖^6)-(1/6)*(∫ x:Z,‖s.u c x‖^6):=by
   have p3:D (λ x:Z=>‖s.u E x‖^6) Y:=(by rw[hq];exact q3 F 6 U);have p5:D (λ x:Z=>‖s.u c x‖^6) Y:=(by rw[A];exact q3 q 6 U);rw[<- mul_sub,<- bB p3 p5,<- bz];refine br N ((p3.sub p5).const_mul (1/6)) λ x=>?_;dsimp only[w];set a:=s.u E x;set b:=s.u c x;have uh:((((‖b‖^4:O):V)*L b)*(a-b)).re<=‖b‖^5*‖a‖-‖b‖^6:=by
    have h1:(((‖b‖^4:O):V)*L b)*(a-b)=((‖b‖^4:O):V)*(L b*a)-((‖b‖^6:O):V):=by
     have uo:L b*b=((‖b‖^2:O):V):=(by rw[dR,Complex.mul_conj,bW])
     calc
      (((‖b‖^4:O):V)*L b)*(a-b)
       = ((‖b‖^4:O):V)*(L b*a)-((‖b‖^4:O):V)*(L b*b):=R0
      _=_:=by rw[uo];push_cast;ring
    rw[h1,bZ,Complex.ofReal_re,Complex.re_ofReal_mul];have us:(L b*a).re<=‖b‖*‖a‖:=by
     calc
      (L b*a).re<=‖L b*a‖:=(le_abs_self _).trans (bV _)
      _=‖b‖*‖a‖:=by rw[nM,bN]
    nlinarith[ce (P b) 4]
   have hy:=wf (P b) (P a);linarith
  rw[he E hi,he c (d0 d),hk];linarith
lemma vI {l:O} (f:0<l) {E:O->O} (c:CO E (Icc (-l) l)) (d:∀t₀∈Ioo (-l) l,∃g:O->O,HD g 0 t₀/\∀t₁∈Icc (-l) l,g t₁ - g t₀<=E t₁ - E t₀):∀t∈Icc (-l) l,E t=E 0:=by
 have A:∀a b:O,-l<a->a<b->b<l->E a<=E b:=by
  intro a b ha hz hb
  suffices ∀x:O,0<x->E a+x*a<=E b+x*b by
   by_contra z;push Not at z
   have h3:0<(E a-E b)/(2*(b-a)):=cf K K;have h:=this ((E a-E b)/(2*(b-a))) h3;have hj:(E a-E b)/(2*(b-a))*(b-a)=(E a-E b)/2:=(by have p5:b-a≠0:=K;field_simp);linarith
  intro x p3
  by_contra z;push Not at z
  let G:O->O:=λ t=>E t+x*t;have hr:CO G (Icc a b):=(c.mono λ t F=>⟨by linarith[F.1],by linarith[F.2]⟩).add (continuousOn_const.mul continuousOn_id);let S:Set O:={t∈Icc a b | G a<=G t};have p2:S.Nonempty:=⟨a,⟨ch,hz.le⟩,ch⟩;have he:BddAbove S:=⟨b,λ _ F=>F.1.2⟩;have h8:IsClosed S:=(by have h6:S=Icc a b ∩ G ⁻¹' Ici (G a):=(by ext t;rfl);rw[h6];exact hr.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici);set j:O:=sSup S;have k:j∈S:=h8.csSup_mem p2 he;have hs:j<b:=by
   rcases eq_or_lt_of_le k.1.2 with h6 | hm
   ·have p9:G a<=G b:=h6 ▸ k.2
    dsimp only[G] at p9;linarith
   ·exact hm
  have r:j∈Ioo (-l) l:=⟨by linarith[k.1.1],K⟩;obtain ⟨g,v,h5⟩:=d j r;have I:=v.tendsto_slope_zero_right;have hy:∀ᶠ h:O in 𝓝[>] 0,-x<h⁻¹*(g (j+h)-g j):=I.eventually (Ioi_mem_nhds K);have hp:∀ᶠ h:O in 𝓝[>] 0,h∈Ioo 0 (b-j):=Ioo_mem_nhdsGT K;obtain ⟨h,p7,M⟩:=(hy.and hp).exists;have p:j+h∈Icc a b:=⟨by linarith[k.1.1,M.1],by linarith[M.2]⟩;have hi:j+h∉S:=λ hmem=>(by have pa:j+h<=j:=le_csSup he hmem;linarith[M.1]);have hw:G (j+h)<G a:=(by by_contra hf;push Not at hf;exact hi ⟨p,hf⟩);have R:G (j+h)<G j:=hw.trans_le k.2;have hc:E (j+h)-E j < -x*h:=(by dsimp only[G] at R;linarith);have h4:g (j+h)-g j < -x*h:=(h5 (j+h) ⟨by linarith[p.1],by linarith[p.2]⟩).trans_lt hc;have hj:h⁻¹*(g (j+h)-g j) < -x:=(by have h3:0<h:=M.1;have hn:h⁻¹*(-x*h)=-x:=(by field_simp);rw[<- hn];exact mul_lt_mul_of_pos_left h4 (inv_pos.mpr h3));linarith
 have C:∀a b:O,-l<a->a<b->b<l->E b<=E a:=by
  intro a b ha hz hb
  suffices ∀x:O,0<x->E b-x*b<=E a-x*a by
   by_contra z;push Not at z
   have h3:0<(E b-E a)/(2*(b-a)):=cf K K;have h:=this ((E b-E a)/(2*(b-a))) h3;have hj:(E b-E a)/(2*(b-a))*(b-a)=(E b-E a)/2:=(by have p5:b-a≠0:=K;field_simp);linarith
  intro x p3
  by_contra z;push Not at z
  let H:O->O:=λ t=>E t-x*t;have hq:CO H (Icc a b):=(c.mono λ t F=>⟨by linarith[F.1],by linarith[F.2]⟩).sub (continuousOn_const.mul continuousOn_id);let T:Set O:={t∈Icc a b | H b<=H t};have p1:T.Nonempty:=⟨b,⟨hz.le,ch⟩,ch⟩;have hd:BddBelow T:=⟨a,λ _ F=>F.1.1⟩;have h7:IsClosed T:=(by have h6:T=Icc a b ∩ H ⁻¹' Ici (H b):=(by ext t;rfl);rw[h6];exact hq.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici);set j:O:=sInf T;have k:j∈T:=h7.csInf_mem p1 hd;have hu:a<j:=by
   rcases eq_or_lt_of_le k.1.1 with h6 | hm
   ·have p8:H b<=H a:=h6 ▸ k.2
    dsimp only[H] at p8;linarith
   ·exact hm
  have r:j∈Ioo (-l) l:=⟨K,by linarith[k.1.2]⟩;obtain ⟨g,v,h5⟩:=d j r;have I:=v.tendsto_slope_zero_left;have hy:∀ᶠ h:O in 𝓝[<] 0,h⁻¹*(g (j+h)-g j)<x:=I.eventually (Iio_mem_nhds p3);have hp:∀ᶠ h:O in 𝓝[<] 0,h∈Ioo (a-j) 0:=Ioo_mem_nhdsLT K;obtain ⟨h,p7,M⟩:=(hy.and hp).exists;have p:j+h∈Icc a b:=⟨by linarith[M.1],by linarith[k.1.2,M.2]⟩;have hh:j+h∉T:=λ hmem=>(by have hf:j<=j+h:=csInf_le hd hmem;linarith[M.2]);have hv:H (j+h)<H b:=(by by_contra hf;push Not at hf;exact hh ⟨p,hf⟩);have N:H (j+h)<H j:=hv.trans_le k.2;have hc:E (j+h)-E j<x*h:=(by dsimp only[H] at N;linarith);have h4:g (j+h)-g j<x*h:=(h5 (j+h) ⟨by linarith[p.1],by linarith[p.2]⟩).trans_lt hc;have hj:x<h⁻¹*(g (j+h)-g j):=(by have hx:h<0:=M.2;have p5:h≠0:=hx.ne;have hn:h⁻¹*(x*h)=x:=(by field_simp);rw[<- hn];exact mul_lt_mul_of_neg_left h4 (inv_lt_zero.mpr hx));linarith
 have w:∀t∈Ioo (-l) l,E t=E 0:=λ t F=>by
  rcases lt_trichotomy t 0 with z | rfl | p6
  ·exact le_antisymm (A t 0 F.1 z f) (C t 0 F.1 z f)
  ·rfl
  ·exact le_antisymm (C 0 t K p6 F.2) (A 0 t K p6 F.2)
 intro t F;rcases eq_or_lt_of_le F.1 with hg | ho
 ·
  rw[<- hg];let q:ℕ->O:=λ n=>-l+l/((n:O)+2);have m:∀n:ℕ,q n∈Ioo (-l) l:=λ n=>(by dsimp only[q];have h1:0<l/((n:O)+2):=cf f X;have h2:l/((n:O)+2)<l:=(by rw[cA X];nlinarith[cg (α:=O) n]);exact ⟨K,K⟩);have s:Tendsto q atTop (𝓝[Icc (-l) l] (-l)):=(by rw[tendsto_nhdsWithin_iff];refine ⟨?_,B λ n=>d0 (m n)⟩;have h0:Tendsto (λ n:ℕ=>l/((n:O)+2)) atTop (𝓝 0):=es.div_atTop (tendsto_natCast_atTop_atTop.atTop_add es);simpa[q] using es.add h0);have h9:Tendsto (λ n:ℕ=>E (q n)) atTop (𝓝 (E (-l))):=(c (-l) (hg ▸ F)).tendsto.comp s;have y:Tendsto (λ n:ℕ=>E (q n)) atTop (𝓝 (E 0)):=(by have h:(λ n:ℕ=>E (q n))=λ _=>E 0:=funext λ n=>w (q n) (m n);rw[h];exact es);exact et h9 y
 ·rcases eq_or_lt_of_le F.2 with p4 | hk
  ·
   rw[p4];let q:ℕ->O:=λ n=>l-l/((n:O)+2);have m:∀n:ℕ,q n∈Ioo (-l) l:=λ n=>(by dsimp only[q];have h1:0<l/((n:O)+2):=cf f X;have h2:l/((n:O)+2)<l:=(by rw[cA X];nlinarith[cg (α:=O) n]);exact ⟨K,K⟩);have s:Tendsto q atTop (𝓝[Icc (-l) l] l):=(by rw[tendsto_nhdsWithin_iff];refine ⟨?_,B λ n=>d0 (m n)⟩;have h0:Tendsto (λ n:ℕ=>l/((n:O)+2)) atTop (𝓝 0):=es.div_atTop (tendsto_natCast_atTop_atTop.atTop_add es);simpa[q] using es.sub h0);have h9:Tendsto (λ n:ℕ=>E (q n)) atTop (𝓝 (E l)):=(c l (p4 ▸ F)).tendsto.comp s;have y:Tendsto (λ n:ℕ=>E (q n)) atTop (𝓝 (E 0)):=(by have h:(λ n:ℕ=>E (q n))=λ _=>E 0:=funext λ n=>w (q n) (m n);rw[h];exact es);exact et h9 y
  ·exact w t ⟨ho,hk⟩
lemma xZ {l:O} (a:0<l) (s:LS l) {t:O} (b:t∈Icc (-l) l):NLSCritical.energy (s.u t)=NLSCritical.energy (s.u 0):=
 vI a (y1 s) (λ _ ht₀=>xp a s ht₀) t b
end
end H4E
namespace H4E
noncomputable section
open OMA.CA
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
lemma vO (f:SW Z V):∫⁻ x:Z,e (‖(f:Q) x‖^10)<=e (20^10) *∑j:J,(∫⁻ x:Z,e (‖fderiv O (f:Q) x (W j 1)‖^(30/13:O)))^(13/3:O):=by
 have S:CD O ∞ (f:Q):=f.smooth ⊤;let G:J->Z->EE:=λ j x=>e ((20/3:O)*‖f x‖^(17/3:O)*‖q9 j f x‖);set I:EE:=∫⁻ x:Z,e (‖(f:Q) x‖^10);have R:I<=(∫⁻ x:Z,G 0 x)^(1/2:O)*(∫⁻ x:Z,G 1 x)^(1/2:O)*(∫⁻ x:Z,G 2 x)^(1/2:O):=by
  have h:=vY (p:=(20/3:O)) U f;simpa only[I,G,show (3:O)*(20/3)/2=((10:ℕ):O) by norm_num,
   show (20/3:O)-1=17/3 by norm_num,aC] using h
 set D:J->EE:=λ j=>∫⁻ x:Z,e (‖q9 j f x‖^(30/13:O));have h0:∀j:J,∫⁻ x:Z,G j x<=e (20/3:O)*I ^ (17/30:O)*(D j)^(13/30:O):=λ j=>by
  have C:∀x:Z,G j x=e (20/3:O) *(e (‖f x‖^(17/3:O))*e (‖q9 j f x‖)):=λ x=>(by dsimp only[G];rw[<- af X,<- af X];ring_nf);simp_rw[C];rw[b2 _ _ am];have w:HG (30/17:O) (30/13:O):=eD.mpr ⟨U,U⟩;have N:AM (λ x:Z=>e (‖f x‖^(17/3:O))) Y:=(al.comp (f.cn.norm.rpow_const λ _=>Or.inr U)).measurable.aE;have M:AM (λ x:Z=>e ‖q9 j f x‖) Y:=(al.comp ((q6 S (e3 j)).cn.norm)).measurable.aE;have t:=aY Y w N M;have ha:(∫⁻ x:Z,e (‖f x‖^(17/3:O))^(30/17:O))^(1/(30/17:O))=I ^ (17/30:O):=by
   rw[show (1:O)/(30/17)=17/30 by norm_num];congr 1;refine b5 λ x=>?_
   rw[ah,<- aB (P _),
    show (17/3:O)*(30/17)=(10:ℕ) by norm_num,aC]
  have hb:(∫⁻ x:Z,e ‖q9 j f x‖^(30/13:O))^(1/(30/13:O))=(D j)^(13/30:O):=by
   rw[show (1:O)/(30/13)=13/30 by norm_num];congr 1;refine b5 λ x=>?_
   rw[ah]
  rw[ha,hb] at t;exact (mM' ch t).trans_eq (dQ _ _ _).symm
 have d:I≠⊤:=(by have A:Ig (λ x:Z=>‖(f:Q) x‖^10) Y:=(f.memLp 10 Y).integrable_norm_pow U;rw[show I=e (∫ x:Z,‖(f:Z->V) x‖^10) from (av A (B λ _=>X)).symm];exact am);rcases eq_or_ne I 0 with z | z
 ·change I<=e (20^10)*∑j:J,(D j)^(13/3:O)
  rw[z];exact bot_le
 ·have q:I<=e ((20/3:O)^(3/2:O)) *((D 0)^(13/60:O)*(D 1)^(13/60:O)*(D 2)^(13/60:O))*I ^ (17/20:O):=by
   have E:∀j:J,(∫⁻ x:Z,G j x)^(1/2:O)<=e (20/3:O)^(1/2:O)*(I ^ (17/60:O)*(D j)^(13/60:O)):=λ j=>by
    refine (eL (h0 j) U).trans_eq ?_;rw[eM _ _,eM _ _,<- aP,<- aP,show (17/30:O)*(1/2)=17/60 by norm_num,
     show (13/30:O)*(1/2)=13/60 by norm_num,dQ]
   refine R.trans ((mM' (mM' (E 0) (E 1)) (E 2)).trans_eq ?_);have h3:e (20/3:O)^(1/2:O)*e (20/3:O)^(1/2:O) *e (20/3:O)^(1/2:O)=e ((20/3:O)^(3/2:O)):=by
    rw[<- aS _ _ U U,<- aS _ _ U U,
     show (1/2:O)+1/2+1/2=3/2 by norm_num,ah]
   have T:I ^ (17/60:O)*I ^ (17/60:O)*I ^ (17/60:O)=I ^ (17/20:O):=(by rw[<- aS _ _ U U,<- aS _ _ U U];norm_num);rw[<- h3,<- T];ring
  have s:I=I ^ (3/20:O)*I ^ (17/20:O):=(by rw[<- aS _ _ U U];norm_num)
  conv_lhs at q=>rw[s]
  have k:I ^ (17/20:O)≠0:=(ENNReal.rpow_pos (pos_iff_ne_zero.mpr z) d).ne';have g:I ^ (17/20:O)≠⊤:=aV U d;have r:=(ENNReal.mul_le_mul_iff_left k g).mp q;have n:=eL r (U: (0:O)<=20/3);rw[<- aP,show (3/20:O)*(20/3)=1 by norm_num,eR1',eM _ _,ah,<- aB U,show (3/2:O)*(20/3)=(10:ℕ) by norm_num,aC,eM _ _,eM _ _,<- aP,<- aP,<- aP,
   show (13/60:O)*(20/3)=13/9 by norm_num] at n
  have y:(D 0)^(13/9:O)*(D 1)^(13/9:O)*(D 2)^(13/9:O)<=∑j:J,(D j)^(13/3:O):=by
   set a:=(D 0)^(13/9:O);set b:=(D 1)^(13/9:O);set c:=(D 2)^(13/9:O);set m:=max a (max b c);have v:a*b*c<=m^(3:O):=(by have t:a*b*c<=m*m*m:=mM' (mM' (cm _ _) ((cm _ _).trans (co _ _))) ((co _ _).trans (co _ _));refine t.trans_eq ?_;rw[show (3:O)=(3:ℕ) by norm_num,aR];ring)
   have F:m^(3:O)<=a^(3:O)+b^(3:O)+c^(3:O):=by
    rcases cl a (max b c) with t | t
    ·rw[show m=max b c from cs t]
     rcases cl b c with h2 | h2
     ·rw[cs h2];exact le_add_self
     ·rw[cr h2];exact (le_add_of_nonneg_left zero_le').trans le_self_add
    ·rw[show m=a from cr t];exact le_self_add.trans le_self_add
   refine (v.trans F).trans_eq ?_;rw[Fin.sum_univ_three];dsimp only[a,b,c];simp_rw[<- aP,show (13/9:O)*3=13/3 by norm_num]
  refine n.trans (mM' (ai ?_) y);exact ay U U 10
end
end H4E
namespace OMA.C22
noncomputable section
open OMA.CA
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace Metric
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace ContDiff
open NLSCritical H3N
open Filter.Eventually (of_forall)
open EuclideanSpace (single)
lemma qj {a b:EE} (h:a<=b) (c:EE):c*a<=c*b:=mM' ch h
lemma wi {a b:EE} (h:a<=b) (c:EE):a*c<=b*c:=mM' h ch
lemma vG (c a b:O):(λ t=>c+t) ⁻¹' Icc (c+a) (c+b)=Icc a b:=by ext t;simp only[d6,mem_Icc];constructor <;> intro ⟨p,q⟩ <;> constructor <;> linarith
lemma wj (c a b:O) (f:O->EE):∫⁻ t in Icc a b,f (c+t)=∫⁻ r in Icc (c+a) (c+b),f r:=by rw[<- vG c a b];exact (ed (Y:Me O) c).setLIntegral_comp_preimage_emb (ec c) f _
lemma vk (c a b:O) (f:O->O):∫ t in Icc a b,f (c+t)=∫ r in Icc (c+a) (c+b),f r:=by rw[<- vG c a b];exact (ed (Y:Me O) c).setIntegral_preimage_emb (ec c) f _
lemma qr {E:Type*} [a9 E] (c a b:O) {f:O->E}:iO (λ t=>f (c+t)) (Icc a b) Y↔iO f (Icc (c+a) (c+b)) Y:=by rw[<- vG c a b];exact (ed (Y:Me O) c).integrableOn_comp_preimage (ec c)
lemma qL {b:Type*} [a6 b] {c:Me b} {r:O} (f:0<r) {F:b -> L2R3} (d:AS F c):AM (λ a=>q0 r (F a)) c:=
 (qp f d.stronglyMeasurable_mk).aE.congr (by filter_upwards[d.ae_eq_mk]with a g;rw[<- g])
lemma xA {a b:O} (d:0<=a) (c:0<=b):(a+b)^10<=1024*(a^10+b^10):=by
 have g:a+b<=2*max a b:=(by linarith[cm a b,co a b]);have f:=ay K g 10;rw[mP,show (2:O)^10=1024 by norm_num] at f
 rcases cl a b with h | h
 ·rw[cs h] at f;nlinarith[ce d 10]
 ·rw[cr h] at f;nlinarith[ce c 10]
lemma v2:vE:=
 λ _ hl s t ht=>H4E.xZ hl s ht
lemma w3 (j:J) (f:SW Z V) (a:Z):fourier ((H4E.q7 j f:SW Z V):Q) a=(2*pI*G*(a j:V))*fourier (f:Q) a:=by have c:LineDeriv.lineDerivOp (W j (1:O)) f=H4E.q7 j f:=rfl;have h:=congr_arg (λ g:SW Z V=>g a) (SchwartzMap.fourier_lineDerivOp_eq f (W j (1:O)));rw[c] at h;have k:(fourier (H4E.q7 j f):SW Z V) a=fourier ((H4E.q7 j f:SW Z V):Q) a:=eo (dG (H4E.q7 j f)) a;have d:(inner O a (W j (1:O)):O)=a j:=(by rw[EuclideanSpace.inner_single_right];simp);have b:HT (λ y:Z=>inner O y (W j (1:O))):=((innerSL O).flip (W j (1:O))).hasTemperateGrowth;rw[<- k,h];simp only[SchwartzMap.smul_apply,dP];rw[sSL b,d,eo (dG f) a,bQ];ring
lemma y2 (f:SW Z V):∫ x:Z,‖(f:Q) x‖^2=∫ ξ:Z,‖fourier (f:Q) ξ‖^2:=by simpa[dG] using (SchwartzMap.integral_norm_sq_fourier f).symm
lemma vq (f:SW Z V):D (λ ξ:Z=>‖ξ‖^2*‖fourier (f:Q) ξ‖^2) Y:=by
 set g:SW Z V:=fourier f;have b:∀a:Z,fourier (f:Q) a=g a:=λ a=>(eo (dG f) a).symm;simp_rw[b];obtain ⟨C,c⟩:=g.decay' 2 0;refine (g.integrable.norm.const_mul (max C 0)).mono' (by fun_prop) (aA _ λ a=>?_);rw[rNN' X];have d:‖a‖^2*‖g a‖<=max C 0:=(by have h:‖a‖^2*‖g a‖<=C:=(by change ‖a‖^2*‖g.toFun a‖<=C;simpa[norm_iteratedFDeriv_zero] using c a);exact h.trans (cm _ _))
 calc
  ‖a‖^2*‖g a‖^2=(‖a‖^2*‖g a‖)*‖g a‖:=R0
  _<=max C 0*‖g a‖:=ax d (P _)
lemma v9 (f:SW Z V):(∑j:J,∫ x:Z,‖fderiv O (f:Q) x (W j (1:O))‖^2)=(4*pI^2)*∫ ξ:Z,‖ξ‖^2*‖fourier (f:Q) ξ‖^2:=by
 have b:=vq f;have c:∀j:J,D (λ a:Z=>(a j)^2*‖fourier (f:Q) a‖^2) Y:=λ j=>by
  refine b.mono' ?_ (aA _ λ a=>?_)
  ·rw[<- dG f]
   exact (((dD 2 _ j).pow 2).mul ((fourier f).cn.norm.pow 2)).aM
  ·rw[rNN' X]
   have h1:|a j|<=‖a‖:=(by simpa only[c6] using dB a j);have k:(a j)^2<=‖a‖^2:=(by nlinarith[cc (a j),cb (a j),P a]);exact ax k (sN _)
 have d:∀j:J,∫ x:Z,‖fderiv O (f:Q) x (W j (1:O))‖^2=(4*pI^2)*∫ a:Z,(a j)^2*‖fourier (f:Q) a‖^2:=λ j=>by
  change ∫ x:Z,‖(H4E.q7 j f:Z->V) x‖^2=_;rw[y2 (H4E.q7 j f)];have g:(λ a:Z=>‖fourier (H4E.q7 j f:Q) a‖^2)=λ a:Z=>(4*pI^2)*((a j)^2*‖fourier (f:Q) a‖^2):=by
   ext a;rw[w3,nM,mP,nM,nM,nM];simp only[Complex.norm_ofNat,bO,bP,c6,ca Real.pi_pos,dW];have h:|a j|^2=(a j)^2:=cc _
   calc
    (2*pI*|a j|)^2*‖fourier (f:Q) a‖^2
     = (4*pI^2)*(|a j|^2*‖fourier (f:Q) a‖^2):=R0
    _=(4*pI^2)*((a j)^2*‖fourier (f:Z->V) a‖^2):=by rw[h]
  rw[g,bz]
 simp_rw[d];rw[<- de];congr 1;rw[<- iFg fU λ j _=>c j];congr 1;ext a;rw[<- dh,EuclideanSpace.norm_sq_eq];congr 1;refine dc rfl λ j _=>by rw[c6,cc]
lemma vS {l:O} (s:LS l) (t:O):0<=energy (s.u t):=
 iN λ _=>aD (mN U (di λ _ _=>sN _)) X
lemma xb {l:O} (b:0<l) (s:LS l) {t:O} (a:t∈Icc (-l) l):∑j:J,∫ x:Z,‖fderiv O (s.u t) x (W j (1:O))‖^2<=2*energy (s.u 0):=by rw[<- v2 l b s t a];obtain ⟨f,k⟩:=s.schwartz t a;have h:∀j:J,D (λ x:Z=>‖fderiv O (f:Q) x (W j (1:O))‖^2) Y:=λ j=>H4E.q3 (H4E.q7 j f) 2 U;have g:D (λ x:Z=>(1/2:O)*∑j:J,‖fderiv O (f:Q) x (W j (1:O))‖^2) Y:=(iFb fU λ j _=>h j).const_mul (1/2);have d:D (λ x:Z=>(1/6:O)*‖(f:Q) x‖^6) Y:=(H4E.q3 f 6 U).const_mul (1/6);unfold energy;rw[k,bA g d,bz,iFg fU λ j _=>h j];have c:0<=∫ x:Z,(1/6:O)*‖(f:Q) x‖^6:=iN λ _=>X;linarith
lemma x9 {E:O} (hE:0<E) (f:SW Z V) (a:(4/5:O)*E<=energy (f:Q)):min ((2/5:O)*E) ((E/(10000:O))^(1/3:O))<=∑j:J,∫ x:Z,‖fderiv O (f:Q) x (W j (1:O))‖^2:=by
 set K:O:=∑j:J,∫ x:Z,‖fderiv O (f:Q) x (W j (1:O))‖^2;have c:0<=K:=di λ _ _=>iN λ _=>sN _;have h:∀j:J,D (λ x:Z=>‖fderiv O (f:Q) x (W j (1:O))‖^2) Y:=λ j=>H4E.q3 (H4E.q7 j f) 2 U;have g:D (λ x:Z=>(1/2:O)*∑j:J,‖fderiv O (f:Q) x (W j (1:O))‖^2) Y:=(iFb fU λ j _=>h j).const_mul (1/2);have d:D (λ x:Z=>(1/6:O)*‖(f:Q) x‖^6) Y:=(H4E.q3 f 6 U).const_mul (1/6);have m:energy (f:Q)=(1/2:O)*K+(1/6:O)*∫ x:Z,‖(f:Q) x‖^6:=(by unfold energy;rw[bA g d,bz,bz,iFg fU λ j _=>h j]);have n:∫ x:Z,‖(f:Q) x‖^6<=4096*K^3:=H4E.xw f;have h1:(4/5:O)*E<=(1/2:O)*K+(4096/6:O)*K^3:=l0
 by_contra hlt
 push Not at hlt;have q:K<(2/5:O)*E:=lT hlt (ct _ _);have k:K<(E/(10000:O))^(1/3:O):=lT hlt (cu _ _);have p:K^3<=E/10000:=by
  have b:=ay c k.le 3;rw[<- aC ((E/(10000:O))^(1/3:O)) 3,<- aB X,
   show (1/3:O)*((3:ℕ):O)=1 by norm_num,aF] at b
  exact b
 nlinarith
lemma xo (f g:SW Z V) (j:J) {h:O} (a:0<h):‖q1 j h (f.toLp 2 Y-g.toLp 2 Y)‖^2<=(4*pI^2)*∫ ξ:Z,‖ξ‖^2*‖fourier (f:Q) ξ - fourier (g:Q) ξ‖^2:=by have d:f.toLp 2 Y-g.toLp 2 Y=(f-g).toLp 2 Y:=(by apply bn;filter_upwards[ei (f.toLp 2 Y) (g.toLp 2 Y),f.coeFn_toLp 2 Y,g.coeFn_toLp 2 Y,(f-g).coeFn_toLp 2 Y]with x n m k h4;rw[n,dy,m,k,h4];rfl);rw[d];have n:=vT (f-g) j a;have m:∫ x:Z,‖fderiv O ((f-g:SW Z V):Q) x (W j (1:O))‖^2<=∑i:J,∫ x:Z,‖fderiv O ((f-g:SW Z V):Q) x (W i (1:O))‖^2:=dd (f:=λ i:J=>∫ x:Z,‖fderiv O ((f-g:SW Z V):Q) x (W i (1:O))‖^2) (λ i _=>iN λ _=>sN _) (f1 j);have k:=v9 (f-g);have b:∀c:Z,fourier ((f-g:SW Z V):Q) c=fourier (f:Q) c-fourier (g:Q) c:=λ c=>(by rw[<- dG,<- dG,<- dG];change (SchwartzMap.fourierTransformCLM V (f-g)) c=_;rw[cK];rfl);simp_rw[b] at k;linarith
lemma vw (f:SW Z V) (j:J) {B:O} (hB:0<=B) (a:∀{h:O},0<h->‖q1 j h (f.toLp 2 Y)‖<=B):∫ x:Z,‖fderiv O (f:Q) x (W j (1:O))‖^2<=B^2:=by
 have b:D (λ x:Z=>‖fderiv O (f:Q) x (W j (1:O))‖^2) Y:=H4E.q3 (H4E.q7 j f) 2 U;rw[<- aj (sN B),av b (aA _ λ _=>sN _)];let g:ℕ->O:=λ n=>((n:O)+1)⁻¹;have w:∀n:ℕ,0<g n:=λ n=>(by dsimp only[g];positivity);have c:Tendsto g atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add es);let G:ℕ->Z->EE:=λ n x=>e (‖(((g n)⁻¹:O):V)*((f:Q) (x+g n•W j (1:O))-(f:Q) x)‖^2);have d:∀n:ℕ,Mb (G n):=λ n=>(by refine al.measurable.comp ?_;exact (H.mul ((f.cn.comp (ds.add H)).sub f.cn)).norm.pow 2 |>.measurable);have q:∀x:Z,Tendsto (λ n=>G n x) atTop (𝓝 (e (‖fderiv O (f:Q) x (W j (1:O))‖^2))):=λ x=>(by have y:HD (λ r:O=>(f:Q) (x+r•W j (1:O))) (fderiv O (f:Q) x (W j (1:O))) 0:=(by have t:HD (λ r:O=>x+r•W j (1:O)) (W j (1:O)) 0:=(by simpa using (eB (0:O)).smul_const (W j (1:O)) |>.const_add x);have z:HasFDerivAt (f:Q) (fderiv O (f:Q) x) (x+(0:O)•W j (1:O)):=(by rw[cG,dU];exact (f.smooth ⊤).df (by simp) x |>.hasFDerivAt);simpa only[eF] using z.comp_hasDerivAt 0 t);have k:Tendsto (λ r:O=>r⁻¹•((f:Q) (x+r•W j (1:O))-(f:Q) x)) (𝓝[≠] 0) (𝓝 (fderiv O (f:Q) x (W j (1:O)))):=(by simpa[hasDerivAt_iff_tendsto_slope,slope_def_module,cG,dU] using y.tendsto_slope_zero);have v:Tendsto (λ n=>(((g n)⁻¹:O):V)*((f:Q) (x+g n•W j (1:O))-(f:Q) x)) atTop (𝓝 (fderiv O (f:Q) x (W j (1:O)))):=(by have C:=k.comp (tNW _ c (oF λ n=>(w n).ne'));refine C.congr λ n=>?_;dsimp only[Function.comp_apply];rw[bQ]);exact (al.comp (cN.pow 2)).continuousAt.tendsto.comp v);have m:∫⁻ x:Z,e (‖fderiv O (f:Q) x (W j (1:O))‖^2)<=liminf (λ n=>∫⁻ x:Z,G n x) atTop:=by
  calc
   ∫⁻ x:Z,e (‖fderiv O (f:Q) x (W j (1:O))‖^2)
    = ∫⁻ x:Z,liminf (λ n=>G n x) atTop:=b5 λ x=>(q x).liminf_eq.symm
   _<=liminf (λ n=>∫⁻ x:Z,G n x) atTop:=bd d
 refine m.trans (liminf_le_of_frequently_le' (oF λ n=>?_).frequently);have p:∫⁻ x:Z,G n x=e (‖q1 j (g n) (f.toLp 2 Y)‖^2):=(by have s:=H4E.qD (q1 j (g n) (f.toLp 2 Y));rw[<- s,av ((bk (lA _)).mp (bl _)) (aA _ λ _=>sN _)];refine ej ?_;filter_upwards[qs j (g n) (f.coeFn_toLp 2 Y)]with x A;dsimp only[G];rw[A]);rw[p];exact ai (ay (P _) (a (w n)) 2)
lemma xz (d a c b:V):
 let F:V->V:=λ z=>((‖z‖^4:O):V)*z;let M:O:=max (max ‖d‖ ‖a‖) (max ‖c‖ ‖b‖)
 ‖(F d-F c)-(F a-F b)‖<=5*M^4*‖(d-c)-(a-b)‖ +16*M^3*‖a-b‖*(‖d-a‖+‖c-b‖):=by
 intro F M;have k:∀z:V,F z=z^3*(L z)^2:=λ z=>by
  dsimp only[F];have g:((‖z‖^2:O):V)=z*L z:=(by rw[Complex.mul_conj,bW]);have p:((‖z‖^4:O):V)=(z*L z)^2:=(by rw[<- g,show (4:ℕ)=2*2 by rfl,pow_mul];push_cast;rfl)
  rw[p];ring
 have f:‖d‖<=M:=(cm _ _).trans (cm _ _);have t:‖a‖<=M:=(co _ _).trans (cm _ _);have j:‖c‖<=M:=(cm _ _).trans (co _ _);have s:‖b‖<=M:=(co _ _).trans (co _ _);have v:0<=M:=(nN d).trans f;let P:V->V->V:=λ z w=>(z^2+z*w+w^2)*(L z)^2;let Q:V->V->V:=λ z w=>w^3*(L z+L w);have h:∀z w:V,F z-F w=(z-w)*P z w+(L (z-w))*Q z w:=λ z w=>(by rw[k z,k w,cK];dsimp only[P,Q];ring);have S:(F d-F c)-(F a-F b)=((d-c)-(a-b))*P d c +(a-b)*(P d c-P a b) +(L ((d-c)-(a-b)))*Q d c +(L (a-b))*(Q d c-Q a b):=(by rw[h d c,h a b];simp only[cK];ring);have q:∀{x y:V},‖x‖<=M->‖y‖<=M->‖x^2+x*y+y^2‖<=3*M^2:=λ {x y} hx hy=>(by have g:=(bL (x^2+x*y) (y^2)).trans (bJ (bL _ _) ch);rw[nP,nM,nP] at g;nlinarith[nN x,nN y]);have r:∀{x y:V},‖x‖<=M->‖y‖<=M->‖L x+L y‖<=2*M:=λ {x y} hx hy=>(bL _ _).trans (by rw[bN,bN];linarith);have h6:‖P d c‖<=3*M^4:=(by dsimp only[P];rw[nM,nP,bN];have g:=bK (q f j) (ay (nN _) f 2) (sN _) (mN U (sN M));linarith);have h5:‖Q d c‖<=2*M^4:=(by dsimp only[Q];rw[nM,nP];have g:=bK (ay (nN _) j 3) (r f j) (nN _) (ce v 3);linarith);have n:‖P d c-P a b‖<=9*M^3*(‖d-a‖+‖c-b‖):=by
  rw[show P d c-P a b=((d-a)*(d+a+c)+(c-b)*(a+c+b))*(starRingEnd V d)^2 +(a^2+a*b+b^2)*(starRingEnd V (d-a)*(starRingEnd V d+starRingEnd V a)) by dsimp only[P];rw[cK];ring]
  have hA:‖d+a+c‖<=3*M:=(bL _ _).trans ((bJ (bL _ _) ch).trans K);have hB:‖a+c+b‖<=3*M:=(bL _ _).trans ((bJ (bL _ _) ch).trans K);have C:‖((d-a)*(d+a+c)+(c-b)*(a+c+b))*(L d)^2‖<=3*M^3*(‖d-a‖+‖c-b‖):=(by rw[nM,nP,bN];have g:‖(d-a)*(d+a+c)+(c-b)*(a+c+b)‖<=3*M*(‖d-a‖+‖c-b‖):=(by have h0:=bL ((d-a)*(d+a+c)) ((c-b)*(a+c+b));rw[nM,nM] at h0;have ha:=aw hA (nN (d-a));have hb:=aw hB (nN (c-b));linarith);have p:=bK g (ay (nN _) f 2) (sN _) (mN (mN U v) (aD (nN _) (nN _)));linarith);have A:‖(a^2+a*b+b^2)*(L (d-a)*(L d+L a))‖<=6*M^3*(‖d-a‖+‖c-b‖):=(by rw[nM,nM,bN];have g:=bK (q t s) (aw (r f t) (nN (d-a))) (mN (nN (d-a)) (nN (L d+L a))) (mN U (sN M));have p:3*M^2*(‖d-a‖*(2*M))<=6*M^3*(‖d-a‖+‖c-b‖):=(by have h0:0<=6*M^3*‖c-b‖:=mN (mN U (ce v 3)) (nN _);have T:3*M^2*(‖d-a‖*(2*M))=6*M^3*‖d-a‖:=R0;linarith);exact g.trans p);exact (bL _ _).trans K
 have m:‖Q d c-Q a b‖<=7*M^3*(‖d-a‖+‖c-b‖):=by
  rw[show Q d c-Q a b=(c-b)*(c^2+c*b+b^2)*(starRingEnd V d+starRingEnd V c) +b^3*(starRingEnd V (d-a)+starRingEnd V (c-b)) by dsimp only[Q];rw[cK,cK];ring]
  have C:‖(c-b)*(c^2+c*b+b^2)*(L d+L c)‖<=6*M^3*(‖d-a‖+‖c-b‖):=(by rw[nM,nM];have g:=bK (aw (q j s) (nN (c-b))) (r f j) (nN (L d+L c)) (mN (nN (c-b)) (mN U (sN M)));have p:‖c-b‖*(3*M^2)*(2*M)<=6*M^3*(‖d-a‖+‖c-b‖):=(by have h0:0<=6*M^3*‖d-a‖:=mN (mN U (ce v 3)) (nN _);have T:‖c-b‖*(3*M^2)*(2*M)=6*M^3*‖c-b‖:=R0;linarith);exact g.trans p);have A:‖b^3*(L (d-a)+L (c-b))‖<=M^3*(‖d-a‖+‖c-b‖):=(by rw[nM,nP];exact bK (ay (nN _) s 3) ((bL _ _).trans (by rw[bN,bN])) (nN _) (ce v 3));exact (bL _ _).trans K
 rw[S];have h4:‖((d-c)-(a-b))*P d c+(a-b)*(P d c-P a b) +L ((d-c)-(a-b))*Q d c+L (a-b)*(Q d c-Q a b)‖<=‖(d-c)-(a-b)‖*‖P d c‖+‖a-b‖*‖P d c-P a b‖ +‖(d-c)-(a-b)‖*‖Q d c‖+‖a-b‖*‖Q d c-Q a b‖:=(by have g:=bL (((d-c)-(a-b))*P d c+(a-b)*(P d c-P a b) +L ((d-c)-(a-b))*Q d c) (L (a-b)*(Q d c-Q a b));have p:=bL (((d-c)-(a-b))*P d c+(a-b)*(P d c-P a b)) (L ((d-c)-(a-b))*Q d c);have h3:=bL (((d-c)-(a-b))*P d c) ((a-b)*(P d c-P a b));simp only[nM,bN] at g p h3;linarith);have R:‖(d-c)-(a-b)‖*‖P d c‖<=3*M^4*‖(d-c)-(a-b)‖:=(by nlinarith[nN ((d-c)-(a-b))]);have N:‖(d-c)-(a-b)‖*‖Q d c‖<=2*M^4*‖(d-c)-(a-b)‖:=(by nlinarith[nN ((d-c)-(a-b))]);have I:‖a-b‖*‖P d c-P a b‖<=9*M^3*‖a-b‖*(‖d-a‖+‖c-b‖):=by
  calc
   ‖a-b‖*‖P d c-P a b‖
    <= ‖a-b‖*(9*M^3*(‖d-a‖+‖c-b‖)):=aw n (nN _)
   _=9*M^3*‖a-b‖*(‖d-a‖+‖c-b‖):=R0
 have E:‖a-b‖*‖Q d c-Q a b‖<=7*M^3*‖a-b‖*(‖d-a‖+‖c-b‖):=by
  calc
   ‖a-b‖*‖Q d c-Q a b‖
    <= ‖a-b‖*(7*M^3*(‖d-a‖+‖c-b‖)):=aw m (nN _)
   _=7*M^3*‖a-b‖*(‖d-a‖+‖c-b‖):=R0
 linarith
lemma yk {a b c d:O} (n:0<=a) (j:0<=b) (g:0<=c) (f:0<=d) (k:ℕ):(max (max a b) (max c d))^k<=a^k+b^k+c^k+d^k:=by
 set m:=max (max a b) (max c d);have r:m=a\/m=b\/m=c\/m=d:=by
  rcases cl (max a b) (max c d) with h | h
  ·rw[show m=max c d from cs h]
   rcases cl c d with p | p
   ·exact Or.inr (Or.inr (Or.inr (cs p)))
   ·exact Or.inr (Or.inr (Or.inl (cr p)))
  ·rw[show m=max a b from cr h]
   rcases cl a b with p | p
   ·exact Or.inr (Or.inl (cs p))
   ·exact Or.inl (cr p)
 rcases r with q | q | q | q <;> rw[q] <;>
  linarith[ce n k,ce j k,ce g k,ce f k]
lemma wN {f g:Q} (a:Continuous f) (b:Continuous g) (d:D (λ x:Z=>‖f x‖^10) Y) (c:D (λ x:Z=>‖g x‖^10) Y) (w:L2R3) (v:Z):(∫⁻ x:Z,(e (‖f (x+v)‖^3*‖g x‖)*e ‖(w:Q) x‖)^(30/23:O))^(23/30:O)<=e ((∫ x:Z,‖f x‖^10)^(3/10:O)*(∫ x:Z,‖g x‖^10)^(1/10:O)) *q0 (30/11) w:=by
 have p:AM (λ x:Z=>e (‖f (x+v)‖^3*‖g x‖)^(30/23:O)) Y:=((al.comp (((a.comp (ds.add H)).norm.pow 3).mul b.norm)).measurable.pC _).aE;have t:AM (λ x:Z=>e ‖(w:Q) x‖^(30/23:O)) Y:=((lA w).norm.aE.ennreal_ofReal).pC _;have m:HG (23/12) (23/11):=(by constructor <;> norm_num);have I:∫⁻ x:Z,(e (‖f (x+v)‖^3*‖g x‖)*e ‖(w:Q) x‖)^(30/23:O)<=(∫⁻ x:Z,(e (‖f (x+v)‖^3*‖g x‖)^(30/23:O))^(23/12:O))^(12/23:O) *(∫⁻ x:Z,(e ‖(w:Q) x‖^(30/23:O))^(23/11:O))^(11/23:O):=(by have E:(λ x:Z=>(e (‖f (x+v)‖^3*‖g x‖)*e ‖(w:Q) x‖)^(30/23:O))=λ x=>e (‖f (x+v)‖^3*‖g x‖)^(30/23:O)*e ‖(w:Q) x‖^(30/23:O):=(by ext x;exact eM _ _);rw[E];have h:=aY Y m p t;simpa only[Pi.mul_apply,show (1:O)/(23/12)=12/23 by norm_num,show (1:O)/(23/11)=11/23 by norm_num] using h)
 have j:(∫⁻ x:Z,(e (‖f (x+v)‖^3*‖g x‖)^(30/23:O))^(23/12:O))^(12/23:O)<=(e ((∫ x:Z,‖f x‖^10)^(3/10:O)*(∫ x:Z,‖g x‖^10)^(1/10:O)))^(30/23:O):=by
  have k:HG (4/3) 4:=(by constructor <;> norm_num);have C:AM (λ x:Z=>e (‖f (x+v)‖^(15/2:O))) Y:=(al.comp ((a.comp (ds.add H)).norm.rpow_const (λ _=>Or.inr U))).measurable.aE;have A:AM (λ x:Z=>e (‖g x‖^(5/2:O))) Y:=(al.comp (b.norm.rpow_const (λ _=>Or.inr U))).measurable.aE;have z:∫⁻ x:Z,(e (‖f (x+v)‖^3*‖g x‖)^(30/23:O))^(23/12:O)=∫⁻ x:Z,e (‖f (x+v)‖^(15/2:O))*e (‖g x‖^(5/2:O)):=by
   refine b5 λ x=>?_;rw[<- aP,show (30/23:O)*(23/12)=5/2 by norm_num,ah,rM X (P _),<- aC ‖f (x+v)‖ 3,<- aB (P _),
    show ((3:ℕ):O)*(5/2)=15/2 by norm_num,af]
  rw[z];have y:=aY Y k C A;have r:∫⁻ x:Z,e (‖f (x+v)‖^(15/2:O))^(4/3:O)=e (∫ x:Z,‖f x‖^10):=by
   have s:(λ x:Z=>e (‖f (x+v)‖^(15/2:O))^(4/3:O))=λ x=>e (‖f (x+v)‖^10):=(by ext x;rw[ah,<- aB (P _),show (15/2:O)*(4/3)=((10:ℕ):O) by norm_num,aC])
   rw[s,(ee Y v).lintegral_comp (f:=λ x=>e (‖f x‖^10)) (by exact (al.comp (a.norm.pow 10)).measurable),<- av d (aA _ λ _=>X)]
  have q:∫⁻ x:Z,e (‖g x‖^(5/2:O))^(4:O)=e (∫ x:Z,‖g x‖^10):=by
   have s:(λ x:Z=>e (‖g x‖^(5/2:O))^(4:O))=λ x=>e (‖g x‖^10):=(by ext x;rw[ah,<- aB (P _),show (5/2:O)*4=((10:ℕ):O) by norm_num,aC])
   rw[s,<- av c (aA _ λ _=>X)]
  rw[r,q] at y;refine (eL y (U: (0:O)<=12/23)).trans_eq ?_;rw[eM _ _,<- aP,<- aP,
   show (1:O)/(4/3)*(12/23)=(3/10)*(30/23) by norm_num,
   show (1:O)/4*(12/23)=(1/10)*(30/23) by norm_num,
   ah (iN λ _=>X) U,
   ah (iN λ _=>X) U,
   af,eM _ _,
   ah,
   ah,
   <- aB (iN λ _=>X),
   <- aB (iN λ _=>X)]
 have n:(∫⁻ x:Z,(e ‖(w:Q) x‖^(30/23:O))^(23/11:O))^(11/23:O)=(q0 (30/11) w)^(30/23:O):=by
  unfold q0 qo;rw[<- aP,show (1:O)/(30/11)*(30/23)=11/23 by norm_num]
  congr 1;refine b5 λ x=>?_;rw[<- aP,show (30/23:O)*(23/11)=30/11 by norm_num,ah]
 have F:=I.trans (mM' j n.le);refine (eL F (U: (0:O)<=23/30)).trans_eq ?_;rw[eM _ _,<- aP,<- aP,
  show (30/23:O)*(23/30)=1 by norm_num,eR1',eR1']
def qZ {j h:O} (g:LS j) (f:LS h) (d c a b:O):O:=
 ∫ t in Icc a b,∫ x:Z,‖g.u (d+t) x-f.u (c+t) x‖^10
lemma vH {k j:O} (g:LS k) (f:LS j) {d c a b:O} (r:-k<=d+a) (q:d+b<=k) (n:-j<=c+a) (m:c+b<=j):iO (λ t:O=>∫ x:Z,‖g.u (d+t) x-f.u (c+t) x‖^10) (Icc a b) Y:=by
 have h3:iO (λ t:O=>∫ x:Z,‖g.u (d+t) x‖^10) (Icc a b) Y:=(qr d a b).mpr (g.L10_loc.mono_set (cZ r q));have h0:iO (λ t:O=>∫ x:Z,‖f.u (c+t) x‖^10) (Icc a b) Y:=(qr c a b).mpr (f.L10_loc.mono_set (cZ n m));have C:Continuous (λ p:O × Z=>(d+p.1,p.2)):=(H.add dq).prodMk dr;have A:Continuous (λ p:O × Z=>(c+p.1,p.2)):=(H.add dq).prodMk dr;have N:CO (λ p:O × Z=>g.u (d+p.1) p.2) (Icc a b ×ˢ univ):=g.smooth.cO.comp C.cO (λ p hp=>⟨⟨by linarith[hp.1.1],by linarith[hp.1.2]⟩,trivial⟩);have M:CO (λ p:O × Z=>f.u (c+p.1) p.2) (Icc a b ×ˢ univ):=f.smooth.cO.comp A.cO (λ p hp=>⟨⟨by linarith[hp.1.1],by linarith[hp.1.2]⟩,trivial⟩);have hS:Ms (Icc a b ×ˢ (univ:Set Z)):=cS.prod cY;have s:Mb (λ p:O × Z=>if p.1∈Icc a b then ‖g.u (d+p.1) p.2-f.u (c+p.1) p.2‖^(10:ℕ) else 0):=by
  refine dp hS ?_ ?_
  ·have h1:(Icc a b ×ˢ (univ:Set Z)).domRestrict (λ p:O × Z=>if p.1∈Icc a b then ‖g.u (d+p.1) p.2-f.u (c+p.1) p.2‖^(10:ℕ) else 0)=(Icc a b ×ˢ (univ:Set Z)).domRestrict (λ p:O × Z=>‖g.u (d+p.1) p.2-f.u (c+p.1) p.2‖^(10:ℕ)):=by
    ext ⟨p,hp⟩;exact cH hp.1
   rw[h1];exact (continuousOn_iff_continuous_restrict.mp ((N.sub M).norm.pow 10)).measurable
  ·have h2:((Icc a b ×ˢ (univ:Set Z))ᶜ).domRestrict (λ p:O × Z=>if p.1∈Icc a b then ‖g.u (d+p.1) p.2-f.u (c+p.1) p.2‖^(10:ℕ) else 0)=λ _=>0:=by
    ext ⟨p,hp⟩;exact cJ (λ h=>hp ⟨h,trivial⟩)
   rw[h2];exact mC
 have R:AS (λ t:O=>∫ x:Z,‖g.u (d+t) x-f.u (c+t) x‖^10) (vR (Icc a b)):=(by have E:SM (uC λ t (x:Z)=>if t∈Icc a b then ‖g.u (d+t) x-f.u (c+t) x‖^(10:ℕ) else 0):=s.stronglyMeasurable;refine (E.integral_prod_right (ν:=Y)).aM.congr ?_;filter_upwards[d8 cS]with t S;simp only[cH S]);refine ((h3.add h0).const_mul (1024:O)).mono' R ?_;filter_upwards[d8 cS]with t S;rw[rNN' (iN λ _=>X)];obtain ⟨z,w⟩:=g.schwartz (d+t) ⟨by linarith[S.1],by linarith[S.2]⟩;obtain ⟨y,v⟩:=f.schwartz (c+t) ⟨by linarith[S.1],by linarith[S.2]⟩;have I:D (λ x:Z=>‖g.u (d+t) x‖^10) Y:=(by rw[w];exact H4E.q3 z 10 U);have F:D (λ x:Z=>‖f.u (c+t) x‖^10) Y:=(by rw[v];exact H4E.q3 y 10 U);have T:D (λ x:Z=>‖g.u (d+t) x-f.u (c+t) x‖^10) Y:=(by have h4:(λ x:Z=>‖g.u (d+t) x-f.u (c+t) x‖^10)=λ x=>‖((z-y:SW Z V):Z->V) x‖^10:=(by ext x;rw[w,v];rfl);rw[h4];exact H4E.q3 (z-y) 10 U);rw[dx,<- bA I F,<- bz];refine br T ((I.add F).const_mul 1024) λ x=>?_;exact (ay (P _) (bM _ _) 10).trans (xA (P _) (P _))
set_option maxHeartbeats 400000 in
lemma wn {m k:O} (c:LS m) (b:LS k) {t₁ t₂:O} (g:t₁∈Icc (-m) m) (d:t₂∈Icc (-k) k) (j:J) {h:O} (n:0<h):q0 (30/23) (q1 j h (qc c t₁ - qc b t₂))<=e (10*((∫ x:Z,‖c.u t₁ x‖^10)^(2/5:O)+(∫ x:Z,‖b.u t₂ x‖^10)^(2/5:O))) *q0 (30/11) (q1 j h (qJ c t₁ - qJ b t₂)) +e (32*((∫ x:Z,‖c.u t₁ x‖^10)^(3/10:O)+(∫ x:Z,‖b.u t₂ x‖^10)^(3/10:O)) *(∫ x:Z,‖c.u t₁ x-b.u t₂ x‖^10)^(1/10:O)) *(q0 (30/11) (q1 j h (qJ c t₁))+q0 (30/11) (q1 j h (qJ b t₂))):=by
 set v:Z:=h•eS j (1:O);set w:L2R3:=q1 j h (qJ c t₁ - qJ b t₂);set q:L2R3:=q1 j h (qJ c t₁);set p:L2R3:=q1 j h (qJ b t₂);obtain ⟨h8,h6⟩:=c.schwartz t₁ g;obtain ⟨h7,h5⟩:=b.schwartz t₂ d;have t:Continuous (c.u t₁):=(by rw[h6];exact h8.cn);have r:Continuous (b.u t₂):=(by rw[h5];exact h7.cn);have ht:Continuous (λ x:Z=>c.u t₁ x-b.u t₂ x):=t.sub r;have N:D (λ x:Z=>‖c.u t₁ x‖^10) Y:=(by rw[h6];exact H4E.q3 h8 10 U);have I:D (λ x:Z=>‖b.u t₂ x‖^10) Y:=(by rw[h5];exact H4E.q3 h7 10 U);have p4:D (λ x:Z=>‖c.u t₁ x-b.u t₂ x‖^10) Y:=(by have p5:(λ x:Z=>‖c.u t₁ x-b.u t₂ x‖^10)=λ x=>‖((h8-h7:SW Z V):Z->V) x‖^10:=(by ext x;rw[h6,h5];rfl);rw[p5];exact H4E.q3 (h8-h7) 10 U);have he:((qc c t₁ - qc b t₂:L2R3):Q) =ᵐ[Y] λ x=>((‖c.u t₁ x‖^4:O):V)*c.u t₁ x-((‖b.u t₂ x‖^4:O):V)*b.u t₂ x:=(by filter_upwards[ei (qc c t₁) (qc b t₂),wB c g,wB b d]with x h1 h2 h3;rw[h1,dy,h2,h3];push_cast;rfl);have hj:((qJ c t₁ - qJ b t₂:L2R3):Q) =ᵐ[Y] λ x=>c.u t₁ x-b.u t₂ x:=(by filter_upwards[ei (qJ c t₁) (qJ b t₂),qX c g,qX b d]with x h1 h2 h3;rw[h1,dy,h2,h3]);let T:Fin 12->Z->EE:=![ λ x=>e (5*‖c.u t₁ (x+v)‖^4)*e ‖(w:Q) x‖,λ x=>e (5*‖c.u t₁ x‖^4)*e ‖(w:Q) x‖,λ x=>e (5*‖b.u t₂ (x+v)‖^4)*e ‖(w:Q) x‖,λ x=>e (5*‖b.u t₂ x‖^4)*e ‖(w:Q) x‖,λ x=>e 16*(e (‖c.u t₁ (x+v)‖^3*‖c.u t₁ x-b.u t₂ x‖)*e ‖(q:Q) x‖),λ x=>e 16*(e (‖c.u t₁ x‖^3*‖c.u t₁ x-b.u t₂ x‖)*e ‖(q:Q) x‖),λ x=>e 16*(e (‖b.u t₂ (x+v)‖^3*‖c.u t₁ x-b.u t₂ x‖)*e ‖(q:Q) x‖),λ x=>e 16*(e (‖b.u t₂ x‖^3*‖c.u t₁ x-b.u t₂ x‖)*e ‖(q:Q) x‖),λ x=>e 16*(e (‖c.u t₁ (x+v)‖^3*‖c.u t₁ x-b.u t₂ x‖)*e ‖(p:Q) x‖),λ x=>e 16*(e (‖c.u t₁ x‖^3*‖c.u t₁ x-b.u t₂ x‖)*e ‖(p:Q) x‖),λ x=>e 16*(e (‖b.u t₂ (x+v)‖^3*‖c.u t₁ x-b.u t₂ x‖)*e ‖(p:Q) x‖),λ x=>e 16*(e (‖b.u t₂ x‖^3*‖c.u t₁ x-b.u t₂ x‖)*e ‖(p:Q) x‖)
 ]
 have p2:∀ᵐ x:Z,e ‖((q1 j h (qc c t₁ - qc b t₂):L2R3):Q) x‖<=∑i:Fin 12,T i x:=by
  filter_upwards[qs j h he,qs j h hj,qs j h (qX c g),qs j h (qX b d)]with x h0 hw hw1 hw2;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,dU,T,w,q,p,Fin.succ_zero_eq_one,dE,Matrix.cons_val_succ];rw[h0,hw,hw1,hw2];have hq:=xz (c.u t₁ (x+v)) (c.u t₁ x) (b.u t₂ (x+v)) (b.u t₂ x);dsimp only at hq;set M:O:=max (max ‖c.u t₁ (x+v)‖ ‖c.u t₁ x‖) (max ‖b.u t₂ (x+v)‖ ‖b.u t₂ x‖);have p6:M^4<=‖c.u t₁ (x+v)‖^4+‖c.u t₁ x‖^4+‖b.u t₂ (x+v)‖^4+‖b.u t₂ x‖^4:=yk (P _) (P _) (P _) (P _) 4;have p7:M^3<=‖c.u t₁ (x+v)‖^3+‖c.u t₁ x‖^3+‖b.u t₂ (x+v)‖^3+‖b.u t₂ x‖^3:=yk (P _) (P _) (P _) (P _) 3;have hi:0<=h⁻¹:=inv_nonneg.mpr n.le;have hk:‖((h⁻¹:O):V)*((((‖c.u t₁ (x+v)‖^4:O):V)*c.u t₁ (x+v)-((‖b.u t₂ (x+v)‖^4:O):V)*b.u t₂ (x+v))-(((‖c.u t₁ x‖^4:O):V)*c.u t₁ x-((‖b.u t₂ x‖^4:O):V)*b.u t₂ x))‖<=(5*‖c.u t₁ (x+v)‖^4+5*‖c.u t₁ x‖^4+5*‖b.u t₂ (x+v)‖^4+5*‖b.u t₂ x‖^4) *‖((h⁻¹:O):V)*((c.u t₁ (x+v)-b.u t₂ (x+v))-(c.u t₁ x-b.u t₂ x))‖ +16*(‖c.u t₁ (x+v)‖^3+‖c.u t₁ x‖^3+‖b.u t₂ (x+v)‖^3+‖b.u t₂ x‖^3)*‖c.u t₁ x-b.u t₂ x‖ *(‖((h⁻¹:O):V)*(c.u t₁ (x+v)-c.u t₁ x)‖+‖((h⁻¹:O):V)*(b.u t₂ (x+v)-b.u t₂ x)‖):=(by simp only[nM,bO,c6,aO hi];have h1:=aw hq hi;have h2:h⁻¹*(5*M^4*‖(c.u t₁ (x+v)-b.u t₂ (x+v))-(c.u t₁ x-b.u t₂ x)‖)<=(5*‖c.u t₁ (x+v)‖^4+5*‖c.u t₁ x‖^4+5*‖b.u t₂ (x+v)‖^4+5*‖b.u t₂ x‖^4) *(h⁻¹*‖(c.u t₁ (x+v)-b.u t₂ (x+v))-(c.u t₁ x-b.u t₂ x)‖):=(by have hl:0<=5*(h⁻¹*‖(c.u t₁ (x+v)-b.u t₂ (x+v))-(c.u t₁ x-b.u t₂ x)‖):=X;have hm:=ax p6 hl;linarith);have h3:h⁻¹*(16*M^3*‖c.u t₁ x-b.u t₂ x‖*(‖c.u t₁ (x+v)-c.u t₁ x‖+‖b.u t₂ (x+v)-b.u t₂ x‖))<=16*(‖c.u t₁ (x+v)‖^3+‖c.u t₁ x‖^3+‖b.u t₂ (x+v)‖^3+‖b.u t₂ x‖^3)*‖c.u t₁ x-b.u t₂ x‖ *(h⁻¹*‖c.u t₁ (x+v)-c.u t₁ x‖+h⁻¹*‖b.u t₂ (x+v)-b.u t₂ x‖):=(by have hl:0<=16*‖c.u t₁ x-b.u t₂ x‖*(h⁻¹*‖c.u t₁ (x+v)-c.u t₁ x‖+h⁻¹*‖b.u t₂ (x+v)-b.u t₂ x‖):=X;have hm:=ax p7 hl;linarith);linarith);refine (ai hk).trans_eq ?_
  repeat rw[<- af X]
  repeat rw[<- ag X X]
  congr 1;ring
 have hg:∀i:Fin 12,AM (T i) Y:=λ i=>by
  have hd:∀{f:Q},Continuous f->AM (λ x:Z=>e (5*‖f x‖^4)*e ‖(w:Q) x‖) Y:=λ hf=>(al.comp (H.mul (hf.norm.pow 4))).measurable.aE.mul (lA w).norm.aE.ennreal_ofReal;have h4:∀{f:Q} (W:L2R3),Continuous f->AM (λ x:Z=>e 16*(e (‖f x‖^3*‖c.u t₁ x-b.u t₂ x‖)*e ‖(W:Q) x‖)) Y:=λ W hf=>mC.aE.mul ((al.comp ((hf.norm.pow 3).mul ht.norm)).measurable.aE.mul (lA W).norm.aE.ennreal_ofReal);have hc:=t.comp (continuous_add_right v);have hb:=r.comp (continuous_add_right v)
  fin_cases i <;> dsimp only[T]
  ·exact hd hc
  ·exact hd t
  ·exact hd hb
  ·exact hd r
  ·exact h4 q hc
  ·exact h4 q t
  ·exact h4 q hb
  ·exact h4 q r
  ·exact h4 p hc
  ·exact h4 p t
  ·exact h4 p hb
  ·exact h4 p r
 have hn:q0 (30/23) (q1 j h (qc c t₁ - qc b t₂))<=∑i:Fin 12,(∫⁻ x:Z,(T i x)^(30/23:O))^(23/30:O):=by
  have hs:q0 (30/23) (q1 j h (qc c t₁ - qc b t₂))<=(∫⁻ x:Z,(∑i:Fin 12,T i x)^(30/23:O))^(23/30:O):=by
   unfold q0 qo;rw[show (1:O)/(30/23)=23/30 by norm_num]
   refine eL (b8 ?_) U;filter_upwards[p2]with x hx;rw[<- ah (P _) U];exact eL hx U
  have h9:∀(S:Finset (Fin 12)),(∫⁻ x:Z,(∑i∈S,T i x)^(30/23:O))^(23/30:O)<=∑i∈S,(∫⁻ x:Z,(T i x)^(30/23:O))^(23/30:O):=λ S=>by
   classical
   induction S using Finset.induction_on with
   | empty=>simp
   | insert a s ha ih=>
    have h1:∀x:Z,∑i∈insert a s,T i x=T a x+∑i∈s,T i x:=λ x=>dj ha;simp_rw[h1];rw[dj ha];have p3:AM (λ x:Z=>∑i∈s,T i x) Y:=Finset.aemeasurable_fun_sum s λ i _=>hg i;have hr:=aZ (hg a) p3 (U: (1:O)<=30/23);rw[show (1:O)/(30/23)=23/30 by norm_num] at hr
    exact hr.trans (bJ ch ih)
  exact hs.trans (h9 fU)
 have ho:∀(F:Z->EE),(∫⁻ x:Z,(e 16*F x)^(30/23:O))^(23/30:O)=e 16*(∫⁻ x:Z,(F x)^(30/23:O))^(23/30:O):=λ F=>by
  have h1:(λ x:Z=>(e 16*F x)^(30/23:O))=λ x=>e 16^(30/23:O)*(F x)^(30/23:O):=(by ext x;exact eM _ _);rw[h1,b2 _ _ (aV U am),eM _ _,<- aP,
   show (30/23:O)*(23/30)=1 by norm_num,eR1']
 have y:∀{f:Q} (hfc:Continuous f) (hfi:D (λ x:Z=>‖f x‖^10) Y) (W:L2R3) (u_sh:Z),(∫⁻ x:Z,(e 16*(e (‖f (x+u_sh)‖^3*‖c.u t₁ x-b.u t₂ x‖)*e ‖(W:Q) x‖))^(30/23:O))^(23/30:O)<=e (16*(∫ x:Z,‖f x‖^10)^(3/10:O)*(∫ x:Z,‖c.u t₁ x-b.u t₂ x‖^10)^(1/10:O))*q0 (30/11) W:=λ {f} hfc hfi W u_sh=>(by rw[ho];refine (qj (wN hfc ht hfi p4 W u_sh) _).trans_eq ?_;rw[<- dQ,<- af U,dQ]);set E:=(∫ x:Z,‖c.u t₁ x‖^10)^(2/5:O);set C:=(∫ x:Z,‖b.u t₂ x‖^10)^(2/5:O);set A:=(∫ x:Z,‖c.u t₁ x‖^10)^(3/10:O);set z:=(∫ x:Z,‖b.u t₂ x‖^10)^(3/10:O);set R:=(∫ x:Z,‖c.u t₁ x-b.u t₂ x‖^10)^(1/10:O);let B:Fin 12->EE:=![ e (5*E)*q0 (30/11) w,e (5*E)*q0 (30/11) w,e (5*C)*q0 (30/11) w,e (5*C)*q0 (30/11) w,e (16*A*R)*q0 (30/11) q,e (16*A*R)*q0 (30/11) q,e (16*z*R)*q0 (30/11) q,e (16*z*R)*q0 (30/11) q,e (16*A*R)*q0 (30/11) p,e (16*A*R)*q0 (30/11) p,e (16*z*R)*q0 (30/11) p,e (16*z*R)*q0 (30/11) p];have hp:∀i:Fin 12,(∫⁻ x:Z,(T i x)^(30/23:O))^(23/30:O)<=B i:=λ i=>by
  fin_cases i
  ·exact qT c g w v
  ·simpa[T,B] using qT c g w 0
  ·exact qT b d w v
  ·simpa[T,B] using qT b d w 0
  ·exact y t N q v
  ·simpa[T,B] using y t N q 0
  ·exact y r I q v
  ·simpa[T,B] using y r I q 0
  ·exact y t N p v
  ·simpa[T,B] using y t N p 0
  ·exact y r I p v
  ·simpa[T,B] using y r I p 0
 refine (hn.trans (db λ i _=>hp i)).trans_eq ?_;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,dU,B,Fin.succ_zero_eq_one,dE,Matrix.cons_val_succ];have p1:0<=E:=c7 (iN λ _=>X) _;have hz:0<=C:=c7 (iN λ _=>X) _;have hy:0<=A:=c7 (iN λ _=>X) _;have hv:0<=z:=c7 (iN λ _=>X) _;have hu:0<=R:=c7 (iN λ _=>X) _;have p9:e (10*(E+C))=e (5*E)+e (5*E)+(e (5*C)+e (5*C)):=(by rw[show 10*(E+C)=(5*E+5*E)+(5*C+5*C) by ring,ag,ag,ag])
 have p8:e (32*(A+z)*R)=e (16*A*R)+e (16*A*R)+(e (16*z*R)+e (16*z*R)):=(by rw[show 32*(A+z)*R=(16*A*R+16*A*R)+(16*z*R+16*z*R) by ring,ag,ag,ag])
 rw[p9,p8];ring
lemma xu {a b:O} {F:O->O} (d:iO F (Icc a b) Y) (c:∀t,0<=F t) {W:O->EE} (f:AM W (vR (Icc a b))):(∫⁻ t in Icc a b,(e ((F t)^(2/5:O))*W t)^(5/3:O))^(3/5:O)<=e ((∫ t in Icc a b,F t)^(2/5:O)) *(∫⁻ t in Icc a b,(W t)^(5:O))^(1/5:O):=by
 have g:HG (3/2) 3:=(by constructor <;> norm_num);have m:AM (λ t:O=>e ((F t)^(2/3:O))) (vR (Icc a b)):=(d.aM.aE.pC _).ennreal_ofReal;have k:AM (λ t:O=>(W t)^(5/3:O)) (vR (Icc a b)):=f.pC _;have n:∫⁻ t in Icc a b,(e ((F t)^(2/5:O))*W t)^(5/3:O)=∫⁻ t in Icc a b,e ((F t)^(2/3:O))*(W t)^(5/3:O):=(by refine b5 λ t=>?_;rw[eM _ _,ah (c7 (c t) _) U,<- aB (c t),show (2/5:O)*(5/3)=2/3 by norm_num])
 rw[n];have p:=aY (vR (Icc a b)) g m k;have j:(∫⁻ t in Icc a b,e ((F t)^(2/3:O))^(3/2:O))=e (∫ t in Icc a b,F t):=by
  have q:(λ t:O=>e ((F t)^(2/3:O))^(3/2:O))=λ t=>e (F t):=(by ext t;rw[ah (c7 (c t) _) U,<- aB (c t),show (2/3:O)*(3/2)=1 by norm_num,aF])
  rw[q,<- av d (aA _ c)]
 have h:(∫⁻ t in Icc a b,((W t)^(5/3:O))^(3:O))=∫⁻ t in Icc a b,(W t)^(5:O):=b5 λ t=>(by rw[<- aP,show (5/3:O)*3=5 by norm_num]);rw[j,h] at p;refine (eL p (U: (0:O)<=3/5)).trans_eq ?_;rw[eM _ _,<- aP,<- aP,
  show (1:O)/(3/2)*(3/5)=2/5 by norm_num,
  show (1:O)/3*(3/5)=1/5 by norm_num,
  ah (sIN cS λ t _=>c t) U]
lemma vW {a b:O} {F G:O->O} (g:iO F (Icc a b) Y) (f:iO G (Icc a b) Y) (c:∀t,0<=F t) (d:∀t,0<=G t) {W:O->EE} (h:AM W (vR (Icc a b))):(∫⁻ t in Icc a b,(e ((F t)^(3/10:O)*(G t)^(1/10:O))*W t)^(5/3:O))^(3/5:O)<=e ((∫ t in Icc a b,F t)^(3/10:O)*(∫ t in Icc a b,G t)^(1/10:O)) *(∫⁻ t in Icc a b,(W t)^(5:O))^(1/5:O):=by
 have k:HG (3/2) 3:=(by constructor <;> norm_num);have A:AM (λ t:O=>e ((F t)^(3/10:O)*(G t)^(1/10:O))^(5/3:O)) (vR (Icc a b)):=(((g.aM.aE.pC _).mul (f.aM.aE.pC _)).ennreal_ofReal).pC _;have z:AM (λ t:O=>(W t)^(5/3:O)) (vR (Icc a b)):=h.pC _;have C:∫⁻ t in Icc a b,(e ((F t)^(3/10:O)*(G t)^(1/10:O))*W t)^(5/3:O)=∫⁻ t in Icc a b,e ((F t)^(3/10:O)*(G t)^(1/10:O))^(5/3:O)*(W t)^(5/3:O):=b5 λ t=>eM _ _;rw[C];have v:=aY (vR (Icc a b)) k A z;have m:(∫⁻ t in Icc a b,(e ((F t)^(3/10:O)*(G t)^(1/10:O))^(5/3:O))^(3/2:O))<=(e (∫ t in Icc a b,F t))^(3/4:O)*(e (∫ t in Icc a b,G t))^(1/4:O):=by
  have j:HG (4/3) 4:=(by constructor <;> norm_num);have y:AM (λ t:O=>e ((F t)^(3/4:O))) (vR (Icc a b)):=(g.aM.aE.pC _).ennreal_ofReal;have x:AM (λ t:O=>e ((G t)^(1/4:O))) (vR (Icc a b)):=(f.aM.aE.pC _).ennreal_ofReal;have w:∫⁻ t in Icc a b,(e ((F t)^(3/10:O)*(G t)^(1/10:O))^(5/3:O))^(3/2:O)=∫⁻ t in Icc a b,e ((F t)^(3/4:O))*e ((G t)^(1/4:O)):=by
   refine b5 λ t=>?_;rw[<- aP,show (5/3:O)*(3/2)=5/2 by norm_num,ah (mN (c7 (c t) _) (c7 (d t) _)) U,rM (c7 (c t) _) (c7 (d t) _),<- aB (c t),<- aB (d t),
    show (3/10:O)*(5/2)=3/4 by norm_num,show (1/10:O)*(5/2)=1/4 by norm_num,
    af (c7 (c t) _)]
  rw[w];have s:=aY (vR (Icc a b)) j y x;have p:∫⁻ t in Icc a b,e ((F t)^(3/4:O))^(4/3:O)=e (∫ t in Icc a b,F t):=by
   have E:(λ t=>e ((F t)^(3/4:O))^(4/3:O))=λ t=>e (F t):=(by ext t;rw[ah (c7 (c t) _) U,<- aB (c t),show (3/4:O)*(4/3)=1 by norm_num,aF])
   rw[E,<- av g (aA _ c)]
  have n:∫⁻ t in Icc a b,e ((G t)^(1/4:O))^(4:O)=e (∫ t in Icc a b,G t):=by
   have E:(λ t=>e ((G t)^(1/4:O))^(4:O))=λ t=>e (G t):=(by ext t;rw[ah (c7 (d t) _) U,<- aB (d t),show (1/4:O)*4=1 by norm_num,aF])
   rw[E,<- av f (aA _ d)]
  rw[p,n,show (1:O)/(4/3)=3/4 by norm_num] at s
  exact s
 have r:(∫⁻ t in Icc a b,((W t)^(5/3:O))^(3:O))=∫⁻ t in Icc a b,(W t)^(5:O):=b5 λ t=>(by rw[<- aP,show (5/3:O)*3=5 by norm_num]);rw[r] at v;have q:=v.trans (wi (eL m U) _);refine (eL q (U: (0:O)<=3/5)).trans_eq ?_;rw[eM _ _,eM _ _,eM _ _,<- aP,<- aP,<- aP,<- aP,<- aP,
  show (3/4:O)*(1/(3/2)*(3/5))=3/10 by norm_num,
  show (1/4:O)*(1/(3/2)*(3/5))=1/10 by norm_num,
  show (1:O)/3*(3/5)=1/5 by norm_num,
  ah (sIN cS λ t _=>c t) U,
  ah (sIN cS λ t _=>d t) U,
  <- af (c7 (sIN cS λ t _=>c t) _)]
lemma wc {p n:O} (m:LS p) (g:LS n) {f d a b:O} (A:-p<=f+a) (E:a<b) (w:f+b<=p) (v:-n<=d+a) (q:d+b<=n) (j:J) {h:O} (C:0<h):(∫⁻ t in Icc a b,(q0 (30/23) (q1 j h (qc m (f+t)-qc g (d+t))))^(5/3:O))^(3/5:O)<=e (10*((qa m (f+a) (f+b))^(2/5:O)+(qa g (d+a) (d+b))^(2/5:O))) *(∫⁻ t in Icc a b,(q0 (30/11) (q1 j h (qJ m (f+t)-qJ g (d+t))))^(5:O))^(1/5:O) +e (32*((qa m (f+a) (f+b))^(3/10:O)+(qa g (d+a) (d+b))^(3/10:O)) *(qZ m g f d a b)^(1/10:O)) *((∫⁻ t in Icc a b,(q0 (30/11) (q1 j h (qJ m (f+t))))^(5:O))^(1/5:O) +(∫⁻ t in Icc a b,(q0 (30/11) (q1 j h (qJ g (d+t))))^(5:O))^(1/5:O)):=by
 have hm:0<p:=K;have hl:0<n:=K;let h5:O->O:=λ t=>∫ x:Z,‖m.u (f+t) x‖^10;let h4:O->O:=λ t=>∫ x:Z,‖g.u (d+t) x‖^10;let Fw:O->O:=λ t=>∫ x:Z,‖m.u (f+t) x-g.u (d+t) x‖^10;have N:iO h5 (Icc a b) Y:=(qr f a b).mpr (m.L10_loc.mono_set (cZ A w));have M:iO h4 (Icc a b) Y:=(qr d a b).mpr (g.L10_loc.mono_set (cZ v q));have R:iO Fw (Icc a b) Y:=vH m g A w v q;have hd:∫ t in Icc a b,h5 t=qa m (f+a) (f+b):=vk f a b (λ r=>∫ x:Z,‖m.u r x‖^10);have hb:∫ t in Icc a b,h4 t=qa g (d+a) (d+b):=vk d a b (λ r=>∫ x:Z,‖g.u r x‖^10);let Ww:O->EE:=λ t=>q0 (30/11) (q1 j h (qJ m (f+t)-qJ g (d+t)));let h9:O->EE:=λ t=>q0 (30/11) (q1 j h (qJ m (f+t)));let h8:O->EE:=λ t=>q0 (30/11) (q1 j h (qJ g (d+t)));have p5:CO (λ t=>qJ m (f+t)) (Icc a b):=(qU v2 m hm).comp (cC.add ds).cO (λ t ht=>⟨by linarith[ht.1],by linarith[ht.2]⟩);have p4:CO (λ t=>qJ g (d+t)) (Icc a b):=(qU v2 g hl).comp (cC.add ds).cO (λ t ht=>⟨by linarith[ht.1],by linarith[ht.2]⟩);have h3:∀{P:O -> L2R3},CO P (Icc a b) -> AM (λ t=>q0 (30/11) (q1 j h (P t))) (vR (Icc a b)):=λ hP=>qL U (((q1 j h).cn.cC hP).aM cS);have T:AM Ww (vR (Icc a b)):=h3 (p5.sub p4);have I:AM h9 (vR (Icc a b)):=h3 p5;have F:AM h8 (vR (Icc a b)):=h3 p4;let G:Fin 6->O->EE:=![ λ t=>e 10*(e ((h5 t)^(2/5:O))*Ww t),λ t=>e 10*(e ((h4 t)^(2/5:O))*Ww t),λ t=>e 32*(e ((h5 t)^(3/10:O)*(Fw t)^(1/10:O))*h9 t),λ t=>e 32*(e ((h4 t)^(3/10:O)*(Fw t)^(1/10:O))*h9 t),λ t=>e 32*(e ((h5 t)^(3/10:O)*(Fw t)^(1/10:O))*h8 t),λ t=>e 32*(e ((h4 t)^(3/10:O)*(Fw t)^(1/10:O))*h8 t)
 ]
 have hi:∀i:Fin 6,AM (G i) (vR (Icc a b)):=λ i=>by
  have hg:=N.aM.aE;have hf:=M.aM.aE;have ha:=R.aM.aE
  fin_cases i <;> dsimp only[G]
  ·exact aemeasurable_const.mul ((hg.pC _).ennreal_ofReal.mul T)
  ·exact aemeasurable_const.mul ((hf.pC _).ennreal_ofReal.mul T)
  ·exact aemeasurable_const.mul ((((hg.pC _).mul (ha.pC _)).ennreal_ofReal).mul I)
  ·exact aemeasurable_const.mul ((((hf.pC _).mul (ha.pC _)).ennreal_ofReal).mul I)
  ·exact aemeasurable_const.mul ((((hg.pC _).mul (ha.pC _)).ennreal_ofReal).mul F)
  ·exact aemeasurable_const.mul ((((hf.pC _).mul (ha.pC _)).ennreal_ofReal).mul F)
 have pa:∀t∈Icc a b,q0 (30/23) (q1 j h (qc m (f+t)-qc g (d+t)))<=∑i:Fin 6,G i t:=λ t ht=>by
  have p9:=wn m g (t₁:=f+t) (t₂:=d+t) ⟨by linarith[ht.1],by linarith[ht.2]⟩ ⟨by linarith[ht.1],by linarith[ht.2]⟩ j C;refine p9.trans_eq ?_;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,dU,G,h5,h4,Fw,Ww,h9,h8,dE,Matrix.cons_val_succ];have h1:∀x y:O,0<=x->0<=y->e (10*(x+y))=e 10*e x+e 10*e y:=λ x y hx hy=>(by rw[af,ag hx hy,mul_add]);have h2:∀x y z:O,0<=x->0<=y->0<=z->e (32*(x+y)*z)=e 32*e (x*z)+e 32*e (y*z):=λ x y z hx hy hz=>(by rw[show 32*(x+y)*z=32*(x*z+y*z) by ring,af,ag (mN hx hz) (mN hy hz),mul_add])
  rw[h1 _ _ (c7 (iN λ _=>X) _) (c7 (iN λ _=>X) _),h2 _ _ _ (c7 (iN λ _=>X) _) (c7 (iN λ _=>X) _) (c7 (iN λ _=>X) _)];ring
 have hj:(∫⁻ t in Icc a b,(q0 (30/23) (q1 j h (qc m (f+t)-qc g (d+t))))^(5/3:O))^(3/5:O)<=∑i:Fin 6,(∫⁻ t in Icc a b,(G i t)^(5/3:O))^(3/5:O):=by
  have hp:(∫⁻ t in Icc a b,(q0 (30/23) (q1 j h (qc m (f+t)-qc g (d+t))))^(5/3:O))^(3/5:O)<=(∫⁻ t in Icc a b,(∑i:Fin 6,G i t)^(5/3:O))^(3/5:O):=eL (bf cS (B λ t ht=>eL (pa t ht) U)) U;have he:∀(S:Finset (Fin 6)),(∫⁻ t in Icc a b,(∑i∈S,G i t)^(5/3:O))^(3/5:O)<=∑i∈S,(∫⁻ t in Icc a b,(G i t)^(5/3:O))^(3/5:O):=λ S=>by
   classical
   induction S using Finset.induction_on with
   | empty=>simp
   | insert k s hk ih=>
    have h1:∀t:O,∑i∈insert k s,G i t=G k t+∑i∈s,G i t:=λ t=>dj hk;simp_rw[h1];rw[dj hk];have ho:=aZ (hi k) (Finset.aemeasurable_fun_sum s λ i _=>hi i) (U: (1:O)<=5/3);rw[show (1:O)/(5/3)=3/5 by norm_num] at ho
    exact ho.trans (bJ ch ih)
  exact hp.trans (he fU)
 have p3:∀(c:O) (hc:0<=c) (H:O->EE),(∫⁻ t in Icc a b,(e c*H t)^(5/3:O))^(3/5:O)=e c*(∫⁻ t in Icc a b,(H t)^(5/3:O))^(3/5:O):=λ c hc H=>by
  have h1:(λ t=>(e c*H t)^(5/3:O))=λ t=>e c^(5/3:O)*(H t)^(5/3:O):=(by ext t;exact eM _ _);rw[h1,b2 _ _ (aV U am),eM _ _,<- aP,
   show (5/3:O)*(3/5)=1 by norm_num,eR1']
 have h7:∀t,0<=h5 t:=λ t=>iN λ _=>X;have h6:∀t,0<=h4 t:=λ t=>iN λ _=>X;have h0:∀t,0<=Fw t:=λ t=>iN λ _=>X;refine hj.trans ?_;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,dU,G,dE,Matrix.cons_val_succ,p3 10 U,p3 32 U];have hw:=qj (xu N h7 T) (e 10);have hv:=qj (xu M h6 T) (e 10);have hu:=qj (vW N R h7 h0 I) (e 32);have hs:=qj (vW M R h6 h0 I) (e 32);have hr:=qj (vW N R h7 h0 F) (e 32);have hq:=qj (vW M R h6 h0 F) (e 32);rw[hd] at hw hu hr;rw[hb] at hv hs hq;have hn:=bJ hw (bJ hv (bJ hu (bJ hs (bJ hr hq))));refine hn.trans_eq ?_;have p8:0<=qa m (f+a) (f+b):=iN λ _=>iN λ _=>X;have p7:0<=qa g (d+a) (d+b):=iN λ _=>iN λ _=>X;have p6:0<=qZ m g f d a b:=iN λ _=>iN λ _=>X;change _=e (10*(qa m (f+a) (f+b)^(2/5:O)+qa g (d+a) (d+b)^(2/5:O)))*_ +e (32*(qa m (f+a) (f+b)^(3/10:O)+qa g (d+a) (d+b)^(3/10:O))*qZ m g f d a b^(1/10:O))*_;have p2:e (10*(qa m (f+a) (f+b)^(2/5:O)+qa g (d+a) (d+b)^(2/5:O)))=e 10*(e (qa m (f+a) (f+b)^(2/5:O))+e (qa g (d+a) (d+b)^(2/5:O))):=(by rw[af,ag (c7 p8 _) (c7 p7 _)]);have p1:e (32*(qa m (f+a) (f+b)^(3/10:O)+qa g (d+a) (d+b)^(3/10:O))*qZ m g f d a b^(1/10:O))=e 32*(e (qa m (f+a) (f+b)^(3/10:O)*qZ m g f d a b^(1/10:O)) +e (qa g (d+a) (d+b)^(3/10:O)*qZ m g f d a b^(1/10:O))):=(by rw[show 32*(qa m (f+a) (f+b)^(3/10:O)+qa g (d+a) (d+b)^(3/10:O))*qZ m g f d a b^(1/10:O)=32*(qa m (f+a) (f+b)^(3/10:O)*qZ m g f d a b^(1/10:O) +qa g (d+a) (d+b)^(3/10:O)*qZ m g f d a b^(1/10:O)) by ring,af,ag (mN (c7 p8 _) (c7 p6 _)) (mN (c7 p7 _) (c7 p6 _))])
 rw[p2,p1];dsimp only[Ww,h9,h8,qZ,Fw];ring
lemma vb {l:O} (s:LS l) {a t:O} (b:a∈Icc (-l) l) (c:t∈Icc (-l) l) (j:J) (h:O):IntervalIntegrable (λ σ=>o (-σ) (q1 j h (qc s (a+σ)))) Y 0 (t-a):=by
 have f:iO (λ k=>o (-k) (qc s k)) (Icc (-l) l) Y:=ql (qC s);have q:IntervalIntegrable (λ k=>o (-k) (qc s k)) Y a t:=by
  rcases cl a t with v | r
  ·exact (eb v).mpr (f.mono_set (cZ b.1 c.2))
  ·exact ((eb r).mpr (f.mono_set (cZ c.1 b.2))).symm
 have p:IntervalIntegrable (λ d=>o (-(a+d)) (qc s (a+d))) Y 0 (t-a):=(by have y:=q.comp_add_left a;simpa only[e0] using y);have n:IntervalIntegrable (λ d=>o (-d) (qc s (a+d))) Y 0 (t-a):=(by have x:IntervalIntegrable (λ d=>o a (o (-(a+d)) (qc s (a+d)))) Y 0 (t-a):=⟨(o a).toContinuousLinearMap.integrable_comp p.1,(o a).toContinuousLinearMap.integrable_comp p.2⟩;have m:(λ d=>o a (o (-(a+d)) (qc s (a+d))))=λ d=>o (-d) (qc s (a+d)):=(by ext d;rw[vh,show a+-(a+d)=-d by ring]);rwa[m] at x)
 have w:IntervalIntegrable (λ d=>q1 j h (o (-d) (qc s (a+d)))) Y 0 (t-a):=⟨(q1 j h).integrable_comp n.1,(q1 j h).integrable_comp n.2⟩;have g:(λ d=>q1 j h (o (-d) (qc s (a+d))))=λ d=>o (-d) (q1 j h (qc s (a+d))):=funext λ d=>qM j h (-d) _;rwa[g] at w
set_option maxHeartbeats 400000 in
lemma wr {f d:O} (c:LS f) (b:LS d) {τ₁ τ₂ a t:O} (n:τ₁+a∈Icc (-f) f) (m:τ₁+t∈Icc (-f) f) (k:τ₂+a∈Icc (-d) d) (g:τ₂+t∈Icc (-d) d) (j:J) (h:O):q1 j h (qJ c (τ₁+t)-qJ b (τ₂+t))=o (t-a) (q1 j h (qJ c (τ₁+a)-qJ b (τ₂+a)))-G•o (t-a) (∫ σ in (0:O)..(t-a),o (-σ) (q1 j h (qc c (τ₁+a+σ)-qc b (τ₂+a+σ)))):=by have s:=vm v2 c n m j h;have r:=vm v2 b k g j h;unfold y4 at s r;have w:(τ₁+t)-(τ₁+a)=t-a:=R0;have v:(τ₂+t)-(τ₂+a)=t-a:=R0;rw[w] at s;rw[v] at r;have y:IntervalIntegrable (λ p=>o (-p) (q1 j h (qc c (τ₁+a+p)))) Y 0 (t-a):=(by simpa only[w] using vb c n m j h);have x:IntervalIntegrable (λ p=>o (-p) (q1 j h (qc b (τ₂+a+p)))) Y 0 (t-a):=(by simpa only[v] using vb b k g j h);have q:(∫ p in (0:O)..(t-a),o (-p) (q1 j h (qc c (τ₁+a+p))))-(∫ p in (0:O)..(t-a),o (-p) (q1 j h (qc b (τ₂+a+p))))=∫ p in (0:O)..(t-a),o (-p) (q1 j h (qc c (τ₁+a+p)-qc b (τ₂+a+p))):=(by rw[<- intervalIntegral.integral_sub y x];refine e4 λ p _=>?_;simp only[cK]);have A:q1 j h (qJ c (τ₁+t))=o (t-a) (q1 j h (qJ c (τ₁+a)))-G•o (t-a) (∫ p in (0:O)..(t-a),o (-p) (q1 j h (qc c (τ₁+a+p)))):=(by rw[cK,qM] at s;have E:=eq_add_of_sub_eq s;rw[E];abel);have z:q1 j h (qJ b (τ₂+t))=o (t-a) (q1 j h (qJ b (τ₂+a)))-G•o (t-a) (∫ p in (0:O)..(t-a),o (-p) (q1 j h (qc b (τ₂+a+p)))):=(by rw[cK,qM] at r;have C:=eq_add_of_sub_eq r;rw[C];abel);rw[cK,A,z,cK,cK,<- q,cK,smul_sub];abel
lemma vA {q₁ r₁ A:O} (p:0<q₁) (n:1<=r₁) (q:∀(D:O),0<D->∀(F:O -> L2R3),iO F (Icc (-D) D) Y -> (∫⁻ σ in Icc (-D) D,(q0 r₁ (o σ (∫ r in (0:O)..σ,o (-r) (F r))))^q₁)^(1/q₁)<=e A*(∫⁻ r in Icc (-D) D,(q0 (30/23) (F r))^(5/3:O))^(3/5:O)) {C:O} (s:∀(D:O),0<D->∀(f:L2R3),(∫⁻ σ in Icc (-D) D,(q0 r₁ (o σ f))^q₁)^(1/q₁)<=e C*e ‖f‖) (g:1<=q₁) {m k:O} (d:LS m) (c:LS k) {τ₁ τ₂ a b:O} (y:-m<=τ₁+a) (v:a<b) (I:τ₁+b<=m) (w:-k<=τ₂+a) (E:τ₂+b<=k) (j:J) (h:O):(∫⁻ t in Icc a b,(q0 r₁ (q1 j h (qJ d (τ₁+t)-qJ c (τ₂+t))))^q₁)^(1/q₁)<=e C*e ‖q1 j h (qJ d (τ₁+a)-qJ c (τ₂+a))‖ +e A *(∫⁻ t in Icc a b,(q0 (30/23) (q1 j h (qc d (τ₁+t)-qc c (τ₂+t))))^(5/3:O))^(3/5:O):=by set D:O:=b-a;have hD:0<D:=sub_pos.mpr v;have h5:a+D=b:=cL a b;have M:0<r₁:=K;let F:O -> L2R3:=(Icc 0 D).indicator (λ σ=>q1 j h (qc d (τ₁+a+σ)-qc c (τ₂+a+σ)));have R:iO F (Icc (-D) D) Y:=(by have h1:iO (λ σ=>q1 j h (qc d (τ₁+a+σ))) (Icc 0 D) Y:=(qr (τ₁+a) 0 D).mpr (eI ((q1 j h).integrable_comp (qC d)) (cZ K K));have h2:iO (λ σ=>q1 j h (qc c (τ₂+a+σ))) (Icc 0 D) Y:=(qr (τ₂+a) 0 D).mpr (eI ((q1 j h).integrable_comp (qC c)) (cZ K K));exact ((bG cS).mpr ((h1.sub h2).congr_fun (λ σ _=>(cK _ _ _).symm) cS)).iO);set N:L2R3:=q1 j h (qJ d (τ₁+a)-qJ c (τ₂+a));have h9:AM (λ σ=>q0 r₁ (o σ N)) (vR (Icc 0 D)):=qL M (qm N).aM;have h8:AM (λ σ=>q0 r₁ (o σ (∫ r in (0:O)..σ,o (-r) (F r)))) (vR (Icc 0 D)):=(by have hg:iO F (Icc 0 D) Y:=R.mono_set (cZ K ch);have h0:CO (λ σ=>∫ r in (0:O)..σ,o (-r) (F r)) (Icc 0 D):=(by have hi:iO (λ r=>o (-r) (F r)) (Icc 0 D) Y:=ql hg;simpa only[uIcc_of_le hD.le] using intervalIntegral.continuousOn_primitive_interval (a:=0) (b:=D) (by rwa[uIcc_of_le hD.le]));exact qL M ((vU h0).aM cS));have h6:(∫⁻ t in Icc a b,(q0 r₁ (q1 j h (qJ d (τ₁+t)-qJ c (τ₂+t))))^q₁)^(1/q₁)<=(∫⁻ σ in Icc 0 D,(q0 r₁ (o σ N))^q₁)^(1/q₁) +(∫⁻ σ in Icc 0 D,(q0 r₁ (o σ (∫ r in (0:O)..σ,o (-r) (F r))))^q₁)^(1/q₁):=(by rw[<- h5,qN];have hf:∀σ∈Icc 0 D,q0 r₁ (q1 j h (qJ d (τ₁+(a+σ))-qJ c (τ₂+(a+σ))))<=q0 r₁ (o σ N)+q0 r₁ (o σ (∫ r in (0:O)..σ,o (-r) (F r))):=λ σ hσ=>(by have ha:=wr d c (τ₁:=τ₁) (τ₂:=τ₂) (a:=a) (t:=a+σ) ⟨y,K⟩ ⟨by linarith[hσ.1],by linarith[hσ.2]⟩ ⟨w,K⟩ ⟨by linarith[hσ.1],by linarith[hσ.2]⟩ j h;rw[cP] at ha;rw[ha,sub_eq_add_neg];have S:=vn n (o σ N) (-(G•o σ (∫ r in (0:O)..σ,o (-r) (q1 j h (qc d (τ₁+a+r)-qc c (τ₂+a+r))))));have hc:-(G•o σ (∫ r in (0:O)..σ,o (-r) (q1 j h (qc d (τ₁+a+r)-qc c (τ₂+a+r)))))=(-G)•o σ (∫ r in (0:O)..σ,o (-r) (F r)):=(by rw[neg_smul];refine ep (λ z=>-(G•o σ z)) (e4 λ r hr=>?_);rw[uIcc_of_le hσ.1] at hr;simp only[F,indicator_of_mem (show r∈Icc 0 D from ⟨hr.1,hr.2.trans hσ.2⟩)]);rw[hc] at S ⊢;rw[wv M,norm_neg,bP,aQ,dX] at S;dsimp only[N] at S;exact S);have h1:=eL (bf (μ:=Y) cS (B λ σ hσ=>eL (hf σ hσ) p.le)) (X: (0:O)<=1/q₁);exact h1.trans (aZ h9 h8 g));have h4:(∫⁻ σ in Icc 0 D,(q0 r₁ (o σ N))^q₁)^(1/q₁)<=e C*e ‖N‖:=(eL (b4 (cZ K ch)) X).trans (s D hD N);have h3:(∫⁻ σ in Icc 0 D,(q0 r₁ (o σ (∫ r in (0:O)..σ,o (-r) (F r))))^q₁)^(1/q₁)<=e A *(∫⁻ t in Icc a b,(q0 (30/23) (q1 j h (qc d (τ₁+t)-qc c (τ₂+t))))^(5/3:O))^(3/5:O):=(by have h1:=(eL (b4 (cZ (K: -D<=0) ch)) X).trans (q D hD F R);refine h1.trans_eq ?_;congr 2;rw[<- h5,qN];have T:Icc (-D) D=Ico (-D) 0 ∪ Icc 0 D:=(Ico_union_Icc_eq_Icc K hD.le).symm;have hd:Disjoint (Ico (-D) 0) (Icc 0 D):=disjoint_left.mpr λ x h1 h2=>not_lt.mpr h2.1 h1.2;rw[T,lintegral_union cS hd];have hb:∫⁻ r in Ico (-D) 0,(q0 (30/23) (F r))^(5/3:O)=0:=(by have h7:=(R.mono_set (λ r (hr:r∈Ico (-D) 0)=>⟨hr.1,hr.2.le.trans hD.le⟩)).aM;have he:AM (λ r=>(q0 (30/23) (F r))^(5/3:O)) (vR (Ico (-D) 0)):=(qL U h7).pC (5/3:O);rw[bb he];filter_upwards[d8 measurableSet_Ico]with r hr;simp only[dz,F,indicator_of_notMem (show r∉Icc 0 D from λ hm=>not_lt.mpr hm.1 hr.2),wu (U: (0:O)<30/23),er (U: (0:O)<5/3)]);rw[hb,dV];refine bg cS λ r hr=>?_;simp only[F,indicator_of_mem hr,add_assoc]);exact h6.trans (bJ h4 h3)
lemma xq {q:O} (m:∀(E:Set O),Ms E->∀(F:O -> L2R3),iO F E Y -> e ‖∫ σ in E,o (-σ) (F σ)‖<=e q*(∫⁻ σ in E,(q0 (30/23) (F σ))^(5/3:O))^(3/5:O)) {g f:O} (d:LS g) (c:LS f) {τ₁ τ₂ a b t:O} (p:-g<=τ₁+a) (s:a<=b) (w:τ₁+b<=g) (n:-f<=τ₂+a) (v:τ₂+b<=f) (k:t∈Icc a b) (j:J) (h:O):e ‖q1 j h (qJ d (τ₁+t)-qJ c (τ₂+t))‖<=e ‖q1 j h (qJ d (τ₁+a)-qJ c (τ₂+a))‖ +e q *(∫⁻ r in Icc a b,(q0 (30/23) (q1 j h (qc d (τ₁+r)-qc c (τ₂+r))))^(5/3:O))^(3/5:O):=by have A:=wr d c (τ₁:=τ₁) (τ₂:=τ₂) (a:=a) (t:=t) ⟨p,K⟩ ⟨by linarith[k.1],by linarith[k.2]⟩ ⟨n,K⟩ ⟨by linarith[k.1],by linarith[k.2]⟩ j h;rw[A];have z:‖o (t-a) (q1 j h (qJ d (τ₁+a)-qJ c (τ₂+a)))-G•o (t-a) (∫ σ in (0:O)..(t-a),o (-σ) (q1 j h (qc d (τ₁+a+σ)-qc c (τ₂+a+σ))))‖<=‖q1 j h (qJ d (τ₁+a)-qJ c (τ₂+a))‖ +‖∫ σ in Icc 0 (t-a),o (-σ) (q1 j h (qc d (τ₁+a+σ)-qc c (τ₂+a+σ)))‖:=(by have y:=bM (o (t-a) (q1 j h (qJ d (τ₁+a)-qJ c (τ₂+a)))) (G•o (t-a) (∫ σ in (0:O)..(t-a),o (-σ) (q1 j h (qc d (τ₁+a+σ)-qc c (τ₂+a+σ)))));refine y.trans_eq ?_;rw[(o (t-a)).norm_map,dO,bP,dX,(o (t-a)).norm_map,e2 (sub_nonneg.mpr k.1),<- e1]);refine (ai z).trans ?_;rw[ag (P _) (P _)];refine bJ ch ?_;have x:iO (λ σ=>q1 j h (qc d (τ₁+a+σ)-qc c (τ₂+a+σ))) (Icc 0 (t-a)) Y:=(by have y:iO (λ σ=>q1 j h (qc d (τ₁+a+σ))) (Icc 0 (t-a)) Y:=(qr (τ₁+a) 0 (t-a)).mpr (eI ((q1 j h).integrable_comp (qC d)) (cZ K (by linarith[k.2])));have M:iO (λ σ=>q1 j h (qc c (τ₂+a+σ))) (Icc 0 (t-a)) Y:=(qr (τ₂+a) 0 (t-a)).mpr (eI ((q1 j h).integrable_comp (qC c)) (cZ K (by linarith[k.2])));exact (y.sub M).congr_fun (λ σ _=>(cK _ _ _).symm) cS);have I:=m (Icc 0 (t-a)) cS _ x;refine I.trans (qj (eL ?_ U) _);have C:∫⁻ σ in Icc 0 (t-a),(q0 (30/23) (q1 j h (qc d (τ₁+a+σ)-qc c (τ₂+a+σ))))^(5/3:O)=∫⁻ r in Icc a t,(q0 (30/23) (q1 j h (qc d (τ₁+r)-qc c (τ₂+r))))^(5/3:O):=(by have y:=qN a (t-a) (λ r=>(q0 (30/23) (q1 j h (qc d (τ₁+r)-qc c (τ₂+r))))^(5/3:O));rw[cL] at y;rw[y];congr 1;ext σ;simp only[add_assoc]);rw[C];exact b4 (cZ ch k.2)
lemma wX {v m:O} (k:LS v) (g:LS m) {d c a b:O} (F:-v<=d+a) (z:a<=b) (E:d+b<=v) (C:-m<=c+a) (A:c+b<=m) {B:J->O} (I:∀j,0<=B j) (w:∀(j:J) {h:O},0<h -> (∫⁻ t in Icc a b,(q0 (30/13) (q1 j h (qJ k (d+t)-qJ g (c+t))))^(10:O))^(1/10:O)<=e (B j)):qZ k g d c a b<=20^10*∑j:J,(B j)^10:=by
 rcases eq_or_lt_of_le z with rfl | p7
 ·unfold qZ;simp only[Icc_self,ef,c8,cG,bD]
  exact mN X (di λ j _=>ce (I j) 10)
 have p3:∀j:J,∫⁻ t in Icc a b,(∫⁻ x:Z,e (‖fderiv O (λ y=>k.u (d+t) y-g.u (c+t) y) x (W j (1:O))‖^(30/13:O)))^(13/3:O)<=e ((B j)^10):=λ j=>by
  let hn:ℕ->O:=λ n=>((n:O)+1)⁻¹;have p2:∀n,0<hn n:=λ n=>(by dsimp only[hn];positivity);have h5:Tendsto hn atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add es);have hf:∀t∈Icc a b,(∫⁻ x:Z,e (‖fderiv O (λ y=>k.u (d+t) y-g.u (c+t) y) x (W j (1:O))‖^(30/13:O)))^(13/3:O)<=liminf (λ n=>(q0 (30/13) (q1 j (hn n) (qJ k (d+t)-qJ g (c+t))))^(10:O)) atTop:=λ t T=>by
   obtain ⟨N,S⟩:=k.schwartz (d+t) ⟨by linarith[T.1],by linarith[T.2]⟩;obtain ⟨M,R⟩:=g.schwartz (c+t) ⟨by linarith[T.1],by linarith[T.2]⟩;let f:SW Z V:=N-M;have hr:(λ y=>k.u (d+t) y-g.u (c+t) y)=(f:Q):=(by ext y;rw[S,R];rfl);rw[hr];let Gn:ℕ->Z->EE:=λ n x=>e (‖(((hn n)⁻¹:O):V)*((f:Q) (x+hn n•W j (1:O))-(f:Q) x)‖^(30/13:O));have hw:∀n,Mb (Gn n):=λ n=>al.measurable.comp (((H.mul ((f.cn.comp (ds.add H)).sub f.cn)).norm.measurable).pC _);have h7:∀x:Z,Tendsto (λ n=>Gn n x) atTop (𝓝 (e (‖fderiv O (f:Q) x (W j (1:O))‖^(30/13:O)))):=λ x=>(by have pa:HD (λ r:O=>(f:Q) (x+r•W j (1:O))) (fderiv O (f:Q) x (W j (1:O))) 0:=(by have hq:HD (λ r:O=>x+r•W j (1:O)) (W j (1:O)) 0:=(by simpa using (eB (0:O)).smul_const (W j (1:O)) |>.const_add x);have pb:HasFDerivAt (f:Q) (fderiv O (f:Q) x) (x+(0:O)•W j (1:O)):=(by rw[cG,dU];exact (f.smooth ⊤).df (by simp) x |>.hasFDerivAt);simpa only[eF] using pb.comp_hasDerivAt 0 hq);have h8:Tendsto (λ r:O=>r⁻¹•((f:Q) (x+r•W j (1:O))-(f:Q) x)) (𝓝[≠] 0) (𝓝 (fderiv O (f:Q) x (W j (1:O)))):=(by simpa[hasDerivAt_iff_tendsto_slope,slope_def_module,cG,dU] using pa.tendsto_slope_zero);have hu:Tendsto (λ n=>(((hn n)⁻¹:O):V)*((f:Q) (x+hn n•W j (1:O))-(f:Q) x)) atTop (𝓝 (fderiv O (f:Q) x (W j (1:O)))):=(by refine (h8.comp (tNW _ h5 (oF λ n=>(p2 n).ne'))).congr λ n=>?_;dsimp only[Function.comp_apply];rw[bQ]);exact (al.comp (cN.rpow_const (λ _=>Or.inr U))).continuousAt.tendsto.comp hu);have hh:∫⁻ x:Z,e (‖fderiv O (f:Q) x (W j (1:O))‖^(30/13:O))<=liminf (λ n=>∫⁻ x:Z,Gn n x) atTop:=by
    calc
     _=∫⁻ x:Z,liminf (λ n=>Gn n x) atTop:=b5 λ x=>(h7 x).liminf_eq.symm
     _<=liminf (λ n=>∫⁻ x:Z,Gn n x) atTop:=bd hw
   have hj:=eL hh (U: (0:O)<=13/3);have hv:(liminf (λ n=>∫⁻ x:Z,Gn n x) atTop)^(13/3:O)=liminf (λ n=>(∫⁻ x:Z,Gn n x)^(13/3:O)) atTop:=(mML (f:=λ a:EE=>a^(13/3:O)) (λ _ _ z=>eL z U) _ aW.continuousAt);rw[hv] at hj;refine hj.trans_eq ?_;congr 1;ext n;unfold q0 qo;rw[<- aP,show (1:O)/(30/13)*10=13/3 by norm_num]
   congr 1;refine ej ?_;have hl:((qJ k (d+t)-qJ g (c+t):L2R3):Q) =ᵐ[Y] (f:Q):=(by filter_upwards[ei (qJ k (d+t)) (qJ g (c+t)),qX k (t:=d+t) ⟨by linarith[T.1],by linarith[T.2]⟩,qX g (t:=c+t) ⟨by linarith[T.1],by linarith[T.2]⟩]with x ha hb hc;rw[ha,dy,hb,hc,S,R];rfl);filter_upwards[qs j (hn n) hl]with x hx;dsimp only[Gn];rw[hx]
  have hi:∀n:ℕ,AM (λ t=>(q0 (30/13) (q1 j (hn n) (qJ k (d+t)-qJ g (c+t))))^(10:O)) (vR (Icc a b)):=λ n=>(by have ho:0<v:=K;have hm:0 < m:=K;have hd:Continuous (λ t:O=>d+t):=H.add ds;have h9:Continuous (λ t:O=>c+t):=H.add ds;have pg:CO (λ t=>qJ k (d+t)) (Icc a b):=(qU v2 k ho).comp hd.cO (λ t T=>⟨by linarith[T.1],by linarith[T.2]⟩);have pf:CO (λ t=>qJ g (c+t)) (Icc a b):=(qU v2 g hm).comp h9.cO (λ t T=>⟨by linarith[T.1],by linarith[T.2]⟩);exact (qL U (((q1 j (hn n)).cn.cC (pg.sub pf)).aM cS)).pC (10:O))
  calc
   ∫⁻ t in Icc a b,(∫⁻ x:Z,e (‖fderiv O (λ y=>k.u (d+t) y-g.u (c+t) y) x (W j (1:O))‖^(30/13:O)))^(13/3:O)
    <= ∫⁻ t in Icc a b,liminf (λ n=>(q0 (30/13) (q1 j (hn n) (qJ k (d+t)-qJ g (c+t))))^(10:O)) atTop:=bf cS (oF hf)
   _<=liminf (λ n=>∫⁻ t in Icc a b,(q0 (30/13) (q1 j (hn n) (qJ k (d+t)-qJ g (c+t))))^(10:O)) atTop:=lintegral_liminf_le' hi
   _<=e ((B j)^10):=by
     refine liminf_le_of_frequently_le' (oF λ n=>?_).frequently
     have h1:=eL (w j (p2 n)) (U: (0:O)<=10)
     rw[<- aP,show (1/10:O)*10=1 by norm_num,eR1',ah (I j) U,
      show (10:O)=((10:ℕ):O) by norm_num,aC] at h1
     exact h1
 rw[<- aj (mN X (di λ j _=>ce (I j) 10))];unfold qZ;rw[av (vH k g F E C A) (aA _ λ _=>iN λ _=>X)];have p9:∀t∈Icc a b,e (∫ x:Z,‖k.u (d+t) x-g.u (c+t) x‖^10)<=e (20^10)*∑j:J,(∫⁻ x:Z,e (‖fderiv O (λ y=>k.u (d+t) y-g.u (c+t) y) x (W j (1:O))‖^(30/13:O)))^(13/3:O):=λ t T=>(by obtain ⟨N,S⟩:=k.schwartz (d+t) ⟨by linarith[T.1],by linarith[T.2]⟩;obtain ⟨M,R⟩:=g.schwartz (c+t) ⟨by linarith[T.1],by linarith[T.2]⟩;have p1:D (λ x:Z=>‖((N-M:SW Z V):Q) x‖^10) Y:=H4E.q3 (N-M) 10 U;have hk:(λ y=>k.u (d+t) y-g.u (c+t) y)=((N-M:SW Z V):Q):=(by ext y;rw[S,R];rfl);have h6:∀y:Z,k.u (d+t) y-g.u (c+t) y=((N-M:SW Z V):Q) y:=eo hk;rw[hk];have p6:e (∫ x:Z,‖k.u (d+t) x-g.u (c+t) x‖^10)=∫⁻ x:Z,e (‖((N-M:SW Z V):Q) x‖^10):=(by simp_rw[h6];exact av p1 (aA _ λ _=>X));rw[p6];exact H4E.vO (N-M));have h3:∀j:J,AM (λ t:O=>(∫⁻ x:Z,e (‖fderiv O (λ y=>k.u (d+t) y-g.u (c+t) y) x (W j (1:O))‖^(30/13:O)))^(13/3:O)) (vR (Icc a b)):=λ j=>by
  have h4:∀{l:O} (s:LS l) {τ:O} (ha:-l<=τ+a) (hb:τ+b<=l),CO (λ p:O × Z=>fderiv O (s.u (τ+p.1)) p.2 (W j (1:O))) (Icc a b ×ˢ univ):=λ {l} s {τ} ha hb=>(by have hU:UniqueDiffOn O (Icc (-l) l ×ˢ (univ:Set Z)):=(uniqueDiffOn_Icc K).prod uniqueDiffOn_univ;have hs:CO (λ p:O × Z=>fderivWithin O (λ q:O × Z=>s.u q.1 q.2) (Icc (-l) l ×ˢ univ) p (0,W j (1:O))) (Icc (-l) l ×ˢ univ):=(ContinuousLinearMap.apply O V ((0:O),W j (1:O))).cn.cC (s.smooth.continuousOn_fderivWithin hU U);have p8:Continuous (λ p:O × Z=>(τ+p.1,p.2)):=(H.add dq).prodMk dr;refine (hs.comp (s:=Icc a b ×ˢ univ) p8.cO (λ p hp=>⟨⟨by linarith[hp.1.1],by linarith[hp.1.2]⟩,trivial⟩)).congr λ p hp=>?_;have hy:(τ+p.1,p.2)∈Icc (-l) l ×ˢ (univ:Set Z):=⟨⟨by linarith[hp.1.1],by linarith[hp.1.2]⟩,trivial⟩;have hF:=(s.smooth.differentiableOn U (τ+p.1,p.2) hy).hasFDerivWithinAt;have hg:HasFDerivWithinAt (λ y:Z=>(τ+p.1,y)) (ContinuousLinearMap.inr O O Z) univ p.2:=((hasFDerivAt_const (τ+p.1) p.2).prodMk (hasFDerivAt_id p.2)).hasFDerivWithinAt;have h0:HasFDerivAt (s.u (τ+p.1)) _ p.2:=hasFDerivWithinAt_univ.mp (hF.comp p.2 hg (λ y _=>⟨hy.1,trivial⟩));rw[h0.fderiv];rfl);have pe:=h4 k F E;have pc:=h4 g C A;have hS:Ms (Icc a b ×ˢ (univ:Set Z)):=cS.prod cY;have he:Mb (λ p:O × Z=>if p.1∈Icc a b then e (‖fderiv O (k.u (d+p.1)) p.2 (W j (1:O))-fderiv O (g.u (c+p.1)) p.2 (W j (1:O))‖^(30/13:O)) else 0):=by
   refine dp hS ?_ ?_
   ·have h1:(Icc a b ×ˢ (univ:Set Z)).domRestrict (λ p:O × Z=>if p.1∈Icc a b then e (‖fderiv O (k.u (d+p.1)) p.2 (W j (1:O))-fderiv O (g.u (c+p.1)) p.2 (W j (1:O))‖^(30/13:O)) else 0)=(Icc a b ×ˢ (univ:Set Z)).domRestrict (λ p:O × Z=>e (‖fderiv O (k.u (d+p.1)) p.2 (W j (1:O))-fderiv O (g.u (c+p.1)) p.2 (W j (1:O))‖^(30/13:O))):=by
     ext ⟨p,hp⟩;exact cH hp.1
    rw[h1];exact (continuousOn_iff_continuous_restrict.mp (al.cC ((pe.sub pc).norm.rpow_const λ _ _=>Or.inr U))).measurable
   ·have h2:((Icc a b ×ˢ (univ:Set Z))ᶜ).domRestrict (λ p:O × Z=>if p.1∈Icc a b then e (‖fderiv O (k.u (d+p.1)) p.2 (W j (1:O))-fderiv O (g.u (c+p.1)) p.2 (W j (1:O))‖^(30/13:O)) else 0)=λ _=>0:=by
     ext ⟨p,hp⟩;exact cJ (λ h=>hp ⟨h,trivial⟩)
    rw[h2];exact mC
  have hz:Mb (λ t:O=>(∫⁻ x:Z,if t∈Icc a b then e (‖fderiv O (k.u (d+t)) x (W j (1:O))-fderiv O (g.u (c+t)) x (W j (1:O))‖^(30/13:O)) else 0)^(13/3:O)):=(he.lintegral_prod_right').pC _;refine hz.aE.congr ?_;filter_upwards[d8 cS]with t T;congr 1;refine b5 λ x=>?_;simp only[cH T];obtain ⟨N,S⟩:=k.schwartz (d+t) ⟨by linarith[T.1],by linarith[T.2]⟩;obtain ⟨M,R⟩:=g.schwartz (c+t) ⟨by linarith[T.1],by linarith[T.2]⟩;have p5:DA O (k.u (d+t)) x:=(by rw[S];exact (N.smooth ⊤).df (by simp) x);have p4:DA O (g.u (c+t)) x:=(by rw[R];exact (M.smooth ⊤).df (by simp) x);rw[eC p5 p4];rfl
 calc
  ∫⁻ t in Icc a b,e (∫ x:Z,‖k.u (d+t) x-g.u (c+t) x‖^10)
   <= ∫⁻ t in Icc a b,e (20^10)*∑j:J,(∫⁻ x:Z,e (‖fderiv O (λ y=>k.u (d+t) y-g.u (c+t) y) x (W j (1:O))‖^(30/13:O)))^(13/3:O):=bf cS (oF p9)
  _=e (20^10)*∑j:J,∫⁻ t in Icc a b,(∫⁻ x:Z,e (‖fderiv O (λ y=>k.u (d+t) y-g.u (c+t) y) x (W j (1:O))‖^(30/13:O)))^(13/3:O):=(by rw[b2 _ _ am,lintegral_finset_sum' fU λ j _=>h3 j])
  _<=e (20^10)*∑j:J,e ((B j)^10):=qj (db λ j _=>p3 j) _
  _=e (20^10*∑j:J,(B j)^10):=(by rw[af,eRSum λ j _=>ce (I j) 10])
lemma w2 {b g:O} (d:0<b) (q:0<g) (n:∀(D:O),0<D->∀(f:L2R3),(∫⁻ σ in Icc (-D) D,(q0 (30/11) (o σ f))^(5:O))^(1/5:O)<=e b*e ‖f‖) (m:∀(D:O),0<D->∀(F:O -> L2R3),iO F (Icc (-D) D) Y -> (∫⁻ σ in Icc (-D) D,(q0 (30/11) (o σ (∫ r in (0:O)..σ,o (-r) (F r))))^(5:O))^(1/5:O)<=e g*(∫⁻ r in Icc (-D) D,(q0 (30/23) (F r))^(5/3:O))^(3/5:O)) {l E:O} (hE:0<E) (s:LS l) (w:energy (s.u 0)<=2*E) {a T:O} (c:-l<=a) (k:a<T) (t:T<=l) (p:qa s a T<=(1/(20*g))^(5/2:O)) (j:J) {h:O} (v:0<h):(∫⁻ τ in Icc a T,(q0 (30/11) (q1 j h (qJ s τ)))^(5:O))^(1/5:O)<=e (2*b*(4*E)^(1/2:O)):=by
 have hl:0<l:=K;have x:a∈Icc (-l) l:=⟨c,K⟩;have h8:energy (s.u a)=energy (s.u 0):=v2 l hl s a x;obtain ⟨h7,h3⟩:=s.schwartz a x;have A:‖q1 j h (qJ s a)‖<=(2*energy (s.u a))^(1/2:O):=xH s x h7 h3 j v;have h0:=vN v2 (q₁:=5) (r₁:=30/11) U U d q q n m m s c k t p j v A;have hD:0<T-a:=sub_pos.mpr k;have C:(∫⁻ y in Icc a T,(q0 (30/11) (o (y-a) (q1 j h (qJ s a))))^(5:O))^(1/5:O)<=e b*e ‖q1 j h (qJ s a)‖:=(by have h6:=qN a (T-a) (λ y=>(q0 (30/11) (o (y-a) (q1 j h (qJ s a))))^(5:O));rw[cL] at h6;rw[h6];have N:∫⁻ σ in Icc 0 (T-a),(q0 (30/11) (o (a+σ - a) (q1 j h (qJ s a))))^(5:O)=∫⁻ σ in Icc 0 (T-a),(q0 (30/11) (o σ (q1 j h (qJ s a))))^(5:O):=b5 λ σ=>(by rw[cP]);rw[N];exact (eL (b4 (cZ K ch)) U).trans (n (T-a) hD (q1 j h (qJ s a))));have M:(∫⁻ y in Icc a T,(q0 (30/11) (q1 j h (qJ s y)))^(5:O))^(1/5:O)<=(∫⁻ y in Icc a T,(q0 (30/11) (o (y-a) (q1 j h (qJ s a))))^(5:O))^(1/5:O) +(∫⁻ y in Icc a T,(q0 (30/11) (q1 j h (y4 s a y)))^(5:O))^(1/5:O):=(by have S:AM (λ y=>q0 (30/11) (o (y-a) (q1 j h (qJ s a)))) (vR (Icc a T)):=qL U ((qm _).comp (ds.sub H)).aM;have R:AM (λ y=>q0 (30/11) (q1 j h (y4 s a y))) (vR (Icc a T)):=qL U (((q1 j h).cn.cC (((qU v2 s hl).mono (cZ c t)).sub ((qm (qJ s a)).comp (ds.sub H)).cO)).aM cS);have ha:∀y∈Icc a T,q0 (30/11) (q1 j h (qJ s y))<=q0 (30/11) (o (y-a) (q1 j h (qJ s a))) +q0 (30/11) (q1 j h (y4 s a y)):=λ y _=>(by have hb:q1 j h (qJ s y)=o (y-a) (q1 j h (qJ s a))+q1 j h (y4 s a y):=(by unfold y4;rw[cK,qM];abel);rw[hb];exact vn U _ _);have h1:=eL (bf (μ:=Y) cS (B λ y hτ=>eL (ha y hτ) (U: (0:O)<=5))) (U: (0:O)<=1/5);exact h1.trans (aZ S R U));have z:20*g*(qa s a T)^(2/5:O)<=1:=by
  have h1:=az (iN λ _=>iN λ _=>X) p (U: (0:O)<=2/5);rw[<- aB X,show (5/2:O)*(2/5)=1 by norm_num,aF] at h1
  have h2:=aw h1 (X: 0<=20*g);rwa[cF X] at h2
 have I:(2*energy (s.u a))^(1/2:O)<=(4*E)^(1/2:O):=az (by have:=vS s a;positivity) K U;have h5:e b*e ‖q1 j h (qJ s a)‖<=e (b*(4*E)^(1/2:O)):=(by rw[<- af d.le];exact ai (aw (A.trans I) d.le));have h4:e (20*g*b*(2*energy (s.u a))^(1/2:O)*(qa s a T)^(2/5:O))<=e (b*(4*E)^(1/2:O)):=by
  refine ai ?_;have h9:20*g*b*(2*energy (s.u a))^(1/2:O)*(qa s a T)^(2/5:O)=(20*g*(qa s a T)^(2/5:O))*(b*(2*energy (s.u a))^(1/2:O)):=R0;rw[h9]
  calc
   _<=1*(b*(2*energy (s.u a))^(1/2:O)):=ax z (mN d.le (c7 (by have:=vS s a;positivity) _))
   _=b*(2*energy (s.u a))^(1/2:O):=dX _
   _<=b*(4*E)^(1/2:O):=aw I d.le
 refine M.trans ((bJ (C.trans h5) (h0.trans h4)).trans_eq ?_);rw[<- ag X X];congr 1;ring
set_option maxHeartbeats 1200000 in
lemma wO {E:O} (c:0<E):∃j > (0:O),∃k > (0:O),∀{h g:O} (f:LS h) (d:LS g) {τ₁ τ₂ a b:O},energy (f.u 0)<=2*E->energy (d.u 0)<=2*E -> -h<=τ₁+a->a<=b->τ₁+b<=h -> -g<=τ₂+a->τ₂+b<=g -> qa f (τ₁+a) (τ₁+b)<=j -> qa d (τ₂+a) (τ₂+b)<=2*j ->
    let D₀:=(∫ ξ:Z,‖ξ‖^2*‖fourier (f.u (τ₁+a)) ξ - fourier (d.u (τ₂+a)) ξ‖^2)^(1/2:O)
    qZ f d τ₁ τ₂ a b<=(k*D₀)^10 /\
    ∀t∈Icc a b,(∫ ξ:Z,‖ξ‖^2*‖fourier (f.u (τ₁+t)) ξ - fourier (d.u (τ₂+t)) ξ‖^2)^(1/2:O)<=k*D₀:=by
 obtain ⟨h4,p6,hm⟩:=qY (q:=5) (r:=30/11) U U U;obtain ⟨p8,pv,pf⟩:=qY (q:=10) (r:=30/13) U U U;obtain ⟨k,S,h7⟩:=qS (q₁:=5) (r₁:=30/11) (q₂:=5/2) (r₂:=30/7) U U U U U U U;obtain ⟨y,p5,ho⟩:=qS (q₁:=10) (r₁:=30/13) (q₂:=5/2) (r₂:=30/7) U U U U U U U;obtain ⟨Cd,ul,p1⟩:=w7 (q:=5/2) (r:=30/7) U U U;have hn:(30/7:O)/(30/7-1)=30/23/\(5/2:O)/(5/2-1)=5/3/\(1:O)/(5/3)=3/5:=U;rw[hn.1,hn.2.1,hn.2.2] at h7 ho p1;set z:O:=4*h4*(4*E)^(1/2:O);have ut:0<z:=X;set g:O:=192*z;have u3:0<g:=X;set m:O:=h4/k;have us:0 < m:=X;set hk:O:=(1/(20*k))^(5/2:O)/2;set hx:O:=(1/(60*k))^(5/2:O);set hw:O:=(1/(80*y*g))^(10/3:O);set d:O:=min (min hk hx) hw;have ha:0<d:=cv (cv X X) X;set w:O:=80*(p8+y*m)*(2*pI);set hi:O:=Real.sqrt 3*(1+Cd*m+Cd*g*d^(3/10:O)*w);set hj:O:=max w hi+1;have uk:0<hj:=X;refine ⟨d,ha,hj,uk,λ {l₁ l₂} s₁ s₂ {τ₁ τ₂ a b} hE1 hE2 h1a hab h1b h2a h2b hL1 hL2=>?_⟩;dsimp only;set f:O:=(∫ T:Z,‖T‖^2*‖fourier (s₁.u (τ₁+a)) T-fourier (s₂.u (τ₂+a)) T‖^2)^(1/2:O);have A:0<=f:=c7 (iN λ _=>X) _;rcases eq_or_lt_of_le hab with rfl | h8
 ·constructor
  ·unfold qZ
   simp only[Icc_self,ef,c8,cG,bD];positivity
  ·intro t ht
   have ub:t=a:=le_antisymm ht.2 ht.1;rw[ub];have u8:1<=hj:=by dsimp only[hj];linarith[cm w hi,show (0:O)<=w by positivity]
   calc
    f=1*f:=(dX f).symm
    _<=hj*f:=ax u8 A
 have ps:0<l₁:=K;have pr:0<l₂:=K;have pu:qa s₁ (τ₁+a) (τ₁+b)<=(1/(20*k))^(5/2:O):=(by have:=hL1.trans ((ct _ _).trans (ct _ _));dsimp only[hk] at this;linarith[show (0:O)<(1/(20*k))^(5/2:O) by positivity])
 have pt:qa s₂ (τ₂+a) (τ₂+b)<=(1/(20*k))^(5/2:O):=(by have:=hL2.trans (aw ((ct _ _).trans (ct _ _)) U);dsimp only[hk] at this;linarith);have hs:0<=qa s₁ (τ₁+a) (τ₁+b):=iN λ _=>iN λ _=>X;have hq:0<=qa s₂ (τ₂+a) (τ₂+b):=iN λ _=>iN λ _=>X;have h9:0<=(qZ s₁ s₂ τ₁ τ₂ a b)^(1/10:O):=c7 (iN λ _=>iN λ _=>X) _;set n:O:=(qZ s₁ s₂ τ₁ τ₂ a b)^(1/10:O);have pn:(2:O)^(2/5:O)<=2:=by
  calc
   (2:O)^(2/5:O)<=(2:O)^(1:O):=Real.rpow_le_rpow_of_exponent_le U U
   _=2:=aF 2
 have po:(2:O)^(3/10:O)<=2:=by
  calc
   (2:O)^(3/10:O)<=(2:O)^(1:O):=Real.rpow_le_rpow_of_exponent_le U U
   _=2:=aF 2
 have pk:10*((qa s₁ (τ₁+a) (τ₁+b))^(2/5:O)+(qa s₂ (τ₂+a) (τ₂+b))^(2/5:O))<=30*d^(2/5:O):=(by have h1:=az hs hL1 (U: (0:O)<=2/5);have h2:=az hq hL2 (U: (0:O)<=2/5);rw[rM U ha.le] at h2;have un:(2:O)^(2/5:O)*d^(2/5:O)<=2*d^(2/5:O):=ax pn X;linarith);have R:k*(30*d^(2/5:O))<=1/2:=by
  have h1:=az ha.le ((ct _ _).trans (cu _ _)) (U: (0:O)<=2/5);dsimp only[hx] at h1;rw[<- aB X,show (5/2:O)*(2/5)=1 by norm_num,aF] at h1
  have h2:=aw h1 (X: 0<=30*k);have ph:30*k*(1/(60*k))=1/2:=(by field_simp[S.ne'];ring);linarith
 have pj:32*((qa s₁ (τ₁+a) (τ₁+b))^(3/10:O)+(qa s₂ (τ₂+a) (τ₂+b))^(3/10:O))<=96*d^(3/10:O):=(by have h1:=az hs hL1 (U: (0:O)<=3/10);have h2:=az hq hL2 (U: (0:O)<=3/10);rw[rM U ha.le] at h2;have un:(2:O)^(3/10:O)*d^(3/10:O)<=2*d^(3/10:O):=ax po X;linarith);have F:∀(j:J) {h:O},0<h -> ‖q1 j h (qJ s₁ (τ₁+a)-qJ s₂ (τ₂+a))‖<=2*pI*f:=λ j {h} hh=>by
  obtain ⟨v,M⟩:=s₁.schwartz (τ₁+a) ⟨h1a,K⟩;obtain ⟨s,I⟩:=s₂.schwartz (τ₂+a) ⟨h2a,K⟩;have ua:qJ s₁ (τ₁+a)=v.toLp 2 Y:=(by apply bn;filter_upwards[qX s₁ (t:=τ₁+a) ⟨h1a,K⟩,v.coeFn_toLp 2 Y]with x p q;rw[p,M,q]);have u9:qJ s₂ (τ₂+a)=s.toLp 2 Y:=(by apply bn;filter_upwards[qX s₂ (t:=τ₂+a) ⟨h2a,K⟩,s.coeFn_toLp 2 Y]with x p q;rw[p,I,q]);rw[ua,u9];have pq:=xo v s j hh;rw[<- M,<- I] at pq;have u4:(2*pI*f)^2=(4*pI^2)*∫ T:Z,‖T‖^2*‖fourier (s₁.u (τ₁+a)) T-fourier (s₂.u (τ₂+a)) T‖^2:=by
   rw[mP,<- aC f 2,show f=(∫ T:Z,‖T‖^2*‖fourier (s₁.u (τ₁+a)) T-fourier (s₂.u (τ₂+a)) T‖^2)^(1/2:O) from rfl,<- aB (iN λ _=>X),show (1/2:O)*(2:ℕ)=1 by norm_num,aF]
   ring
  rw[<- u4] at pq;have hl:=Real.sqrt_le_sqrt pq;rwa[aJ (P _),aJ X] at hl
 have h5:∀(j:J) {h:O},0<h -> (∫⁻ t in Icc a b,(q0 (30/23) (q1 j h (qc s₁ (τ₁+t)-qc s₂ (τ₂+t))))^(5/3:O))^(3/5:O)<=e (m*(2*pI*f)+g*d^(3/10:O)*n):=λ j {h} hh=>by
  set Xw:EE:=(∫⁻ t in Icc a b,(q0 (30/11) (q1 j h (qJ s₁ (τ₁+t)-qJ s₂ (τ₂+t))))^(5:O))^(1/5:O);set Yw:EE:=(∫⁻ t in Icc a b,(q0 (30/23) (q1 j h (qc s₁ (τ₁+t)-qc s₂ (τ₂+t))))^(5/3:O))^(3/5:O);have uj:(∫⁻ t in Icc a b,(q0 (30/11) (q1 j h (qJ s₁ (τ₁+t))))^(5:O))^(1/5:O)<=e (2*h4*(4*E)^(1/2:O)):=(by rw[wj τ₁ a b (λ r=>(q0 (30/11) (q1 j h (qJ s₁ r)))^(5:O))];exact w2 p6 S hm h7 c s₁ hE1 h1a K h1b pu j hh);have ui:(∫⁻ t in Icc a b,(q0 (30/11) (q1 j h (qJ s₂ (τ₂+t))))^(5:O))^(1/5:O)<=e (2*h4*(4*E)^(1/2:O)):=(by rw[wj τ₂ a b (λ r=>(q0 (30/11) (q1 j h (qJ s₂ r)))^(5:O))];exact w2 p6 S hm h7 c s₂ hE2 h2a K h2b pt j hh);have pp:(∫⁻ t in Icc a b,(q0 (30/11) (q1 j h (qJ s₁ (τ₁+t))))^(5:O))^(1/5:O) +(∫⁻ t in Icc a b,(q0 (30/11) (q1 j h (qJ s₂ (τ₂+t))))^(5:O))^(1/5:O)<=e z:=(by refine (bJ uj ui).trans_eq ?_;rw[<- ag X X];congr 1;dsimp only[z];ring);have hc:Xw<⊤:=by
   have p9:Xw<=(∫⁻ t in Icc a b,(q0 (30/11) (q1 j h (qJ s₁ (τ₁+t))))^(5:O))^(1/5:O) +(∫⁻ t in Icc a b,(q0 (30/11) (q1 j h (qJ s₂ (τ₂+t))))^(5:O))^(1/5:O):=by
    have pb:Continuous (λ t:O=>τ₁+t):=H.add ds;have pa:Continuous (λ t:O=>τ₂+t):=H.add ds;have uh:CO (λ t=>qJ s₁ (τ₁+t)) (Icc a b):=(qU v2 s₁ ps).comp pb.cO (λ t ht=>⟨by linarith[ht.1],by linarith[ht.2]⟩);have ug:CO (λ t=>qJ s₂ (τ₂+t)) (Icc a b):=(qU v2 s₂ pr).comp pa.cO (λ t ht=>⟨by linarith[ht.1],by linarith[ht.2]⟩);have uf:AM (λ t=>q0 (30/11) (q1 j h (qJ s₁ (τ₁+t)))) (vR (Icc a b)):=qL U (((q1 j h).cn.cC uh).aM cS);have ue:AM (λ t=>q0 (30/11) (q1 j h (qJ s₂ (τ₂+t)))) (vR (Icc a b)):=qL U (((q1 j h).cn.cC ug).aM cS);have uc:∀t∈Icc a b,q0 (30/11) (q1 j h (qJ s₁ (τ₁+t)-qJ s₂ (τ₂+t)))<=q0 (30/11) (q1 j h (qJ s₁ (τ₁+t)))+q0 (30/11) (q1 j h (qJ s₂ (τ₂+t))):=λ t _=>by
     rw[cK,sub_eq_add_neg];have hy:=vn (U: (1:O)<=30/11) (q1 j h (qJ s₁ (τ₁+t))) (-q1 j h (qJ s₂ (τ₂+t)));have u0:-q1 j h (qJ s₂ (τ₂+t))=(-1:V)•q1 j h (qJ s₂ (τ₂+t)):=by simp
     rw[u0] at hy ⊢;rw[wv (U: (0:O)<30/11),norm_neg,norm_one,aQ,dX] at hy;exact hy
    exact (eL (bf (μ:=Y) cS (oF λ t ht=>eL (uc t ht) (U: (0:O)<=5))) (U: (0:O)<=1/5)).trans (aZ uf ue (U: (1:O)<=5))
   exact ci (p9.trans pp) eLt
  have hb:Yw<=e (30*d^(2/5:O))*Xw+e (96*d^(3/10:O)*n*z):=(by have h1:=wc s₁ s₂ h1a h8 h1b h2a h2b j hh;refine h1.trans (bJ (wi (ai pk) _) ?_);refine (mM' (ai (ax pj h9)) pp).trans_eq ?_;rw[<- af X]);have p3:=vA (q₁:=5) (r₁:=30/11) U U h7 hm U s₁ s₂ h1a h8 h1b h2a h2b j h;have N:Xw<=e (h4*(2*pI*f))+e (1/2)*Xw +e (k*(96*d^(3/10:O)*n*z)):=(by have h1:=p3.trans (bJ (qj (ai (F j hh)) _) (qj hb _));rw[<- af p6.le,mul_add,<- dQ (e k),<- af S.le,<- af S.le] at h1;have h2:=h1.trans (bJ ch (bJ (wi (ai R) _) ch));simpa only[add_assoc] using h2);have pl:Xw<=e (2*h4*(2*pI*f)+2*k*(96*d^(3/10:O)*n*z)):=(by have ud:Xw≠⊤:=hc.ne;rw[<- ap ud] at N ⊢;have hr:Xw.toReal<=h4*(2*pI*f)+(1/2)*Xw.toReal+k*(96*d^(3/10:O)*n*z):=(by rw[<- af U,<- ag X X,<- ag X X] at N;exact (aj X).mp N);exact ai K);refine hb.trans ?_;refine (bJ (qj pl _) ch).trans ?_;rw[<- af X,<- ag X X];refine ai ?_;have u7:30*d^(2/5:O)<=1/(2*k):=(by have h1:=R;rw[lDI X];linarith);have ur:(30*d^(2/5:O))*(2*h4*(2*pI*f))<=m*(2*pI*f):=(by have h1:=ax u7 (X: 0<=2*h4*(2*pI*f));have ph:1/(2*k)*(2*h4*(2*pI*f))=m*(2*pI*f):=(by dsimp only[m];field_simp[S.ne']);linarith);have uq:(30*d^(2/5:O))*(2*k*(96*d^(3/10:O)*n*z))<=96*d^(3/10:O)*n*z:=(by have h1:=ax u7 (X: 0<=2*k*(96*d^(3/10:O)*n*z));have ph:1/(2*k)*(2*k*(96*d^(3/10:O)*n*z))=96*d^(3/10:O)*n*z:=(by field_simp[S.ne']);linarith);have up:g*d^(3/10:O)*n=2*(96*d^(3/10:O)*n*z):=(by dsimp only[g];ring);linarith
 set C:O:=(p8+y*m)*(2*pI*f)+y*g*d^(3/10:O)*n;have hg:0<=C:=X;have p4:∀(j:J) {h:O},0<h -> (∫⁻ t in Icc a b,(q0 (30/13) (q1 j h (qJ s₁ (τ₁+t)-qJ s₂ (τ₂+t))))^(10:O))^(1/10:O)<=e C:=λ j {h} hh=>(by have py:=vA (q₁:=10) (r₁:=30/13) U U ho pf U s₁ s₂ h1a h8 h1b h2a h2b j h;refine py.trans ((bJ (qj (ai (F j hh)) _) (qj (h5 j hh) _)).trans_eq ?_);rw[<- af pv.le,<- af p5.le,<- ag X X];congr 1;dsimp only[C];ring);have h0:qZ s₁ s₂ τ₁ τ₂ a b<=(40*C)^10:=by
  have hf:=wX s₁ s₂ h1a hab h1b h2a h2b (B:=λ _=>C) (λ _=>hg) p4;simp only[Finset.sum_const,dk,nsmul_eq_mul] at hf;refine hf.trans ?_;rw[mP,show (40:O)^10=20^10*2^10 by norm_num]
  have h3:(3:O)<=2^10:=U;have um:(0:O)<=20^10:=X;have pw:0<=C^10:=ce hg 10
  calc
   20^10*(3*C^10)<=20^10*(2^10*C^10):=aw (ax h3 pw) um
   _=20^10*2^10*C^10:=R0
 have p7:n<=40*C:=by
  have hl:=az (iN λ _=>iN λ _=>X) h0 (U: (0:O)<=1/10);rw[<- aC (40*C) 10,<- aB X,
   show ((10:ℕ):O)*(1/10:O)=1 by norm_num,aF] at hl
  exact hl
 have he:40*y*g*d^(3/10:O)<=1/2:=by
  have h1:=az ha.le (cu _ _) (U: (0:O)<=3/10);dsimp only[hw] at h1;rw[<- aB X,show (10/3:O)*(3/10)=1 by norm_num,aF] at h1
  have h2:=aw h1 (X: 0<=40*y*g);have ph:40*y*g*(1/(80*y*g))=1/2:=(by field_simp[p5.ne',u3.ne'];ring);linarith
 have hu:n<=w*f:=(by have uo:40*(y*g*d^(3/10:O)*n)<=(1/2)*n:=(by have:=ax he h9;linarith);have ph:40*((p8+y*m)*(2*pI*f))=(1/2)*(w*f):=(by dsimp only[w];ring);dsimp only[C] at p7;linarith);constructor
 ·have pm:w<=hj:=by dsimp only[hj];linarith[cm w hi]
  have hp:=ay h9 (hu.trans (ax pm A)) 10;rw[<- aC n 10] at hp;dsimp only[n] at hp;have hv:0<=qZ s₁ s₂ τ₁ τ₂ a b:=iN λ _=>iN λ _=>X;rw[<- aB hv,
   show (1/10:O)*((10:ℕ):O)=1 by norm_num,aF] at hp
  exact hp
 ·
  intro t ht;obtain ⟨v,M⟩:=s₁.schwartz (τ₁+t) ⟨by linarith[ht.1],by linarith[ht.2]⟩;obtain ⟨s,I⟩:=s₂.schwartz (τ₂+t) ⟨by linarith[ht.1],by linarith[ht.2]⟩;have p2:∀(j:J) {h:O},0<h -> ‖q1 j h ((v-s).toLp 2 Y)‖<=(1+Cd*m+Cd*g*d^(3/10:O)*w)*(2*pI*f):=λ j {h} hh=>(by have pe:(v-s).toLp 2 Y=qJ s₁ (τ₁+t)-qJ s₂ (τ₂+t):=(by apply bn;filter_upwards[(v-s).coeFn_toLp 2 Y,ei (qJ s₁ (τ₁+t)) (qJ s₂ (τ₂+t)),qX s₁ (t:=τ₁+t) ⟨by linarith[ht.1],by linarith[ht.2]⟩,qX s₂ (t:=τ₂+t) ⟨by linarith[ht.1],by linarith[ht.2]⟩]with x a1 a2 a3 a4;rw[a1,a2,dy,a3,a4,M,I];rfl);rw[pe];have hd:=xq p1 s₁ s₂ h1a hab h1b h2a h2b ht j h;have u1:=hd.trans (bJ (ai (F j hh)) (qj (h5 j hh) _));rw[<- af ul.le,<- ag X X] at u1;have hr:=(aj X).mp u1;have u5:Cd*(g*d^(3/10:O)*n)<=Cd*g*d^(3/10:O)*(w*f):=(by have:=aw hu (X: 0<=Cd*g*d^(3/10:O));linarith);have pc:(1:O)<=2*pI:=(by linarith[Real.pi_gt_three]);have px:Cd*g*d^(3/10:O)*(w*f)<=Cd*g*d^(3/10:O)*w*(2*pI*f):=(by have:=aw pc (X: 0<=Cd*g*d^(3/10:O)*w*f);linarith);linarith);have h6:∑j:J,∫ x:Z,‖fderiv O ((v-s:SW Z V):Q) x (W j (1:O))‖^2<=3*((1+Cd*m+Cd*g*d^(3/10:O)*w)*(2*pI*f))^2:=by
   calc
    _<=∑_j:J,((1+Cd*m+Cd*g*d^(3/10:O)*w)*(2*pI*f))^2:=db λ j _=>vw (v-s) j X (p2 j)
    _=_:=by simp[dk]
  have pz:=v9 (v-s);have pg:∀T:Z,fourier ((v-s:SW Z V):Q) T=fourier (s₁.u (τ₁+t)) T-fourier (s₂.u (τ₂+t)) T:=λ T=>(by rw[M,I,<- dG,<- dG,<- dG];change (SchwartzMap.fourierTransformCLM V (v-s)) T=_;rw[cK];rfl);simp_rw[pg] at pz;rw[pz] at h6;have u2:∫ T:Z,‖T‖^2*‖fourier (s₁.u (τ₁+t)) T-fourier (s₂.u (τ₂+t)) T‖^2<=(hi*f)^2:=(by have u6:(0:O)<4*pI^2:=X;have hz:(4*pI^2)*(hi*f)^2=3*((1+Cd*m+Cd*g*d^(3/10:O)*w)*(2*pI*f))^2:=(by dsimp only[hi];rw[mP,mP,Real.sq_sqrt U];ring);rw[<- hz] at h6;exact le_of_mul_le_mul_left h6 u6);have hl:=az (iN λ _=>X) u2 (U: (0:O)<=1/2);rw[<- aC (hi*f) 2,<- aB X,
   show ((2:ℕ):O)*(1/2:O)=1 by norm_num,aF] at hl
  exact hl.trans (ax ((co w hi).trans (by dsimp only[hj];linarith)) A)
lemma vo {E h m:O} (hE:0<E) (M:0<h) (s:0 < m) (n:∀{k j:O} (g:LS k) (f:LS j) {d c a b:O},energy (g.u 0)<=2*E->energy (f.u 0)<=2*E -> -k<=d+a->a<=b->d+b<=k -> -j<=c+a->c+b<=j -> qa g (d+a) (d+b)<=h -> qa f (c+a) (c+b)<=2*h ->
 let D₀:=(∫ ξ:Z,‖ξ‖^2*‖fourier (g.u (d+a)) ξ - fourier (f.u (c+a)) ξ‖^2)^(1/2:O)
 qZ g f d c a b<=(m*D₀)^10 /\
 ∀t∈Icc a b,(∫ ξ:Z,‖ξ‖^2*‖fourier (g.u (d+t)) ξ - fourier (f.u (c+t)) ξ‖^2)^(1/2:O)<=m*D₀)
 {k j:O} (g:LS k) (f:LS j)
 {d c a b:O} (A:energy (g.u 0)<=2*E) (z:energy (f.u 0)<=2*E)
 (q:-k<=d+a) (v:a<=b) (F:d+b<=k)
 (p:-j<=c+a) (C:c+b<=j)
 (w:qa g (d+a) (d+b)<=h/2048)
 (I:(∫ ξ:Z,‖ξ‖^2*‖fourier (g.u (d+a)) ξ - fourier (f.u (c+a)) ξ‖^2)^(1/2:O)<=(h/2048)^(1/10:O)/m):
 qa f (c+a) (c+b)<=h /\
 ∀t∈Icc a b,(∫ ξ:Z,‖ξ‖^2*‖fourier (g.u (d+t)) ξ - fourier (f.u (c+t)) ξ‖^2)^(1/2:O)<=m*(∫ ξ:Z,‖ξ‖^2*‖fourier (g.u (d+a)) ξ - fourier (f.u (c+a)) ξ‖^2)^(1/2:O):=by
 have h4:∀t∈Icc a b,qa f (c+a) (c+t)<=1024*qa g (d+a) (d+t)+1024*qZ g f d c a t:=λ t ht=>(by have hk:iO (λ r=>∫ x:Z,‖g.u (d+r) x‖^10) (Icc a t) Y:=(qr d a t).mpr (g.L10_loc.mono_set (cZ q (by linarith[ht.2])));have hp:iO (λ r=>∫ x:Z,‖f.u (c+r) x‖^10) (Icc a t) Y:=(qr c a t).mpr (f.L10_loc.mono_set (cZ p (by linarith[ht.2])));have hj:=vH g f (a:=a) (b:=t) q (by linarith[ht.2]) p (by linarith[ht.2]);have hd:qa g (d+a) (d+t)=∫ r in Icc a t,∫ x:Z,‖g.u (d+r) x‖^10:=(vk d a t (λ r=>∫ x:Z,‖g.u r x‖^10)).symm;have hc:qa f (c+a) (c+t)=∫ r in Icc a t,∫ x:Z,‖f.u (c+r) x‖^10:=(vk c a t (λ r=>∫ x:Z,‖f.u r x‖^10)).symm;rw[hd,hc,qZ,<- bz,<- bz,<- bA (hk.const_mul 1024) (hj.const_mul 1024)];refine bv hp ((hk.const_mul 1024).add (hj.const_mul 1024)) cS λ r hr=>?_;obtain ⟨h3,S⟩:=g.schwartz (d+r) ⟨by linarith[hr.1],by linarith[hr.2,ht.2]⟩;obtain ⟨h0,R⟩:=f.schwartz (c+r) ⟨by linarith[hr.1],by linarith[hr.2,ht.2]⟩;have hh:D (λ x=>‖g.u (d+r) x‖^10) Y:=(by rw[S];exact H4E.q3 h3 10 U);have hn:D (λ x=>‖f.u (c+r) x‖^10) Y:=(by rw[R];exact H4E.q3 h0 10 U);have hg:D (λ x=>‖g.u (d+r) x-f.u (c+r) x‖^10) Y:=(by have ho:(λ x=>‖g.u (d+r) x-f.u (c+r) x‖^10)=λ x=>‖((h3-h0:SW Z V):Q) x‖^10:=(by ext x;rw[S,R];rfl);rw[ho];exact H4E.q3 (h3-h0) 10 U);rw[<- bz,<- bz,<- bA (hh.const_mul 1024) (hg.const_mul 1024)];refine br hn ((hh.const_mul 1024).add (hg.const_mul 1024)) λ x=>?_;have hb:‖f.u (c+r) x‖<=‖g.u (d+r) x‖+‖g.u (d+r) x-f.u (c+r) x‖:=(by have h1:=bM (g.u (d+r) x) (g.u (d+r) x-f.u (c+r) x);rwa[sub_sub_cancel] at h1);exact ((ay (P _) hb 10).trans (xA (P _) (P _))).trans_eq R0);have T:∀t∈Icc a b,qa f (c+a) (c+t)<=2*h->qa f (c+a) (c+t)<=h:=λ t ht h2η=>by
  have h7:qa g (d+a) (d+t)<=h/2048:=(by have hf:=bw (g.L10_loc.mono_set (cZ q F)) (aA _ λ _=>iN λ _=>X) (cZ (le_refl (d+a)) (by linarith[ht.2]:d+t<=d+b)).eventuallyLE;exact hf.trans w);have hm:=(n g f A z q ht.1 (by linarith[ht.2]) p (by linarith[ht.2]) (h7.trans K) h2η).1;have h9:(m*(∫ ξ:Z,‖ξ‖^2*‖fourier (g.u (d+a)) ξ - fourier (f.u (c+a)) ξ‖^2)^(1/2:O))^10<=h/2048:=by
   have h1:m*(∫ ξ:Z,‖ξ‖^2*‖fourier (g.u (d+a)) ξ - fourier (f.u (c+a)) ξ‖^2)^(1/2:O)<=(h/2048)^(1/10:O):=(by have:=aw I s.le;rwa[mul_div_cancel₀ _ s.ne'] at this);have h2:=ay (mN s.le (c7 (iN λ _=>X) _)) h1 10;rwa[<- aC ((h/2048)^(1/10:O)) 10,<- aB X,
    show (1/10:O)*((10:ℕ):O)=1 by norm_num,aF] at h2
  linarith[h4 t ht,hm,h9,h7]
 have h6:qa f (c+a) (c+b)<=h:=by
  by_contra hgt
  push Not at hgt;have h5:Continuous (λ t:O=>c+t):=H.add ds;have N:CO (λ t=>qa f (c+a) (c+t)) (Icc a b):=(vV f p K C).comp h5.cO (λ t ht=>⟨by linarith[ht.1],by linarith[ht.2]⟩);have hi:qa f (c+a) (c+a)=0:=(by unfold qa;simp only[Icc_self,ef,c8,cG,bD]);set y:O:=min ((3/2:O)*h) (qa f (c+a) (c+b));have hl:h<y:=cv K hgt;have he:y∈Icc (qa f (c+a) (c+a)) (qa f (c+a) (c+b)):=(by rw[hi];exact ⟨K,cu _ _⟩);obtain ⟨ha,h8,hq⟩:=intermediate_value_Icc v N he;have hf:=T ha h8 (by linarith[ct ((3/2:O)*h) (qa f (c+a) (c+b))]);linarith
 exact ⟨h6,(n g f A z q v F p C (w.trans K) K).2⟩
lemma xB {E:O} (d:0<E):∃g > (0:O),∃k > (0:O),∀(M:ℕ) {j h:O} (f:LS j) (c:LS h) {τ₁ τ₂ a b:O},energy (f.u 0)<=2*E->energy (c.u 0)<=2*E -> -j<=τ₁+a->a<=b->τ₁+b<=j -> -h<=τ₂+a->τ₂+b<=h -> qa f (τ₁+a) (τ₁+b)<=((M+1:ℕ):O)*(g/2048) -> (∫ ξ:Z,‖ξ‖^2*‖fourier (f.u (τ₁+a)) ξ - fourier (c.u (τ₂+a)) ξ‖^2)^(1/2:O)<=(g/2048)^(1/10:O)/(k+1)^(M+1) -> qa c (τ₂+a) (τ₂+b)<=((M+1:ℕ):O)*g/\∀t∈Icc a b,(∫ ξ:Z,‖ξ‖^2*‖fourier (f.u (τ₁+t)) ξ - fourier (c.u (τ₂+t)) ξ‖^2)^(1/2:O)<=(k+1)^(M+1) *(∫ ξ:Z,‖ξ‖^2*‖fourier (f.u (τ₁+a)) ξ - fourier (c.u (τ₂+a)) ξ‖^2)^(1/2:O):=by
 obtain ⟨m,s,h,w,A⟩:=wO d;refine ⟨m,s,h,w,λ M=>?_⟩
 induction M with
 | zero=>
  intro h9 h8 g n f k a b I F y h0 x R N h5 v;simp only[dV,Nat.cast_one,dX,pow_one] at h5 v ⊢;have p:=vo d s w A g n I F y h0 x R N h5 (v.trans (cy X w K));refine ⟨p.1,λ t S=>(p.2 t S).trans (ax K (c7 (iN λ _=>X) _))⟩
 | succ M ih=>
  intro h9 h8 g n f k a b I F y h0 x R N h5 v;have hg:1<=h+1:=K;have j:(h+1)^(M+1)<=(h+1)^(M+2):=(by rw[dS];exact le_mul_of_one_le_right X hg)
  by_cases hsmall:qa g (f+a) (f+b)<=((M+1:ℕ):O)*(m/2048)
  ·have q:=ih g n I F y h0 x R N hsmall (v.trans (cy X X j))
   refine ⟨q.1.trans (ax (by push_cast;linarith) s.le),λ t S=>(q.2 t S).trans (ax j (c7 (iN λ _=>X) _))⟩
  ·push Not at hsmall
   have T:Continuous (λ t:O=>f+t):=H.add ds;have C:CO (λ t=>qa g (f+a) (f+t)) (Icc a b):=(vV g y K x).comp T.cO (λ t S=>⟨by linarith[S.1],by linarith[S.2]⟩);have hf:qa g (f+a) (f+a)=0:=(by unfold qa;simp only[Icc_self,ef,c8,cG,bD]);have he:((M+1:ℕ):O)*(m/2048)∈Icc (qa g (f+a) (f+a)) (qa g (f+a) (f+b)):=(by rw[hf];exact ⟨X,hsmall.le⟩);obtain ⟨c,z,ha⟩:=intermediate_value_Icc h0 C he;have q:=ih g n I F y z.1 (by linarith[z.2]) R (by linarith[z.2]) ha.le (v.trans (cy X X j));have h4:qa g (f+c) (f+b)<=m/2048:=(by have hl:=xU g (a:=f+a) (c:=f+c) (b:=f+b) y (by linarith[z.1]) (by linarith[z.2]) x;have r:((M+1+1:ℕ):O)=((M+1:ℕ):O)+1:=(by push_cast;ring);rw[r] at h5;linarith);have hk:(∫ ξ:Z,‖ξ‖^2*‖fourier (g.u (f+c)) ξ - fourier (n.u (k+c)) ξ‖^2)^(1/2:O)<=(m/2048)^(1/10:O)/h:=(by have h1:=q.2 c (right_mem_Icc.mpr z.1);have h2:=aw v (X: 0<=(h+1)^(M+1));have hi:(h+1)^(M+1)*((m/2048)^(1/10:O)/(h+1)^(M+2))=(m/2048)^(1/10:O)/(h+1):=(by rw[show M+2=(M+1)+1 from rfl,dS];have hd:h+1≠0:=K;have hb:(h+1)^(M+1)≠0:=pow_ne_zero _ hd;field_simp[hd,hb];ring);exact (h1.trans h2).trans (by rw[hi];exact cy X w K));have p:=vo d s w A g n I F (by linarith[z.1]) z.2 x (by linarith[z.1]) N h4 hk;constructor
   ·have h7:=xU n (a:=k+a) (c:=k+c) (b:=k+b) R (by linarith[z.1]) (by linarith[z.2]) N
    have r:((M+1+1:ℕ):O)=((M+1:ℕ):O)+1:=(by push_cast;ring);rw[h7,r];linarith[q.1,p.1]
   ·intro t S
    rcases cl t c with hh | hj
    ·exact (q.2 t ⟨S.1,hh⟩).trans (ax j (c7 (iN λ _=>X) _))
    ·have h1:=p.2 t ⟨hj,S.2⟩
     have h2:=q.2 c (right_mem_Icc.mpr z.1);have h3:=h1.trans (aw h2 w.le);refine h3.trans ?_;have h6:h*((h+1)^M*(h+1))<=(h+1)^(M+1+1):=(by rw[dS,dS];nlinarith[ce (K: (0:O)<=h+1) M]);rw[<- dQ h];exact ax h6 (c7 (iN λ _=>X) _)
lemma xj {E:O} (c:0<E):∃d > (0:O),∃f > (0:O),∀{l:O} (s:LS l) {a b:O},energy (s.u 0)<=2*E->-l<=a->a<=b->b<=l -> qa s a b<=d -> ∀t∈Icc a b,∫ ξ:Z,‖ξ‖^2*‖fourier (s.u t) ξ - q5 (t-a) ξ*fourier (s.u a) ξ‖^2<=f*E*(qa s a b)^(4/5:O):=by
 obtain ⟨N,h9,h3⟩:=qY (q:=5) (r:=30/11) U U U;obtain ⟨hm,h8,w⟩:=qS (q₁:=5) (r₁:=30/11) (q₂:=5/2) (r₂:=30/7) U U U U U U U;obtain ⟨Cd,hk,y⟩:=w7 (q:=5/2) (r:=30/7) U U U;have g:(30/7:O)/(30/7-1)=30/23/\(5/2:O)/(5/2-1)=5/3/\(1:O)/(5/3)=3/5:=U;rw[g.1,g.2.1,g.2.2] at w y;set n:O:=(1/(20*hm))^(5/2:O);have h2:0<n:=X;set C:O:=3*(Cd*20*N)^2*4/(4*pI^2);have hc:0<C:=X;refine ⟨n,h2,C,hc,λ {l} s {a b} hEs ha hab hb hL10 t ht=>?_⟩;have A:0<=qa s a b:=iN λ _=>iN λ _=>X;rcases eq_or_lt_of_le hab with rfl | k
 ·have hg:t=a:=le_antisymm ht.2 ht.1
  rw[hg,e0];have h0:∀f:Z,‖f‖^2*‖fourier (s.u a) f-q5 0 f*fourier (s.u a) f‖^2=0:=λ f=>(by rw[xG,dX,e0,nZ,dT U,dZ]);simp_rw[h0,bC];positivity
 have hl:0<l:=K;obtain ⟨T,h6⟩:=s.schwartz a ⟨ha,K⟩;obtain ⟨S,h5⟩:=s.schwartz t ⟨by linarith[ht.1],by linarith[ht.2]⟩;obtain ⟨d,R⟩:=ve T (t-a);have h7:∀f:Z,fourier (d:Q) f=q5 (t-a) f*fourier (s.u a) f:=λ f=>(by let G:SW Z V:=SchwartzMap.smulLeftCLM V (q5 (t-a)) (fourier T);have F:(d:Q)=(fourierInv G:Q):=(by ext z;rw[R,wJ,sFI];refine eo (ep fourierInv (funext λ η=>?_)) z;dsimp only[G];rw[sSL (v1 (t-a)) (fourier T) η,dP,dG];rfl);have h1:fourier (d:Z->V) f=fourier (fourierInv G:Z->V) f:=(by rw[F]);rw[h1,<- dG];change (fourier (fourierInv G):SW Z V) f=_;rw[FourierTransform.fourier_fourierInv_eq];dsimp only[G];rw[sSL (v1 (t-a)) (fourier T) f,dP,dG,h6]);have m:∀(j:J) {h:O},0<h -> ‖q1 j h ((S-d).toLp 2 Y)‖<=Cd*20*N*(4*E)^(1/2:O)*(qa s a b)^(2/5:O):=λ j {h} hh=>(by have hj:(S-d).toLp 2 Y=y4 s a t:=(by apply bn;have hf:qJ s a=T.toLp 2 Y:=(by apply bn;filter_upwards[qX s ⟨ha,K⟩,T.coeFn_toLp 2 Y]with x p q;rw[p,h6,q]);unfold y4;rw[hf];filter_upwards[(S-d).coeFn_toLp 2 Y,ei (qJ s t) (o (t-a) (T.toLp 2 Y)),qX s (t:=t) ⟨by linarith[ht.1],by linarith[ht.2]⟩,qH T (t-a)]with x p1 p2 p3 p4;rw[p1,p2,dy,p3,p4,h5,<- R];rfl);rw[hj,vm v2 s ⟨ha,K⟩ ⟨by linarith[ht.1],by linarith[ht.2]⟩ j h];rw[norm_neg,dO,bP,dX,(o (t-a)).norm_map,e2 (sub_nonneg.mpr ht.1),<- e1];rw[<- aj X];have M:iO (λ σ=>q1 j h (qc s (a+σ))) (Icc 0 (t-a)) Y:=(qr a 0 (t-a)).mpr (eI ((q1 j h).integrable_comp (qC s)) (cZ K (by linarith[ht.2])));have hd:=y (Icc 0 (t-a)) cS _ M;have hi:∫⁻ σ in Icc 0 (t-a),(q0 (30/23) (q1 j h (qc s (a+σ))))^(5/3:O)<=∫⁻ τ in Icc a b,(q0 (30/23) (q1 j h (qc s τ)))^(5/3:O):=(by have h1:=qN a (t-a) (λ τ=>(q0 (30/23) (q1 j h (qc s τ)))^(5/3:O));rw[cL] at h1;rw[<- h1];exact b4 (cZ ch ht.2));have hY:=vp v2 s ha k hb j hh;have hX:=w2 h9 h8 h3 w c s hEs ha k hb hL10 j hh;refine hd.trans ((qj ((eL hi U).trans (hY.trans (qj hX _))) _).trans_eq ?_);rw[<- af X,<- af hk.le];congr 1;ring);have v:∑j:J,∫ x:Z,‖fderiv O ((S-d:SW Z V):Q) x (W j (1:O))‖^2<=3*(Cd*20*N*(4*E)^(1/2:O)*(qa s a b)^(2/5:O))^2:=by
  calc
   _<=∑_j:J,(Cd*20*N*(4*E)^(1/2:O)*(qa s a b)^(2/5:O))^2:=db λ j _=>vw (S-d) j X (m j)
   _=_:=by simp[dk]
 have h4:=v9 (S-d);have I:∀f:Z,fourier ((S-d:SW Z V):Q) f=fourier (s.u t) f-q5 (t-a) f*fourier (s.u a) f:=λ f=>(by rw[<- h7 f,h5,<- dG,<- dG,<- dG];change (SchwartzMap.fourierTransformCLM V (S-d)) f=_;rw[cK];rfl);simp_rw[I] at h4;rw[h4] at v;have he:(0:O)<4*pI^2:=X;rw[<- le_div_iff₀' he] at v;refine v.trans_eq ?_;rw[mP,mP,<- aC ((4*E)^(1/2:O)) 2,<- aB X,
  show (1/2:O)*((2:ℕ):O)=1 by norm_num,aF,
  <- aC ((qa s a b)^(2/5:O)) 2,<- aB A,
  show (2/5:O)*((2:ℕ):O)=4/5 by norm_num]
 dsimp only[C];ring
lemma vv {b h:O} (hR:1<=b) (t:0<h) {f d:Q} {c g:O} (w:0<c) (v:0<g) (q:AS f Y) (p:AS d Y) (m:D (λ a:Z=>‖a‖^2*‖f a‖^2) Y) (j:D (λ a:Z=>‖a‖^2*‖d a‖^2) Y) (r:h<=∫ a:Z,‖a‖^2*‖f a‖^2) (s:∫ a in {a:Z | ‖a‖<=c/b\/b*c<=‖a‖},‖a‖^2*‖f a‖^2<=h/8) (n:∫ a in {a:Z | ‖a‖<=g/b\/b*g<=‖a‖},‖a‖^2*‖d a‖^2<=h/8) (k:∫ a:Z,‖a‖^2*‖f a-d a‖^2<=h/8):c/b^2<=g/\g<=b^2*c:=by
 have A:Ms {a:Z | ‖a‖<=c/b\/b*c<=‖a‖}:=(cW cN.measurable mC).union (cW mC cN.measurable);have T:Ms {a:Z | ‖a‖<=g/b\/b*g<=‖a‖}:=(cW cN.measurable mC).union (cW mC cN.measurable);have x:¬ Disjoint {a:Z | c/b<‖a‖/\‖a‖<b*c} {a:Z | g/b<‖a‖/\‖a‖<b*g}:=(by intro I;have S:{a:Z | ‖a‖<=c/b\/b*c<=‖a‖}ᶜ ⊆ {a:Z | ‖a‖<=g/b\/b*g<=‖a‖}:=(by intro a R;have h1:c/b<‖a‖/\‖a‖<b*c:=(by simp only[mem_compl_iff,mem_setOf_eq,not_or,not_le] at R;exact R);have h2:=Set.disjoint_left.mp I h1;simp only[mem_setOf_eq,not_and_or,not_lt] at h2 ⊢;exact h2);have h0:=integral_add_compl A m;have N:(7/8:O)*h<=∫ a in {a:Z | ‖a‖<=c/b\/b*c<=‖a‖}ᶜ,‖a‖^2*‖f a‖^2:=l0;have y:D (λ a:Z=>‖a‖^2*‖f a-d a‖^2) Y:=(by refine ((m.const_mul 2).add (j.const_mul 2)).mono' ((cN.pow 2).aM.mul ((q.sub p).norm.pow 2)) (aA _ λ a=>?_);rw[rNN' X];have h1:‖f a-d a‖^2<=2*‖f a‖^2+2*‖d a‖^2:=(by have C:‖f a-d a‖<=‖f a‖+‖d a‖:=bM _ _;nlinarith[sN (‖f a‖-‖d a‖),ay (P _) C 2]);have h2:=aw h1 (sN ‖a‖);rw[dx];linarith);have M:∫ a in {a:Z | ‖a‖<=c/b\/b*c<=‖a‖}ᶜ,‖a‖^2*‖f a‖^2<=(2*∫ a in {a:Z | ‖a‖<=c/b\/b*c<=‖a‖}ᶜ,‖a‖^2*‖d a‖^2) +(2*∫ a in {a:Z | ‖a‖<=c/b\/b*c<=‖a‖}ᶜ,‖a‖^2*‖f a-d a‖^2):=(by rw[<- bz,<- bz,<- bA (j.iO.const_mul 2) (y.iO.const_mul 2)];refine bv m.iO ((j.iO.const_mul 2).add (y.iO.const_mul 2)) A.compl λ a _=>?_;have C:‖f a‖<=‖d a‖+‖f a-d a‖:=(by have:=bL (d a) (f a-d a);rwa[cL] at this);have h3:‖f a‖^2<=2*‖d a‖^2+2*‖f a-d a‖^2:=(by nlinarith[sN (‖d a‖-‖f a-d a‖),ay (P _) C 2]);have hm:=aw h3 (sN ‖a‖);linarith);have h5:∫ a in {a:Z | ‖a‖<=c/b\/b*c<=‖a‖}ᶜ,‖a‖^2*‖d a‖^2<=h/8:=(bw j.iO (aA _ λ _=>X) S.eventuallyLE).trans n;have h4:∫ a in {a:Z | ‖a‖<=c/b\/b*c<=‖a‖}ᶜ,‖a‖^2*‖f a-d a‖^2<=h/8:=(setIntegral_le_integral y (aA _ λ _=>X)).trans k;linarith);rw[Set.not_disjoint_iff] at x;obtain ⟨a,F,E⟩:=x;have z:0<b:=K;constructor
 ·have h1:c/b<b*g:=F.1.trans E.2
  rw[cA z] at h1;rw[cz (sq_pos_of_pos z)];nlinarith
 ·have h2:g/b<b*c:=E.1.trans F.2
  rw[cA z] at h2;nlinarith
lemma xy {a:O} (b:0<a):Y {ξ:Z | ‖ξ‖<=a}<=e ((2*a)^3):=by let c:Set Z:={d:Z | ∀i:J,d i∈Icc (-a) a};have g:{d:Z | ‖d‖<=a} ⊆ c:=λ d hξ i=>(by have k:|d i|<=‖d‖:=(by simpa only[c6] using dB d i);exact abs_le.mp (k.trans hξ));refine (measure_mono g).trans ?_;have f:Y c=e ((2*a)^3):=(by have j:=eVP (J);have h:(MeasurableEquiv.toLp 2 (J->O)).symm ⁻¹' (Set.univ.pi λ _:J=>Icc (-a) a)=c:=(by ext d;simp only[d6,c,mem_setOf_eq,mem_univ_pi];rfl);rw[<- h,j.measure_preimage (MeasurableSet.univ_pi λ _=>cS).nullMeasurableSet,MeasureTheory.volume_pi_pi];simp only[Real.volume_Icc,sub_neg_eq_add,<- two_mul,Finset.prod_const,dk,ar (X: 0<=2*a)]);exact f.le
lemma xn {E:O} (hE:0<E):∃d > (0:O),∃c > (0:O),∀{Λ a Δ:O},0<Λ->0<a->0<Δ -> ∀b:SW Z V,(∑j:J,∫ x:Z,‖fderiv O (b:Q) x (W j (1:O))‖^2)<=3*E -> (∫ ξ in {ξ:Z | Λ<‖ξ‖},‖ξ‖^2*‖fourier (b:Q) ξ‖^2)<=a -> ∫⁻ σ in Icc 0 Δ,∫⁻ x:Z,e (‖q4 b σ x‖^10)<=e (d*a^5+c*Δ*Λ^2*E^5):=by
 obtain ⟨h7,T,hi⟩:=qY (q:=10) (r:=30/13) U U U;set h6:O:=20^10*3*1024*(h7*(2*pI))^10;set h5:O:=20^10*3*1024*4*3^5;refine ⟨h6,X,h5,X,λ {Λ η_tail Δ} hΛ hη hΔ f₀ hgrad htail=>?_⟩;have h9:∀j:J,∫⁻ m in Icc 0 Δ,(q0 (30/13) (o m ((H4E.q7 j f₀).toLp 2 Y)))^(10:O)<=e (1024*((h7*(2*pI))^10*η_tail^5+4*3^5*Δ*Λ^2*E^5)):=λ j=>by
  let w:SW Z V:=H4E.q7 j f₀;let c:Q:=({d:Z | ‖d‖<=Λ}).indicator (fourier (w:Q));let n:Q:=({d:Z | Λ<‖d‖}).indicator (fourier (w:Q));have y:Ms {d:Z | ‖d‖<=Λ}:=cW cN.measurable mC;have S:Ms {d:Z | Λ<‖d‖}:=cX mC cN.measurable;have M:MemLp (fourier (w:Q)) 2 Y:=(by rw[<- dG];exact (fourier w).memLp 2 Y);have g:MemLp c 2 Y:=M.indicator y;have p:MemLp n 2 Y:=M.indicator S;let k:L2R3:=(a7 Z V).symm (g.toLp c);let v:L2R3:=(a7 Z V).symm (p.toLp n);have hd:w.toLp 2 Y=k+v:=by
   apply (a7 Z V).injective;rw[map_add,el,el];apply bn;have hk:(a7 Z V (w.toLp 2 Y):Q) =ᵐ[Y] fourier (w:Q):=(by have A:a7 Z V (w.toLp 2 Y)=(fourier w).toLp 2 Y:=sTF w;rw[A];filter_upwards[(fourier w).coeFn_toLp 2 Y]with d z;rw[z,dG]);filter_upwards[hk,lCA' (g.toLp c) (p.toLp n),g.coeFn_toLp,p.coeFn_toLp]with d A h2 h3 h4;rw[A,h2,dx,h3,h4];dsimp only[c,n]
   by_cases z:‖d‖<=Λ
   ·rw[iM (show d∈{d:Z | ‖d‖<=Λ} from z),en (show d∉{d:Z | Λ<‖d‖} from not_lt.mpr z),dU]
   ·rw[en (show d∉{d:Z | ‖d‖<=Λ} from z),iM (show d∈{d:Z | Λ<‖d‖} from lt_of_not_ge z),dV]
  have he:∫⁻ m in Icc 0 Δ,(q0 (30/13) (o m (w.toLp 2 Y)))^(10:O)<=(e 1024*∫⁻ m in Icc 0 Δ,(q0 (30/13) (o m k))^(10:O)) +(e 1024*∫⁻ m in Icc 0 Δ,(q0 (30/13) (o m v))^(10:O)):=by
   have ho:AM (λ m=>(q0 (30/13) (o m k))^(10:O)) (vR (Icc 0 Δ)):=(qL U (qm k).aM).pC (10:O);rw[<- b2 _ _ am,<- b2 _ _ am,<- eH (ho.const_mul _)];refine bf cS (B λ m _=>?_);rw[hd,map_add];have hu:=vn (U: (1:O)<=30/13) (o m k) (o m v);set a:=q0 (30/13) (o m k);set b:=q0 (30/13) (o m v);have pa:(a+b)^(10:O)<=e 1024*a^(10:O)+e 1024*b^(10:O):=by
    have hm:a+b<=e 2*max a b:=(by rw[show e 2=2 by simp,two_mul];exact bJ (cm _ _) (co _ _))
    have hp:=eL hm (U: (0:O)<=10);rw[eM _ _,ah,
     show (2:O)^(10:O)=1024 by norm_num] at hp
    rcases cl a b with h | h
    ·rw[cs h] at hp;exact hp.trans le_add_self
    ·rw[cr h] at hp;exact hp.trans (lAN zero_le')
   exact (eL hu U).trans pa
  have I:‖v‖<=2*pI*η_tail^(1/2:O):=by
   have p4:‖v‖^2<=(2*pI*η_tail^(1/2:O))^2:=by
    have A:‖v‖=‖p.toLp n‖:=(a7 Z V).symm.norm_map _;rw[A,<- H4E.qD (p.toLp n)];have h2:∫ d:Z,‖(p.toLp n:Q) d‖^2=∫ d in {d:Z | Λ<‖d‖},‖fourier (w:Q) d‖^2:=by
     rw[<- bH S];refine bq ?_;filter_upwards[p.coeFn_toLp]with d z;rw[z];dsimp only[n]
     by_cases h:Λ<‖d‖
     ·rw[iM (show d∈{d:Z | Λ<‖d‖} from h),iM (show d∈{d:Z | Λ<‖d‖} from h)]
     ·rw[en (show d∉{d:Z | Λ<‖d‖} from h),en (show d∉{d:Z | Λ<‖d‖} from h),nZ,dT U]
    rw[h2];have R:D (λ d:Z=>‖fourier (w:Q) d‖^2) Y:=(by have:=H4E.q3 (fourier w) 2 U;exact this.congr (aA _ λ d=>by change ‖(fourier w:Z->V) d‖^2=_;rw[dG]))
    have p7:∫ d in {d:Z | Λ<‖d‖},‖fourier (w:Q) d‖^2<=(4*pI^2)*∫ d in {d:Z | Λ<‖d‖},‖d‖^2*‖fourier (f₀:Q) d‖^2:=by
     rw[<- bz];refine bv R.iO ((vq f₀).iO.const_mul _) S λ d _=>?_;dsimp only[w];rw[w3,nM,mP,nM,nM,nM];simp only[Complex.norm_ofNat,bO,bP,c6,ca Real.pi_pos,dW];have ht:|d j|<=‖d‖:=by simpa only[c6] using dB d j
     have hv:|d j|^2<=‖d‖^2:=ay (cb _) ht 2;have p6:(2*pI*|d j|)^2<=(4*pI^2)*‖d‖^2:=by
      rw[show (2*pI*|d j|)^2=(4*pI^2)*|d j|^2 by ring]
      exact aw hv X
     calc
      (2*pI*|d j|)^2*‖fourier (f₀:Q) d‖^2
       <= ((4*pI^2)*‖d‖^2)*‖fourier (f₀:Q) d‖^2:=ax p6 (sN _)
      _=4*pI^2*(‖d‖^2*‖fourier (f₀:Q) d‖^2):=R0
    calc
     _<=(4*pI^2)*η_tail:=p7.trans (aw htail X)
     _=(2*pI*η_tail^(1/2:O))^2:=by
       rw[mP,<- aC (η_tail^(1/2:O)) 2,<- aB hη.le,
        show (1/2:O)*((2:ℕ):O)=1 by norm_num,aF];ring
   have p5:=Real.sqrt_le_sqrt p4;rwa[aJ (P _),aJ X] at p5
  have hj:∫⁻ m in Icc 0 Δ,(q0 (30/13) (o m v))^(10:O)<=e ((h7*(2*pI))^10*η_tail^5):=by
   have A:=(eL (b4 (cZ (K: -Δ<=0) ch)) (U: (0:O)<=1/10)).trans (hi Δ hΔ v);have h2:=eL A (U: (0:O)<=10);rw[<- aP,show (1/10:O)*10=1 by norm_num,eR1',<- af T.le,ah,
    show (10:O)=((10:ℕ):O) by norm_num,aC] at h2
   refine h2.trans (ai ?_);have h3:=ay (mN T.le (P _)) (aw I T.le) 10;refine h3.trans_eq ?_;rw[<- dQ,mP,<- aC (η_tail^(1/2:O)) 10,<- aB hη.le,
    show (1/2:O)*((10:ℕ):O)=((5:ℕ):O) by norm_num,aC]
  have C:‖k‖^2<=3*E:=by
   have A:‖k‖=‖g.toLp c‖:=(a7 Z V).symm.norm_map _;rw[A,<- H4E.qD (g.toLp c)];have h2:∫ d:Z,‖(g.toLp c:Q) d‖^2<=∫ d:Z,‖fourier (w:Q) d‖^2:=by
    have R:D (λ d:Z=>‖fourier (w:Q) d‖^2) Y:=(by have:=H4E.q3 (fourier w) 2 U;exact this.congr (aA _ λ d=>by change ‖(fourier w:Z->V) d‖^2=_;rw[dG]))
    refine bs ((bk (lA _)).mp (bl _)) R ?_;filter_upwards[g.coeFn_toLp]with d z;rw[z];dsimp only[c]
    by_cases h:‖d‖<=Λ
    ·rw[iM (show d∈{d:Z | ‖d‖<=Λ} from h)]
    ·rw[en (show d∉{d:Z | ‖d‖<=Λ} from h),nZ,dT U];positivity
   rw[<- y2 w] at h2;have h3:∫ x:Z,‖(w:Q) x‖^2<=∑i:J,∫ x:Z,‖fderiv O (f₀:Q) x (W i (1:O))‖^2:=dd (f:=λ i:J=>∫ x:Z,‖fderiv O (f₀:Q) x (W i (1:O))‖^2) (λ i _=>iN λ _=>sN _) (f1 j);exact (h2.trans h3).trans hgrad
  have hg:∀m:O,(q0 (30/13) (o m k))^(10:O)<=e (4*3^5*Λ^2*E^5):=λ m=>by
   have N:D (λ d:Z=>q5 m d*c d) Y:=(by have F:D (fourier (w:Q)) Y:=(by rw[<- dG];exact (fourier w).integrable);refine (F.indicator y).norm.mono' ((qI m).aM.mul (F.aM.indicator y)) (aA _ λ d=>by rw[nM,qg,dX]));have t:MemLp (λ d:Z=>q5 m d*c d) 2 Y:=(by refine g.mono ((qI m).aM.mul g.aM) (aA _ λ d=>by rw[nM,qg,dX]));have hb:(o m k:Q) =ᵐ[Y] fourierInv (λ d=>q5 m d*c d):=(by have A:o m k=(a7 Z V).symm (t.toLp (λ d=>q5 m d*c d)):=(by show (a7 Z V).symm (qe m (a7 Z V ((a7 Z V).symm (g.toLp c))))=_;rw[el];congr 1;apply bn;filter_upwards[qw m (g.toLp c),g.coeFn_toLp,t.coeFn_toLp]with d p1 p2 p3;rw[p1,p2,p3]);rw[A];exact (qA N t));have hr:∀x:Z,‖fourierInv (λ d=>q5 m d*c d) x‖<=(2*Λ)^(3/2:O)*(3*E)^(1/2:O):=λ x=>by
    rw[c5];have A:‖∫ d:Z,fC (inner O d x)•(q5 m d*c d)‖<=∫ d:Z,‖c d‖:=(by refine (bu _).trans_eq (bq (aA _ λ d=>?_));dsimp only;rw[dM,dP,nM,nM,mem_sphere_zero_iff_norm.mp (fC _).2,qg,dX,dX]);refine A.trans ?_;have hq:D (λ d:Z=>‖c d‖) Y:=(by have F:D (fourier (w:Q)) Y:=(by rw[<- dG];exact (fourier w).integrable);exact (F.indicator y).norm);rw[<- aj X,av hq (aA _ λ _=>P _)];have p9:∫⁻ d:Z,e ‖c d‖<=(∫⁻ d:Z,({d:Z | ‖d‖<=Λ}).indicator (λ _=>(1:EE)) d^(2:O))^(1/2:O) *(∫⁻ d:Z,e ‖c d‖^(2:O))^(1/2:O):=by
     have p8:∫⁻ d:Z,e ‖c d‖=∫⁻ d:Z,({d:Z | ‖d‖<=Λ}).indicator (λ _=>(1:EE)) d*e ‖c d‖:=by
      refine b5 λ d=>?_;dsimp only[c]
      by_cases h:‖d‖<=Λ
      ·rw[iM (show d∈{d:Z | ‖d‖<=Λ} from h),iM (show d∈{d:Z | ‖d‖<=Λ} from h),dX]
      ·rw[en (show d∉{d:Z | ‖d‖<=Λ} from h),en (show d∉{d:Z | ‖d‖<=Λ} from h),dY,nZ,an]
     rw[p8];exact aY Y Real.HolderConjugate.two_two (mC.indicator y).aE (g.aM.norm.aE.ennreal_ofReal)
    have ha:(∫⁻ d:Z,({d:Z | ‖d‖<=Λ}).indicator (λ _=>(1:EE)) d^(2:O))^(1/2:O)<=e ((2*Λ)^(3/2:O)):=by
     have hz:(λ d:Z=>({d:Z | ‖d‖<=Λ}).indicator (λ _=>(1:EE)) d^(2:O))=({d:Z | ‖d‖<=Λ}).indicator (λ _=>(1:EE)):=by
      ext d;by_cases h:‖d‖<=Λ
      ·rw[iM (show d∈{d:Z | ‖d‖<=Λ} from h),ENNReal.one_rpow]
      ·rw[en (show d∉{d:Z | ‖d‖<=Λ} from h),er U]
     rw[hz,b9 y,setLIntegral_const,dX];refine (eL (xy hΛ) U).trans_eq ?_;rw[ah,<- aC (2*Λ) 3,<- aB X,
      show ((3:ℕ):O)*(1/2:O)=3/2 by norm_num]
    have hl:(∫⁻ d:Z,e ‖c d‖^(2:O))^(1/2:O)<=e ((3*E)^(1/2:O)):=(by have hy:∫⁻ d:Z,e ‖c d‖^(2:O)=e (‖k‖^2):=(by have A:‖k‖=‖g.toLp c‖:=(a7 Z V).symm.norm_map _;rw[A,<- H4E.qD (g.toLp c),av ((bk (lA _)).mp (bl _)) (aA _ λ _=>sN _)];refine ej ?_;filter_upwards[g.coeFn_toLp]with d z;rw[z,ah,rP2]);rw[hy];refine (eL (ai C) U).trans_eq ?_;rw[ah]);refine p9.trans ((mM' ha hl).trans_eq ?_);rw[<- af X]
   unfold q0 qo;rw[<- aP,show (1:O)/(30/13)*10=13/3 by norm_num]
   set h0:O:=(2*Λ)^(3/2:O)*(3*E)^(1/2:O);have pb:∫⁻ x:Z,e (‖(o m k:Q) x‖^(30/13:O))<=e (h0^(4/13:O)*(3*E)):=(by have A:∫⁻ x:Z,e (‖(o m k:Q) x‖^(30/13:O))<=e (h0^(4/13:O))*∫⁻ x:Z,e (‖(o m k:Q) x‖^2):=(by rw[<- b2 _ _ am];refine b8 ?_;filter_upwards[hb]with x hx;rw[<- af X];refine ai ?_;have h8:‖(o m k:Q) x‖^(30/13:O)=‖(o m k:Q) x‖^(4/13:O)*‖(o m k:Q) x‖^2:=(by rw[<- rP2,<- Real.rpow_add' (P _) U];norm_num);rw[h8];refine ax (az (P _) ?_ U) (sN _);rw[hx];exact hr x);have h2:∫⁻ x:Z,e (‖(o m k:Q) x‖^2)=e (‖k‖^2):=(by rw[<- (o m).norm_map k,<- H4E.qD (o m k),av ((bk (lA _)).mp (bl _)) (aA _ λ _=>sN _)]);rw[h2] at A;refine A.trans ((qj (ai C) _).trans_eq ?_);rw[<- af X]);refine (eL pb (U: (0:O)<=13/3)).trans_eq ?_;rw[ah];congr 1;rw[rM,<- aB X,
    show (4/13:O)*(13/3)=4/3 by norm_num]
   dsimp only[h0];rw[rM,<- aB X,<- aB X,
    show (3/2:O)*(4/3)=((2:ℕ):O) by norm_num,aC,
    show (1/2:O)*(4/3)=2/3 by norm_num,dQ,
    <- aH (X: (0:O)<3*E),
    show (2/3:O)+13/3=((5:ℕ):O) by norm_num,aC,mP,mP]
   ring
  have hh:∫⁻ m in Icc 0 Δ,(q0 (30/13) (o m k))^(10:O)<=e (4*3^5*Δ*Λ^2*E^5):=(by have A:=bf (μ:=Y) (s:=Icc 0 Δ) cS (B λ m _=>hg m);rw[setLIntegral_const,Real.volume_Icc,cQ,<- af X] at A;refine A.trans_eq (congr_arg e R0));refine he.trans ((bJ (qj hh _) (qj hj _)).trans_eq ?_);rw[<- af U,<- af U,<- ag X X];congr 1;ring
 have hf:∀m:O,∫⁻ x:Z,e (‖q4 f₀ m x‖^10)<=e (20^10)*∑j:J,(q0 (30/13) (o m ((H4E.q7 j f₀).toLp 2 Y)))^(10:O):=λ m=>by
  obtain ⟨ψ,hs⟩:=ve f₀ m;have A:∫⁻ x:Z,e (‖q4 f₀ m x‖^10)=∫⁻ x:Z,e (‖(ψ:Z->V) x‖^10):=b5 λ x=>by rw[hs x]
  rw[A];refine (H4E.vO ψ).trans_eq ?_;congr 1;refine dc rfl λ j _=>?_;unfold q0 qo;rw[<- aP,show (1:O)/(30/13)*10=13/3 by norm_num]
  congr 1;have hc:(ψ:Q)=q4 f₀ m:=funext hs;have hn:q8 f₀ j m=q4 (H4E.q7 j f₀) m:=(by ext x;unfold q8 q4;refine bq (aA _ λ d=>?_);change fC ⟪d,x⟫_O•(((2*pI*d j:O):V)*G*q5 m d*(fourier f₀:SW Z V) d)=fC ⟪d,x⟫_O•(q5 m d*(fourier (H4E.q7 j f₀):SW Z V) d);rw[dG,dG,w3];congr 1;push_cast;ring);refine ej ?_;filter_upwards[qH (H4E.q7 j f₀) m]with x hx;rw[hc,w6,hn,<- hx]
 have hw:∀j:J,AM (λ m=>(q0 (30/13) (o m ((H4E.q7 j f₀).toLp 2 Y)))^(10:O)) (vR (Icc 0 Δ)):=λ j=>(qL U (qm _).aM).pC (10:O)
 calc
  ∫⁻ m in Icc 0 Δ,∫⁻ x:Z,e (‖q4 f₀ m x‖^10)
   <= ∫⁻ m in Icc 0 Δ,e (20^10)*∑j:J,(q0 (30/13) (o m ((H4E.q7 j f₀).toLp 2 Y)))^(10:O):=bf cS (B λ m _=>hf m)
  _=e (20^10)*∑j:J,∫⁻ m in Icc 0 Δ,(q0 (30/13) (o m ((H4E.q7 j f₀).toLp 2 Y)))^(10:O):=(by rw[b2 _ _ am,lintegral_finset_sum' fU λ j _=>hw j])
  _<=e (20^10)*∑_j:J,e (1024*((h7*(2*pI))^10*η_tail^5+4*3^5*Δ*Λ^2*E^5)):=qj (db λ j _=>h9 j) _
  _=e (h6*η_tail^5+h5*Δ*Λ^2*E^5):=by
    rw[Finset.sum_const,dk,nsmul_eq_mul,
     show ((3:ℕ):EE)=e 3 by simp,<- af U,<- af X]
    congr 1;dsimp only[h6,h5];ring
lemma wa {E a:O} (hE:0<E) (b:0<a):∃d > (0:O),∀{l:O} (s:LS l) {c T:O} (f:SW Z V),energy (s.u 0)<=2*E->-l<=c->c<=T->T<=l->s.u c=(f:Q) -> (∫⁻ σ in Icc 0 (T-c),∫⁻ x:Z,e (‖q4 f σ x‖^10))<=e d -> qa s c T<=a:=by
 obtain ⟨p7,p5,hj⟩:=qY (q:=5) (r:=30/11) U U U;obtain ⟨pk,p4,M⟩:=qS (q₁:=5) (r₁:=30/11) (q₂:=5/2) (r₂:=30/7) U U U U U U U;obtain ⟨ha,hm,A⟩:=qS (q₁:=10) (r₁:=30/13) (q₂:=5/2) (r₂:=30/7) U U U U U U U;have w:(30/7:O)/(30/7-1)=30/23/\(5/2:O)/(5/2-1)=5/3/\(1:O)/(5/3)=3/5:=U;rw[w.1,w.2.1,w.2.2] at M A;set v:O:=(1/(20*pk))^(5/2:O);set K:O:=1024*3*20^10*((20*ha*p7)^10*(4*E)^5);have hK:0<K:=X;set c:O:=min (min v ((1/(2*K))^(1/3:O))) (2*a);have hq:0<c:=cv (cv X X) X;set f:O:=c/4096;refine ⟨f,X,λ {l} s {t₀ T} f₀ hEs ht₀_l ht₀T hTl hf₀ hfree=>?_⟩;have I:∀t∈Icc t₀ T,qa s t₀ t<=c->qa s t₀ t<=c/2:=λ t ht hle_δ=>by
  rcases eq_or_lt_of_le ht.1 with rfl | z
  ·unfold qa;simp only[Icc_self,ef,c8,cG,bD];positivity
  have hl:0<l:=(by linarith[ht.2]);have g:t₀∈Icc (-l) l:=⟨ht₀_l,by linarith[ht.2]⟩;have k:0<=qa s t₀ t:=iN λ _=>iN λ _=>X;have p8:energy (s.u t₀)<=2*E:=(by rw[v2 l hl s t₀ g];exact hEs);have h8:(2*energy (s.u t₀))^(1/2:O)<=(4*E)^(1/2:O):=az (by have:=vS s t₀;positivity) l0 U;set B:O:=20*ha*p7*(4*E)^(1/2:O)*(qa s t₀ t)^(2/5:O);have hn:0<=B:=X;have hz:∀j:J,∫⁻ d in Icc t₀ t,(∫⁻ x:Z,e (‖fderiv O (vL s t₀ f₀ d) x (W j 1)‖^(30/13:O)))^(13/3:O)<=e (B^10):=λ j=>(by refine wD v2 s ht₀_l z (ht.2.trans hTl) f₀ hf₀ j hn λ {h} hh=>?_;have h1:=vN v2 (q₁:=10) (r₁:=30/13) U U p5 p4 hm hj M A s ht₀_l z (ht.2.trans hTl) (hle_δ.trans ((ct _ _).trans (ct _ _))) j hh (xH s g f₀ hf₀ j hh);refine h1.trans (ai ?_);exact ax (aw h8 X) X);have h3:∫⁻ d in Icc t₀ t,∫⁻ x:Z,e (‖vL s t₀ f₀ d x‖^10)<=e (3*20^10*B^10):=by
   have he:∀d∈Icc t₀ t,∫⁻ x:Z,e (‖vL s t₀ f₀ d x‖^10)<=e (20^10)*∑j:J,(∫⁻ x:Z,e (‖fderiv O (vL s t₀ f₀ d) x (W j 1)‖^(30/13:O)))^(13/3:O):=λ d m=>(by obtain ⟨F,n⟩:=s.schwartz d ⟨by linarith[m.1],by linarith[m.2,ht.2]⟩;obtain ⟨h9,hb⟩:=ve f₀ (d-t₀);have p1:vL s t₀ f₀ d=((F-h9:SW Z V):Q):=(by ext x;unfold vL;rw[n,<- hb];rfl);rw[p1];exact H4E.vO (F-h9));have hx:∫⁻ d in Icc t₀ t,∫⁻ x:Z,e (‖vL s t₀ f₀ d x‖^10)<=e (20^10)*∑j:J,∫⁻ d in Icc t₀ t,(∫⁻ x:Z,e (‖fderiv O (vL s t₀ f₀ d) x (W j 1)‖^(30/13:O)))^(13/3:O):=by
    have h1:=bf (μ:=Y) cS (oF he);rw[b2 _ _ am] at h1;refine h1.trans (qj ?_ _);have hf:∀j:J,AM (λ d:O=>(∫⁻ x:Z,e (‖fderiv O (vL s t₀ f₀ d) x (W j 1)‖^(30/13:O)))^(13/3:O)) (vR (Icc t₀ t)):=λ j=>by
     have pc:CO (λ p:O × Z=>fderiv O (s.u p.1) p.2 (W j 1)) (Icc t₀ t ×ˢ univ):=(by have hU:UniqueDiffOn O (Icc (-l) l ×ˢ (univ:Set Z)):=(uniqueDiffOn_Icc l0).prod uniqueDiffOn_univ;have hk:=(ContinuousLinearMap.apply O V ((0:O),W j 1)).cn.cC (s.smooth.continuousOn_fderivWithin hU U);refine (hk.mono (Set.prod_mono (cZ ht₀_l (ht.2.trans hTl)) Subset.rfl)).congr λ p hp=>?_;have hv:p∈Icc (-l) l ×ˢ (univ:Set Z):=⟨⟨by linarith[hp.1.1],by linarith[hp.1.2,ht.2]⟩,trivial⟩;have hF:=(s.smooth.differentiableOn U p hv).hasFDerivWithinAt;have hg:HasFDerivWithinAt (λ y:Z=>(p.1,y)) (ContinuousLinearMap.inr O O Z) univ p.2:=((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).hasFDerivWithinAt;have pj:=hasFDerivWithinAt_univ.mp (hF.comp p.2 hg (λ y _=>show (p.1,y)∈Icc (-l) l ×ˢ (univ:Set Z) from ⟨hv.1,trivial⟩));have h0:HasFDerivAt (s.u p.1) _ p.2:=pj;rw[h0.fderiv];rfl);have pb:Continuous (λ p:O × Z=>q8 f₀ j (p.1-t₀) p.2):=(vg f₀ j).comp ((dq.sub H).prodMk dr);have hS:Ms (Icc t₀ t ×ˢ (univ:Set Z)):=cS.prod cY;have h5:Mb (λ p:O × Z=>if p.1∈Icc t₀ t then e (‖fderiv O (s.u p.1) p.2 (W j 1)-q8 f₀ j (p.1-t₀) p.2‖^(30/13:O)) else 0):=by
      refine dp hS ?_ ?_
      ·have ph:(Icc t₀ t ×ˢ (univ:Set Z)).domRestrict (λ p:O × Z=>if p.1∈Icc t₀ t then e (‖fderiv O (s.u p.1) p.2 (W j 1)-q8 f₀ j (p.1-t₀) p.2‖^(30/13:O)) else 0)=(Icc t₀ t ×ˢ (univ:Set Z)).domRestrict (λ p:O × Z=>e (‖fderiv O (s.u p.1) p.2 (W j 1)-q8 f₀ j (p.1-t₀) p.2‖^(30/13:O))):=by
        ext ⟨p,hp⟩;exact cH hp.1
       rw[ph];exact (continuousOn_iff_continuous_restrict.mp (al.cC ((pc.sub pb.cO).norm.rpow_const λ _ _=>Or.inr U))).measurable
      ·have pf:((Icc t₀ t ×ˢ (univ:Set Z))ᶜ).domRestrict (λ p:O × Z=>if p.1∈Icc t₀ t then e (‖fderiv O (s.u p.1) p.2 (W j 1)-q8 f₀ j (p.1-t₀) p.2‖^(30/13:O)) else 0)=λ _=>0:=by
        ext ⟨p,hp⟩;exact cJ (λ h=>hp ⟨h,trivial⟩)
       rw[pf];exact mC
     refine ((h5.lintegral_prod_right' (ν:=Y)).pC (13/3:O)).aE.congr ?_;filter_upwards[d8 cS]with d m;congr 1;refine b5 λ x=>?_;simp only[cH m];obtain ⟨F,n⟩:=s.schwartz d ⟨by linarith[m.1],by linarith[m.2,ht.2]⟩;have p2:DA O (s.u d) x:=by rw[n];exact (F.smooth ⊤).df (by simp) x
     have p3:DA O (q4 f₀ (d-t₀)) x:=(v5 f₀ (d-t₀)).df U x;have pa:fderiv O (vL s t₀ f₀ d) x (W j 1)=fderiv O (s.u d) x (W j 1)-q8 f₀ j (d-t₀) x:=(by unfold vL;rw[eC p2 p3];simp only[ContinuousLinearMap.sub_apply,w6]);rw[pa]
    rw[lintegral_finset_sum' fU λ j _=>hf j]
   refine hx.trans ((qj (db λ j _=>hz j) _).trans_eq ?_);rw[Finset.sum_const,dk,nsmul_eq_mul,show ((3:ℕ):EE)=e 3 by simp,<- af U,<- af X]
   congr 1;ring
  have R:∫⁻ d in Icc t₀ t,∫⁻ x:Z,e (‖q4 f₀ (d-t₀) x‖^10)<=e f:=(by have hu:=qN t₀ (t-t₀) (λ d=>∫⁻ x:Z,e (‖q4 f₀ (d-t₀) x‖^10));rw[cL] at hu;rw[hu];have h7:∫⁻ σ in Icc 0 (t-t₀),∫⁻ x:Z,e (‖q4 f₀ (t₀+σ - t₀) x‖^10)=∫⁻ σ in Icc 0 (t-t₀),∫⁻ x:Z,e (‖q4 f₀ σ x‖^10):=b5 λ σ=>(by simp only[cP]);rw[h7];exact (b4 (cZ ch (sub_le_sub_right ht.2 t₀))).trans hfree);have S:e (qa s t₀ t)=∫⁻ d in Icc t₀ t,∫⁻ x:Z,e (‖s.u d x‖^10):=(by unfold qa;rw[av (s.L10_loc.mono_set (cZ ht₀_l (ht.2.trans hTl))) (aA _ λ _=>iN λ _=>X)];refine bg cS λ d m=>?_;obtain ⟨F,n⟩:=s.schwartz d ⟨by linarith[m.1],by linarith[m.2,ht.2]⟩;rw[n,av (H4E.q3 F 10 U) (aA _ λ _=>X)]);have h4:e (qa s t₀ t)<=e (1024*f+K*(qa s t₀ t)^4):=by
   rw[S];have he:∀d∈Icc t₀ t,∫⁻ x:Z,e (‖s.u d x‖^10)<=(e 1024*∫⁻ x:Z,e (‖q4 f₀ (d-t₀) x‖^10)) +(e 1024*∫⁻ x:Z,e (‖vL s t₀ f₀ d x‖^10)):=λ d m=>by
    rw[<- b2 _ _ am,<- b2 _ _ am,<- eH (by
      have hc:=(v5 f₀ (d-t₀)).cn;exact (al.comp (hc.norm.pow 10)).measurable.aE.const_mul _)]
    refine b7 λ x=>?_;rw[<- af U,<- af U,<- ag X X];refine ai ?_;have hs:‖s.u d x‖<=‖q4 f₀ (d-t₀) x‖+‖vL s t₀ f₀ d x‖:=(by unfold vL;have:=bL (q4 f₀ (d-t₀) x) (s.u d x-q4 f₀ (d-t₀) x);rwa[cL] at this);have hp:=(ay (P _) hs 10).trans (xA (P _) (P _));linarith
   have hi:AM (λ d:O=>e 1024*∫⁻ x:Z,e (‖q4 f₀ (d-t₀) x‖^10)) (vR (Icc t₀ t)):=(by have hc:Continuous (λ p:O × Z=>e (‖q4 f₀ (p.1-t₀) p.2‖^10)):=al.comp (((qQ f₀).comp ((dq.sub H).prodMk dr)).norm.pow 10);exact (hc.measurable.lintegral_prod_right').aE.const_mul _);have h1:∫⁻ d in Icc t₀ t,∫⁻ x:Z,e (‖s.u d x‖^10)<=(e 1024*∫⁻ d in Icc t₀ t,∫⁻ x:Z,e (‖q4 f₀ (d-t₀) x‖^10)) +(e 1024*∫⁻ d in Icc t₀ t,∫⁻ x:Z,e (‖vL s t₀ f₀ d x‖^10)):=(bf cS (oF he)).trans_eq (by rw[eH hi,b2 _ _ am,b2 _ _ am]);refine h1.trans ((bJ (qj R _) (qj h3 _)).trans_eq ?_);rw[<- af U,<- af U,<- ag X X];congr 1;have p6:1024*(3*20^10*B^10)=K*(qa s t₀ t)^4:=by
    dsimp only[B,K];rw[mP,mP,<- aC ((4*E)^(1/2:O)) 10,<- aB X,
     show (1/2:O)*((10:ℕ):O)=((5:ℕ):O) by norm_num,aC,
     <- aC ((qa s t₀ t)^(2/5:O)) 10,<- aB k,
     show (2/5:O)*((10:ℕ):O)=((4:ℕ):O) by norm_num,aC]
    ring
   rw[p6]
  have hr:=(aj X).mp h4;have pe:K*c^3<=1/2:=by
   have h1:=ay hq.le ((ct _ _).trans (cu v ((1/(2*K))^(1/3:O)))) 3;rw[<- aC ((1/(2*K))^(1/3:O)) 3,<- aB X,
    show (1/3:O)*((3:ℕ):O)=1 by norm_num,aF] at h1
   have h2:=aw h1 hK.le;have p1:K*(1/(2*K))=1/2:=(by field_simp[hK.ne']);linarith
  have pn:K*(qa s t₀ t)^4<=(1/2)*qa s t₀ t:=(by have h1:(qa s t₀ t)^4=(qa s t₀ t)^3*qa s t₀ t:=R0;rw[h1,<- dQ];exact ax ((aw (ay k hle_δ 3) hK.le).trans pe) k);have pg:1024*f=c/4:=(by dsimp only[f];ring);linarith
 have C:qa s t₀ T<=c/2:=by
  by_contra hgt
  push Not at hgt;have N:CO (λ t=>qa s t₀ t) (Icc t₀ T):=vV s ht₀_l ht₀T hTl;have hy:qa s t₀ t₀=0:=(by unfold qa;simp only[Icc_self,ef,c8,cG,bD]);set y:O:=min ((3/4:O)*c) (qa s t₀ T);have p9:c/2<y:=cv l0 hgt;have hw:y∈Icc (qa s t₀ t₀) (qa s t₀ T):=by rw[hy];exact ⟨l0,cu _ _⟩
  obtain ⟨ho,hd,pl⟩:=intermediate_value_Icc ht₀T N hw;have pm:=I ho hd (by linarith[ct ((3/4:O)*c) (qa s t₀ T)]);linarith
 have h6:c/2<=a:=(by have:=cu (min v ((1/(2*K))^(1/3:O))) (2*a);linarith);exact C.trans h6
lemma wZ (g:ℕ->Q) (c:∀k,AS (g k) Y) (d:∀k,D (λ a:Z=>‖a‖^2*‖g k a‖^2) Y) (b:∀ε > (0:O),∃K₀:ℕ,∀j ≥ K₀,∀k ≥ K₀,∫ a:Z,‖a‖^2*‖g j a-g k a‖^2<=ε):∃u:Q,(AS u Y/\D (λ a:Z=>‖a‖^2*‖u a‖^2) Y)/\∀ε > (0:O),∃K₀:ℕ,∀k ≥ K₀,∫ a:Z,‖a‖^2*‖g k a-u a‖^2<=ε:=by
 let w:ℕ->Q:=λ k a=>((‖a‖:O):V)*g k a;have h:∀k,MemLp (w k) 2 Y:=λ k=>(bk ((bR.comp cN).aM.mul (c k))).mpr ((d k).congr (aA _ λ a=>by simp only[w,Pi.mul_apply,eE,nM,bO,rNN' (P a),mP]))
 let W:ℕ -> L2R3:=λ k=>(h k).toLp (w k);have x:∀j k:ℕ,‖W j-W k‖^2=∫ a:Z,‖a‖^2*‖g j a-g k a‖^2:=λ j k=>(by rw[<- H4E.qD (W j-W k)];refine bq ?_;filter_upwards[ei (W j) (W k),(h j).coeFn_toLp,(h k).coeFn_toLp]with a t S M;rw[t,dy,S,M];dsimp only[w];rw[<- mul_sub,nM,bO,rNN' (P a),mP]);have p:CauchySeq W:=(by rw[Metric.cauchySeq_iff];intro ε F;obtain ⟨K₀,q⟩:=b (ε^2/4) X;refine ⟨K₀,λ j S k M=>?_⟩;rw[cR];have I:‖W j-W k‖^2<ε^2:=(by rw[x j k];exact (q j S k M).trans_lt (by nlinarith));nlinarith[P (W j-W k)]);obtain ⟨f,v⟩:=cauchySeq_tendsto_of_complete p;let m:Q:=λ a=>if ‖a‖=0 then 0 else (((‖a‖:O):V))⁻¹;have n:Mb m:=(by refine Measurable.ite (measurableSet_eq_fun cN.measurable mC) mC ((bR.comp cN).measurable.inv));let u:Q:=λ a=>m a*(f:Q) a;have s:AS u Y:=n.aM.mul (lA f);have A:∀ᵐ a:Z ∂Y,a≠0:=(by rw[ae_iff];simp only[not_not,Set.setOf_eq_eq_singleton];exact measure_singleton (0:Z));have r:∀ᵐ a:Z ∂Y,((‖a‖:O):V)*u a=(f:Q) a:=(by filter_upwards[A]with a z;have hn:‖a‖≠0:=norm_ne_zero_iff.mpr z;dsimp only[u,m];rw[cJ hn,<- dQ,mIC (cNZ.mpr hn),dX]);have y:D (λ a:Z=>‖a‖^2*‖u a‖^2) Y:=(by have E:=(bk (lA f)).mp (bl f);refine E.congr ?_;filter_upwards[r]with a z;rw[<- z,nM,bO,rNN' (P a),mP]);refine ⟨u,⟨s,y⟩,λ ε F=>?_⟩;rw[Metric.tendsto_atTop] at v;obtain ⟨K₀,q⟩:=v (ε^(1/2:O)) X;refine ⟨K₀,λ k M=>?_⟩;have C:‖W k-f‖<ε^(1/2:O):=(by simpa only[cR] using q k M);have I:‖W k-f‖^2<=ε:=by
  have h1:=ay (P _) C.le 2;rwa[<- aC (ε^(1/2:O)) 2,<- aB F.le,
   show (1/2:O)*((2:ℕ):O)=1 by norm_num,aF] at h1
 have T:∫ a:Z,‖a‖^2*‖g k a-u a‖^2=‖W k-f‖^2:=(by rw[<- H4E.qD (W k-f)];refine bq ?_;filter_upwards[ei (W k) f,(h k).coeFn_toLp,r]with a t R N;rw[t,dy,R,<- N];dsimp only[w];rw[<- mul_sub,nM,bO,rNN' (P a),mP]);rw[T];exact I
lemma xf {d b c:Q} (g:D (λ a:Z=>‖a‖^2*‖d a-b a‖^2) Y) (f:D (λ a:Z=>‖a‖^2*‖b a-c a‖^2) Y) (h:D (λ a:Z=>‖a‖^2*‖d a-c a‖^2) Y):∫ a:Z,‖a‖^2*‖d a-c a‖^2<=(2*∫ a:Z,‖a‖^2*‖d a-b a‖^2)+(2*∫ a:Z,‖a‖^2*‖b a-c a‖^2):=by rw[<- bz,<- bz,<- bA (g.const_mul 2) (f.const_mul 2)];refine br h ((g.const_mul 2).add (f.const_mul 2)) λ a=>?_;have j:‖d a-c a‖<=‖d a-b a‖+‖b a-c a‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _;have k:‖d a-c a‖^2<=2*‖d a-b a‖^2+2*‖b a-c a‖^2:=(by nlinarith[sN (‖d a-b a‖-‖b a-c a‖),ay (P _) j 2]);have hm:=aw k (sN ‖a‖);linarith
lemma qP {b a:Q} (f:AS b Y) (d:AS a Y) (h:D (λ c:Z=>‖c‖^2*‖b c‖^2) Y) (g:D (λ c:Z=>‖c‖^2*‖a c‖^2) Y):D (λ c:Z=>‖c‖^2*‖b c-a c‖^2) Y:=by refine ((h.const_mul 2).add (g.const_mul 2)).mono' ((cN.pow 2).aM.mul ((f.sub d).norm.pow 2)) (aA _ λ c=>?_);rw[rNN' X];have j:‖b c-a c‖<=‖b c‖+‖a c‖:=bM _ _;have k:‖b c-a c‖^2<=2*‖b c‖^2+2*‖a c‖^2:=(by nlinarith[sN (‖b c‖-‖a c‖),ay (P _) j 2]);have hm:=aw k (sN ‖c‖);rw[dx];linarith
set_option maxHeartbeats 800000 in
theorem y9:OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2:=by
 unfold OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2;intro R3' e' M' E m2 c_cut δ hE hK₁ hc_cut hδ R hR nn pw l τ b s N m4 hk pz ux;dsimp only[R3',e',M',nn] at m4 hk pz ux ⊢;let ze:(Q)->O->O->Prop:=λ g Nt η=>∃x:Z,(∫ y in {y | R η/Nt<=‖y-x‖},((1/2)*(∑j,‖fderiv O g y (W j (1:O))‖^2)+(1/6)*‖g y‖^6)<=η)/\(∫ n in {n | ‖n‖<=Nt/R η\/R η*Nt<=‖n‖},‖n‖^2*‖fourier g n‖^2<=η);have pj:∀k,0<l k:=λ k=>(hk k).1;have hb:∀k,-(l k)<=τ k:=λ k=>(hk k).2.1;have hc:∀k,0<b k:=λ k=>(hk k).2.2.1;have h5:∀k,τ k+b k<=l k:=λ k=>(hk k).2.2.2.1;have hm:∀k,CO (N k) (Icc 0 (b k)):=λ k=>(hk k).2.2.2.2.1;have C:∀k,∀t∈Icc 0 (b k),1<=N k t:=λ k=>(hk k).2.2.2.2.2.1;have uy:∀k,(4/5)*E<=energy ((s k).u 0):=λ k=>(hk k).2.2.2.2.2.2.2.1;have px:∀k,energy ((s k).u 0)<=(6/5)*E:=λ k=>(hk k).2.2.2.2.2.2.2.2.1;have m7:∀k:ℕ,((k:O)+1)<=∫ t in Icc 0 (b k),N k t^2:=λ k=>(hk k).2.2.2.2.2.2.2.2.2.1;have ue:∀k:ℕ,∫ t in Icc 0 (b k),(N k t)⁻¹<=m2:=λ k=>(hk k).2.2.2.2.2.2.2.2.2.2.1;have p1:∀k:ℕ,∀η ≥ (((k:O)+1))⁻¹,∀t∈Icc 0 (b k),ze ((s k).u (τ k+t)) (N k t) η:=λ k=>(hk k).2.2.2.2.2.2.2.2.2.2.2;have py:∀k,energy ((s k).u 0)<=2*E:=λ k=>by linarith[px k]
 have h6:∀k {t:O},t∈Icc 0 (b k) -> AS (fourier ((s k).u (τ k+t))) Y/\D (λ n:Z=>‖n‖^2*‖fourier ((s k).u (τ k+t)) n‖^2) Y:=λ k {t} I=>(by obtain ⟨ft,nd⟩:=(s k).schwartz (τ k+t) ⟨by linarith[hb k,I.1],by linarith[h5 k,I.2]⟩;rw[nd];refine ⟨?_,vq ft⟩;rw[<- dG];exact (fourier ft).cn.aM);set h9:O:=min ((2/5:O)*E) ((E/(10000:O))^(1/3:O))/(4*pI^2);have m0:0<h9:=(by dsimp only[h9];exact cf (cv X X) X);have ud:∀k {t:O},t∈Icc 0 (b k) -> h9<=∫ n:Z,‖n‖^2*‖fourier ((s k).u (τ k+t)) n‖^2:=λ k {t} I=>(by have uw:τ k+t∈Icc (-(l k)) (l k):=⟨by linarith[hb k,I.1],by linarith[h5 k,I.2]⟩;obtain ⟨ft,nd⟩:=(s k).schwartz (τ k+t) uw;have zz:(4/5:O)*E<=energy (ft:Q):=(by rw[<- nd,v2 (l k) (pj k) (s k) (τ k+t) uw];exact uy k);have hlb:=x9 hE ft zz;have hpl:=v9 ft;rw[nd,div_le_iff₀' (X: (0:O)<4*pI^2)];linarith);set hf:O:=h9/8;have pf:0<hf:=X;set v:O:=R hf;have mv:1<=v:=hR hf pf;set p4:ℕ:=a8 (hf⁻¹);have nk:∀k ≥ p4,((k+1:O))⁻¹<=hf:=λ k f=>(by have h1:hf⁻¹<=(k:O):=(Nat.le_ceil _).trans (Nat.cast_le.mpr f);have h2:hf⁻¹<=(k:O)+1:=K;have h3:(0:O)<(k:O)+1:=X;rw[inv_le_iff_one_le_mul₀ h3];have h4:=aw h2 pf.le;rw[mIC pf.ne'] at h4;linarith);have hg:∀k ≥ p4,∀t∈Icc 0 (b k),∫ n in {n:Z | ‖n‖<=N k t/v\/v*N k t<=‖n‖},‖n‖^2*‖fourier ((s k).u (τ k+t)) n‖^2<=h9/8:=λ k f t I=>(p1 k hf (nk k f) t I).choose_spec.2;let r:Set O:=
  {T:O | 0<=T/\∃hu:O,0<=hu/\∃z:ℕ,∀k ≥ z,T<=b k/\qa (s k) (τ k) (τ k+T)<=hu}
 have pn:(0:O)∈r:=(by refine ⟨ch,0,ch,0,λ k _=>⟨(hc k).le,?_⟩⟩;unfold qa;rw[dU];simp only[Icc_self,ef,c8,cG,bD,ch]);have hh:∀{T t:O},T∈r->0<=t->t<=T->t∈r:=λ {T t} hT ht0 htT=>(by obtain ⟨_,hu,hM,z,F⟩:=hT;refine ⟨ht0,hu,hM,z,λ k f=>⟨htT.trans (F k f).1,?_⟩⟩;have p6:Icc (τ k) (τ k+t) ⊆ Icc (τ k) (τ k+T):=cZ ch K;have zv:iO (λ σ=>∫ x:Z,‖(s k).u σ x‖^10) (Icc (τ k) (τ k+T)) Y:=(s k).L10_loc.mono_set (cZ (hb k) (by linarith[(F k f).1,h5 k]));exact (bw zv (aA _ λ _=>iN λ _=>X) p6.eventuallyLE).trans (F k f).2);have hi:∀T∈r,∀ε > (0:O),∃z:ℕ,∀j ≥ z,∀k ≥ z,T<=b j/\T<=b k/\∀t∈Icc 0 T,∫ n:Z,‖n‖^2*‖fourier ((s j).u (τ j+t)) n-fourier ((s k).u (τ k+t)) n‖^2<=ε:=by
  intro T hT ε pg;obtain ⟨ni,hu,hM,K_T,nw⟩:=hT;obtain ⟨pe,hηp,C_p,hCp,z2⟩:=xB hE;set pp:ℕ:=a8 (hu/(pe/2048));have zb:hu<=((pp+1:ℕ):O)*(pe/2048):=(by have h1:hu/(pe/2048)<=(pp:O):=Nat.le_ceil _;have h2:=ax h1 (X: (0:O)<=pe/2048);rw[div_mul_cancel₀ _ X] at h2;have h3:(pp:O)*(pe/2048)<=((pp+1:ℕ):O)*(pe/2048):=ax (by push_cast;linarith) X;exact h2.trans h3);set u3:O:=min ((pe/2048)^(1/10:O)/(C_p+1)^(pp+1)) (ε^(1/2:O)/(C_p+1)^(pp+1));have nf:0<u3:=cv X X;set η:O:=u3^2;obtain ⟨A,nv⟩:=pz (η/4) X;refine ⟨max K_T A,λ j hj k f=>?_⟩;have z5:=nw j (cp hj);have zt:=nw k (cp f);refine ⟨z5.1,zt.1,?_⟩;have z6:∫ n:Z,‖n‖^2*‖fourier ((s j).u (τ j)) n-fourier ((s k).u (τ k)) n‖^2<=η:=(by have p3:=h6 j ⟨ch,(hc j).le⟩;have p2:=h6 k ⟨ch,(hc k).le⟩;rw[dU] at p3 p2;have no:=xf (qP p3.1 m4.1 p3.2 m4.2) (qP m4.1 p2.1 m4.2 p2.2) (qP p3.1 p2.1 p3.2 p2.2);have zk:∫ n:Z,‖n‖^2*‖pw n-fourier ((s k).u (τ k)) n‖^2=∫ n:Z,‖n‖^2*‖fourier ((s k).u (τ k)) n-pw n‖^2:=bq (aA _ λ n=>by dsimp only;rw[norm_sub_rev]);rw[zk] at no;linarith[nv j (cq hj),nv k (cq f)]);have pt:(∫ n:Z,‖n‖^2*‖fourier ((s j).u (τ j+0)) n-fourier ((s k).u (τ k+0)) n‖^2)^(1/2:O)<=u3:=by
   rw[dU,dU];have h1:=az (iN λ _=>X) z6 (U: (0:O)<=1/2);dsimp only[η] at h1;rwa[<- aC u3 2,<- aB nf.le,
    show ((2:ℕ):O)*(1/2:O)=1 by norm_num,aF] at h1
  have zn:=(z2 pp (s j) (s k) (τ₁:=τ j) (τ₂:=τ k) (a:=0) (b:=T) (py j) (py k) (by linarith[hb j]) ni (by linarith[z5.1,h5 j]) (by linarith[hb k]) (by linarith[zt.1,h5 k]) (by rw[dU];exact z5.2.trans zb) (pt.trans (ct _ _))).2;intro t I;have hrt:=(zn t I).trans ((aw (pt.trans (cu _ _)) X).trans_eq (by
   rw[mul_div_cancel₀ _ X]))
  have zl:=ay (c7 (iN λ _=>X) _) hrt 2;rw[<- aC (_^(1/2:O)) 2,<- aB (iN λ _=>X),
   show (1/2:O)*((2:ℕ):O)=1 by norm_num,aF,
   <- aC (ε^(1/2:O)) 2,<- aB pg.le,
   show (1/2:O)*((2:ℕ):O)=1 by norm_num,aF] at zl
  exact zl
 have ph:∀t:O,t∈r -> ∃u:Q,(AS u Y/\D (λ n:Z=>‖n‖^2*‖u n‖^2) Y)/\∀ε > (0:O),∃z:ℕ,∀k ≥ z,t<=b k/\∫ n:Z,‖n‖^2*‖fourier ((s k).u (τ k+t)) n-u n‖^2<=ε:=λ t I=>(by have ⟨ht0,_,_,ho,pu⟩:=I;let g:ℕ->Q:=λ k=>fourier ((s (k+ho)).u (τ (k+ho)+t));have hgm:∀k,AS (g k) Y:=λ k=>(h6 (k+ho) ⟨ht0,(pu (k+ho) (Nat.le_add_left _ _)).1⟩).1;have hgi:∀k,D (λ n:Z=>‖n‖^2*‖g k n‖^2) Y:=λ k=>(h6 (k+ho) ⟨ht0,(pu (k+ho) (Nat.le_add_left _ _)).1⟩).2;have hgc:∀ε > (0:O),∃z:ℕ,∀j ≥ z,∀k ≥ z,∫ n:Z,‖n‖^2*‖g j n-g k n‖^2<=ε:=λ ε pg=>(by obtain ⟨z,F⟩:=hi t I ε pg;refine ⟨z,λ j hj k f=>(F (j+ho) (by omega) (k+ho) (by omega)).2.2 t ⟨ht0,ch⟩⟩);obtain ⟨u,huM,n8⟩:=wZ g hgm hgi hgc;refine ⟨u,huM,λ ε pg=>?_⟩;obtain ⟨z,F⟩:=n8 ε pg;refine ⟨z+ho,λ k f=>⟨(pu k (by omega)).1,?_⟩⟩;have h1:=F (k-ho) (by omega);dsimp only[g] at h1;rwa[Nat.sub_add_cancel (by omega)] at h1)
 classical
 let hw:O->Q:=λ t=>if t=0 then pw else if I:t∈r then (ph t I).choose else 0;have hp:∀t:O,AS (hw t) Y/\D (λ n:Z=>‖n‖^2*‖hw t n‖^2) Y:=λ t=>by
  dsimp only[hw];split_ifs with h0 I
  ·exact m4
  ·exact (ph t I).choose_spec.1
  ·exact ⟨aestronglyMeasurable_const,by simp only[dz,nZ,dT (U: 2≠0),dZ];exact integrable_zero _ _ _⟩
 have mf:hw 0=pw:=(by dsimp only[hw];rw[cH rfl]);have m3:∀t∈r,∀ε > (0:O),∃z:ℕ,∀k ≥ z,t<=b k/\∫ n:Z,‖n‖^2*‖fourier ((s k).u (τ k+t)) n-hw t n‖^2<=ε:=λ t I ε pg=>by
  dsimp only[hw]
  by_cases h0:t=0
  ·subst h0;rw[cH rfl]
   obtain ⟨z,F⟩:=pz ε pg;refine ⟨z,λ k f=>⟨(hc k).le,?_⟩⟩;rw[dU];exact F k f
  ·rw[cJ h0,dif_pos I];exact (ph t I).choose_spec.2 ε pg
 have uh:∀T∈r,∀ε > (0:O),∃z:ℕ,∀k ≥ z,T<=b k/\∀t∈Icc 0 T,∫ n:Z,‖n‖^2*‖fourier ((s k).u (τ k+t)) n-hw t n‖^2<=ε:=(by intro T hT ε pg;obtain ⟨zf,mz⟩:=hi T hT (ε/4) X;refine ⟨zf,λ k f=>⟨(mz k f k f).1,λ t I=>?_⟩⟩;have hq:t∈r:=hh hT I.1 I.2;obtain ⟨ho,pu⟩:=m3 t hq (ε/4) X;let j:ℕ:=max zf ho;have zu:zf<=j:=cm _ _;have nu:ho<=j:=co _ _;have p2:=h6 k ⟨I.1,I.2.trans (mz k f k f).1⟩;have p3:=h6 j ⟨I.1,(pu j nu).1⟩;have no:=xf (qP p2.1 p3.1 p2.2 p3.2) (qP p3.1 (hp t).1 p3.2 (hp t).2) (qP p2.1 (hp t).1 p2.2 (hp t).2);have h1:=(mz k f j zu).2.2 t I;have h2:=(pu j nu).2;linarith);have hx:∀T∈r,∃A ≥ p4,∀j ≥ A,∀k ≥ A,T<=b j/\T<=b k/\∀t∈Icc 0 T,N j t/v^2<=N k t/\N k t<=v^2*N j t:=(by intro T hT;obtain ⟨z,F⟩:=hi T hT (h9/8) X;refine ⟨max z p4,co _ _,λ j hj k f=>?_⟩;have mn:=F j (cp hj) k (cp f);refine ⟨mn.1,mn.2.1,λ t I=>?_⟩;have na:t∈Icc 0 (b j):=⟨I.1,I.2.trans mn.1⟩;have nz:t∈Icc 0 (b k):=⟨I.1,I.2.trans mn.2.1⟩;have p3:=h6 j na;have p2:=h6 k nz;exact vv mv m0 (by linarith[C j t na]) (by linarith[C k t nz]) p3.1 p2.1 p3.2 p2.2 (ud j na) (hg j (cq hj) t na) (hg k (cq f) t nz) (mn.2.2 t I));have us:∀M:O,∃t∈r,∃z:ℕ,∀k ≥ z,t<=b k/\M<=N k t:=by
  intro M_in
  by_contra hno
  push Not at hno;set M:O:=max M_in 1;have hM1:1<=M:=co _ _;set hd:O:=v^2*M;have ut:0<hd:=X;have u1:∀t∈r,∃ho:ℕ,∀k ≥ ho,t<=b k/\N k t<=hd:=λ t I=>(by obtain ⟨A,_,pm⟩:=hx t I;obtain ⟨j,hj,zo⟩:=hno t I A;have z0:t<=b j:=(pm j hj j hj).1;have nj:N j t<M:=lT (zo z0) (cm _ _);refine ⟨A,λ k f=>⟨(pm j hj k f).2.1,?_⟩⟩;have uz:=((pm j hj k f).2.2 t ⟨I.1,ch⟩).2;have:v^2*N j t<=v^2*M:=aw nj.le (sN v);linarith)
  by_cases hbdd:BddAbove r
  ·
   set q:O:=sSup r;have hT_nn:0<=q:=le_csSup hbdd pn;obtain ⟨uj,n7,ps,zd,mb⟩:=xj hE;set h7:O:=min uj ((h9/(8*ps*E))^(5/4:O));have p5:0<h7:=cv n7 X;have ul:h7<=uj:=ct _ _;have mc:ps*E*h7^(4/5:O)<=h9/8:=by
    have h1:=az p5.le (cu uj ((h9/(8*ps*E))^(5/4:O))) (U: (0:O)<=4/5);rw[<- aB X,show (5/4:O)*(4/5)=1 by norm_num,aF] at h1
    have h2:=aw h1 (X: 0<=ps*E);have ug:ps*E*(h9/(8*ps*E))=h9/8:=(by field_simp[zd.ne',hE.ne']);linarith
   obtain ⟨h8,zh,uo⟩:=wa hE p5;obtain ⟨u6,nm,pr,nl,ma⟩:=xn hE;set w:O:=(h8/(2*u6))^(1/5:O);have hl:0<w:=X;have hC1_bd:u6*w^5<=h8/2:=by
    dsimp only[w];rw[<- aC _ 5,<- aB X,
     show (1/5:O)*((5:ℕ):O)=1 by norm_num,aF]
    have ug:u6*(h8/(2*u6))=h8/2:=(by field_simp[nm.ne']);linarith
   set Λ:O:=R w*hd;have u9:0<Λ:=mul_pos (by linarith[hR w hl]) ut;set Δ:O:=h8/(2*pr*Λ^2*E^5);have me:0<Δ:=X;have hC2_bd:pr*Δ*Λ^2*E^5<=h8/2:=(by dsimp only[Δ];have hden:(2*pr*Λ^2*E^5:O)≠0:=X;have ug:pr*(h8/(2*pr*Λ^2*E^5))*Λ^2*E^5=h8/2:=(by field_simp[nl.ne',u9.ne',hE.ne']);linarith);set u4:ℕ:=a8 (w⁻¹);have n1:∀k ≥ u4,((k+1:O))⁻¹<=w:=λ k f=>(by have h1:w⁻¹<=(k:O)+1:=(by linarith[Nat.le_ceil (w⁻¹),(Nat.cast_le (α:=O)).mpr f]);rw[inv_le_iff_one_le_mul₀ X];have h2:=aw h1 hl.le;rw[mIC hl.ne'] at h2;linarith);obtain ⟨d,S,nq⟩:=exists_lt_of_lt_csSup ⟨0,pn⟩ (K: q - Δ/2<q);have np:d<=q:=le_csSup hbdd S;have ⟨ht_near_0,M_near,hM_near,K_near,hK_near⟩:=S;obtain ⟨ny,n3⟩:=u1 d S;obtain ⟨A,zx,pm⟩:=hx d S;set pa:O:=v^2*hd;have zi:0<pa:=X;set uu:ℕ:=max A (max K_near (max ny (max u4 p4)));have um:∀k ≥ uu,
     let po:=min (b k) (q+Δ/2)
     d<=po/\qa (s k) (τ k+d) (τ k+po)<=h7/\∀t∈Icc 0 po,N k t<=pa:=by
    intro k f po;have zs:A<=k:=cp f;have ml:K_near<=k:=cp (cq f);have nt:ny<=k:=cp (cq (cq f));have zr:u4<=k:=cp (cq (cq (cq f)));have nr:p4<=k:=cq (cq (cq (cq f)));have ha:d<=b k:=(hK_near k ml).1;have m5:d<=po:=le_min ha K;have ui:po-d<=Δ:=by linarith[cu (b k) (q+Δ/2)]
    have he:po<=b k:=ct _ _;have ua:τ k+d∈Icc (-(l k)) (l k):=⟨by linarith[hb k],by linarith[h5 k,ha]⟩;obtain ⟨pv,up⟩:=(s k).schwartz (τ k+d) ua;have uf:(∑j:J,∫ x:Z,‖fderiv O (pv:Q) x (W j (1:O))‖^2)<=3*E:=(by have h1:=xb (pj k) (s k) ua;rw[up] at h1;linarith[px k]);have ub:∫ n in {n:Z | Λ<‖n‖},‖n‖^2*‖fourier (pv:Q) n‖^2<=w:=(by have uv:=(p1 k w (n1 k zr) d ⟨ht_near_0,ha⟩).choose_spec.2;rw[up] at uv;have p6:{n:Z | Λ<‖n‖} ⊆ {n:Z | ‖n‖<=N k d/R w\/R w*N k d<=‖n‖}:=(by intro n hξ;right;have pc:N k d<=hd:=(n3 k nt).2;have mj:R w*N k d<=R w*hd:=aw pc (by linarith[hR w hl]);exact mj.trans (le_of_lt hξ));exact (bw (vq pv).iO (aA _ λ _=>X) p6.eventuallyLE).trans uv);have nc:∫⁻ σ in Icc 0 ((τ k+po)-(τ k+d)),∫⁻ x:Z,e (‖q4 pv σ x‖^10)<=e h8:=by
     rw[show (τ k+po)-(τ k+d)=po-d by ring]
     refine (b4 (cZ ch ui)).trans ?_;exact (ma u9 hl me pv uf ub).trans (ai K)
    have hv:qa (s k) (τ k+d) (τ k+po)<=h7:=uo (s k) pv (py k) (by linarith[hb k]) K (by linarith[h5 k,he]) up nc;refine ⟨m5,hv,λ t I=>?_⟩
    by_cases ht_le:t<=d
    ·
     obtain ⟨ho,zc⟩:=u1 t (hh S I.1 ht_le);let j:ℕ:=max A ho;have uz:=((pm j (cm _ _) k zs).2.2 t ⟨I.1,ht_le⟩).2;have z9:=(zc j (co _ _)).2;have:v^2*N j t<=v^2*hd:=aw z9 (sN v);linarith
    ·
     push Not at ht_le;have ng:=mb (s k) (py k) (by linarith[hb k]) K (by linarith[h5 k,he]) (hv.trans ul) (τ k+t) ⟨K,by linarith[I.2]⟩;have uq:∫ n:Z,‖n‖^2 *‖q5 (t-d) n*fourier ((s k).u (τ k+d)) n-fourier ((s k).u (τ k+t)) n‖^2<=h9/8:=by
      have ug:∀n:Z,‖q5 (t-d) n*fourier ((s k).u (τ k+d)) n-fourier ((s k).u (τ k+t)) n‖=‖fourier ((s k).u (τ k+t)) n-q5 ((τ k+t)-(τ k+d)) n*fourier ((s k).u (τ k+d)) n‖:=λ n=>(by rw[show (τ k+t)-(τ k+d)=t-d by ring,norm_sub_rev])
      simp_rw[ug];have z1:=az (iN λ _=>iN λ _=>X) hv (U: (0:O)<=4/5);exact ng.trans ((aw z1 (X: 0<=ps*E)).trans mc)
     let p9:Q:=λ n=>q5 (t-d) n*fourier ((s k).u (τ k+d)) n;have m6:∀n:Z,‖q5 (t-d) n‖=1:=qg (t-d);have hz:∀n:Z,‖p9 n‖=‖fourier ((s k).u (τ k+d)) n‖:=λ n=>(by dsimp only[p9];rw[nM,m6 n,dX]);have nx:=h6 k ⟨ht_near_0,ha⟩;have zy:=h6 k ⟨I.1,I.2.trans he⟩;have m9:AS p9 Y:=(v1 (t-d)).1.cn.aM.mul nx.1;have mr:D (λ n:Z=>‖n‖^2*‖p9 n‖^2) Y:=nx.2.congr (aA _ λ n=>by dsimp only;rw[hz n]);have zp:h9<=∫ n:Z,‖n‖^2*‖p9 n‖^2:=(by have ug:∫ n:Z,‖n‖^2*‖p9 n‖^2=∫ n:Z,‖n‖^2*‖fourier ((s k).u (τ k+d)) n‖^2:=bq (aA _ λ n=>by dsimp only;rw[hz n]);rw[ug];exact ud k ⟨ht_near_0,ha⟩);have ht1:∫ n in {n:Z | ‖n‖<=N k d/v\/v*N k d<=‖n‖},‖n‖^2*‖p9 n‖^2<=h9/8:=(by have ug:∫ n in {n:Z | ‖n‖<=N k d/v\/v*N k d<=‖n‖},‖n‖^2*‖p9 n‖^2=∫ n in {n:Z | ‖n‖<=N k d/v\/v*N k d<=‖n‖},‖n‖^2*‖fourier ((s k).u (τ k+d)) n‖^2:=bq (aA _ λ n=>by dsimp only;rw[hz n]);rw[ug];exact hg k nr d ⟨ht_near_0,ha⟩);have hov:=vv mv m0 (by linarith[C k d ⟨ht_near_0,ha⟩]) (by linarith[C k t ⟨I.1,I.2.trans he⟩]) m9 zy.1 mr zy.2 zp ht1 (hg k nr t ⟨I.1,I.2.trans he⟩) uq;have pc:N k d<=hd:=(n3 k nt).2;have:v^2*N k d<=v^2*hd:=aw pc (sN v);linarith[hov.2]
   set zg:ℕ:=max uu (a8 ((q+Δ/2)*pa^2)+1);have ur:q+Δ/2∈r:=by
    refine ⟨K,M_near+h7,K,zg,λ k f=>?_⟩;have ns:uu<=k:=cp f;have ml:K_near<=k:=cp (cq ns);have zm:=um k ns;have m1:q+Δ/2<=b k:=by
     by_contra hlt
     push Not at hlt;have u0:min (b k) (q+Δ/2)=b k:=min_eq_left hlt.le;have za:∀t∈Icc 0 (b k),N k t^2<=pa^2:=λ t I=>ay (by linarith[C k t I]) (zm.2.2 t (by rwa[u0])) 2;have my:iO (λ t=>N k t^2) (Icc 0 (b k)) Y:=((hm k).pow 2).integrableOn_Icc;have hr:iO (λ _:O=>pa^2) (Icc 0 (b k)) Y:=
      continuousOn_const.integrableOn_Icc
     have mq:∫ t in Icc 0 (b k),N k t^2<=b k*pa^2:=(by refine (bv my hr cS za).trans_eq ?_;rw[setIntegral_const,dP,Measure.real_def,Real.volume_Icc,cQ,aq (hc k).le]);have mj:b k*pa^2<=(q+Δ/2)*pa^2:=ax hlt.le (sN pa);have z7:(q+Δ/2)*pa^2<=(a8 ((q+Δ/2)*pa^2):O):=Nat.le_ceil _;have mm:((a8 ((q+Δ/2)*pa^2)+1:ℕ):O)<=(k:O):=Nat.cast_le.mpr (cq f);push_cast at mm;linarith[m7 k,mq,mj,z7,mm]
    refine ⟨m1,?_⟩;have u0:min (b k) (q+Δ/2)=q+Δ/2:=min_eq_right m1;have zw:=xU (s k) (a:=τ k) (c:=τ k+d) (b:=τ k+(q+Δ/2)) (hb k) K K (by linarith[h5 k]);have nb:qa (s k) (τ k+d) (τ k+(q+Δ/2))<=h7:=(by have h21:=zm.2.1;rwa[u0] at h21);linarith[zw,(hK_near k ml).2,nb]
   have zq:q+Δ/2<=q:=le_csSup hbdd ur;linarith
  ·
   set hn:O:=m2*(v^2*hd)+1;have pl:0<hn:=X;have p8:hn∈r:=(by rw[not_bddAbove_iff] at hbdd;obtain ⟨T,nh,z8⟩:=hbdd hn;exact hh nh pl.le z8.le);obtain ⟨A,_,pm⟩:=hx hn p8;have hs:hn<=b A:=(pm A ch A ch).1;have mw:∀t∈Icc 0 hn,N A t<=v^2*hd:=λ t I=>(by obtain ⟨ho,zc⟩:=u1 t (hh p8 I.1 I.2);let j:ℕ:=max A ho;have uz:=((pm j (cm _ _) A ch).2.2 t I).2;have z9:=(zc j (co _ _)).2;have:v^2*N j t<=v^2*hd:=aw z9 (sN v);linarith);have mo:∀t∈Icc 0 hn,(v^2*hd)⁻¹<=(N A t)⁻¹:=λ t I=>inv_anti₀ (by linarith[C A t ⟨I.1,I.2.trans hs⟩]) (mw t I);have p7:iO (λ t=>(N A t)⁻¹) (Icc 0 (b A)) Y:=((hm A).inv₀ λ t I=>by linarith[C A t I]).integrableOn_Icc
   have pk:iO (λ t=>(N A t)⁻¹) (Icc 0 hn) Y:=p7.mono_set (cZ ch hs);have h1:hn*(v^2*hd)⁻¹<=∫ t in Icc 0 hn,(N A t)⁻¹:=by
    have hr:iO (λ _:O=>(v^2*hd)⁻¹) (Icc 0 hn) Y:=
     continuousOn_const.integrableOn_Icc
    have uc:=bv hr pk cS mo;rw[setIntegral_const,dP,Measure.real_def,Real.volume_Icc,cQ,aq pl.le] at uc;exact uc
   have h2:∫ t in Icc 0 hn,(N A t)⁻¹<=m2:=(by have z3:0 ≤ᵐ[vR (Icc 0 (b A))] λ t=>(N A t)⁻¹:=(by filter_upwards[d8 cS]with t I;exact inv_nonneg.mpr (by linarith[C A t I]));exact (bw p7 z3 (cZ ch hs).eventuallyLE).trans (ue A));have h3:hn*(v^2*hd)⁻¹<=m2:=h1.trans h2;have h4:=ax h3 (X: (0:O)<=v^2*hd);rw[dQ,inv_mul_cancel₀ X,dW] at h4;linarith
 have un:∀pb∈r,∀M:O,∃t∈r,pb<t/\∃z:ℕ,∀k ≥ z,t<=b k/\M<=N k t:=by
  intro pb mg M;obtain ⟨A,_,pm⟩:=hx pb mg;have n9:pb<=b A:=(pm A ch A ch).1;obtain ⟨u5,n5⟩:=ez.exists_bound_of_continuousOn ((hm A).mono (cZ ch n9));set u7:O:=v^2*max u5 0;obtain ⟨t,hq,z,F⟩:=us (max M (u7+1));refine ⟨t,hq,?_,z,λ k f=>⟨(F k f).1,(cm _ _).trans (F k f).2⟩⟩
  by_contra uc
  push Not at uc;let k:ℕ:=max A z;have hNk_ge:u7+1<=N k t:=(co _ _).trans (F k (co _ _)).2;have uz:=((pm A ch k (cm _ _)).2.2 t ⟨hq.1,uc⟩).2;have mx:N A t<=max u5 0:=(by have h1:|N A t|<=u5:=(by simpa only[c6] using n5 t ⟨hq.1,uc⟩);exact (le_abs_self _).trans (h1.trans (cm _ _)));have pc:N k t<=u7:=uz.trans (aw mx (sN v));linarith
 let uk:ℕ->{p:O × ℕ // p.1∈r/\∀k ≥ p.2,p.1<=b k}:=Nat.rec ⟨(0,0),pn,λ k _=>(hc k).le⟩ λ m prev=>
   let h:=un prev.1.1 prev.2.1 ((m+1:ℕ)+1:O)
   ⟨(h.choose,h.choose_spec.2.2.choose),h.choose_spec.1,λ k f=>(h.choose_spec.2.2.choose_spec k f).1⟩
 let T:ℕ->O:=λ m=>(uk m).1.1;let pq:ℕ->ℕ:=λ m=>(uk m).1.2;have ni:T 0=0:=rfl;have mu:∀m:ℕ,T m∈r:=λ m=>(uk m).2.1;have ms:∀m:ℕ,T m<T (m+1):=λ m=>(un (uk m).1.1 (uk m).2.1 ((m+1:ℕ)+1:O)).choose_spec.2.1;have mt:StrictMono T:=strictMono_nat_of_lt_succ ms;have u2:∀m:ℕ,∀k ≥ pq m,T m<=b k/\(m+1:O)<=N k (T m):=λ m=>by
  cases m with
  | zero=>
   intro k _;refine ⟨(hc k).le,?_⟩;simpa only[ni,Nat.cast_zero,dV] using C k 0 ⟨ch,(hc k).le⟩
  | succ m=>
   intro k f;have mh:=(un (uk m).1.1 (uk m).2.1 ((m+1:ℕ)+1:O)).choose_spec.2.2.choose_spec k f;change T (m+1)<=b k/\(((m+1:ℕ):O)+1)<=N k (T (m+1));exact ⟨mh.1,mh.2⟩
 let φ:ℕ->ℕ:=Nat.rec (pq 0) λ k prev=>max (prev+1) (pq (k+1));have hy:StrictMono φ:=strictMono_nat_of_lt_succ λ k=>lT (Nat.lt_succ_self (φ k)) (cm _ _);have u8:∀k:ℕ,pq k<=φ k:=λ k=>by
  cases k with
  | zero=>exact ch
  | succ k=>exact co _ _
 have md:∀{m k:ℕ},m<=k->pq m<=φ k:=λ {m k} z4=>(u8 m).trans (hy.monotone z4);refine ⟨T,ni,mt,hw,λ k=>l (φ k),λ k=>τ (φ k),λ k=>s (φ k),λ k=>N (φ k),hp,λ k=>⟨pj (φ k),hb (φ k),uy (φ k),px (φ k)⟩,?_,?_,?_⟩
 ·
  intro m k z4;have mi:=u2 m (φ k) (md z4);have p6:Icc 0 (T m) ⊆ Icc 0 (b (φ k)):=cZ ch mi.1;refine ⟨by linarith[mi.1,h5 (φ k)],(hm (φ k)).mono p6,λ t I=>C (φ k) t (p6 I),mi.2,?_,?_⟩
  ·have m8:iO (λ t=>(N (φ k) t)⁻¹) (Icc 0 (b (φ k))) Y:=((hm (φ k)).inv₀ λ t I=>by linarith[C (φ k) t I]).integrableOn_Icc
   have z3:0 ≤ᵐ[vR (Icc 0 (b (φ k)))] λ t=>(N (φ k) t)⁻¹:=(by filter_upwards[d8 cS]with t I;exact inv_nonneg.mpr (by linarith[C (φ k) t I]));exact (bw m8 z3 p6.eventuallyLE).trans (ue (φ k))
  ·intro η hη t I
   have zj:(Nat.cast (R:=O) (φ k)+1)⁻¹<=η:=(by have uc:Nat.cast (R:=O) k+1<=Nat.cast (R:=O) (φ k)+1:=bJ (Nat.cast_le.mpr (hy.id_le k)) ch;exact (inv_anti₀ X uc).trans hη);exact p1 (φ k) η zj t (p6 I)
 ·
  intro m ε pg;obtain ⟨z,F⟩:=uh (T m) (mu m) ε pg;refine ⟨z,λ k f=>(F (φ k) (f.trans (hy.id_le k))).2⟩
 ·
  rw[mf];exact ux
end
end OMA.C22
theorem OMA.solution:OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2:=
 OMA.C22.y9
