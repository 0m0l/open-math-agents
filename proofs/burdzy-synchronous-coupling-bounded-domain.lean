import OMAStatements.S_burdzy_synchronous_coupling_bounded_domain
import Mathlib
/-!
Problem: https://lefttosolve.com/problem/burdzy-synchronous-coupling-bounded-domain
Upstream: https://sites.math.washington.edu/~burdzy/open_mathjax.php
Credit: @agi2029

The answer is no: in every such domain, with any number of holes, the distance tends to 0 a.s.
(Burdzy, Chen and Jones, 2006, proved this for at most one hole.) In the statement `ContDiffOn ℝ ⊤`
means real-analytic, so this covers real-analytic walls, not all smooth ones.
* Room.pull_pos: a two-point drift is positive. The Fourier series of -log|cos| splits it into terms, each an
  energy minus area excess of harmonic maps, compared with a maximal surface in Minkowski space.
* oh: so U(x,y), of size |x-y|^p, has negative drift, and pushes at the wall lower it.
* ctrl, meet: a steering and support argument: the paths come arbitrarily close.
* pp: a grid supermartingale estimate with U: close paths rarely separate again.
* rT: transfer from the statement.
Long names are shortened below by aliases to respect the size limit.
-/
namespace TW
alias ab:=mul_le_mul_of_nonneg_left
alias ac:=Filter.Eventually.of_forall
alias ad:=Real.norm_eq_abs
alias af:=mul_le_mul_of_nonneg_right
alias ag:=subset_closure
alias ah:=norm_nonneg
alias ai:=continuous_const
alias aj:=MeasureTheory.integral_const_mul
alias ak:=Complex.normSq_eq_norm_sq
alias al:=abs_of_nonneg
alias am:=contDiff_const
alias ao:=sq_nonneg
alias ap:=smul_eq_mul
alias aq:=dist_eq_norm
alias ar:=abs_nonneg
alias au:=Set.inter_subset_left
alias av:=image_eq_zero_of_notMem_tsupport
alias aw:=norm_mul
alias ax:=abs_of_pos
alias ay:=intervalIntegral.integral_const_mul
alias az:=contDiff_infty_iff_fderiv
alias aA:=continuousOn_const
alias aB:=abs_mul
alias aC:=measurable_pi_lambda
alias aD:=le_abs_self
alias aE:=norm_pos_iff
alias aF:=smul_apply
alias aG:=pow_le_pow_left₀
alias aH:=Complex.normSq_apply
alias aI:=min_le_right
alias aJ:=le_rfl
alias aK:=MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
alias aL:=frontier_subset_closure
alias aM:=Complex.abs_re_le_norm
alias aN:=Complex.abs_im_le_norm
alias aO:=min_le_left
alias aP:=Real.dist_eq
alias aQ:=self_mem_nhdsWithin
alias aR:=summable_pow_mul_geometric_of_norm_lt_one
alias aS:=Metric.ball_subset_closedBall
alias aT:=mul_le_of_le_one_left
alias aU:=norm_add_le
alias aV:=mul_le_mul
alias aW:=zero_le_one
alias aX:=intervalIntegral.integral_add
alias aY:=MeasureTheory.integral_add
alias aZ:=nhdsWithin_le_nhds
alias a8:=norm_sub_le
alias a9:=abs_le
alias ba:=Metric.eventually_nhds_iff_ball
alias bc:=map_smul
alias bd:=contDiffAt_const
alias bf:=mul_one
alias bg:=measurableSet_Ioc
alias bh:=MeasureTheory.setIntegral_congr_fun
alias bl:=ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
alias bm:=Metric.ball_mem_nhds
alias bn:=Complex.measurable_re
alias bo:=Complex.measurable_im
alias bp:=ContinuousLinearMap.ext
alias bq:=Real.sin_sq_add_cos_sq
alias bt:=Metric.isOpen_ball
alias bu:=hasDerivAt_id
alias bw:=Summable.of_nonneg_of_le
alias bx:=tendsto_nhds_unique
alias bz:=one_mul
alias bC:=analyticAt_const
alias bD:=MeasureTheory.setIntegral_const
alias bE:=Set.indicator_of_mem
alias bF:=half_pos
alias bG:=add_zero
alias bI:=InnerProductSpace.harmonicContOnCl_const
alias bJ:=MeasureTheory.Measure.restrict_apply_univ
alias bK:=mul_le_of_le_one_right
alias bL:=continuousAt_const
alias bM:=MeasureTheory.norm_setIntegral_le_of_norm_le_const
alias bN:=LipschitzWith.of_dist_le_mul
alias bO:=Metric.mem_ball_self
alias bP:=Finset.sum_congr
alias bQ:=Complex.normSq_mul
alias bR:=sub_self
alias bS:=div_mul_cancel₀
alias bT:=Metric.sphere_subset_closedBall
alias bV:=Metric.mem_ball
alias bW:=mul_nonneg
alias bX:=mul_comm
alias bY:=interior_subset
alias bZ:=Nat.cast_nonneg
alias b8:=MeasureTheory.hasSum_integral_of_summable_integral_norm
alias b9:=measurable_const
alias cc:=Set.mem_iInter
alias ce:=MeasureTheory.integrable_const
alias cn:=ContinuousLinearMap.comp_apply
alias cx:=MulZeroClass.mul_zero
alias cy:=Metric.mem_closedBall
alias cz:=MeasureTheory.integral_congr_ae
alias cC:=intervalIntegral.integral_sub
alias cD:=Complex.im_ofReal_mul
alias cE:=InnerProductSpace.harmonicAt_congr_nhds
alias cF:=sub_apply
alias cG:=add_apply
alias cH:=sub_zero
alias cI:=intervalIntegrable_const
alias cK:=Set.Ioc_subset_Icc_self
alias cL:=closure_minimal
alias cM:=Real.sin_pos_of_pos_of_lt_pi
alias cN:=mul_ne_zero
alias cO:=le_of_eq
alias cP:=le_max_left
alias cQ:=Real.pi_pos
alias cR:=Finset.mem_range
alias cS:=continuous_iff_continuousAt
alias cW:=le_max_right
alias cX:=add_sub_cancel_left
alias cY:=MeasureTheory.measure_ne_top
alias cZ:=le_antisymm
alias c7:=map_neg
alias c8:=tendsto_const_nhds
alias da:=div_mul_eq_mul_div
alias db:=Metric.uniformContinuousOn_iff
alias dd:=MeasureTheory.measureReal_mono
alias de:=norm_sub_rev
alias df:=le_div_iff₀
alias dh:=div_lt_iff₀
alias di:=Prod.norm_def
alias dj:=Complex.continuous_conj
alias dl:=lt_of_le_of_lt
alias dm:=le_trans
alias dn:=Continuous.intervalIntegrable
alias dp:=isClosed_tsupport
alias dq:=MeasureTheory.setIntegral_mono_on
alias ds:=HasCompactSupport.intro
alias du:=CompactIccSpace.isCompact_Icc
alias dv:=Complex.norm_real
alias dw:=MeasureTheory.integral_nonneg
alias dD:=sub_eq_zero
alias dE:=Real.smoothTransition.one_of_one_le
alias dF:=Complex.ext
alias dG:=Complex.continuous_im
alias dH:=zero_smul
alias dI:=norm_ne_zero_iff
alias dJ:=measurableSet_le
alias dK:=MeasureTheory.measureReal_nonneg
alias dL:=MeasureTheory.integrableOn_const
alias dM:=norm_pow
alias dN:=norm_neg
alias dO:=mem_nhdsWithin_of_mem_nhds
alias dP:=mem_closure_iff_frequently
alias dQ:=fderiv_fun_sub
alias dR:=Nat.add_sub_cancel
alias dS:=InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane
alias dW:=one_pow
alias dX:=Set.mem_iUnion₂
alias dY:=MeasureTheory.measure_eq_zero_iff_ae_notMem
alias dZ:=Metric.closedBall_subset_ball
alias d6:=summable_nat_add_iff
alias d7:=mem_ball_zero_iff
alias d8:=map_add
alias ea:=isClosed_le
alias ed:=Metric.isOpen_iff
alias ef:=Metric.nhds_basis_closedBall
alias eg:=Set.mem_preimage
alias eh:=MeasureTheory.integral_sub
alias ej:=InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
alias el:=Metric.tendsto_nhds
alias eo:=zero_add
alias ep:=mem_closedBall_zero_iff
alias es:=le_of_forall_pos_le_add
alias et:=isClosed_closure
alias ew:=fderiv_const_mul
alias ey:=continuous_snd
alias eA:=MeasureTheory.ae_restrict_iff'
alias eC:=MulZeroClass.zero_mul
alias eD:=Complex.mul_conj
alias eE:=min_eq_left
alias eF:=ContinuousLinearMap.le_opNorm
alias eH:=Nat.eq_zero_or_pos
alias eI:=eventually_nhds_iff
alias eJ:=summable_geometric_of_lt_one
alias eK:=congrArg
alias eL:=ProperSpace.isCompact_closedBall
alias eM:=Metric.mem_closedBall_self
alias eN:=Metric.isClosed_closedBall
alias eO:=norm_zero
alias eP:=mul_assoc
alias eR:=exists_nat_gt
alias eU:=MeasureTheory.measure_mono_null
alias eV:=MeasureTheory.Measure.isProbabilityMeasure_map
alias eW:=Complex.normSq_add_mul_I
alias eX:=one_pos
alias eY:=isClosed_frontier
alias eZ:=inv_mul_cancel₀
alias fa:=Real.toNNReal_coe
alias fc:=tendsto_one_div_add_atTop_nhds_zero_nat
alias fd:=lt_of_le_of_ne
alias fe:=le_total
alias fg:=isCompact_iff_compactSpace
alias fh:=hasFDerivAt_id
alias fl:=div_le_one
alias fm:=Complex.sub_im
alias fn:=ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
alias fo:=norm_smul
alias fp:=map_sub
alias fq:=hasDerivAt_const
alias ft:=Complex.re_add_im
alias fy:=le_of_lt
alias fz:=hasDerivWithinAt_iff_tendsto_slope'
alias fA:=div_le_iff₀
alias fB:=MeasureTheory.integral_indicator
alias fC:=ContinuousMap.smul_apply
alias fD:=ContinuousLinearMap.le_of_opNorm_le
alias fE:=Real.cos_le_one
alias fF:=abs_lt
alias fG:=Real.cos_lt_cos_of_nonneg_of_le_pi
alias fJ:=MeasureTheory.tendsto_integral_of_dominated_convergence
alias fK:=MeasureTheory.HasFiniteIntegral.of_bounded
alias fL:=ENNReal.toReal_pos
alias fM:=Complex.imCLM_apply
alias fN:=one_ne_zero
alias fO:=ContinuousMap.sub_apply
alias fP:=MeasureTheory.Measure.isFiniteMeasure_map
alias fU:=intervalIntegrable_iff
alias fX:=convex_closedBall
alias fY:=contDiff_infty
alias f6:=intervalIntegral.integral_of_le
alias f7:=intervalIntegral.integral_congr
alias f8:=ContinuousAt.continuousWithinAt
alias f9:=Complex.normSq_nonneg
alias gb:=Metric.continuous_iff
alias gg:=norm_norm
alias gj:=if_neg
alias gk:=contDiffOn_const
alias gl:=abs_add_le
alias gm:=Set.mem_setOf_eq
alias go:=mul_pow
alias gp:=map_mul
alias gq:=le_of_tendsto
alias gr:=intervalIntegral.hasSum_integral_of_dominated_convergence
alias gs:=continuous_id
alias gt:=analyticAt_id
alias gu:=Real.sqrt_pos
alias gx:=norm_div
alias gz:=MeasurableSet.iInter
alias gA:=NormOneClass.norm_one
alias gD:=Real.exp_le_exp
alias gF:=Complex.sub_re
alias gG:=measurable_pi_apply
alias gI:=Real.continuous_cos
alias gJ:=MeasureTheory.measureReal_def
alias gK:=true_imp_iff
alias gL:=min_eq_right
alias gM:=max_eq_right
alias gN:=abs_neg
alias gO:=Set.Ioc_union_Ioc_eq_Ioc
alias gP:=Set.Ioc_subset_Ioc_right
alias gQ:=Real.toNNReal_le_iff_le_coe
alias gR:=Real.cos_add
alias gS:=Filter.inter_mem
alias gT:=real_inner_self_eq_norm_sq
alias gX:=div_nonneg
alias gZ:=antitoneOn_of_deriv_nonpos
alias g0:=add_le_add
alias g9:=NNReal.dist_eq
alias hI:=MeasurableSet.univ
alias ic:=Finset.mul_sum
alias ie:=Complex.real_smul
alias io:=Set.indicator_of_notMem
alias ip:=Metric.closedBall_subset_cthickening
alias iq:=Complex.re_ofReal_mul
alias ir:=nonneg_of_mul_nonneg_left
alias it:=hasStrictFDerivAt_norm_sq
alias iu:=MeasureTheory.measure_mono
alias iv:=MeasureTheory.lintegral_prod
alias iw:=MeasureTheory.integral_integral_swap
alias ix:=MeasureTheory.Measure.map_apply
alias iy:=sub_ne_zero
alias iA:=mul_pos
alias iB:=measurableSet_Iic
alias iC:=max_eq_left
alias iD:=div_le_div_iff₀
alias iF:=Summable.mul_left
alias iG:=Set.disjoint_left
alias iH:=NNReal.coe_nonneg
alias iI:=Metric.closedBall_subset_closedBall
alias iO:=not_lt
alias iQ:=lt_trichotomy
alias iR:=lt_min
alias iT:=iteratedFDeriv_two_apply
alias iX:=if_pos
alias i6:=Set.inter_subset_right
alias i7:=Nat.lt_succ_iff_lt_or_eq
alias i8:=ENNReal.ofReal_le_ofReal
alias i9:=Complex.exp_two_pi_mul_I
alias jc:=isCompact_sphere
alias jk:=dist_comm
alias jl:=RCLike.norm_conj
alias jm:=MeasureTheory.integral_mono_ae
alias jn:=MeasureTheory.ae_all_iff
alias jo:=Eq.trans
alias jp:=Continuous.continuousOn
alias jr:=Complex.conj_conj
alias jy:=continuous_subtype_val
alias jz:=circleIntegrable_const
alias jA:=Set.mem_inter_iff
alias jB:=Real.sin_add
alias jC:=Real.cos_sub
alias jD:=MeasureTheory.setIntegral_mono_set
alias jE:=MeasureTheory.Integrable.const_mul
alias jH:=HasStrictFDerivAt.localInverse_apply_image
alias jI:=Complex.mul_im
alias jL:=isClosed_iInter
alias jN:=HasStrictDerivAt.eventually_right_inverse
alias jP:=AnalyticAt.comp
alias jR:=mul_neg_of_pos_of_neg
alias jT:=Real.toNNReal_coe_nat
alias jU:=Metric.tendsto_atTop'
alias jV:=MeasureTheory.measure_mono_ae
alias jW:=MeasureTheory.ae_restrict_mem
alias jX:=MeasureTheory.abs_integral_le_integral_abs
alias jY:=Finset.sum_range_succ
alias j5:=poissonKernel_eq_re_herglotzRieszKernel
alias j8:=intervalIntegral.integral_comp_mul_left
alias j9:=continuousOn_iff_continuous_domRestrict
alias ka:=continuousOn_herglotzRieszKernel_sphere
alias kg:=MeasureTheory.Integrable.of_bound
alias ki:=Complex.reCLM_apply
alias kj:=Complex.continuous_ofReal
alias kl:=sub_neg_eq_add
alias km:=sub_add_cancel
alias kp:=pow_succ
alias kr:=not_le
alias kt:=neg_eq_zero
alias ku:=max_le
alias kv:=le_or_gt
alias kA:=fderiv_fun_add
alias kE:=eq_or_ne
alias kG:=div_le_self
alias kH:=continuous_fst
alias kI:=contDiff_id
alias kK:=add_sub_cancel
alias kP:=Set.Ioc_disjoint_Ioc_of_le
alias kQ:=Real.sin_nonpos_of_nonpos_of_neg_pi_le
alias kR:=Real.sin_le_sin_of_le_of_le_pi_div_two
alias kS:=Nat.not_even_iff_odd
alias kU:=Finset.single_le_sum
alias kW:=Complex.norm_natCast
alias kX:=Complex.normSq_ofReal
alias kY:=lt_irrefl
alias kZ:=add_mul
alias k0:=Filter.eventually_atTop
alias k6:=innerSL_apply_apply
alias k8:=Real.smoothTransition.zero_of_nonpos
alias k9:=Real.norm_of_nonneg
alias la:=Real.abs_sin_le_one
alias lb:=Metric.mem_nhds_iff
alias lc:=MeasureTheory.setIntegral_nonneg
alias ld:=ENNReal.toReal_mono
alias lh:=pow_le_one₀
alias ll:=dist_triangle
alias lq:=Pi.zero_apply
alias ls:=Metric.infDist_le_dist_of_mem
alias lv:=Complex.continuous_re
alias lB:=mul_left_cancel₀
alias lD:=intervalIntegral.integral_congr_ae
alias lN:=abs_le_of_sq_le_sq
alias lQ:=tendsto_iff_norm_sub_tendsto_zero
alias lY:=mul_sub
alias l3:=measurableSet_Iio
alias l9:=intervalIntegral.integral_nonneg
alias mf:=abs_zero
alias mg:=abs_two
alias ml:=Real.coe_toNNReal
alias mp:=MeasureTheory.Measure.restrict_eq_zero
alias mq:=Ioi_mem_nhds
alias ms:=Function.comp_def
alias mw:=Finset.sum_nonneg
alias mA:=ContinuousLinearMap.le_opNorm₂
alias mB:=hasSum_geometric_of_norm_lt_one
alias mC:=Set.mem_ofPred_eq
alias mD:=Metric.isBounded_ball
alias mK:=mul_nonpos_of_nonneg_of_nonpos
alias mL:=measurable_deriv
alias m9:=contDiffAt_infty
alias na:=Set.mem_iUnion
alias nd:=MeasureTheory.integral_mono_of_nonneg
alias nf:=Complex.norm_eq_sqrt_sq_add_sq
alias ng:=Complex.conj_eq_iff_im
alias nw:=isLocalMin_of_deriv_deriv_pos
alias nz:=isClosed_eq
alias nA:=intervalIntegral.integral_div
alias nH:=cauchySeq_tendsto_of_complete
alias nO:=Metric.continuousWithinAt_iff
alias nS:=Filter.eventually_ge_atTop
alias nT:=ContinuousLinearMap.add_apply
alias nU:=Complex.norm_exp_ofReal_mul_I
alias nV:=Complex.norm_conj
alias nY:=subset_tsupport
alias n7:=slope_def_field
alias od:=isOpen_setOf_eventually_nhds
alias ol:=ProbabilityTheory.integral_id_gaussianReal
alias oo:=Complex.exp_sub
alias oq:=Complex.exp_add
alias os:=neg_neg
alias ot:=sub_nonneg
alias ou:=sub_eq_add_neg
alias ow:=sq_abs
alias oH:=norm_deriv_le_of_lipschitz
alias oI:=nonneg_of_mul_nonneg_right
alias oL:=measurable_snd
alias oM:=measurable_fst
alias oN:=map_div₀
alias oP:=le_of_sq_le_sq
alias o9:=eq_or_lt_of_le
alias pj:=div_eq_mul_inv
alias pk:=div_eq_div_iff
alias po:=convex_Icc
alias pr:=contDiffAt_snd
alias pt:=contDiffAt_fst
alias pP:=mem_closure_iff_seq_limit
alias pQ:=eventually_nhdsWithin_iff
alias pR:=div_le_div_of_nonneg_left
alias pS:=zero_apply
alias pW:=lt_div_iff₀
alias pX:=le_of_tendsto_of_tendsto
alias qb:=false_imp_iff
alias qd:=exists_nat_ge
alias qi:=continuous_real_toNNReal
alias qj:=contDiff_infty_iff_deriv
alias qn:=Summable.of_norm_bounded
alias qq:=MeasureTheory.measure_mono_null_ae
alias qu:=Complex.continuous_normSq
alias qv:=Complex.conj_im
alias qw:=smul_zero
alias qz:=neg_apply
alias qD:=isOpen_lt
alias qL:=contDiff_iff_contDiffAt
alias qM:=abs_cases
alias qO:=Real.sin_pos_of_mem_Ioo
alias qP:=Real.sin_pi_div_two_sub
alias qQ:=Metric.ball_subset_ball
alias qS:=ContinuousMap.add_apply
noncomputable section
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
section
variable{Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
structure PB (μ:Measure Ω) (W:ℝ≥0->Ω->ℂ):Prop where
 m:∀t,Measurable (W t)
 c:∀ω,Continuous (W · ω)
 r:IsPreBrownianReal (λt ω=>(W t ω).re) μ
 i:IsPreBrownianReal (λt ω=>(W t ω).im) μ
 ind:IndepFun (λω t=>(W t ω).re) (λω t=>(W t ω).im) μ
variable{W:ℝ≥0->Ω->ℂ}
abbrev Fs (W:ℝ≥0->Ω->ℂ) (s:ℝ≥0):MeasurableSpace Ω:=MeasurableSpace.comap (λω (t:Iic s)=>W t ω) inferInstance
abbrev Fu (W:ℝ≥0->Ω->ℂ) (s:ℝ≥0):MeasurableSpace Ω:=MeasurableSpace.comap (λω (t:ℝ≥0)=>W (s+t) ω-W s ω) inferInstance
lemma iJ (h:∀t,Measurable (W t)) (s:ℝ≥0):Fs W s<=mΩ:=(aC (λω (t:Iic s)=>W t ω) λt=>h t).comap_le
lemma rU (h:∀t,Measurable (W t)) (s:ℝ≥0):Fu W s<=mΩ:=(aC _ λt=>(h _).sub (h _)).comap_le
omit mΩ in
lemma lu {s t:ℝ≥0} (h:t<=s):Measurable[Fs W s] (W t):=
 (gG (⟨t,h⟩:Iic s)).comp (comap_measurable λω (t:Iic s)=>W t ω)
omit mΩ in
lemma nR (s t:ℝ≥0):Measurable[Fu W s] λω=>W (s+t) ω-W s ω:=
 (gG t).comp (comap_measurable λω (t:ℝ≥0)=>W (s+t) ω-W s ω)
omit mΩ in
lemma kh {s t:ℝ≥0} (h:s<=t):Fs W s<=Fs W t:=
 measurable_iff_comap_le.1 (@aC _ _ _ (Fs W t) _ _ λu=>lu (u.2.trans h))
lemma o4 {α β γ δ:Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {a:Ω->α} {b:Ω->β} {c:Ω->γ} {d:Ω->δ}
  (ha:Measurable a) (hb:Measurable b) (hc:Measurable c) (hd:Measurable d)
  (h:IndepFun (λω=>(a ω,b ω)) (λω=>(c ω,d ω)) μ) (h1:IndepFun a b μ) (h2:IndepFun c d μ) :
  IndepFun (λω=>(a ω,c ω)) (λω=>(b ω,d ω)) μ:=by
 have h3:IndepFun a c μ:=h.comp oM oM
 have h4:IndepFun b d μ:=h.comp oL oL
 haveI:=eV (μ:=μ) ha.aemeasurable
 haveI:=eV (μ:=μ) hb.aemeasurable
 haveI:=eV (μ:=μ) hc.aemeasurable
 haveI:=eV (μ:=μ) hd.aemeasurable
 rw[bl (ha.prodMk hb).aemeasurable (hc.prodMk hd).aemeasurable] at h
 rw[bl ha.aemeasurable hb.aemeasurable] at h1
 rw[bl hc.aemeasurable hd.aemeasurable] at h2
 rw[bl ha.aemeasurable hc.aemeasurable] at h3
 rw[bl hb.aemeasurable hd.aemeasurable] at h4
 rw[bl (ha.prodMk hc).aemeasurable (hb.prodMk hd).aemeasurable,h3,h4]
 rw[h1,h2] at h
 set A:=μ.map a;set B:=μ.map b;set C:=μ.map c;set D:=μ.map d
 have hσ:Measurable λp:(α×β)×(γ×δ)=>((p.1.1,p.2.1),(p.1.2,p.2.2)):=by fun_prop
 have e:μ.map (λω=>((a ω,c ω),(b ω,d ω)))=((A.prod B).prod (C.prod D)).map λp:(α×β)×(γ×δ)=>((p.1.1,p.2.1),(p.1.2,p.2.2)):=by rw[<-h,Measure.map_map hσ ((ha.prodMk hb).prodMk (hc.prodMk hd))];rfl
 rw[e]
 refine(Measure.ext_of_lintegral _ λf hf=>?_)
 have hF:Measurable λp:(α×β)×(γ×δ)=>f ((p.1.1,p.2.1),(p.1.2,p.2.2)):=hf.comp hσ
 rw[lintegral_map hf hσ,iv (λp:(α×β)×(γ×δ)=>f ((p.1.1,p.2.1),(p.1.2,p.2.2))) hF.aemeasurable,iv _ ((by fun_prop:Measurable λp:α×β=>∫⁻ y,f ((p.1,y.1),(p.2,y.2))∂(C.prod D))).aemeasurable,
  iv _ hf.aemeasurable,iv _ (by fun_prop:Measurable λp:α×γ=>∫⁻ y,f (p,y)∂(B.prod D)).aemeasurable]
 refine lintegral_congr λx=>?_
 have e1:∀y,∫⁻ z,f ((x,z.1),(y,z.2))∂(C.prod D)=∫⁻ u,∫⁻ v,f ((x,u),(y,v))∂D∂C:=λy=>iv _ (by fun_prop)
 have e2:∀u,∫⁻ z,f ((x,u),z)∂(B.prod D)=∫⁻ y,∫⁻ v,f ((x,u),(y,v))∂D∂B:=λu=>iv _ (by fun_prop)
 simp only[e1,e2]
 exact lintegral_lintegral_swap (by fun_prop)
lemma PB.indep (h:PB μ W) (s:ℝ≥0):Indep (Fs W s) (Fu W s) μ:=by
 have mr:∀t,Measurable λω=>(W t ω).re:=λt=>bn.comp (h.m t)
 have mi:∀t,Measurable λω=>(W t ω).im:=λt=>bo.comp (h.m t)
 have hφ:Measurable λf:ℝ≥0->ℝ=>((λt:Iic s=>f t),λt:ℝ≥0=>f (s+t)-f s):=by fun_prop
 have h0:=h.ind.comp hφ hφ
 have h1:=o4 (aC _ λt=>mr _) (aC _ λt=>(mr _).sub (mr _)) (aC _ λt=>mi _) (aC _ λt=>(mi _).sub (mi _))
  h0 (h.r.indepFun_shift s).symm (h.i.indepFun_shift s).symm
 have g1:Measurable λp:(Iic s->ℝ)×(Iic s->ℝ)=>λt=>(⟨p.1 t,p.2 t⟩:ℂ):=by
  refine aC _ λt=>?_
  exact Complex.measurableEquivRealProd.symm.measurable.comp (by fun_prop:Measurable λp:(Iic s->ℝ)×(Iic s->ℝ)=>(p.1 t,p.2 t))
 have g2:Measurable λp:(ℝ≥0->ℝ)×(ℝ≥0->ℝ)=>λt=>(⟨p.1 t,p.2 t⟩:ℂ):=by
  refine aC _ λt=>?_
  exact Complex.measurableEquivRealProd.symm.measurable.comp (by fun_prop:Measurable λp:(ℝ≥0->ℝ)×(ℝ≥0->ℝ)=>(p.1 t,p.2 t))
 exact(IndepFun_iff_Indep _ _ _).1 (h1.comp g1 g2)
lemma PB.shift (h:PB μ W) (s:ℝ≥0):PB μ λt ω=>W (s+t) ω-W s ω where
 m t:=(h.m _).sub (h.m _)
 c ω:=((h.c ω).comp (by fun_prop)).sub ai
 r:=by simpa using h.r.shift s
 i:=by simpa using h.i.shift s
 ind:=by
  have hφ:Measurable λf:ℝ≥0->ℝ=>λt:ℝ≥0=>f (s+t)-f s:=by fun_prop
  simpa[ms] using h.ind.comp hφ hφ
def M4:ℝ:=∫x,x^4∂(gaussianReal 0 1)
lemma rP:0<=M4:=dw λ_=>by positivity
lemma qG (v:ℝ≥0) (n:ℕ):Integrable (λx:ℝ=>x^n) (gaussianReal 0 v):=by
 have:=(memLp_id_gaussianReal (μ:=0) (v:=v) n).integrable_norm_pow'
 refine(integrable_norm_iff (by fun_prop)).1 (this.congr (ac λx=>by simp))
lemma o3 (v:ℝ≥0):∫x,x^4∂(gaussianReal 0 v)=M4*(v:ℝ)^2:=by
 have h:=gaussianReal_map_const_mul (μ:=0) (v:=1) (√(v:ℝ))
 have e:gaussianReal 0 v=(gaussianReal 0 1).map λx=>√(v:ℝ)*x:=by rw[h,cx,bf];congr 1;apply NNReal.eq;simp
 rw[e,integral_map (by fun_prop) (by fun_prop)]
 simp only[go]
 rw[aj,bX];unfold M4
 congr 1
 have h2:√(v:ℝ)^2=v:=Real.sq_sqrt v.2
 rw[show(4:ℕ)=2*2 by rfl,pow_mul,h2]
lemma qF (v:ℝ≥0):∫x,x^2∂(gaussianReal 0 v)=v:=by
 have h1:=variance_id_gaussianReal (μ:=0) (v:=v)
 rw[variance_eq_integral (by fun_prop)] at h1
 simpa using h1
structure Mo (μ:Measure Ω) (h:ℝ) (D:Ω->ℂ):Prop where
 m:Measurable D
 r1:∫ω,(D ω).re∂μ=0
 i1:∫ω,(D ω).im∂μ=0
 r2:∫ω,(D ω).re^2∂μ=h
 i2:∫ω,(D ω).im^2∂μ=h
 ri:∫ω,(D ω).re*(D ω).im∂μ=0
 l:Integrable (λω=>‖D ω‖^4) μ
 l4:∫ω,‖D ω‖^4∂μ<=4*M4*h^2
lemma PB.mo (h:PB μ W) (s t:ℝ≥0):Mo μ t λω=>W (s+t) ω-W s ω:=by
 have h':=h.shift s
 have lr:=h'.r.hasLaw_eval t
 have li:=h'.i.hasLaw_eval t
 set D:=λω=>W (s+t) ω-W s ω
 have hD:Measurable D:=h'.m t
 have hn:∀n:ℕ,Integrable (λω=>(D ω).re^n) μ/\Integrable (λω=>(D ω).im^n) μ:=λn=>
  ⟨(lr.map_eq ▸ qG t n:Integrable (λx:ℝ=>x^n) (μ.map _)).comp_aemeasurable lr.aemeasurable,
   (li.map_eq ▸ qG t n:Integrable (λx:ℝ=>x^n) (μ.map _)).comp_aemeasurable li.aemeasurable⟩
 have p:∀ω,‖D ω‖^4=((D ω).re^2+(D ω).im^2)^2:=λω=>by rw[show(4:ℕ)=2*2 by rfl,pow_mul,<-ak,aH];ring
 have p2:∀ω,‖D ω‖^4<=2*(D ω).re^4+2*(D ω).im^4:=λω=>by rw[p];nlinarith[ao ((D ω).re^2-(D ω).im^2)]
 have i4:Integrable (λω=>2*(D ω).re^4+2*(D ω).im^4) μ:=((hn 4).1.const_mul 2).add ((hn 4).2.const_mul 2)
 have i5:Integrable (λω=>‖D ω‖^4) μ:=i4.mono' (by fun_prop) (ac λω=>by rw[ad,al (by positivity)];exact p2 ω)
 refine⟨hD,?_,?_,?_,?_,?_,i5,?_⟩
 ·exact lr.integral_eq.trans ol
 ·exact li.integral_eq.trans ol
 ·exact(lr.integral_comp (f:=λx:ℝ=>x^2) (by fun_prop)).trans (qF t)
 ·exact(li.integral_comp (f:=λx:ℝ=>x^2) (by fun_prop)).trans (qF t)
 ·have h3:IndepFun (λω=>(D ω).re) (λω=>(D ω).im) μ:=h'.ind.comp (gG t) (gG t)
  have:=h3.integral_mul_eq_mul_integral (by fun_prop) (by fun_prop)
  refine this.trans ?_
  have h5:∫ω,(D ω).re∂μ=0:=lr.integral_eq.trans ol
  rw[h5,eC]
 ·refine(integral_mono i5 i4 p2).trans ?_
  have h7:∫ω,(D ω).re^4∂μ=M4*(t:ℝ)^2:=(lr.integral_comp (f:=λx:ℝ=>x^4) (by fun_prop)).trans (o3 t)
  have h8:∫ω,(D ω).im^4∂μ=M4*(t:ℝ)^2:=(li.integral_comp (f:=λx:ℝ=>x^4) (by fun_prop)).trans (o3 t)
  rw[aY ((hn 4).1.const_mul 2) ((hn 4).2.const_mul 2),aj,aj,h7,h8]
  linarith
lemma lW {f:ℝ≥0->Ω->ℝ} (hf:∀t,Measurable (f t)) (h:IsPreBrownianReal f μ):IsProjectiveLimit (μ.map (λω t=>f t ω)) BrownianReal.projectiveFamily:=by
 intro I
 rw[Measure.map_map (by fun_prop) (aC _ hf)]
 exact(h.hasLaw I).map_eq
lemma mN {Ω':Type*} [MeasurableSpace Ω'] {μ':Measure Ω'} [IsProbabilityMeasure μ'] {b:ℝ≥0->Ω->ℝ} {b':ℝ≥0->Ω'->ℝ}
 (h:IsPreBrownianReal b μ) (h':IsPreBrownianReal b' μ') (hm:∀t,Measurable (b t)) (hm':∀t,Measurable (b' t)) :
 μ.map (λω t=>b t ω)=μ'.map (λω t=>b' t ω):=(lW hm h).unique (lW hm' h')
lemma qc (q:ℚ≥0):((q:ℝ≥0):ℝ)=(q:ℝ):=rfl
def Sm (a:ℝ) (h:ℝ≥0):Set (ℝ≥0->ℝ):=⋂q:ℚ≥0,{f | (q:ℝ≥0)<=1->|f (q*h)-f 0|<=a}
lemma Sm_m (a:ℝ) (h:ℝ≥0):MeasurableSet (Sm a h):=.iInter λq=>by
 by_cases hq:(q:ℝ≥0)<=1
 ·simp only[hq,gK];exact dJ (by fun_prop) b9
 ·simp[hq]
lemma np {g:ℝ≥0->ℝ} (hg:Continuous g) {a:ℝ} (h:∀q:ℚ≥0,(q:ℝ≥0)<=1->|g q|<=a):∀u≤1,|g u|<=a:=by
 have ha:0<=a:=(ar _).trans (h 0 (by simp))
 have hd:Dense (range ((↑):ℚ≥0->ℝ≥0)):=by
  refine Metric.dense_iff.2 λu r hr=>?_
  obtain⟨q,h1,h2⟩:=exists_rat_btwn (show(u:ℝ)<u+r by linarith)
  have hq:0<=q:=by exact_mod_cast u.2.trans h1.le
  let p:ℚ≥0:=⟨q,hq⟩
  refine⟨(p:ℝ≥0),?_,⟨p,rfl⟩⟩
  rw[bV,g9]
  change |(q:ℝ)-u| < r
  rw[ax (by linarith)];linarith
 have hc:Continuous λu:ℝ≥0=>|g (min u 1)|:=(hg.comp (gs.min ai)).abs
 have hcl:IsClosed {u:ℝ≥0 | |g (min u 1)|<=a}:=ea hc ai
 have h1:|g 1|<=a:=by simpa using h 1 (by simp)
 have hsub:range ((↑):ℚ≥0->ℝ≥0)⊆{u:ℝ≥0 | |g (min u 1)|<=a}:=by
  rintro _ ⟨q,rfl⟩
  change |g (min (q:ℝ≥0) 1)|<=a
  rcases fe (q:ℝ≥0) 1 with h2 | h2
  ·rw[eE h2];exact h q h2
  ·rw[gL h2];exact h1
 intro u hu
 have:u∈{u:ℝ≥0 | |g (min u 1)|<=a}:=hcl.closure_subset_iff.2 hsub (hd u)
 have h2:|g (min u 1)|<=a:=this
 rwa [eE hu] at h2
lemma lH {b:ℝ≥0->Ω->ℝ} (hc:∀ω,Continuous (b · ω)) {a:ℝ} (ha:0<a) :
  ∃n:ℕ,μ ((λω t=>b t ω) ⁻¹' ⋂m≥n,Sm a (1/(m+1)))≠0:=by
 by_contra! hcon
 have h0:=measure_iUnion_null hcon
 have:⋃n:ℕ,(λω t=>b t ω) ⁻¹' (⋂m≥n,Sm a (1/(m+1)))=univ:=by
  refine eq_univ_of_forall λω=>na.2 ?_
  obtain⟨δ,hδ,h⟩:=gb.1 (hc ω) 0 a ha
  obtain⟨n,hn⟩:=eR (1/δ)
  refine⟨n,mem_iInter₂.2 λm hm=>cc.2 λq hq=>?_⟩
  have h1:dist ((q:ℝ≥0)*(1/(m+1))) 0<δ:=by
   rw[g9];push_cast
   have h2:(q:ℝ)<=1:=by exact_mod_cast hq
   have h3:(0:ℝ)<=q:=by positivity
   have h4:(n:ℝ)<=m:=by exact_mod_cast hm
   rw[cH,al (by positivity)]
   calc
    (q:ℝ)*(1/(m+1))<=1*(1/(m+1)):=by gcongr
    _<δ:=by
     rw[bz,dh (by positivity)]
     rw[dh hδ] at hn;nlinarith
  exact(h _ h1).le
 rw[this,measure_univ] at h0
 exact fN h0
lemma rj {b:ℝ≥0->Ω->ℝ} (h:IsPreBrownianReal b μ) (hh:ℝ≥0) :
  IndepFun (λω (u:Iic (1:ℝ≥0))=>b (u*hh) ω-u*b hh ω) (λω (_:Unit)=>b hh ω) μ:=by
 have mX t:=h.aemeasurable t
 apply IsGaussianProcess.indepFun_of_covariance_eq_zero
 ·apply h.isGaussianProcess.of_isGaussianProcess
  rintro(⟨t,ht⟩ | _)
  ·exact⟨{t*hh,hh},
    {
     toFun x:=x ⟨t*hh,by simp⟩-t*x ⟨hh,by simp⟩
     map_add' x y:=by simp;ring
     map_smul' c x:=by simp;ring
     cont:=by fun_prop },by simp⟩
  ·exact⟨{hh},
    {
     toFun x:=x ⟨hh,by simp⟩
     map_add' x y:=by simp
     map_smul' c x:=by simp
     cont:=by fun_prop },by simp⟩
 any_goals fun_prop
 ·rintro⟨t,ht:t<=1⟩ _
  have:=h.isGaussianProcess.isProbabilityMeasure
  have l2:∀t,MemLp (b t) 2 μ:=λt=>(h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  rw[covariance_fun_sub_left (l2 _) ((l2 _).const_mul _) (l2 _),covariance_const_mul_left,h.covariance_fun_eval,h.covariance_fun_eval,min_self,
   eE (aT (by positivity) ht)]
  push_cast;ring
def Ce (a v δ:ℝ) (h:ℝ≥0):Set (ℝ≥0->ℝ):={f | |f h-v|<=δ}∩⋂q:ℚ≥0,{f | (q:ℝ≥0)<=1->|f (q*h)-q*f h|<=a}
lemma Ce_m (a v δ:ℝ) (h:ℝ≥0):MeasurableSet (Ce a v δ h):=by
 refine(dJ (by fun_prop) b9).inter (.iInter λq=>?_)
 by_cases hq:(q:ℝ≥0)<=1
 ·simp only[hq,gK];exact dJ (by fun_prop) b9
 ·simp[hq]
lemma pu {b:ℝ≥0->Ω->ℝ} (h:IsPreBrownianReal b μ) (hm:∀t,Measurable (b t)) {a:ℝ} {hh:ℝ≥0} (hh0:0<hh)
  (hs:μ ((λω t=>b t ω) ⁻¹' Sm (a/2) hh)≠0) (v:ℝ) {δ:ℝ} (hδ:0<δ):μ ((λω t=>b t ω) ⁻¹' Ce a v δ hh)≠0:=by
 set A:Set (Iic (1:ℝ≥0)->ℝ):=⋂q:ℚ≥0,{f |∀hq:(q:ℝ≥0)<=1,|f ⟨q,hq⟩|<=a}
 have hA:MeasurableSet A:=.iInter λq=>by
  by_cases hq:(q:ℝ≥0)<=1
  ·simp only[hq,forall_true_left];exact dJ (by fun_prop) b9
  ·simp[hq]
 set B:Set (Unit->ℝ):={f | |f ()-v|<=δ}
 have hB:MeasurableSet B:=dJ (by fun_prop) b9
 have e:(λω t=>b t ω) ⁻¹' Ce a v δ hh=(λω (u:Iic (1:ℝ≥0))=>b (u*hh) ω-u*b hh ω) ⁻¹' A∩(λω (_:Unit)=>b hh ω) ⁻¹' B:=by
  ext ω;simp only[Ce,A,B,eg,jA,cc,mC]
  rw[and_comm];push_cast;rfl
 rw[e,(rj h hh).measure_inter_preimage_eq_mul _ _ hA hB]
 refine cN (λh0=>hs ?_) ?_
 ·refine qq ?_ h0
  filter_upwards[h.eval_zero_ae_eq_zero] with ω hω hS
  refine cc.2 λq hq=>?_
  have h1:=cc.1 hS q hq
  have h2:=cc.1 hS 1 (by simp)
  simp only[NNRat.cast_one,bz,hω,cH] at h1 h2
  have h3:(q:ℝ)<=1:=by exact_mod_cast hq
  have h4:(0:ℝ)<=q:=by positivity
  have h5:|(q:ℝ)*b hh ω|<=a/2:=by rw[aB,al h4];exact(aT (ar _) h3).trans h2
  change |b (q*hh) ω-((q:ℝ≥0):ℝ)*b hh ω|<=a
  rw[qc]
  have:=gl (b (q*hh) ω) (-((q:ℝ)*b hh ω))
  rw[gN,<-ou] at this
  linarith
 ·have hl:=h.hasLaw_eval hh
  have e2:(λω (_:Unit)=>b hh ω) ⁻¹' B=b hh ⁻¹' Icc (v-δ) (v+δ):=by ext ω;simp only[B,eg,mC,mem_Icc,a9];constructor<;>rintro⟨h1,h2⟩<;>constructor<;>linarith
  rw[e2,<-ix (hm _) measurableSet_Icc,hl.map_eq]
  intro h0
  have:=gaussianReal_absolutelyContinuous' (0:ℝ) (v:=hh) hh0.ne' h0
  simp at this;linarith
lemma lR {b:ℝ≥0->Ω->ℝ} (h:IsPreBrownianReal b μ) (hm:∀t,Measurable (b t)) (hc:∀ω,Continuous (b · ω)) {ψ:ℝ≥0->ℝ} {K:ℝ≥0} (hψ:LipschitzWith K ψ)
  {ε:ℝ} (hε:0<ε):∃A:Set (ℝ≥0->ℝ),MeasurableSet A/\μ ((λω t=>b t ω) ⁻¹' A)≠0 /\
   ∀ω,(λt=>b t ω)∈A->∀u≤1,|(b u ω-b 0 ω)-(ψ u-ψ 0)|<=ε:=by
 obtain⟨n0,hn0⟩:=lH (μ:=μ) hc (show 0<ε/4/2 by positivity)
 obtain⟨n1,hn1⟩:=eR (4*(K:ℝ)/ε)
 set N:ℕ:=max n0 n1+1
 set hh:ℝ≥0:=1/N
 have hN:(0:ℝ)<N:=by simp only[N];positivity
 have hh0:0<hh:=by simp only[hh,N];positivity
 have hNh:(N:ℝ)*hh=1:=by simp only[hh];push_cast;field_simp
 have hKh:(K:ℝ)*hh<=ε/4:=by
  have h1:(n1:ℝ)<=N:=by exact_mod_cast (by simp only[N];omega:n1<=N)
  have h2:4*(K:ℝ)<N*ε:=by rw[dh hε] at hn1;nlinarith
  have h3:(hh:ℝ)=1/N:=by simp[hh]
  rw[h3,mul_one_div,fA hN];linarith
 have short:μ ((λω t=>b t ω) ⁻¹' Sm (ε/4/2) hh)≠0:=λh0=>hn0 (eU (preimage_mono λf hf=>by
  have:=mem_iInter₂.1 hf (max n0 n1) (cP _ _)
  have e:hh=1/((max n0 n1:ℕ)+1):=by simp only[hh,N];push_cast;rfl
  rw[e];exact this) h0)
 set δ:=ε/4/N
 have hδ:0<δ:=by positivity
 set v:ℕ->ℝ:=λk=>ψ ((k+1:ℕ)*hh)-ψ (k*hh)
 set sh:ℕ->(ℝ≥0->ℝ)->(ℝ≥0->ℝ):=λk f t=>f (k*hh+t)-f (k*hh)
 have shm:∀k,Measurable (sh k):=λk=>by simp only[sh];fun_prop
 set A:ℕ→Set (ℝ≥0->ℝ):=λn=>⋂k<n,sh k ⁻¹' Ce (ε/4) (v k) δ hh
 have hA:∀n,MeasurableSet (A n):=λn=>.iInter λk=>.iInter λ_=>shm k (Ce_m _ _ _ _)
 have pos:∀n,μ ((λω t=>b t ω) ⁻¹' A n)≠0:=by
  intro n
  induction n with
  | zero=>simp[A]
  | succ n ih=>
   have e:(λω t=>b t ω) ⁻¹' A (n+1)=(λω t=>b t ω) ⁻¹' A n∩(λω t=>b (n*hh+t) ω-b (n*hh) ω) ⁻¹' Ce (ε/4) (v n) δ hh:=by
    ext ω;simp only[A,eg,cc,jA,i7]
    constructor
    ·intro h;exact⟨λk hk=>h k (Or.inl hk),h n (Or.inr rfl)⟩
    ·rintro⟨h1,h2⟩ k (hk | rfl)
     ·exact h1 k hk
     ·exact h2
   have h':=h.shift (n*hh)
   have hm':∀t,Measurable λω=>b (n*hh+t) ω-b (n*hh) ω:=λt=>(hm _).sub (hm _)
   have hp:μ ((λω t=>b (n*hh+t) ω-b (n*hh) ω) ⁻¹' Ce (ε/4) (v n) δ hh)≠0:=by
    refine pu h' hm' hh0 ?_ _ hδ
    rw[<-ix (aC _ hm') (Sm_m _ _),mN h' h hm' hm,ix (aC _ hm) (Sm_m _ _)]
    exact short
   set st:(Iic ((n:ℝ≥0)*hh)->ℝ)->(ℝ≥0->ℝ):=λf t=>f ⟨min t (n*hh),mem_Iic.2 (aI _ _)⟩
   have stm:Measurable st:=by simp only[st];fun_prop
   have e2:(λω t=>b t ω) ⁻¹' A n=(λω (t:Iic ((n:ℝ≥0)*hh))=>b t ω) ⁻¹' (st ⁻¹' A n):=by
    ext ω;simp only[A,eg,cc]
    refine forall₂_congr λk hk=>?_
    have hk1:((k:ℝ≥0)+1)*hh<=n*hh:=by gcongr;exact_mod_cast hk
    have e3:∀u≤hh,sh k (st λt:Iic ((n:ℝ≥0)*hh)=>b t ω) u=sh k (λt=>b t ω) u:=λu hu=>by
     simp only[sh,st]
     rw[eE (dm (by rw[kZ,bz];gcongr) hk1),eE (dm (by rw[kZ];exact le_self_add) hk1)]
    simp only[Ce,jA,mC,cc]
    rw[e3 hh aJ]
    refine and_congr Iff.rfl (forall_congr' λq=>?_)
    refine imp_congr_right λhq=>?_
    rw[e3 _ (aT (by positivity) hq)]
   rw[e,e2,(h.indepFun_shift (n*hh)).symm.measure_inter_preimage_eq_mul _ _ (stm (hA n)) (Ce_m _ _ _ _),<-e2]
   exact cN ih hp
 refine⟨A N,hA N,pos N,λω hω u hu=>?_⟩
 have hk:∀k<N,(λt=>b (k*hh+t) ω-b (k*hh) ω)∈Ce (ε/4) (v k) δ hh:=λk hk=>mem_iInter₂.1 hω k hk
 have grid:∀k≤N,|(b (k*hh) ω-b 0 ω)-(ψ (k*hh)-ψ 0)|<=k*δ:=λk=>by
  induction k with
  | zero=>intro _;simp
  | succ k ih=>
   intro hk1
   have h1:=ih (by omega)
   have h2:|(b (k*hh+hh) ω-b (k*hh) ω)-v k|<=δ:=(hk k (by omega)).1
   have e:((k+1:ℕ):ℝ≥0)*hh=k*hh+hh:=by push_cast;ring
   simp only[v,e] at h2
   rw[e]
   have e3:(b (k*hh+hh) ω-b 0 ω)-(ψ (k*hh+hh)-ψ 0)=((b (k*hh) ω-b 0 ω)-(ψ (k*hh)-ψ 0))+((b (k*hh+hh) ω-b (k*hh) ω)-(ψ (k*hh+hh)-ψ (k*hh))):=by ring
   rw[e3]
   refine(gl _ _).trans ?_
   push_cast;linarith
 obtain⟨k,hkN,s,hs,rfl⟩:∃k<N,∃s≤(1:ℝ≥0),u=k*hh+s*hh:=by
  have hN0:0<N:=by simp only[N];omega
  set k:=min ⌊(u:ℝ)*N⌋₊ (N-1)
  have hk1:(k:ℝ)<=u*N:=by
   refine dm ?_ (Nat.floor_le (by positivity))
   exact_mod_cast aO _ _
  have hk2:(u:ℝ)*N<=k+1:=by
   rcases fe ⌊(u:ℝ)*N⌋₊ (N-1) with h1 | h1
   ·have:k = ⌊(u:ℝ)*N⌋₊:=eE h1
    rw[this];exact(Nat.lt_floor_add_one _).le
   ·have h2:k=N-1:=gL h1
    have h3:((k:ℕ):ℝ)+1=N:=by rw[h2];push_cast [Nat.cast_sub (show 1<=N by omega)];ring
    rw[h3];exact aT hN.le (by exact_mod_cast hu)
  refine⟨k,(aI _ _).trans_lt (by omega),⟨u*N-k,by linarith⟩,?_,?_⟩
  ·exact NNReal.coe_le_coe.1 (show(u:ℝ)*N-k<=1 by linarith)
  ·apply NNReal.eq;push_cast
   change(u:ℝ)=k*hh+(u*N-k)*hh
   linear_combination (-(u:ℝ))*hNh
 have h1:=grid k hkN.le
 have h2:=hk k hkN
 have h3:|(b (k*hh+hh) ω-b (k*hh) ω)-v k|<=δ:=h2.1
 have h4:|(b (k*hh+s*hh) ω-b (k*hh) ω)-s*(b (k*hh+hh) ω-b (k*hh) ω)|<=ε/4:=by
  refine np (g:=λs=>(b (k*hh+s*hh) ω-b (k*hh) ω)-s*(b (k*hh+hh) ω-b (k*hh) ω)) ?_ (λq hq=>?_) s hs
  ·exact(((hc ω).comp (by fun_prop)).sub ai).sub ((NNReal.continuous_coe).mul ai)
  ·have:=cc.1 h2.2 q hq
   simpa only[qc] using this
 have e:((k+1:ℕ):ℝ≥0)*hh=k*hh+hh:=by push_cast;ring
 simp only[v,e] at h3
 have l1:=hψ.dist_le_mul (k*hh+hh) (k*hh)
 have l2:=hψ.dist_le_mul (k*hh+s*hh) (k*hh)
 rw[aP,g9] at l1 l2
 push_cast at l1 l2
 rw[cX,al (show(0:ℝ)<=hh from hh.2)] at l1
 rw[cX,al (show(0:ℝ)<=s*hh from bW s.2 hh.2)] at l2
 have hs':(s:ℝ)<=1:=by exact_mod_cast hs
 have hs0:(0:ℝ)<=s:=s.2
 have hkδ:(k:ℝ)*δ+δ<=ε/4:=by
  have h5:(k:ℝ)+1<=N:=by exact_mod_cast hkN
  have h6:(N:ℝ)*δ=ε/4:=by simp only[δ];field_simp
  nlinarith
 set x:=b (k*hh+hh) ω-b (k*hh) ω
 set y:=ψ (k*hh+hh)-ψ (k*hh)
 have h7:|(s:ℝ)*x|<=ε/4+δ:=by
  rw[aB,al hs0]
  refine(aT (ar _) hs').trans ?_
  have:|x|<=|x-y| + |y|:=by have:=gl (x-y) y;simpa using this
  linarith
 have h8:(K:ℝ)*(s*hh)<=ε/4:=by
  refine dm ?_ hKh
  exact ab (aT hh.2 hs') K.2
 rw[a9] at *
 constructor<;>linarith[h1.1,h1.2,h4.1,h4.2,h7.1,h7.2,l2.1,l2.2]
lemma PB.support {W:ℝ≥0->Ω->ℂ} (h:PB μ W) (s:ℝ≥0) {φ:ℝ≥0->ℂ} {K:ℝ≥0} (hφ:LipschitzWith K φ) {ε:ℝ} (hε:0<ε) :
  ∃A:Set Ω,MeasurableSet[Fu W s] A/\μ A≠0/\∀ω∈A,∀u≤1,‖(W (s+u) ω-W s ω)-(φ u-φ 0)‖<=ε:=by
 have h':=h.shift s
 have l1:LipschitzWith K λu=>(φ u).re:=bN λx y=>by rw[aP,<-gF];refine(aM _).trans ?_;rw[<-aq];exact hφ.dist_le_mul x y
 have l2:LipschitzWith K λu=>(φ u).im:=bN λx y=>by rw[aP,<-fm];refine(aN _).trans ?_;rw[<-aq];exact hφ.dist_le_mul x y
 obtain⟨A,hA,pA,sA⟩:=lR h'.r (λt=>bn.comp (h'.m t)) (λω=>lv.comp (h'.c ω)) l1 (bF hε)
 obtain⟨B,hB,pB,sB⟩:=lR h'.i (λt=>bo.comp (h'.m t)) (λω=>dG.comp (h'.c ω)) l2 (bF hε)
 refine⟨_,@MeasurableSet.inter Ω (Fu W s) ((λω t=>(W (s+t) ω-W s ω).re) ⁻¹' A) ((λω t=>(W (s+t) ω-W s ω).im) ⁻¹' B) ?_ ?_,?_,?_⟩
 ·exact(@aC _ _ _ (Fu W s) _ _ λt=>bn.comp (nR s t)) hA
 ·exact(@aC _ _ _ (Fu W s) _ _ λt=>bo.comp (nR s t)) hB
 ·rw[h'.ind.measure_inter_preimage_eq_mul _ _ hA hB];exact cN pA pB
 ·rintro ω ⟨h1,h2⟩ u hu
  have a1:=sA ω h1 u hu;have a2:=sB ω h2 u hu
  simp only[bG,bR,Complex.zero_re,Complex.zero_im,cH] at a1 a2
  refine(Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only[gF,fm] at a1 a2 ⊢
  linarith
end
end
section
open Complex Metric Set MeasureTheory Real InnerProductSpace Filter Topology ComplexConjugate Laplacian
open scoped ContDiff NNReal
section
variable{ν₁ ν₂:Measure ℝ} [IsFiniteMeasureOnCompacts ν₁] [IsFiniteMeasureOnCompacts ν₂] [NullSingletonClass ν₁] [NullSingletonClass ν₂]
lemma bU (ν:Measure ℝ) [IsFiniteMeasureOnCompacts ν] (a t:ℝ):ν (Ioc a t) < ⊤:=
 (iu cK).trans_lt du.measure_lt_top
lemma gC {ν:Measure ℝ} [IsFiniteMeasureOnCompacts ν] {E:Type*} [NormedAddCommGroup E] {f:ℝ->E} (hf:AEStronglyMeasurable f ν) {C:ℝ} (h:∀s,‖f s‖<=C) (a t:ℝ) :
  IntegrableOn f (Ioc a t) ν:=
 ⟨hf.restrict,by
  haveI:IsFiniteMeasure (ν.restrict (Ioc a t)):=⟨by rw[bJ];exact bU ν a t⟩
  exact fK (ac h)⟩
lemma ibp {f g:ℝ->ℝ} (hf:Measurable f) (hg:Measurable g) (hf1:∀s,‖f s‖<=1) (hg1:∀s,‖g s‖<=1) (a t:ℝ) :
  (∫s in Ioc a t,f s∂ν₁)*(∫s in Ioc a t,g s∂ν₂) =
   (∫s in Ioc a t,f s*(∫u in Ioc a s,g u∂ν₂)∂ν₁) +∫s in Ioc a t,g s*(∫u in Ioc a s,f u∂ν₁)∂ν₂:=by
 set I:=Ioc a t
 haveI i1:IsFiniteMeasure (ν₁.restrict I):=⟨by rw[bJ];exact bU ν₁ a t⟩
 haveI i2:IsFiniteMeasure (ν₂.restrict I):=⟨by rw[bJ];exact bU ν₂ a t⟩
 have hfi:Integrable f (ν₁.restrict I):=gC hf.aestronglyMeasurable hf1 a t
 have hgi:Integrable g (ν₂.restrict I):=gC hg.aestronglyMeasurable hg1 a t
 have hp:Integrable (λz:ℝ×ℝ=>f z.1*g z.2) ((ν₁.restrict I).prod (ν₂.restrict I)):=hfi.mul_prod hgi
 set A:Set (ℝ×ℝ):={z | z.2<=z.1}
 have hA:MeasurableSet A:=dJ oL oM
 rw[<-integral_prod_mul (μ:=ν₁.restrict I) (ν:=ν₂.restrict I) f g,<-integral_add_compl hA hp,
  <-fB hA,<-fB hA.compl]
 congr 1
 ·rw[integral_prod _ (hp.indicator hA)]
  refine bh bg λs hs=>?_
  beta_reduce
  rw[<-aj]
  have e:∀u,A.indicator (λz:ℝ×ℝ=>f z.1*g z.2) (s,u)=(Iic s).indicator (λu=>f s*g u) u:=λu=>by simp only[indicator,A,gm,mem_Iic]
  simp only[e]
  rw[fB iB,Measure.restrict_restrict iB]
  congr 2
  ext u;simp only[I,jA,mem_Iic,mem_Ioc]
  have:=hs.2
  constructor
  ·rintro⟨h1,h2,h3⟩;exact⟨h2,h1⟩
  ·rintro⟨h1,h2⟩;exact⟨h2,h1,h2.trans this⟩
 ·rw[integral_prod_symm _ (hp.indicator hA.compl)]
  refine bh bg λs hs=>?_
  beta_reduce
  rw[<-aj]
  have e:∀u,Aᶜ.indicator (λz:ℝ×ℝ=>f z.1*g z.2) (u,s)=(Iio s).indicator (λu=>g s*f u) u:=λu=>by simp only[indicator,A,mem_compl_iff,gm,mem_Iio,kr,bX]
  simp only[e]
  rw[fB l3,Measure.restrict_restrict l3]
  have:Iio s∩I=Ioo a s:=by
   ext u;simp only[I,jA,mem_Iio,mem_Ioc,mem_Ioo]
   have:=hs.2
   constructor
   ·rintro⟨h1,h2,h3⟩;exact⟨h2,h1⟩
   ·rintro⟨h1,h2⟩;exact⟨h2,h1,h2.le.trans this⟩
  rw[this]
  exact(setIntegral_congr_set Ioo_ae_eq_Ioc)
def dt (a b:ℂ):ℝ:=a.re*b.re+a.im*b.im
lemma dz (a:ℂ):dt a a=‖a‖^2:=by rw[<-ak,aH];rfl
lemma il (a b:ℂ):dt a b=dt b a:=by unfold dt;ring
lemma rg (a b c:ℂ):dt (a+b) c=dt a c+dt b c:=by unfold dt;simp;ring
lemma jw (a b c:ℂ):dt (a-b) c=dt a c-dt b c:=by unfold dt;simp;ring
lemma pd (a c:ℂ):dt (-a) c = -dt a c:=by unfold dt;simp;ring
lemma lM (a b:ℂ):|dt a b|<=‖a‖*‖b‖:=by
 refine lN ?_ (by positivity)
 rw[go,<-dz,<-dz];unfold dt
 nlinarith[ao (a.re*b.im-a.im*b.re)]
lemma qK (a b:ℂ):dt a b<=‖a‖*‖b‖:=(aD _).trans (lM a b)
lemma pe (a b:ℂ):-(‖a‖*‖b‖)<=dt a b:=(a9.1 (lM a b)).1
lemma nD:Continuous λz:ℂ× ℂ=>dt z.1 z.2:=by unfold dt;fun_prop
lemma iM {ν:Measure ℝ} [IsFiniteMeasureOnCompacts ν] [NullSingletonClass ν] {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:ℝ->E} (hf:AEStronglyMeasurable f ν) {C:ℝ} (h:∀s,‖f s‖<=C) (a:ℝ) :
  Continuous λt=>∫s in Ioc a t,f s∂ν:=by
 have hi:∀x y,IntervalIntegrable f ν x y:=λx y=>⟨gC hf h x y,gC hf h y x⟩
 have h1:=intervalIntegral.continuous_primitive hi a
 have:(λt=>∫s in Ioc a t,f s∂ν)=λt=>∫s in a..(max a t),f s∂ν:=by
  funext t
  rw[f6 (cP _ _)]
  rcases fe a t with h | h
  ·rw[gM h]
  ·rw[iC h,Ioc_self,Ioc_eq_empty (iO.2 h)]
 rw[this];exact h1.comp (ai.max gs)
lemma ibpc {f g:ℝ->ℂ} (hf:Measurable f) (hg:Measurable g) (hf1:∀s,‖f s‖<=1) (hg1:∀s,‖g s‖<=1) (a t:ℝ) :
  dt (∫s in Ioc a t,f s∂ν₁) (∫s in Ioc a t,g s∂ν₂) =
   (∫s in Ioc a t,dt (∫u in Ioc a s,g u∂ν₂) (f s)∂ν₁) +∫s in Ioc a t,dt (∫u in Ioc a s,f u∂ν₁) (g s)∂ν₂:=by
 have fi:=λs=>gC (ν:=ν₁) hf.aestronglyMeasurable hf1 a s
 have gi:=λs=>gC (ν:=ν₂) hg.aestronglyMeasurable hg1 a s
 have re':∀{ν:Measure ℝ} {f:ℝ->ℂ},(∀s,IntegrableOn f (Ioc a s) ν)->∀s,(∫u in Ioc a s,f u∂ν).re =∫u in Ioc a s,(f u).re∂ν:=λh s=>
  ((Complex.reCLM.integral_comp_comm (h s))).symm
 have im':∀{ν:Measure ℝ} {f:ℝ->ℂ},(∀s,IntegrableOn f (Ioc a s) ν)->∀s,(∫u in Ioc a s,f u∂ν).im =∫u in Ioc a s,(f u).im∂ν:=λh s=>
  ((Complex.imCLM.integral_comp_comm (h s))).symm
 have mr:∀{f:ℝ->ℂ},Measurable f->Measurable λs=>(f s).re:=λh=>bn.comp h
 have mi:∀{f:ℝ->ℂ},Measurable f->Measurable λs=>(f s).im:=λh=>bo.comp h
 have br:∀{f:ℝ->ℂ},(∀s,‖f s‖<=1)->∀s,‖(f s).re‖<=1:=λh s=>(aM _).trans (h s)
 have bi:∀{f:ℝ->ℂ},(∀s,‖f s‖<=1)->∀s,‖(f s).im‖<=1:=λh s=>(aN _).trans (h s)
 have h1:=ibp (ν₁:=ν₁) (ν₂:=ν₂) (mr hf) (mr hg) (br hf1) (br hg1) a t
 have h2:=ibp (ν₁:=ν₁) (ν₂:=ν₂) (mi hf) (mi hg) (bi hf1) (bi hg1) a t
 have ii:∀{ν ν':Measure ℝ} [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts ν'] [NullSingletonClass ν'] {p q:ℝ->ℝ},Measurable p->Measurable q->(∀s,‖p s‖<=1)->(∀s,‖q s‖<=1) ->
   IntegrableOn (λs=>p s *∫u in Ioc a s,q u∂ν') (Ioc a t) ν:=by
  intro ν ν' _ _ _ p q hp hq hp1 hq1
  have hc:=iM (ν:=ν') hq.aestronglyMeasurable hq1 a
  haveI:IsFiniteMeasure (ν.restrict (Ioc a t)):=⟨by rw[bJ];exact bU ν a t⟩
  obtain⟨C,hC⟩:=(du (a:=a) (b:=t)).exists_bound_of_continuousOn hc.continuousOn
  refine⟨(hp.mul hc.measurable).aestronglyMeasurable,fK (C:=C) ?_⟩
  filter_upwards[jW bg] with s hs
  rw[aw]
  calc
   _<=1*‖∫u in Ioc a s,q u∂ν'‖:=af (hp1 s) (ah _)
   _<=C:=by rw[bz];exact hC s (cK hs)
 unfold dt
 simp only[re' fi,re' gi,im' fi,im' gi]
 rw[h1,h2]
 have c:∀x y:ℝ,x*y=y*x:=bX
 rw[show(∫s in Ioc a t,((∫u in Ioc a s,(g u).re∂ν₂)*(f s).re+(∫u in Ioc a s,(g u).im∂ν₂)*(f s).im)∂ν₁) =
   (∫s in Ioc a t,(f s).re*(∫u in Ioc a s,(g u).re∂ν₂)∂ν₁) +∫s in Ioc a t,(f s).im*(∫u in Ioc a s,(g u).im∂ν₂)∂ν₁ by
  rw[<-aY (ii (mr hf) (mr hg) (br hf1) (br hg1)) (ii (mi hf) (mi hg) (bi hf1) (bi hg1))]
  exact cz (ac λs=>by simp only[c]),
  show(∫s in Ioc a t,((∫u in Ioc a s,(f u).re∂ν₁)*(g s).re+(∫u in Ioc a s,(f u).im∂ν₁)*(g s).im)∂ν₂) =
   (∫s in Ioc a t,(g s).re*(∫u in Ioc a s,(f u).re∂ν₁)∂ν₂) +∫s in Ioc a t,(g s).im*(∫u in Ioc a s,(f u).im∂ν₁)∂ν₂ by
  rw[<-aY (ii (mr hg) (mr hf) (br hg1) (br hf1)) (ii (mi hg) (mi hf) (bi hg1) (bi hf1))]
  exact cz (ac λs=>by simp only[c])]
 ring
lemma grow {ν:Measure ℝ} [IsFiniteMeasureOnCompacts ν] [NullSingletonClass ν] {f:ℝ->ℝ} (hf:Continuous f) (h0:∀s,0<=f s) {A c a T:ℝ} (hA:0<=A) (hc:0<=c)
  (h:∀t∈Icc a T,f t<=A+c *∫s in Ioc a t,f s∂ν) (n:ℕ) :
  ∀t∈Icc a T,2*c*ν.real (Ioc a t)<=n->A+c *∫s in Ioc a t,f s∂ν<=2^n*A:=by
 have hi:∀x y,IntegrableOn f (Ioc x y) ν:=λx y=>(hf.continuousOn.integrableOn_compact du).mono_set cK
 have hsp:∀u t,a<=u->u<=t->∫s in Ioc a t,f s∂ν=(∫s in Ioc a u,f s∂ν) +∫s in Ioc u t,f s∂ν:=λu t h1 h2=>by rw[<-gO h1 h2,setIntegral_union (kP aJ) bg (hi _ _) (hi _ _)]
 set G:=λt=>A+c *∫s in Ioc a t,f s∂ν
 have hG0:∀t,0<=G t:=λt=>add_nonneg hA (bW hc (lc bg λs _=>h0 s))
 have hmono:∀u t,a<=u->u<=t->G u<=G t:=λu t h1 h2=>by
  simp only[G];rw[hsp u t h1 h2]
  have:0<=∫s in Ioc u t,f s∂ν:=lc bg λs _=>h0 s
  have:=bW hc this;linarith
 have hm:∀u t,a<=u->u<=t->ν.real (Ioc a t)=ν.real (Ioc a u)+ν.real (Ioc u t):=λu t h1 h2=>by rw[<-gO h1 h2,measureReal_union (kP aJ) bg (bU ν _ _).ne (bU ν _ _).ne]
 have step:∀u t,a<=u->u<=t->t<=T->2*c*ν.real (Ioc u t)<=1->G t<=2*G u:=λu t h1 h2 h3 h4=>by
  have:∫s in Ioc u t,f s∂ν<=G t*ν.real (Ioc u t):=by
   calc
    _<=∫s in Ioc u t,G t∂ν:=dq (hi _ _) (dL (bU ν _ _).ne) bg λs hs=>
     (h s ⟨h1.trans hs.1.le,hs.2.trans h3⟩).trans (hmono s t (h1.trans hs.1.le) hs.2)
    _=_:=by rw[bD,ap,bX]
  have h5:G t=G u+c *∫s in Ioc u t,f s∂ν:=by simp only[G];rw[hsp u t h1 h2];ring
  have h6:=ab this hc
  have h7:=ab h4 (hG0 t)
  nlinarith
 induction n with
 | zero=>
  intro t ht h1
  have:=step a t aJ ht.1 ht.2 (h1.trans (by norm_num))
  rcases o9 hc with h2 | h2
  ·simp only[G,<-h2];simp
  ·have h3:ν.real (Ioc a t)=0:=cZ (by
    by_contra h4;push Not at h4
    have:0<2*c*ν.real (Ioc a t):=by positivity
    simp at h1;linarith) dK
   have h4:ν (Ioc a t)=0:=(measureReal_eq_zero_iff (bU ν _ _).ne).1 h3
   rw[mp.2 h4];simp
 | succ n ih=>
  intro t ht h1
  by_cases h2:2*c*ν.real (Ioc a t)<=n
  ·refine(ih t ht h2).trans ?_
   rw[kp];have:0<=2^n*A:=by positivity
   linarith
  ·push Not at h2
   have hcont:Continuous λu=>2*c*ν.real (Ioc a u):=by
    have:=iM (ν:=ν) (f:=λ_=>(1:ℝ)) aestronglyMeasurable_const (C:=1) (λ_=>by simp) a
    simp only[bD,ap,bf] at this
    exact ai.mul this
   obtain⟨u,hu,hu2⟩:=intermediate_value_Icc ht.1 hcont.continuousOn (show(n:ℝ)∈Icc _ _ from⟨by simp,h2.le⟩)
   simp only at hu2
   have h3:=ih u ⟨hu.1,hu.2.trans ht.2⟩ hu2.le
   have h4:=step u t hu.1 hu.2 ht.2 (by
    have:=hm u t hu.1 hu.2
    push_cast at h1
    rw[this,mul_add,hu2] at h1;linarith)
   calc
    G t<=2*G u:=h4
    _<=2*(2^n*A):=by linarith
    _=_:=by rw[kp];ring
lemma jx {ν:Measure ℝ} [IsFiniteMeasureOnCompacts ν] {H f:ℝ->ℂ} (hH:Continuous H) (hf:Measurable f) (h1:∀s,‖f s‖<=1) (a t:ℝ) :
  IntegrableOn (λs=>dt (H s) (f s)) (Ioc a t) ν:=by
 haveI:IsFiniteMeasure (ν.restrict (Ioc a t)):=⟨by rw[bJ];exact bU ν a t⟩
 obtain⟨C,hC⟩:=(du (a:=a) (b:=t)).exists_bound_of_continuousOn hH.continuousOn
 refine⟨(nD.measurable.comp (hH.measurable.prodMk hf)).aestronglyMeasurable,fK (C:=C) ?_⟩
 filter_upwards[jW bg] with s hs
 calc
  _<=‖H s‖*‖f s‖:=lM _ _
  _<=‖H s‖*1:=ab (h1 s) (ah _)
  _<=C:=by rw[bf];exact hC s (cK hs)
lemma qU {f g:ℝ->ℂ} (hf:Measurable f) (hg:Measurable g) (hf1:∀s,‖f s‖<=1) (hg1:∀s,‖g s‖<=1) (z:ℂ) (a t:ℝ) :
  ‖z+(∫s in Ioc a t,f s∂ν₁) -∫s in Ioc a t,g s∂ν₂‖^2=‖z‖^2 +
   2*(∫s in Ioc a t,dt (z+(∫u in Ioc a s,f u∂ν₁) -∫u in Ioc a s,g u∂ν₂) (f s)∂ν₁) -
   2 *∫s in Ioc a t,dt (z+(∫u in Ioc a s,f u∂ν₁) -∫u in Ioc a s,g u∂ν₂) (g s)∂ν₂:=by
 have cf:=iM (ν:=ν₁) hf.aestronglyMeasurable hf1 a
 have cg:=iM (ν:=ν₂) hg.aestronglyMeasurable hg1 a
 have lin:∀{ν:Measure ℝ} [IsFiniteMeasureOnCompacts ν] {f:ℝ->ℂ},Measurable f->(∀s,‖f s‖<=1)->dt z (∫s in Ioc a t,f s∂ν) =∫s in Ioc a t,dt z (f s)∂ν:=by
  intro ν _ f hf hf1
  let ℓ:ℂ →L[ℝ] ℝ:=z.re•Complex.reCLM+z.im•Complex.imCLM
  have hl:∀b,dt z b=ℓ b:=λb=>by simp[dt,ℓ]
  simp only[hl]
  exact(ℓ.integral_comp_comm (gC hf.aestronglyMeasurable hf1 a t)).symm
 have sp:∀{ν:Measure ℝ} [IsFiniteMeasureOnCompacts ν] {h:ℝ->ℂ},Measurable h->(∀s,‖h s‖<=1) ->
   ∫s in Ioc a t,dt (z+(∫u in Ioc a s,f u∂ν₁) -∫u in Ioc a s,g u∂ν₂) (h s)∂ν =
    (∫s in Ioc a t,dt z (h s)∂ν)+(∫s in Ioc a t,dt (∫u in Ioc a s,f u∂ν₁) (h s)∂ν) -∫s in Ioc a t,dt (∫u in Ioc a s,g u∂ν₂) (h s)∂ν:=by
  intro ν _ h hh hh1
  have i0:=jx (ν:=ν) (H:=λ_=>z) ai hh hh1 a t
  have i1:=jx (ν:=ν) cf hh hh1 a t
  have i2:=jx (ν:=ν) cg hh hh1 a t
  rw[<-aY i0 i1]
  refine jo ?_ (eh (i0.add i1) i2)
  refine cz (ac λs=>?_)
  simp only[jw,rg,Pi.add_apply]
 rw[sp hf hf1,sp hg hg1]
 have h1:=ibpc (ν₁:=ν₁) (ν₂:=ν₁) hf hf hf1 hf1 a t
 have h2:=ibpc (ν₁:=ν₂) (ν₂:=ν₂) hg hg hg1 hg1 a t
 have h3:=ibpc (ν₁:=ν₁) (ν₂:=ν₂) hf hg hf1 hg1 a t
 have h4:=lin (ν:=ν₁) hf hf1
 have h5:=lin (ν:=ν₂) hg hg1
 rw[<-dz,<-dz,<-h4,<-h5]
 set A:=∫s in Ioc a t,f s∂ν₁
 set B:=∫s in Ioc a t,g s∂ν₂
 have e:dt (z+A-B) (z+A-B)=dt z z+2*dt z A-2*dt z B+dt A A+dt B B-2*dt A B:=by unfold dt;simp;ring
 rw[e,h1,h2,h3];ring
end
end
section
open Complex Set MeasureTheory Real Filter Topology ComplexConjugate intervalIntegral
def ex' (t:ℝ):ℂ:=Complex.exp (t*I)
lemma oZ (n:ℤ) (c:ℂ):∫a in(0:ℝ)..2*π,(c*Complex.exp (n*a*I)).re=if n=0 then 2*π*c.re else 0:=by
 have hi:IntervalIntegrable (λa:ℝ=>c*Complex.exp (n*a*I)) volume 0 (2*π):=
  (by fun_prop:Continuous λa:ℝ=>c*Complex.exp (n*a*I)).intervalIntegrable _ _
 have h1:=reCLM.intervalIntegral_comp_comm hi
 simp only[ki] at h1
 rw[h1,ay]
 split_ifs with h
 ·subst h;simp;ring
 ·have h2:(n:ℂ)*I≠0:=cN (by exact_mod_cast h) I_ne_zero
  have h3:∫a in(0:ℝ)..2*π,Complex.exp (n*a*I)=0:=by
   have e:(λa:ℝ=>Complex.exp (n*a*I))=λa:ℝ=>Complex.exp ((n*I)*a):=by funext a;congr 1;ring
   rw[e,integral_exp_mul_complex h2]
   have:Complex.exp (n*I*((2*π:ℝ):ℂ))=1:=by rw[Complex.exp_eq_one_iff];exact⟨n,by push_cast;ring⟩
   rw[this];simp
  rw[h3,cx,zero_re]
lemma og {k l:ℕ} (hk:0<k) (b c:ℂ) :
  ∫a in(0:ℝ)..2*π,(Complex.exp (-(k*a)*I)*b).im*(Complex.exp (-(l*a)*I)*c).im =
   if k=l then π*(b*conj c).re else 0:=by
 have e:∀a:ℝ,(Complex.exp (-(k*a)*I)*b).im*(Complex.exp (-(l*a)*I)*c).im =
   (((b*conj c)*Complex.exp (((l-k:ℤ):ℂ)*a*I)).re-((b*c)*Complex.exp (((-(k+l):ℤ):ℂ)*a*I)).re)/2:=by
  intro a
  have h1:∀u v:ℂ,u.im*v.im=((u*conj v).re-(u*v).re)/2:=λu v=>by simp
  rw[h1]
  congr 3
  ·rw[gp,<-Complex.exp_conj]
   have:conj (-((l:ℂ)*a)*I)=l*a*I:=by simp
   rw[this]
   have:Complex.exp (((l-k:ℤ):ℂ)*a*I)=Complex.exp (-(k*a)*I)*Complex.exp (l*a*I):=by rw[<-oq];congr 1;push_cast;ring
   rw[this];ring
  ·have:Complex.exp (((-(k+l):ℤ):ℂ)*a*I)=Complex.exp (-(k*a)*I)*Complex.exp (-(l*a)*I):=by
    rw[<-oq];congr 1;push_cast;ring
   rw[this];ring
 simp_rw[e]
 have c1:∀(n:ℤ) (d:ℂ),IntervalIntegrable (λa:ℝ=>(d*Complex.exp (n*a*I)).re) volume 0 (2*π):=λn d=>
  (by fun_prop:Continuous λa:ℝ=>(d*Complex.exp (n*a*I)).re).intervalIntegrable _ _
 rw[nA,cC (c1 _ _) (c1 _ _),oZ,oZ]
 have h2:(-(k+l:ℤ):ℤ)≠0:=by omega
 rw[gj h2]
 by_cases h:k=l
 ·subst h;simp;ring
 ·rw[gj (by omega),gj h];simp
lemma gU {b c:ℕ->ℂ} (hb0:b 0=0) (hb:Summable λk=>‖b k‖) (hc:Summable λk=>‖c k‖)
  {u v:ℝ->ℝ} (hu:∀a:ℝ,HasSum (λk:ℕ=>(Complex.exp (-(k*a)*I)*b k).im) (u a))
  (hv:∀a:ℝ,HasSum (λk:ℕ=>(Complex.exp (-(k*a)*I)*c k).im) (v a)) :
  HasSum (λk=>π*(b k*conj (c k)).re) (∫a in(0:ℝ)..2*π,u a*v a):=by
 have nb:∀(d:ℕ->ℂ) (k:ℕ) (a:ℝ),|(Complex.exp (-(k*a)*I)*d k).im|<=‖d k‖:=λd k a=>by
  refine(aN _).trans ?_
  rw[aw]
  have:‖Complex.exp (-((k:ℂ)*a)*I)‖=1:=by have:=nU (-(k*a));push_cast at this;exact this
  rw[this,bz]
 have cont:∀(d:ℕ->ℂ) (k:ℕ),Continuous λa:ℝ=>(Complex.exp (-(k*a)*I)*d k).im:=λd k=>by fun_prop
 have cv:Continuous v:=by
  have:v=λa:ℝ=>∑' k:ℕ,(Complex.exp (-(k*a)*I)*c k).im:=funext λa=>(hv a).tsum_eq.symm
  rw[this]
  exact continuous_tsum (cont c) hc λk a=>by rw[ad];exact nb c k a
 have bv:∀a,|v a|<=∑' k,‖c k‖:=λa=>by
  rw[<-(hv a).tsum_eq,<-ad]
  refine(norm_tsum_le_tsum_norm (hc.of_nonneg_of_le (λ_=>ah _) λk=>?_)).trans
   (Summable.tsum_le_tsum (λk=>?_) (hc.of_nonneg_of_le (λ_=>ah _) λk=>?_) hc)
  all_goals first | exact(ad _).trans_le (nb c k a)
 have s1:HasSum (λk:ℕ=>∫a in(0:ℝ)..2*π,(Complex.exp (-(k*a)*I)*b k).im*v a) (∫a in(0:ℝ)..2*π,u a*v a):=by
  refine gr (λ(k:ℕ) (_:ℝ)=>‖b k‖*∑' k,‖c k‖) (λk=>?_) ?_ ?_ ?_ ?_
  ·exact((cont b k).mul cv).aestronglyMeasurable
  ·intro k;refine ac λa _=>?_
   rw[aw,ad,ad]
   exact aV (nb b k a) (bv a) (ar _) (ah _)
  ·exact ac λa _=>hb.mul_right _
  ·exact cI
  ·exact ac λa _=>(hu a).mul_right (v a)
 suffices h:∀k:ℕ,∫a in(0:ℝ)..2*π,(Complex.exp (-(k*a)*I)*b k).im*v a=π*(b k*conj (c k)).re by
  simpa only[h] using s1
 intro k
 have s2:HasSum (λl:ℕ=>∫a in(0:ℝ)..2*π,(Complex.exp (-(k*a)*I)*b k).im*(Complex.exp (-(l*a)*I)*c l).im)
   (∫a in(0:ℝ)..2*π,(Complex.exp (-(k*a)*I)*b k).im*v a):=by
  refine gr (λ(l:ℕ) (_:ℝ)=>‖b k‖*‖c l‖) (λl=>?_) ?_ ?_ ?_ ?_
  ·exact((cont b k).mul (cont c l)).aestronglyMeasurable
  ·intro l;refine ac λa _=>?_
   rw[aw,ad,ad]
   exact aV (nb b k a) (nb c l a) (ar _) (ah _)
  ·exact ac λa _=>hc.mul_left _
  ·exact cI
  ·exact ac λa _=>(hv a).mul_left _
 rcases eH k with h | h
 ·subst h;simp[hb0]
 ·simp_rw[og h] at s2
  have s3:=hasSum_ite_eq k (π*(b k*conj (c k)).re)
  have s4:(λl=>if k=l then π*(b k*conj (c l)).re else 0)=λl=>if l=k then π*(b k*conj (c k)).re else 0:=by
   funext l;by_cases h':k=l
   ·subst h';simp
   ·rw[gj h',gj (Ne.symm h')]
  rw[s4] at s2
  exact s2.unique s3
lemma oe (j:ℕ):∃φ:ℝ->ℝ,Continuous φ/\(∀s,φ s*Real.sin s^2=Real.sin (j*s)^2) /\
  ∫s in(0:ℝ)..π,φ s=π*j:=by
 have key:∀j:ℕ,∃ψ:ℝ->ℝ,Continuous ψ/\(∀s,ψ s*Real.sin s=Real.sin ((2*j+1)*s))/\∫s in(0:ℝ)..π,ψ s=π:=by
  intro j
  induction j with
  | zero=>exact⟨λ_=>1,ai,λs=>by simp,by simp⟩
  | succ j ih=>
   obtain⟨ψ,h1,h2,h3⟩:=ih
   refine⟨λs=>ψ s+2*Real.cos ((2*(j+1):ℝ)*s),by fun_prop,λs=>?_,?_⟩
   ·rw[kZ,h2];push_cast
    have e1:(2*((j:ℝ)+1)+1)*s=2*(j+1)*s+s:=by ring
    have e2:(2*(j:ℝ)+1)*s=2*(j+1)*s-s:=by ring
    rw[e1,e2,jB,Real.sin_sub];ring
   ·rw[aX (h1.intervalIntegrable _ _) ((by fun_prop:Continuous λs:ℝ=>2*Real.cos ((2*(j+1):ℝ)*s)).intervalIntegrable _ _),h3,
     ay]
    have h4:∫s in(0:ℝ)..π,Real.cos ((2*(j+1):ℝ)*s)=0:=by
     have hne:(2*((j:ℝ)+1))≠0:=by positivity
     rw[j8 _ hne,integral_cos]
     have:Real.sin (2*((j:ℝ)+1)*π)=0:=by have:=Real.sin_nat_mul_pi (2*(j+1));push_cast at this;exact this
     rw[this];simp
    rw[h4];ring
 induction j with
 | zero=>exact⟨λ_=>0,ai,λs=>by simp,by simp⟩
 | succ j ih=>
  obtain⟨φ,h1,h2,h3⟩:=ih
  obtain⟨ψ,p1,p2,p3⟩:=key j
  refine⟨λs=>φ s+ψ s,by fun_prop,λs=>?_,?_⟩
  ·have e:(φ s+ψ s)*Real.sin s^2=Real.sin (j*s)^2+(ψ s*Real.sin s)*Real.sin s:=by rw[<-h2];ring
   rw[e,p2];push_cast
   have e1:((j:ℝ)+1)*s=j*s+s:=by ring
   have e2:(2*(j:ℝ)+1)*s=j*s+(j*s+s):=by ring
   rw[e1,e2,jB (j*s) (j*s+s),jB,gR]
   linear_combination (-Real.sin (j*s)^2)*(bq s)
  ·rw[aX (h1.intervalIntegrable _ _) (p1.intervalIntegrable _ _),h3,p3];push_cast;ring
end
section
open Complex Metric Set MeasureTheory Real InnerProductSpace Filter Topology ComplexConjugate Laplacian
open scoped ContDiff NNReal
def PI (c:ℂ) (R:ℝ) (f:ℂ->ℝ) (w:ℂ):ℝ:=
 circleAverage (poissonKernel c w•f) c R
lemma gn {c:ℂ} {R:ℝ} (hR:0<R) {f:ℂ->ℝ} (hf:CircleIntegrable f c R) :
  HarmonicOnNhd (PI c R f) (ball c R):=by
 have hf':CircleIntegrable (λz=>(f z:ℂ)) c R:=by
  simp only[CircleIntegrable,fU] at hf ⊢
  exact Complex.ofRealCLM.integrable_comp hf
 set Rn:NNReal:=⟨R,hR.le⟩
 have hR':(0:NNReal)<Rn:=hR
 let G:ℂ->ℂ:=λw=>(2*π*I:ℂ)⁻¹•∮ z in C(c,R),(z-w)⁻¹•(f z:ℂ)
 have hG:AnalyticOnNhd ℂ G (ball c R):=by
  have:=(hasFPowerSeriesOn_cauchy_integral (R:=Rn) (c:=c) (f:=λz=>(f z:ℂ)) hf' hR').analyticOnNhd
  intro x hx
  refine this x ?_
  rw[Metric.eball_coe];exact hx
 intro w hw
 have h1:HarmonicAt (λw=>(2*G w-G c).re) w:=
  ((bC.mul (hG w hw)).sub bC).harmonicAt_re
 refine(cE ?_).2 h1
 filter_upwards[bt.mem_nhds hw] with v hv
 have hne:∀u∈ball c R,∀z∈sphere c R,z-u≠0:=by
  intro u hu z hz h
  rw[dD.1 h] at hz
  rw[mem_sphere] at hz;rw[bV] at hu;linarith
 have hint:∀u∈ball c R,CircleIntegrable (λz=>(z-u)⁻¹•(f z:ℂ)) c R:=by
  intro u hu
  have h:ContinuousOn (λz=>(z-u)⁻¹) (sphere c |R|):=by
   rw[ax hR]
   exact ContinuousOn.inv₀ (by fun_prop) (hne u hu)
  exact hf'.continuousOn_smul h
 have hc:c∈ball c R:=bO hR
 have e1:2*G v-G c=circleAverage (λz=>herglotzRieszKernel c v z•(f z:ℂ)) c R:=by
  rw[circleAverage_eq_circleIntegral hR.ne']
  simp only[G,ap]
  rw[mul_left_comm,<-lY,<-circleIntegral.integral_const_mul,<-circleIntegral.integral_sub]
  ·congr 1
   refine circleIntegral.integral_congr hR.le ?_
   intro z hz
   have h2:=hne v hv z hz
   have h3:=hne c hc z hz
   simp only[herglotzRieszKernel]
   have h4:z-c-(v-c)≠0:=by simpa using h2
   field_simp
   ring
  ·exact(hint v hv).const_smul (a:=(2:ℂ))
  ·exact hint c hc
 rw[e1]
 have h2:CircleIntegrable (λz=>herglotzRieszKernel c v z•(f z:ℂ)) c R:=
  hf'.continuousOn_smul (ka hv)
 have:=reCLM.circleAverage_comp_comm h2
 simp only[ki] at this
 rw[<-this,PI,j5]
 congr 1
 ext z
 simp
lemma nq {c w:ℂ} {R:ℝ} (hw:w∈ball c R):ContinuousOn (poissonKernel c w) (sphere c |R|):=by
 rw[j5]
 exact lv.comp_continuousOn (ka hw)
lemma kq {c w:ℂ} {R:ℝ} (hw:w∈ball c R) {f:ℂ->ℝ} (hf:CircleIntegrable f c R) :
 CircleIntegrable (poissonKernel c w•f) c R:=hf.continuousOn_smul (nq hw)
lemma ob {c w z:ℂ} {R:ℝ} (hw:w∈ball c R) (hz:z∈sphere c |R|) :
  0<=poissonKernel c w z:=by
 have h0:0<R:=pos_of_mem_ball hw
 rw[ax h0] at hz
 rw[poissonKernel]
 have a:‖z-c‖=R:=by simpa[aq] using hz
 have b:‖w-c‖<R:=by simpa[aq] using hw
 rw[a]
 have:‖w-c‖^2<=R^2:=by gcongr
 exact gX (by linarith) (by positivity)
lemma ke {c w:ℂ} {R:ℝ} (hw:w∈ball c R) {f g:ℂ->ℝ} (hf:CircleIntegrable f c R)
  (hg:CircleIntegrable g c R) (h:∀z∈sphere c |R|,f z<=g z):PI c R f w<=PI c R g w:=
 circleAverage_mono (kq hw hf) (kq hw hg) λz hz=>
  ab (h z hz) (ob hw hz)
lemma f0 {c w:ℂ} {R:ℝ} (hw:w∈ball c R) {f:ℂ->ℝ}
  (hf:HarmonicContOnCl f (ball c R)):PI c R f w=f w:=
 hf.circleAverage_poissonKernel_smul hw
lemma n9 (c z0:ℂ) (R A B:ℝ) :
  HarmonicOnNhd (λw:ℂ=>A+B*(2*R^2-2*((w-c)*conj (z0-c)).re)) univ:=by
 intro w _
 have:AnalyticAt ℂ (λw:ℂ=>(A:ℂ)+B*(2*R^2-2*((w-c)*conj (z0-c)))) w:=by fun_prop
 refine(cE (ac λv=>?_)).2 this.harmonicAt_re
 simp[<-ofReal_pow]
lemma lA {c z0 z:ℂ} {R:ℝ} (h0:z0∈sphere c R) (hz:z∈sphere c R) :
  2*R^2-2*((z-c)*conj (z0-c)).re=‖z-z0‖^2:=by
 have a:‖z-c‖=R:=by simpa[aq] using hz
 have b:‖z0-c‖=R:=by simpa[aq] using h0
 have e:z-z0=(z-c)-(z0-c):=by ring
 rw[e,<-ak,normSq_sub,ak,ak,a,b];ring
lemma nc {c z0:ℂ} {R:ℝ} (hR:0<R) {f:ℂ->ℝ} (hf:ContinuousOn f (sphere c R))
  (h0:z0∈sphere c R):Tendsto (PI c R f) (𝓝[ball c R] z0) (𝓝 (f z0)):=by
 have hfi:CircleIntegrable f c R:=hf.circleIntegrable hR.le
 rw[el]
 intro ε hε
 obtain⟨δ,hδ,hδ'⟩:=nO.1 (hf z0 h0) (ε/2) (by linarith)
 obtain⟨M,hM⟩:=(jc c R).exists_bound_of_continuousOn hf
 have hM0:0<=M:=(ah _).trans (hM z0 h0)
 set B:=2*M/δ^2
 have hB:0<=B:=by positivity
 have key:∀z∈sphere c R,|f z-f z0|<=ε/2+B*‖z-z0‖^2:=by
  intro z hz
  by_cases h:dist z z0<δ
  ·have:=hδ' hz h
   rw[aP] at this
   have:0<=B*‖z-z0‖^2:=by positivity
   linarith
  ·have h1:δ^2<=‖z-z0‖^2:=by
    rw[<-aq];push Not at h;gcongr
   have h2:2*M<=B*‖z-z0‖^2:=by
    calc
     2*M=B*δ^2:=by simp only[B];field_simp
     _<=_:=by gcongr
   have a:=hM z hz;have b:=hM z0 h0
   rw[ad] at a b
   have:=abs_sub (f z) (f z0)
   linarith
 let q:ℂ->ℝ:=λw=>2*R^2-2*((w-c)*conj (z0-c)).re
 have hq0:q z0=0:=by simp only[q];rw[lA h0 h0];simp
 have hqc:Continuous q:=by fun_prop
 have hq:∀ᶠ w in 𝓝[ball c R] z0,B*q w<ε/2:=by
  have:Tendsto (λw=>B*q w) (𝓝[ball c R] z0) (𝓝 (B*q z0)):=
   ((ai.mul hqc).tendsto z0).mono_left aZ
  rw[hq0,cx] at this
  exact this.eventually_lt_const (by linarith)
 filter_upwards[hq,aQ] with w hw hwb
 have hcs:∀A B:ℝ,HarmonicContOnCl (λw:ℂ=>A+B*q w) (ball c R):=λA B=>
  ((n9 c z0 R A B).mono (subset_univ _)).harmonicContOnCl
 have hci:∀A B:ℝ,CircleIntegrable (λw:ℂ=>A+B*q w) c R:=λA B=>
  (jp (by fun_prop)).circleIntegrable hR.le
 have up:=ke hwb hfi (hci (f z0+ε/2) B) (λz hz=>by
  rw[ax hR] at hz
  have:=(a9.1 (key z hz)).2
  simp only[q];rw[lA h0 hz];linarith)
 have lo:=ke hwb (hci (f z0-ε/2) (-B)) hfi (λz hz=>by
  rw[ax hR] at hz
  have:=(a9.1 (key z hz)).1
  simp only[q];rw[lA h0 hz];linarith)
 rw[f0 hwb (hcs _ _)] at up lo
 rw[aP,fF]
 constructor<;>linarith
def PM (c:ℂ) (R:ℝ) (f:ℂ->ℝ) (w:ℂ):ℝ:=
 open Classical in if w∈ball c R then PI c R f w else f w
lemma nL {c w:ℂ} {R:ℝ} {f:ℂ->ℝ} (h:w∈ball c R):PM c R f w=PI c R f w:=iX h
lemma fH {c w:ℂ} {R:ℝ} {f:ℂ->ℝ} (h:w∉ball c R):PM c R f w=f w:=gj h
lemma nM {c:ℂ} {R:ℝ} (hR:0<R) {f:ℂ->ℝ} (hf:CircleIntegrable f c R) :
  HarmonicOnNhd (PM c R f) (ball c R):=by
 intro w hw
 refine(cE ?_).2 (gn hR hf w hw)
 filter_upwards[bt.mem_nhds hw] with v hv using nL hv
lemma nN {c:ℂ} {R:ℝ} (hR:0<R) {f:ℂ->ℝ} {S:Set ℂ} (hS:closedBall c R⊆S)
  (hf:ContinuousOn f S):ContinuousOn (PM c R f) S:=by
 have hfs:ContinuousOn f (sphere c R):=hf.mono (bT.trans hS)
 intro w hw
 rcases iQ (dist w c) R with h | h | h
 ·have:=(nM hR (hfs.circleIntegrable hR.le) w h).1.continuousAt
  exact this.continuousWithinAt
 ·have hws:w∈sphere c R:=h
  have hn:w∉ball c R:=by simp[h]
  have:ContinuousWithinAt (PM c R f) (S∩ball c R∪S \ ball c R) w:=by
   rw[continuousWithinAt_union]
   constructor
   ·rw[ContinuousWithinAt,fH hn]
    refine((nc hR hfs hws).mono_left (nhdsWithin_mono _ i6)).congr' ?_
    filter_upwards[aQ] with v hv using(nL hv.2).symm
   ·refine((hf w hw).mono sdiff_subset).congr (λv hv=>fH hv.2) (fH hn)
  rwa [inter_union_sdiff] at this
 ·have hn:w∉ball c R:=by simp[h.le]
  refine(hf w hw).congr_of_eventuallyEq ?_ (fH hn)
  have:(closedBall c R)ᶜ∈𝓝 w:=eN.isOpen_compl.mem_nhds (by simp[h])
  filter_upwards[dO this] with v hv
  exact fH λh'=>hv (aS h')
lemma rl (c:ℂ) {r:ℝ} (hr:0<r) :
  circleAverage (λz:ℂ=>‖z‖^2) c r=‖c‖^2+r^2:=by
 let p:ℂ->ℝ:=λz=>((‖c‖^2+r^2:ℝ)+2*((z-c)*conj c)).re
 have hp:HarmonicOnNhd p univ:=λw _=>by
  have:AnalyticAt ℂ (λz:ℂ=>((‖c‖^2+r^2:ℝ):ℂ)+2*((z-c)*conj c)) w:=by fun_prop
  exact this.harmonicAt_re
 have h1:=(hp.mono (subset_univ (closedBall c |r|))).circleAverage_eq
 have h2:p c=‖c‖^2+r^2:=by simp[p,<-ofReal_pow]
 rw[<-h2,<-h1]
 refine circleAverage_congr_sphere λz hz=>?_
 rw[ax hr] at hz
 have a:‖z-c‖=r:=by simpa[aq] using hz
 have e:z=(z-c)+c:=by ring
 have:‖z‖^2=‖z-c‖^2+‖c‖^2+2*((z-c)*conj c).re:=by
  conv_lhs=>rw[e]
  rw[<-ak,normSq_add,ak,ak]
 simp only[p]
 rw[this,a]
 simp[<-ofReal_pow];ring
lemma maxP {U:Set ℂ} (hU:IsOpen U) (hb:Bornology.IsBounded U) {w:ℂ->ℝ} {M:ℝ}
  (hw:ContinuousOn w (closure U))
  (hm:∀c∈U,∃r > 0,closedBall c r⊆U/\w c<=circleAverage w c r)
  (hM:∀x∈frontier U,w x<=M):∀x∈closure U,w x<=M:=by
 intro x hx
 by_contra hlt
 push Not at hlt
 have hc:IsCompact (closure U):=hb.isCompact_closure
 obtain⟨B,hB⟩:=hc.isBounded.exists_norm_le
 set ε:=(w x-M)/(2*(B^2+1))
 have hε:0<ε:=div_pos (by linarith) (by positivity)
 have hεB:ε*B^2<w x-M:=by
  have:ε*(2*(B^2+1))=w x-M:=by simp only[ε];field_simp
  nlinarith[ao B]
 let φ:ℂ->ℝ:=λz=>w z+ε*‖z‖^2
 have hφ:ContinuousOn φ (closure U):=hw.add (by fun_prop)
 obtain⟨x0,h0,hmax⟩:=hc.exists_isMaxOn ⟨x,hx⟩ hφ
 have h1:φ x<=φ x0:=hmax hx
 have h2:x0∈U:=by
  by_contra hn
  have hf:x0∈frontier U:=by rw[hU.frontier_eq];exact⟨h0,hn⟩
  have a:=hM x0 hf
  have b:‖x0‖^2<=B^2:=by have:=hB x0 h0;gcongr
  have:φ x0<=M+ε*B^2:=by simp only[φ];gcongr
  have:w x<=φ x:=by simp only[φ];nlinarith[ao ‖x‖]
  linarith
 obtain⟨r,hr,hrU,hav⟩:=hm x0 h2
 have hs:sphere x0 r⊆closure U:=bT.trans (hrU.trans ag)
 have i1:CircleIntegrable w x0 r:=(hw.mono hs).circleIntegrable hr.le
 have i2:CircleIntegrable (λz:ℂ=>ε*‖z‖^2) x0 r:=
  (jp (by fun_prop)).circleIntegrable hr.le
 have h3:circleAverage φ x0 r<=φ x0:=
  circleAverage_mono_on_of_le_circle (i1.add i2) λz hz=>hmax (hs (by rwa [ax hr] at hz))
 have h4:circleAverage φ x0 r=circleAverage w x0 r+ε*(‖x0‖^2+r^2):=by
  rw[<-rl x0 hr]
  have:=circleAverage_fun_add i1 i2
  rw[this];congr 1
  exact circleAverage_fun_smul (a:=ε)
 have:φ x0=w x0+ε*‖x0‖^2:=rfl
 have:0<ε*r^2:=by positivity
 nlinarith
structure Sub (D:Set ℂ) (v:ℂ->ℝ):Prop where
 cont:ContinuousOn v (closure D)
 cmp:∀c r,0<r->closedBall c r⊆D->∀h:ℂ->ℝ,HarmonicContOnCl h (ball c r) ->
  (∀z∈sphere c r,v z<=h z)->∀z∈closedBall c r,v z<=h z
lemma lO {c:ℂ} {r:ℝ} (hr:0<r) {v:ℂ->ℝ} (hv:ContinuousOn v (closedBall c r)) :
  HarmonicContOnCl (PM c r v) (ball c r):=
 .mk_ball (nM hr ((hv.mono bT).circleIntegrable hr.le))
  (nN hr Subset.rfl hv)
lemma on (c:ℂ) {r:ℝ} (hr:0<r) (v:ℂ->ℝ):PI c r v c=circleAverage v c r:=by
 refine circleAverage_congr_sphere λz hz=>?_
 rw[ax hr] at hz
 have a:‖z-c‖=r:=by simpa[aq] using hz
 simp[poissonKernel,a,hr.ne']
lemma Sub.mean {D:Set ℂ} {v:ℂ->ℝ} (h:Sub D v) {c:ℂ} {r:ℝ} (hr:0<r)
  (hD:closedBall c r⊆D):v c<=circleAverage v c r:=by
 have:=h.cmp c r hr hD _ (lO hr (h.cont.mono (hD.trans ag)))
  (λz hz=>(fH (by rw[mem_sphere] at hz;simp[hz])).ge) c (eM hr.le)
 rwa [nL (bO hr),on c hr] at this
lemma Sub.le_harm {D:Set ℂ} (hD:IsOpen D) (hb:Bornology.IsBounded D) {v h:ℂ->ℝ}
  (hv:Sub D v) (hh:HarmonicContOnCl h D) (hf:∀x∈frontier D,v x<=h x) :
  ∀x∈closure D,v x<=h x:=by
 intro x hx
 have:=maxP hD hb (w:=λz=>v z-h z) (M:=0) (hv.cont.sub hh.continuousOn) ?_
  (λx hx=>by linarith[hf x hx]) x hx
 ·linarith
 ·intro c hc
  obtain⟨r,hr,hrD⟩:=ef.mem_iff.1 (hD.mem_nhds hc)
  refine⟨r,hr,hrD,?_⟩
  have hs:sphere c r⊆closure D:=bT.trans (hrD.trans ag)
  rw[circleAverage_fun_sub ((hv.cont.mono hs).circleIntegrable hr.le)
   ((hh.continuousOn.mono hs).circleIntegrable hr.le)]
  have e:circleAverage h c r=h c:=
   (hh.harmonicOnNhd.mono (by rwa [ax hr])).circleAverage_eq
  rw[e]
  linarith[hv.mean hr hrD]
lemma eQ {U:Set ℂ} (hU:IsOpen U) (hb:Bornology.IsBounded U) {h1 h2:ℂ->ℝ}
  (a:HarmonicContOnCl h1 U) (b:HarmonicContOnCl h2 U) (hf:∀x∈frontier U,h1 x<=h2 x) :
  ∀x∈closure U,h1 x<=h2 x:=by
 intro x hx
 have:=maxP hU hb (w:=λz=>h1 z-h2 z) (M:=0) (a.continuousOn.sub b.continuousOn) ?_
  (λx hx=>by linarith[hf x hx]) x hx
 ·linarith
 ·intro c hc
  obtain⟨r,hr,hrD⟩:=ef.mem_iff.1 (hU.mem_nhds hc)
  exact⟨r,hr,hrD,(((a.harmonicOnNhd.sub b.harmonicOnNhd).mono
   (by rwa [ax hr])).circleAverage_eq (c:=c)).ge⟩
lemma Sub.le_mod {D:Set ℂ} {v:ℂ->ℝ} (h:Sub D v) {c:ℂ} {r:ℝ} (hr:0<r)
  (hD:closedBall c r⊆D) (x:ℂ):v x<=PM c r v x:=by
 by_cases hx:x∈ball c r
 ·exact h.cmp c r hr hD _ (lO hr (h.cont.mono (hD.trans ag)))
   (λz hz=>(fH (by rw[mem_sphere] at hz;simp[hz])).ge) x (aS hx)
 ·rw[fH hx]
lemma Sub.mod {D:Set ℂ} {v:ℂ->ℝ} (h:Sub D v) {c:ℂ} {r:ℝ} (hr:0<r)
  (hD:closedBall c r⊆D):Sub D (PM c r v):=by
 have hpc:=nN hr (hD.trans ag) h.cont
 refine⟨hpc,?_⟩
 intro a s hs haD g hg hle z hz
 have hv:∀z∈closedBall a s,v z<=g z:=
  h.cmp a s hs haD g hg λz hz=>(h.le_mod hr hD z).trans (hle z hz)
 by_cases hzr:z∈ball c r
 swap
 ·rw[fH hzr];exact hv z hz
 rcases(cy.1 hz).lt_or_eq with hzs | hzs
 swap
 ·exact hle z hzs
 have hUo:IsOpen (ball a s∩ball c r):=bt.inter bt
 refine eQ hUo (mD.subset au)
  ((lO hr (h.cont.mono (hD.trans ag))).mono i6)
  (hg.mono au) ?_ z (ag ⟨hzs,hzr⟩)
 intro x hx
 have hxa:x∈closedBall a s:=
  cL (au.trans aS) eN hx.1
 by_cases hxr:x∈ball c r
 ·refine hle x ?_
  rcases(cy.1 hxa).lt_or_eq with h' | h'
  ·exact absurd (show x∈ball a s∩ball c r from⟨h',hxr⟩)
    (by have:=hx.2;rwa [hUo.interior_eq] at this)
  ·exact h'
 ·rw[fH hxr];exact hv x hxa
lemma iz {g:ℂ->ℝ} {x:ℂ} (hg:ContDiffAt ℝ 2 g x) (hm:IsLocalMax g x) (e:ℂ) :
  iteratedFDeriv ℝ 2 g x ![e,e]<=0:=by
 rw[iT]
 simp only[Matrix.cons_val_zero,Matrix.cons_val_one]
 by_contra hlt
 push Not at hlt
 let l:ℝ->ℂ:=λt=>x+t*e
 have hl:∀t,HasDerivAt l e t:=λt=>by
  have:=((bu t).ofReal_comp.mul_const e).const_add x
  simpa[l] using this
 have hl0:l 0=x:=by simp[l]
 have hlc:Tendsto l (𝓝 0) (𝓝 x):=by have:=(hl 0).continuousAt.tendsto;rwa [hl0] at this
 have h1:∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt (g∘l) (fderiv ℝ g (l t) e) t:=by
  have:∀ᶠ y in 𝓝 x,ContDiffAt ℝ 2 g y:=hg.eventually (by simp)
  filter_upwards[hlc.eventually this] with t ht
  exact(ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)
 have h2:deriv (g∘l) =ᶠ[𝓝 0] λt=>fderiv ℝ g (l t) e:=h1.mono λt ht=>ht.deriv
 have hd:DifferentiableAt ℝ (fderiv ℝ g) x:=
  (hg.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
 have h3:HasDerivAt (λt=>fderiv ℝ g (l t) e) (fderiv ℝ (fderiv ℝ g) x e e) 0:=by
  have a:HasDerivAt (λt=>fderiv ℝ g (l t)) (fderiv ℝ (fderiv ℝ g) x e) 0:=by
   have b:=hd.hasFDerivAt;rw[<-hl0] at b
   have:=b.comp_hasDerivAt (0:ℝ) (hl 0)
   rwa [hl0] at this
  exact a.clm_apply (fq _ e) |>.congr_deriv (by simp)
 have h4:deriv (deriv (g∘l)) 0=fderiv ℝ (fderiv ℝ g) x e e:=by rw[h2.deriv_eq];exact h3.deriv
 have hmax:IsLocalMax (g∘l) 0:=by
  have:∀ᶠ t in 𝓝 (0:ℝ),g (l t)<=g x:=hlc.eventually hm
  filter_upwards[this] with t ht
  simpa[hl0] using ht
 have hmin:IsLocalMin (g∘l) 0:=
  nw (by rw[h4];exact hlt) hmax.deriv_eq_zero
   (h1.self_of_nhds.continuousAt)
 have hconst:(g∘l) =ᶠ[𝓝 0] λ_=>(g∘l) 0:=by filter_upwards[hmax,hmin] with t a b using cZ a b
 have h5:deriv (deriv (g∘l)) 0=0:=by
  have:deriv (g∘l) =ᶠ[𝓝 0] deriv λ_=>(g∘l) 0:=hconst.deriv
  rw[this.deriv_eq];simp
 linarith
lemma kx {g:ℂ->ℝ} {x:ℂ} (hg:ContDiffAt ℝ 2 g x) (hm:IsLocalMax g x) :
  Δ g x<=0:=by
 rw[dS]
 have:=iz hg hm 1
 have:=iz hg hm I
 simp only at *
 linarith
lemma iK {D:Set ℂ} {F:ℂ->ℝ} (hF:ContDiff ℝ 2 F) (hp:∀x∈D,0<Δ F x) :
  Sub D F:=by
 refine⟨hF.continuous.continuousOn,?_⟩
 intro c r hr hD h hh hle z hz
 by_contra hlt
 push Not at hlt
 have hcc:ContinuousOn (λz=>F z-h z) (closedBall c r):=
  hF.continuous.continuousOn.sub hh.continuousOn_ball
 obtain⟨x0,h0,hmax⟩:=(eL c r).exists_isMaxOn ⟨z,hz⟩ hcc
 have hz':F z-h z<=F x0-h x0:=hmax hz
 rcases(cy.1 h0).lt_or_eq with h1 | h1
 ·have hb:closedBall c r∈𝓝 x0:=Filter.mem_of_superset (bt.mem_nhds h1) aS
  have hlm:IsLocalMax (F-h) x0:=hmax.isLocalMax hb
  have hh1:=hh.harmonicOnNhd x0 h1
  have:Δ (F-h) x0<=0:=kx (hF.contDiffAt.sub hh1.1) hlm
  rw[hF.contDiffAt.laplacian_sub hh1.1,hh1.2.self_of_nhds] at this
  have:=hp x0 (hD h0)
  simp at *
  linarith
 ·have:=hle x0 h1
  linarith
lemma mO (x:ℂ):Δ (λz:ℂ=>‖z‖^2) x=4:=by
 have h1:∀y:ℂ,HasFDerivAt (λz:ℂ=>‖z‖^2) (2•(innerSL ℝ y)) y:=λy=>
  (it y).hasFDerivAt
 have h2:fderiv ℝ (λz:ℂ=>‖z‖^2)=λy=>2•(innerSL ℝ y):=funext λy=>(h1 y).fderiv
 have h3:fderiv ℝ (fderiv ℝ (λz:ℂ=>‖z‖^2)) x=2•(innerSL ℝ:ℂ →L[ℝ] ℂ →L[ℝ] ℝ):=by
  rw[h2]
  exact((2•(innerSL ℝ:ℂ →L[ℝ] ℂ →L[ℝ] ℝ)).hasFDerivAt (x:=x)).fderiv
 rw[dS]
 simp only[iT,h3]
 have a1:(innerSL ℝ:ℂ →L[ℝ] ℂ →L[ℝ] ℝ) 1 1=1:=by rw[k6,gT];simp
 have a2:(innerSL ℝ:ℂ →L[ℝ] ℂ →L[ℝ] ℝ) I I=1:=by rw[k6,gT];simp
 simp[a1,a2]
 norm_num
def jq (D:Set ℂ) (x0:ℂ):Prop:=∃b:ℂ->ℝ,HarmonicContOnCl b D/\b x0=0 /\
 ∀x∈closure D,x≠x0->0<b x
def dsc (n:ℕ):ℂ×ℝ:=TopologicalSpace.denseSeq (ℂ×ℝ) (Nat.unpair n).1
def itr (D:Set ℂ) (v:ℂ->ℝ):ℕ->ℂ->ℝ
 | 0=>v
 | n+1=>open Classical in
  if 0<(dsc n).2/\closedBall (dsc n).1 (dsc n).2⊆D then PM (dsc n).1 (dsc n).2 (itr D v n)
  else itr D v n
lemma j7 {D:Set ℂ} {v:ℂ->ℝ} (h:Sub D v) (n:ℕ):Sub D (itr D v n):=by
 induction n with
 | zero=>exact h
 | succ n ih=>
  rw[itr];split_ifs with hc
  ·exact ih.mod hc.1 hc.2
  ·exact ih
lemma rc {D:Set ℂ} {v:ℂ->ℝ} (h:Sub D v) (n:ℕ) (x:ℂ):itr D v n x<=itr D v (n+1) x:=by
 rw[itr];split_ifs with hc
 ·exact(j7 h n).le_mod hc.1 hc.2 x
 ·exact aJ
lemma l8 {D:Set ℂ} {v:ℂ->ℝ} (h:Sub D v) (x:ℂ):Monotone λn=>itr D v n x:=
 monotone_nat_of_le_succ λn=>rc h n x
lemma lC {D:Set ℂ} {v:ℂ->ℝ} (n:ℕ) {x:ℂ} (hx:x∉D):itr D v n x=v x:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  rw[itr];split_ifs with hc
  ·rw[fH λh=>hx (hc.2 (aS h)),ih]
  ·exact ih
lemma m6 {D:Set ℂ} (hD:IsOpen D) {x:ℂ} (hx:x∈D) :
  ∃j:ℕ,let p:=TopologicalSpace.denseSeq (ℂ×ℝ) j
   0<p.2/\closedBall p.1 p.2⊆D/\x∈ball p.1 p.2:=by
 obtain⟨r,hr,hrD⟩:=ef.mem_iff.1 (hD.mem_nhds hx)
 have hO:IsOpen (ball x (r/4) ×ˢ Ioo (r/4) (r/2)):=bt.prod isOpen_Ioo
 obtain⟨j,hp⟩:=(TopologicalSpace.denseRange_denseSeq (ℂ×ℝ)).exists_mem_open hO
  ⟨(x,3*r/8),bO (by linarith),by constructor<;>simp only<;>linarith⟩
 refine⟨j,?_⟩
 obtain⟨h1,h2,h3⟩:=hp
 rw[bV] at h1
 refine⟨by linarith,λy hy=>hrD ?_,?_⟩
 ·rw[cy] at hy ⊢
  linarith[ll y (TopologicalSpace.denseSeq (ℂ×ℝ) j).1 x]
 ·rw[bV,jk];linarith
lemma iE {D:Set ℂ} (hD:IsOpen D) (hb:Bornology.IsBounded D)
  (hbar:∀x∈frontier D,jq D x) {v:ℂ->ℝ} (hv:Sub D v) :
  ∃u:ℂ->ℝ,HarmonicContOnCl u D/\∀x∈frontier D,u x=v x:=by
 have hK:IsCompact (closure D):=hb.isCompact_closure
 obtain⟨M,hM⟩:=hK.exists_bound_of_continuousOn hv.cont
 have hfc:frontier D⊆closure D:=aL
 have hfn:∀x∈frontier D,x∉D:=λx hx h=>by rw[hD.frontier_eq] at hx;exact hx.2 h
 have up:∀n,∀x∈closure D,itr D v n x<=M:=λn=>
  (j7 hv n).le_harm hD hb (bI) λx hx=>by rw[lC n (hfn x hx)];exact(a9.1 (hM x (hfc hx))).2
 let u:ℂ->ℝ:=λx=>⨆ n,itr D v n x
 have bdd:∀x∈closure D,BddAbove (range λn=>itr D v n x):=λx hx=>
  ⟨M,by rintro _ ⟨n,rfl⟩;exact up n x hx⟩
 have lim:∀x∈closure D,Tendsto (λn=>itr D v n x) atTop (𝓝 (u x)):=λx hx=>
  tendsto_atTop_ciSup (l8 hv x) (bdd x hx)
 have low:∀n x,v x<=itr D v n x:=λn x=>l8 hv x (Nat.zero_le n)
 have hub:∀x∈frontier D,u x=v x:=λx hx=>by simp only[u,lC _ (hfn x hx)];exact ciSup_const
 have hharm:HarmonicOnNhd u D:=by
  intro x hx
  obtain⟨j,hr,hs,hxb⟩:=m6 hD hx
  set c:=(TopologicalSpace.denseSeq (ℂ×ℝ) j).1
  set r:=(TopologicalSpace.denseSeq (ℂ×ℝ) j).2
  have hsc:sphere c r⊆closure D:=bT.trans (hs.trans ag)
  have hbnd:∀n,∀z∈closure D,‖itr D v n z‖<=M:=λn z hz=>
   a9.2 ⟨(a9.1 (hM z hz)).1.trans (low n z),up n z hz⟩
  have hcm:∀θ,circleMap c r θ∈sphere c r:=λθ=>circleMap_mem_sphere c hr.le θ
  have hci:∀n,CircleIntegrable (itr D v n) c r:=λn=>
   ((j7 hv n).cont.mono hsc).circleIntegrable hr.le
  have hlimθ:∀θ,Tendsto (λn=>itr D v n (circleMap c r θ)) atTop (𝓝 (u (circleMap c r θ))):=
   λθ=>lim _ (hsc (hcm θ))
  have humeas:AEStronglyMeasurable (λθ=>u (circleMap c r θ)) (volume.restrict (uIoc 0 (2*π))):=
   aestronglyMeasurable_of_tendsto_ae atTop
    (λn=>(fU.1 (hci n)).aestronglyMeasurable)
    (ac hlimθ)
  have huM:∀z∈closure D,‖u z‖<=M:=λz hz=>
   gq (lim z hz).norm (ac λn=>hbnd n z hz)
  have hcu:CircleIntegrable u c r:=by
   rw[CircleIntegrable,fU]
   exact⟨humeas,HasFiniteIntegral.restrict_of_bounded M
    (by simp[uIoc]) (ac λθ=>huM _ (hsc (hcm θ)))⟩
  have key:∀w∈ball c r,u w=PI c r u w:=by
   intro w hw
   have hwD:w∈closure D:=ag (hs (aS hw))
   have t1:Tendsto (λk=>itr D v (Nat.pair j k+1) w) atTop (𝓝 (u w)):=by
    have:Tendsto (λk=>Nat.pair j k+1) atTop atTop:=
     tendsto_atTop_mono (λk=>(Nat.right_le_pair j k).trans (Nat.le_succ _)) tendsto_id
    exact(lim w hwD).comp this
   have e1:∀k,itr D v (Nat.pair j k+1) w=PI c r (itr D v (Nat.pair j k)) w:=by
    intro k
    have e:dsc (Nat.pair j k)=(c,r):=by simp[dsc,c,r]
    rw[itr,e,iX ⟨hr,hs⟩,nL hw]
   have t2:Tendsto (λn=>PI c r (itr D v n) w) atTop (𝓝 (PI c r u w)):=by
    obtain⟨K,hK⟩:=(jc c |r|).exists_bound_of_continuousOn (nq hw)
    have hcm':∀θ,circleMap c r θ∈sphere c |r|:=circleMap_mem_sphere' c r
    have hK0:0<=K:=(ah _).trans (hK _ (hcm' 0))
    simp only[PI,circleAverage]
    refine Tendsto.const_smul ?_ _
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (λ_=>K*M) ?_ ?_ ?_ ?_
    ·exact ac λn=>
      (fU.1 (kq hw (hci n))).aestronglyMeasurable
    ·refine ac λn=>ac λθ _=>?_
     simp only[Pi.smul_apply',ap,aw]
     exact aV (hK _ (hcm' θ)) (hbnd n _ (hsc (hcm θ))) (ah _) hK0
    ·exact cI
    ·refine ac λθ _=>?_
     exact(hlimθ θ).const_mul _
   have t3:Tendsto (λk=>PI c r (itr D v (Nat.pair j k)) w) atTop (𝓝 (PI c r u w)):=
    t2.comp (tendsto_atTop_mono (λk=>Nat.right_le_pair j k) tendsto_id)
   exact bx t1 (by simpa only[e1] using t3)
  refine(cE ?_).2 (gn hr hcu x hxb)
  filter_upwards[bt.mem_nhds hxb] with w hw using key w hw
 refine⟨u,⟨hharm,?_⟩,hub⟩
 intro x hx
 by_cases hxD:x∈D
 ·exact(hharm x hxD).1.continuousAt.continuousWithinAt
 have hxf:x∈frontier D:=by rw[hD.frontier_eq];exact⟨hx,hxD⟩
 obtain⟨b,hbh,hb0,hbp⟩:=hbar x hxf
 rw[ContinuousWithinAt,hub x hxf,el]
 intro ε hε
 obtain⟨δ,hδ,hδ'⟩:=nO.1 (hv.cont x hx) (ε/2) (by linarith)
 have hC:∃C:ℝ,0<=C/\∀z∈closure D,v z<=v x+ε/2+C*b z:=by
  have hKc:IsCompact (closure D \ ball x δ):=hK.diff bt
  have hbn:∀z∈closure D,0<=b z:=λz hz=>by
   by_cases h:z=x
   ·rw[h,hb0]
   ·exact(hbp z hz h).le
  rcases(closure D \ ball x δ).eq_empty_or_nonempty with he | hne
  ·refine⟨0,aJ,λz hz=>?_⟩
   have:z∈ball x δ:=by by_contra h;exact(he ▸ (⟨hz,h⟩:z∈closure D \ ball x δ):z∈(∅:Set ℂ))
   have:=fF.1 (hδ' hz this);linarith[this.2]
  ·obtain⟨z0,hz0,hmin⟩:=hKc.exists_isMinOn hne (hbh.continuousOn.mono sdiff_subset)
   have hp:0<b z0:=hbp z0 hz0.1 (by rintro rfl;exact hz0.2 (bO hδ))
   have hM0:0<=M:=(ah _).trans (hM x hx)
   refine⟨2*M/b z0,by positivity,λz hz=>?_⟩
   by_cases h:z∈ball x δ
   ·have h1:=fF.1 (hδ' hz h)
    have:0<=2*M/b z0*b z:=bW (by positivity) (hbn z hz)
    linarith[h1.2]
   ·have h1:b z0<=b z:=hmin ⟨hz,h⟩
    have h2:2*M<=2*M/b z0*b z:=by
     calc
      2*M=2*M/b z0*b z0:=by field_simp
      _<=_:=by gcongr
    have a1:=(a9.1 (hM z hz)).2
    have a2:=(a9.1 (hM x hx)).1
    linarith
 obtain⟨C,hC0,hCb⟩:=hC
 have hup:∀z∈closure D,u z<=v x+ε/2+C*b z:=λz hz=>by
  refine ciSup_le λn=>?_
  have hh:HarmonicContOnCl (λz=>v x+ε/2+C*b z) D:=by
   have:=(hbh.const_smul (c:=C)).const_add (v x+ε/2)
   exact this
  refine(j7 hv n).le_harm hD hb hh (λy hy=>?_) z hz
  rw[lC n (hfn y hy)];exact hCb y (hfc hy)
 have hbt:∀ᶠ z in 𝓝[closure D] x,C*b z<ε/2:=by
  have:Tendsto (λz=>C*b z) (𝓝[closure D] x) (𝓝 (C*b x)):=
   (hbh.continuousOn x hx).const_mul C
  rw[hb0,cx] at this
  exact this.eventually_lt_const (by linarith)
 filter_upwards[hbt,aQ,dO (bm x hδ)] with z h1 h2 h3
 have h4:=fF.1 (hδ' h2 h3)
 have h5:=hup z h2
 have h6:v z<=u z:=le_ciSup (bdd z h2) 0
 rw[aP,fF]
 constructor<;>linarith[h4.1]
lemma oj {D:Set ℂ} (hD:IsOpen D) (hb:Bornology.IsBounded D)
  (hbar:∀x∈frontier D,jq D x) {F:ℂ->ℝ} (hF:ContDiff ℝ 2 F) :
  ∃u:ℂ->ℝ,HarmonicContOnCl u D/\∀x∈frontier D,u x=F x:=by
 have hK:IsCompact (closure D):=hb.isCompact_closure
 have hsq:ContDiff ℝ 2 (λz:ℂ=>‖z‖^2):=contDiff_norm_sq ℝ
 have hlc:Continuous (Δ F):=by
  rw[dS]
  have:=hF.continuous_iteratedFDeriv (m:=2) aJ
  fun_prop
 obtain⟨M,hM⟩:=hK.exists_bound_of_continuousOn hlc.continuousOn
 have hM0:0<=|M|:=ar M
 have hsm:ContDiff ℝ 2 ((|M| + 1)•λz:ℂ=>‖z‖^2):=hsq.const_smul (|M| + 1)
 have s1:Sub D (F+(|M| + 1)•λz:ℂ=>‖z‖^2):=by
  refine iK (hF.add hsm) λx hx=>?_
  rw[hF.contDiffAt.laplacian_add hsm.contDiffAt,laplacian_smul _ hsq.contDiffAt,mO]
  have:=(a9.1 (hM x (ag hx))).1
  simp only[ap]
  linarith[aD M]
 have s2:Sub D ((|M| + 1)•λz:ℂ=>‖z‖^2):=by
  refine iK hsm λx hx=>?_
  rw[laplacian_smul _ hsq.contDiffAt,mO]
  simp only[ap];linarith
 obtain⟨u1,h1,e1⟩:=iE hD hb hbar s1
 obtain⟨u2,h2,e2⟩:=iE hD hb hbar s2
 exact⟨u1-u2,h1.sub h2,λx hx=>by simp[e1 x hx,e2 x hx]⟩
lemma kJ {γ:ℝ->ℂ} (h:AnalyticAt ℝ γ 0) :
  ∃φ:ℂ->ℂ,AnalyticAt ℂ φ 0/\∀ᶠ t:ℝ in 𝓝 0,φ t=γ t:=by
 obtain⟨p,r,hp⟩:=h
 let q:FormalMultilinearSeries ℂ ℂ ℂ:=λn=>ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p.coeff n)
 have hq:p.radius<=q.radius:=by
  refine ENNReal.le_of_forall_nnreal_lt λs hs=>?_
  obtain⟨C,_,hC⟩:=p.norm_mul_pow_le_of_lt_radius hs
  refine q.le_radius_of_bound C λn=>?_
  have:‖q n‖=‖p n‖:=by rw[p.norm_apply_eq_norm_coef];exact ContinuousMultilinearMap.norm_mkPiRing _
  rw[this];exact hC n
 have hq0:0<q.radius:=hp.r_pos.trans_le (hp.r_le.trans hq)
 have hqs:=q.hasFPowerSeriesOnBall hq0
 refine⟨q.sum,hqs.analyticAt,?_⟩
 have hm:Metric.eball (0:ℝ) r∈𝓝 0:=Metric.eball_mem_nhds _ hp.r_pos
 have hm2:∀ᶠ t:ℝ in 𝓝 0,(t:ℂ)∈Metric.eball (0:ℂ) q.radius:=by
  have:Tendsto (λt:ℝ=>(t:ℂ)) (𝓝 0) (𝓝 0):=by simpa using(kj.tendsto (0:ℝ))
  exact this.eventually (Metric.eball_mem_nhds _ hq0)
 filter_upwards[hm,hm2] with t h1 h2
 have a:=hp.hasSum h1
 have b:=hqs.hasSum h2
 rw[eo] at a b
 refine b.unique ?_
 convert a using 2 with n
 simp[q,p.apply_eq_pow_smul_coeff]
lemma ky {h:ℂ->ℝ} {z:ℂ} (hh:HarmonicAt h (conj z)) :
  HarmonicAt (λw=>h (conj w)) z:=by
 obtain⟨ε,hε,hb⟩:=ed.1 (isOpen_setOfPred_harmonicAt (f:=h)) _ hh
 obtain⟨F,hF,he⟩:=ej (λ_ hy=>hb hy)
 have hFd:AnalyticAt ℂ (λw=>conj (F (conj w))) z:=by
  refine DifferentiableOn.analyticAt (s:=ball z ε) (λw hw=>?_) (bm z hε)
  have hw':conj w∈ball (conj z) ε:=by rwa [bV,dist_conj_conj]
  have:=(hF _ hw').differentiableAt.conj_conj
  rw[jr] at this
  exact this.differentiableWithinAt
 refine(cE ?_).2 hFd.harmonicAt_re
 filter_upwards[bm z hε] with w hw
 have hw':conj w∈ball (conj z) ε:=by rwa [bV,dist_conj_conj]
 have:=he hw'
 simp only at this
 simp[this]
lemma lj {h:ℂ->ℝ} {φ:ℂ->ℂ} {z:ℂ} (hφ:AnalyticAt ℂ φ z) (hh:HarmonicAt h (φ z)) :
  HarmonicAt (h∘φ) z:=by
 obtain⟨ε,hε,hb⟩:=ed.1 (isOpen_setOfPred_harmonicAt (f:=h)) _ hh
 obtain⟨F,hF,he⟩:=ej (λ_ hy=>hb hy)
 have h1:AnalyticAt ℂ (F∘φ) z:=(hF _ (bO hε)).comp hφ
 refine(cE ?_).2 h1.harmonicAt_re
 filter_upwards[hφ.continuousAt.eventually (bm _ hε)] with w hw
 exact(he hw).symm
lemma mG {r:ℝ} (hr:0<r) {v:ℂ->ℝ}
  (hc:ContinuousOn v (closedBall 0 r∩{z | 0<=z.im}))
  (hh:HarmonicOnNhd v (ball 0 r∩{z | 0<z.im}))
  (h0:∀z∈closedBall (0:ℂ) r,z.im=0->v z=0) :
  ∃w:ℂ->ℝ,HarmonicOnNhd w (ball 0 r)/\∀z∈closedBall (0:ℂ) r,0<=z.im->w z=v z:=by
 classical
 let V:ℂ->ℝ:=λz=>if 0<=z.im then v z else -v (conj z)
 have hcb:∀z:ℂ,conj z∈closedBall (0:ℂ) r↔z∈closedBall (0:ℂ) r:=λz=>by simp
 have hVc:ContinuousOn V (closedBall 0 r):=by
  have e:closedBall (0:ℂ) r=closedBall 0 r∩{z | 0<=z.im}∪closedBall 0 r∩{z | z.im<=0}:=by
   rw[<-inter_union_distrib_left]
   refine(inter_eq_left.2 λz _=>?_).symm
   exact fe 0 z.im
  rw[e]
  refine ContinuousOn.union_of_isClosed ?_ ?_ ?_ ?_
  ·exact hc.congr λz hz=>iX hz.2
  ·have:ContinuousOn (λz=>-v (conj z)) (closedBall 0 r∩{z | z.im<=0}):=by
    refine(hc.comp dj.continuousOn λz hz=>⟨(hcb z).2 hz.1,?_⟩).neg
    have:=hz.2;simp only[mC] at this ⊢;simpa using this
   refine this.congr λz hz=>?_
   by_cases h:0<=z.im
   ·have h1:z.im=0:=cZ hz.2 h
    have h2:conj z=z:=ng.2 h1
    simp only[V,iX h]
    rw[h2,h0 z hz.1 h1];simp
   ·simp only[V,gj h]
  ·exact eN.inter (ea ai dG)
  ·exact eN.inter (ea dG ai)
 have hw:=lO hr hVc
 set w:=PM 0 r V
 have hwV:∀z∈sphere (0:ℂ) r,w z=V z:=λz hz=>
  fH (by rw[mem_sphere] at hz;simp only[bV,hz];exact kY r)
 have hclb:closure (ball (0:ℂ) r)=closedBall 0 r:=closure_ball 0 hr.ne'
 have hfb:frontier (ball (0:ℂ) r)=sphere 0 r:=frontier_ball 0 hr.ne'
 have hw':HarmonicContOnCl (λz=>-w (conj z)) (ball 0 r):=by
  constructor
  ·intro z hz
   have:conj z∈ball (0:ℂ) r:=by simpa using hz
   exact(ky (hw.harmonicOnNhd _ this)).neg
  ·rw[hclb]
   refine(hw.continuousOn_ball.comp dj.continuousOn λz hz=>(hcb z).2 hz).neg
 have hodd:∀z∈sphere (0:ℂ) r,w z = -w (conj z):=by
  intro z hz
  have hz':conj z∈sphere (0:ℂ) r:=by simpa using hz
  rw[hwV z hz,hwV _ hz']
  simp only[V,qv,jr]
  rcases iQ z.im 0 with h | h | h
  ·rw[gj (kr.2 h),iX (by linarith)]
  ·have h2:conj z=z:=ng.2 h
   have:=h0 z (bT hz) h
   simp[h,h2,this]
  ·rw[iX h.le,gj (by linarith)];simp
 have hod:∀z∈closedBall (0:ℂ) r,w z = -w (conj z):=by
  intro z hz
  rw[<-hclb] at hz
  refine cZ ?_ ?_
  ·exact eQ bt mD hw hw' (λx hx=>(hodd x (hfb ▸ hx)).le) z hz
  ·exact eQ bt mD hw' hw (λx hx=>(hodd x (hfb ▸ hx)).ge) z hz
 have hreal:∀z∈closedBall (0:ℂ) r,z.im=0->w z=0:=by
  intro z hz h
  have:=hod z hz
  rw[ng.2 h] at this;linarith
 refine⟨w,hw.harmonicOnNhd,?_⟩
 set U:Set ℂ:=ball 0 r∩{z | 0<z.im}
 have hU:IsOpen U:=bt.inter (qD ai dG)
 have hUb:Bornology.IsBounded U:=mD.subset au
 have hUc:closure U⊆closedBall 0 r∩{z | 0<=z.im}:=
  cL (λz hz=>⟨aS hz.1,(show 0<z.im from hz.2).le⟩)
   (eN.inter (ea ai dG))
 have a:HarmonicContOnCl w U:=hw.mono au
 have b:HarmonicContOnCl v U:=⟨hh,hc.mono hUc⟩
 have hf:∀x∈frontier U,w x=v x:=by
  intro x hx
  have hx1:=hUc (aL hx)
  have hx2:x∉U:=by rw[hU.frontier_eq] at hx;exact hx.2
  rcases(show 0<=x.im from hx1.2).eq_or_lt with h | h
  ·rw[hreal x hx1.1 h.symm,h0 x hx1.1 h.symm]
  ·have:x∈sphere (0:ℂ) r:=by
    rcases(cy.1 hx1.1).lt_or_eq with h' | h'
    ·exact absurd ⟨h',h⟩ hx2
    ·exact h'
   rw[hwV x this];exact iX h.le
 intro z hz him
 rcases him.eq_or_lt with h | h
 ·rw[hreal z hz h.symm,h0 z hz h.symm]
 rcases(cy.1 hz).lt_or_eq with h' | h'
 ·have hzU:z∈closure U:=ag ⟨h',h⟩
  exact cZ (eQ hU hUb a b (λx hx=>(hf x hx).le) z hzU)
   (eQ hU hUb b a (λx hx=>(hf x hx).ge) z hzU)
 ·rw[hwV z h'];exact iX him
def lw (D:Set ℂ) (x:ℂ):Prop:=
 ∃g:ℂ->ℝ,AnalyticAt ℝ g x/\g x=0/\fderiv ℝ g x≠0/\∀ᶠ y in 𝓝 x,(y∈D↔0<g y)
lemma iL {D:Set ℂ} {x:ℂ} (h:lw D x) :
  ∃φ:ℂ->ℂ,AnalyticAt ℂ φ 0/\φ 0=x/\deriv φ 0≠0 /\
   ∀ᶠ z in 𝓝 (0:ℂ),(φ z∈D↔0<z.im)/\(φ z∈frontier D↔z.im=0):=by
 obtain⟨g,hg,hgx,hdg,hD⟩:=h
 set A:=fderiv ℝ g x
 set a:ℝ:=A 1
 set b:ℝ:=A I
 have hA:∀w:ℂ,A w=w.re*a+w.im*b:=by
  intro w
  have:w=w.re•(1:ℂ)+w.im•I:=by simp[ft]
  conv_lhs=>rw[this]
  rw[d8,bc,bc];simp[a,b]
 have hab:a^2+b^2≠0:=by
  intro h0
  have h1:a=0:=by nlinarith[ao a,ao b]
  have h2:b=0:=by nlinarith[ao a,ao b]
  exact hdg (bp λw=>by rw[hA,h1,h2];simp)
 have habp:0<a^2+b^2:=fd (by positivity) (Ne.symm hab)
 let Ψ:ℂ->ℂ:=λw=>(((w-x).re*b-(w-x).im*a:ℝ):ℂ)+(g w:ℂ)*I
 have hΨ:AnalyticAt ℝ Ψ x:=by
  have h1:AnalyticAt ℝ (λw:ℂ=>((w-x).re*b-(w-x).im*a:ℝ)) x:=by
   have e1:AnalyticAt ℝ (λw:ℂ=>(w-x).re) x:=
    (reCLM.analyticAt _).comp (gt.sub bC)
   have e2:AnalyticAt ℝ (λw:ℂ=>(w-x).im) x:=
    (imCLM.analyticAt _).comp (gt.sub bC)
   exact(e1.mul bC).sub (e2.mul bC)
  exact((ofRealCLM.analyticAt _).comp h1).add (((ofRealCLM.analyticAt _).comp hg).mul bC)
 let L:ℂ →ₗ[ℝ] ℂ:=
  {
   toFun:=λw=>((w.re*b-w.im*a:ℝ):ℂ)+((w.re*a+w.im*b:ℝ):ℂ)*I
   map_add':=λu v=>by simp only[add_re,add_im];push_cast;ring
   map_smul':=λc u=>by simp only[ie,iq,cD,RingHom.id_apply];push_cast;ring }
 have hLinj:Function.Injective L:=by
  rw[<-LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  have h1:w.re*b-w.im*a=0:=by have:=eK Complex.re hw;simpa[L] using this
  have h2:w.re*a+w.im*b=0:=by have:=eK Complex.im hw;simpa[L] using this
  have h3:w.re*(a^2+b^2)=0:=by linear_combination b*h1+a*h2
  have h4:w.im*(a^2+b^2)=0:=by linear_combination b*h2-a*h1
  exact dF (by simpa[hab] using h3) (by simpa[hab] using h4)
 let e:ℂ ≃L[ℝ] ℂ:=(LinearEquiv.ofInjectiveEndo L hLinj).toContinuousLinearEquiv
 have he:∀w,e w=L w:=λw=>rfl
 have hΨd:HasFDerivAt Ψ (e:ℂ →L[ℝ] ℂ) x:=by
  have h1:HasFDerivAt (λw:ℂ=>(w-x).re) reCLM x:=
   reCLM.hasFDerivAt.comp x ((fh x).sub_const x)
  have h2:HasFDerivAt (λw:ℂ=>(w-x).im) imCLM x:=
   imCLM.hasFDerivAt.comp x ((fh x).sub_const x)
  have h3:HasFDerivAt g A x:=hg.differentiableAt.hasFDerivAt
  have h4:=(ofRealCLM.hasFDerivAt.comp x ((h1.mul_const b).sub (h2.mul_const a))).add
   ((ofRealCLM.hasFDerivAt.comp x h3).mul_const I)
  refine h4.congr_fderiv ?_
  ext w
  simp[he,L,hA];ring
 have hΨx:Ψ x=0:=by simp[Ψ,hgx]
 have hΨC:ContDiffAt ℝ ⊤ Ψ x:=hΨ.contDiffAt
 let inv:=hΨC.localInverse hΨd (by simp)
 have hinvC:ContDiffAt ℝ ⊤ inv 0:=by have:=hΨC.to_localInverse hΨd (by simp);rwa [hΨx] at this
 have hinv0:inv 0=x:=by have:=hΨC.localInverse_apply_image hΨd (by simp);rwa [hΨx] at this
 have hstr:HasStrictFDerivAt Ψ (e:ℂ →L[ℝ] ℂ) x:=hΨC.hasStrictFDerivAt' hΨd (by simp)
 have hright:∀ᶠ y in 𝓝 (0:ℂ),Ψ (inv y)=y:=by have:=hstr.eventually_right_inverse;rwa [hΨx] at this
 have hinvd:HasFDerivAt inv (e.symm:ℂ →L[ℝ] ℂ) 0:=by have:=hstr.to_localInverse.hasFDerivAt;rwa [hΨx] at this
 have hinvA:AnalyticAt ℝ inv 0:=hinvC.analyticAt
 let γ:ℝ->ℂ:=λt=>inv (t:ℂ)
 have hγA:AnalyticAt ℝ γ 0:=by
  refine jP (g:=inv) (f:=λt:ℝ=>(t:ℂ)) ?_ (ofRealCLM.analyticAt 0)
  simpa using hinvA
 obtain⟨φ,hφ,hφγ⟩:=kJ hγA
 have hφ0:φ 0=x:=by have:=hφγ.self_of_nhds;simpa[γ,hinv0] using this
 have hreal:Tendsto (λt:ℝ=>(t:ℂ)) (𝓝 0) (𝓝 0):=by simpa using(kj.tendsto (0:ℝ))
 have hgφ:∀ᶠ t:ℝ in 𝓝 0,g (φ t)=0:=by
  filter_upwards[hφγ,hreal.eventually hright] with t h1 h2
  rw[h1]
  have:=eK Complex.im h2
  simpa[Ψ,γ] using this
 set τ:=deriv φ 0
 have hτ:e τ=1:=by
  have h1:HasDerivAt (λt:ℝ=>φ t) τ 0:=by
   have:=hφ.differentiableAt.hasDerivAt
   have h2:HasDerivAt φ τ ((0:ℝ):ℂ):=by rw[ofReal_zero];exact this
   exact h2.comp_ofReal
  have h2:HasDerivAt γ (e.symm 1) 0:=by
   have h3:HasDerivAt (λt:ℝ=>(t:ℂ)) 1 0:=ofRealCLM.hasDerivAt
   have h4:HasFDerivAt inv (e.symm:ℂ →L[ℝ] ℂ) ((0:ℝ):ℂ):=by simpa using hinvd
   exact h4.comp_hasDerivAt (0:ℝ) h3
  have h3:HasDerivAt γ τ 0:=h1.congr_of_eventuallyEq (hφγ.mono λt ht=>ht.symm)
  rw[h3.unique h2];simp
 have hτ1:τ.re*b-τ.im*a=1:=by have:=eK Complex.re hτ;simpa[he,L] using this
 have hτ0:τ≠0:=by rintro h;rw[h] at hτ1;simp at hτ1
 have hinw:A (I*τ)=1:=by rw[hA];simp;linarith
 refine⟨φ,hφ,hφ0,hτ0,?_⟩
 let G:ℂ->ℝ:=λz=>g (φ z)
 have hGA:AnalyticAt ℝ G 0:=by refine jP (g:=g) (f:=φ) (by rwa [hφ0]) hφ.restrictScalars
 have hGd:fderiv ℝ G 0 I=1:=by
  have h1:HasFDerivAt φ ((ContinuousLinearMap.toSpanSingleton ℂ τ).restrictScalars ℝ) 0:=
   (hφ.differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have h2:HasFDerivAt g A (φ 0):=by rw[hφ0];exact hg.differentiableAt.hasFDerivAt
  have h3:=(h2.comp (0:ℂ) h1).fderiv
  change fderiv ℝ (g∘φ) 0 I=1
  rw[h3];simpa using hinw
 have hGc:∀ᶠ z in 𝓝 (0:ℂ),0<fderiv ℝ G z I:=by
  have:ContinuousAt (λz=>fderiv ℝ G z I) 0:=(hGA.fderiv.continuousAt).clm_apply bL
  exact this.eventually_const_lt (by simp only[hGd];norm_num)
 obtain⟨ε,hε,hball⟩:=ba.1 (hGc.and hGA.eventually_analyticAt)
 obtain⟨δ,hδ,hδg⟩:=ba.1 hgφ
 have hsign:∀z∈ball (0:ℂ) (min ε δ),(0<G z↔0<z.im)/\(G z=0↔z.im=0):=by
  intro z hz
  have hzn:‖z‖< min ε δ:=by simpa using hz
  let l:ℝ->ℂ:=λs=>(z.re:ℂ)+(s:ℂ)*I
  have hl:∀s,HasDerivAt l I s:=λs=>by simpa[l] using((bu s).ofReal_comp.mul_const I).const_add (z.re:ℂ)
  have hlz:l z.im=z:=ft z
  have hre:|z.re| < min ε δ:=(aM z).trans_lt hzn
  have hl0:G (l 0)=0:=by
   have:l 0=((z.re:ℝ):ℂ):=by simp[l]
   rw[this]
   exact hδg z.re (by simpa using hre.trans_le (aI _ _))
  have hln:∀s,|s|<=|z.im|->l s∈ball (0:ℂ) ε:=λs hs=>by
   have h1:‖l s‖<=‖z‖:=by
    rw[nf,nf]
    apply Real.sqrt_le_sqrt
    have:=sq_le_sq.2 hs
    simp only[l,add_re,ofReal_re,mul_re,I_re,cx,ofReal_im,I_im,bf,bR,
     bG,add_im,jI,eo]
    linarith
   simpa using h1.trans_lt (hzn.trans_le (aO _ _))
  have hderiv:∀s,|s|<=|z.im|->HasDerivAt (λs=>G (l s)) (fderiv ℝ G (l s) I) s:=λs hs=>
   ((hball _ (hln s hs)).2.differentiableAt.hasFDerivAt).comp_hasDerivAt s (hl s)
  have hpos:∀s,|s|<=|z.im|->0<fderiv ℝ G (l s) I:=λs hs=>(hball _ (hln s hs)).1
  have habs:∀s∈Icc (-|z.im|) |z.im|,|s|<=|z.im|:=λs hs=>a9.2 hs
  have hmono:StrictMonoOn (λs=>G (l s)) (Icc (-|z.im|) |z.im|):=by
   refine strictMonoOn_of_deriv_pos (po _ _) (λs hs=>?_) λs hs=>?_
   ·exact(hderiv s (habs s hs)).continuousAt.continuousWithinAt
   ·have:=habs s (bY hs)
    rw[(hderiv s this).deriv];exact hpos s this
  have m0:(0:ℝ)∈Icc (-|z.im|) |z.im|:=⟨by simp,ar _⟩
  have m1:z.im∈Icc (-|z.im|) |z.im|:=⟨neg_abs_le _,aD _⟩
  have c1:=hmono.lt_iff_lt m0 m1
  have c2:=hmono.injOn.eq_iff m1 m0
  simp only[hl0,hlz] at c1 c2
  exact⟨c1,c2⟩
 have hmin:0< min ε δ:=iR hε hδ
 obtain⟨U,hUD,hUo,hxU⟩:=eI.1 (hD.and (hg.eventually_analyticAt.and
  ((hg.fderiv.continuousAt).eventually_ne hdg)))
 have hφU:∀ᶠ z in 𝓝 (0:ℂ),φ z∈U:=
  hφ.continuousAt.eventually (by rw[hφ0];exact hUo.mem_nhds hxU)
 filter_upwards[bm (0:ℂ) hmin,hφU] with z hz hzU
 obtain⟨s1,s2⟩:=hsign z hz
 refine⟨(hUD _ hzU).1.trans s1,?_⟩
 rw[<-s2]
 have hint:∀y∈U,(y∈frontier D↔g y=0):=by
  intro y hy
  have hyc:ContinuousAt g y:=(hUD y hy).2.1.continuousAt
  constructor
  ·intro hf
   refine cZ ?_ ?_
   ·by_contra hlt
    push Not at hlt
    have:∀ᶠ w in 𝓝 y,w∈D:=by
     filter_upwards[hyc.eventually_const_lt hlt,hUo.mem_nhds hy] with w h1 h2
     exact(hUD w h2).1.2 h1
    exact hf.2 (mem_interior_iff_mem_nhds.2 this)
   ·by_contra hlt
    push Not at hlt
    have:∀ᶠ w in 𝓝 y,w∉D:=by
     filter_upwards[hyc.eventually_lt_const hlt,hUo.mem_nhds hy] with w h1 h2 h3
     exact absurd ((hUD w h2).1.1 h3) (iO.2 h1.le)
    exact(dP.1 hf.1) this
  ·intro h0
   have hyD:y∉D:=λh=>by have:=(hUD y hy).1.1 h;rw[h0] at this;exact kY _ this
   refine⟨?_,λh=>hyD (bY h)⟩
   rw[dP]
   intro hev
   have hle:∀ᶠ w in 𝓝 y,g w<=g y:=by
    filter_upwards[hev,hUo.mem_nhds hy] with w h1 h2
    rw[h0];exact iO.1 λh=>h1 ((hUD w h2).1.2 h)
   exact(hUD y hy).2.2 (IsLocalMax.fderiv_eq_zero hle)
 exact hint _ hzU
lemma k7 {D:Set ℂ} {x:ℂ} (h:lw D x) {u f:ℂ->ℝ}
  (hu:HarmonicContOnCl u D) (hf:AnalyticAt ℝ f x) (huf:∀ᶠ y in 𝓝 x,y∈frontier D->u y=f y) :
  ∃w:ℂ->ℝ,HarmonicAt w x/\∀ᶠ y in 𝓝 x,y∈closure D->w y=u y:=by
 obtain⟨φ,hφ,hφ0,hφd,hφD⟩:=iL h
 have hreal:Tendsto (λt:ℝ=>(t:ℂ)) (𝓝 0) (𝓝 0):=by simpa using(kj.tendsto (0:ℝ))
 have hcA:AnalyticAt ℝ (λt:ℝ=>((f (φ t):ℝ):ℂ)) 0:=by
  have h1:AnalyticAt ℝ (λt:ℝ=>φ t) 0:=by
   refine jP (g:=φ) (f:=λt:ℝ=>(t:ℂ)) ?_ (ofRealCLM.analyticAt 0)
   simpa using hφ.restrictScalars (𝕜:=ℝ)
  have h2:AnalyticAt ℝ (λt:ℝ=>f (φ t)) 0:=
   jP (g:=f) (by simpa[hφ0] using hf) h1
  exact(ofRealCLM.analyticAt _).comp h2
 obtain⟨E,hE,hEf⟩:=kJ hcA
 have hφt:Tendsto φ (𝓝 0) (𝓝 x):=by have:=hφ.continuousAt.tendsto;rwa [hφ0] at this
 obtain⟨δ,hδ,hδE⟩:=ba.1 hEf
 obtain⟨r0,hr0,hball⟩:=ba.1
  (hφD.and (hφ.eventually_analyticAt.and (hE.eventually_analyticAt.and (hφt.eventually huf))))
 set r:=min (r0/2) (δ/2)
 have hr:0<r:=iR (by linarith) (by linarith)
 have hsub:closedBall (0:ℂ) r⊆ball 0 r0:=
  dZ ((aO _ _).trans_lt (by linarith))
 have hsub2:closedBall (0:ℂ) r⊆ball 0 δ:=
  dZ ((aI _ _).trans_lt (by linarith))
 have hcl:∀z∈ball (0:ℂ) r0,0<=z.im->φ z∈closure D:=by
  intro z hz h0
  rcases h0.eq_or_lt with h1 | h1
  ·exact aL ((hball z hz).1.2.2 h1.symm)
  ·exact ag ((hball z hz).1.1.2 h1)
 let v:ℂ->ℝ:=λz=>u (φ z)-(E z).re
 obtain⟨w,hw,hwv⟩:=mG hr (v:=v) (by
   refine ContinuousOn.sub ?_ ?_
   ·refine hu.continuousOn.comp (λz hz=>?_) (λz hz=>hcl z (hsub hz.1) hz.2)
    exact(hball z (hsub hz.1)).2.1.continuousAt.continuousWithinAt
   ·intro z hz
    exact(lv.continuousAt.comp (hball z (hsub hz.1)).2.2.1.continuousAt).continuousWithinAt)
  (by
   intro z hz
   have hz0:=hsub (aS hz.1)
   have h1:HarmonicAt (u∘φ) z:=
    lj (hball z hz0).2.1 (hu.harmonicOnNhd _ ((hball z hz0).1.1.2 hz.2))
   exact h1.sub (hball z hz0).2.2.1.harmonicAt_re)
  (by
   intro z hz h0
   have e:z=((z.re:ℝ):ℂ):=by apply dF<;>simp[h0]
   have h1:=(hball z (hsub hz)).2.2.2 ((hball z (hsub hz)).1.2.2 h0)
   have h2:E z=((f (φ z):ℝ):ℂ):=by
    have:=hδE z.re (by
     have:=hsub2 hz
     rw[bV,dist_zero_right] at this ⊢
     exact(aM z).trans_lt this)
    rwa [<-e] at this
   simp only[v];rw[h1,h2];simp)
 let ψ:=hφ.hasStrictDerivAt.localInverse _ _ _ hφd
 have hψA:AnalyticAt ℂ ψ x:=by have:=hφ.analyticAt_localInverse hφd;rwa [hφ0] at this
 have hψ0:ψ x=0:=by
  have:ψ (φ 0)=0:=jH ..
  rwa [hφ0] at this
 have hψr:∀ᶠ y in 𝓝 x,φ (ψ y)=y:=by
  have:=jN hφ.hasStrictDerivAt hφd
  rwa [hφ0] at this
 refine⟨(λz=>w z+(E z).re)∘ψ,lj hψA ?_,?_⟩
 ·rw[hψ0]
  exact(hw 0 (bO hr)).add hE.harmonicAt_re
 ·have hψt:Tendsto ψ (𝓝 x) (𝓝 0):=by have:=hψA.continuousAt.tendsto;rwa [hψ0] at this
  filter_upwards[hψr,hψt.eventually (bm (0:ℂ) hr)] with y h1 h2 h3
  have h4:=aS h2
  have h5:0<=(ψ y).im:=by
   by_contra hlt
   push Not at hlt
   have a:=(hball _ (hsub h4)).1
   rw[h1] at a
   rw[closure_eq_self_union_frontier] at h3
   rcases h3 with h3 | h3
   ·linarith[a.1.1 h3]
   ·linarith[a.2.1 h3]
  simp only[Function.comp,hwv _ h4 h5,v,h1];ring
lemma mH {g:ℂ->ℝ} {x:ℂ} (hg:AnalyticAt ℝ g x) :
  ∃C≥(0:ℝ),∀ᶠ y in 𝓝 x,|g y-g x-fderiv ℝ g x (y-x)|<=C*‖y-x‖^2:=by
 have hc:ContDiffAt ℝ 1 (fderiv ℝ g) x:=hg.fderiv.contDiffAt
 obtain⟨K,t,ht,hK⟩:=hc.exists_lipschitzOnWith
 obtain⟨ε,hε,hb⟩:=lb.1 (gS ht hg.eventually_analyticAt)
 refine⟨K,K.2,?_⟩
 filter_upwards[bm x hε] with y hy
 have hs:closedBall x ‖y-x‖⊆ball x ε:=by
  refine dZ ?_
  rw[<-aq];exact hy
 have:=(fX x ‖y-x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
  (f:=g) (f':=fderiv ℝ g) (φ:=fderiv ℝ g x) (C:=K*‖y-x‖) (x:=x) (y:=y)
  (λz hz=>((hb (hs hz)).2.differentiableAt.hasFDerivAt).hasFDerivWithinAt)
  (λz hz=>by
   have h1:=hK.dist_le_mul z (hb (hs hz)).1 x (hb (bO hε)).1
   rw[aq,aq] at h1
   refine h1.trans (ab ?_ K.2)
   rw[<-aq];exact hz)
  (eM (ah _)) (by rw[cy,aq])
 rw[ad] at this
 calc
  _<=_:=this
  _=_:=by ring
lemma gH {D:Set ℂ} {x:ℂ} (h:lw D x):jq D x:=by
 obtain⟨g,hg,hgx,hdg,hD⟩:=h
 obtain⟨C,hC,hq⟩:=mH hg
 set A:=fderiv ℝ g x
 let G:ℂ:=(InnerProductSpace.toDual ℝ ℂ).symm A
 have hG:∀w,A w = ⟪G,w⟫_ℝ:=λw=>by simp[G]
 have hG0:G≠0:=by simpa[G] using hdg
 have hGn:0<‖G‖:=aE.2 hG0
 obtain⟨ε,hε,hb⟩:=ba.1 (hD.and (hq.and hg.eventually_analyticAt))
 set s:ℝ:=min (ε/(4*‖G‖)) (1/(4*(C+1)))
 have hs:0<s:=iR (by positivity) (by positivity)
 have hs1:s*‖G‖<=ε/4:=by
  calc
   s*‖G‖<=ε/(4*‖G‖)*‖G‖:=by gcongr;exact aO _ _
   _=ε/4:=by field_simp
 have hs2:s*(4*(C+1))<=1:=by
  calc
   s*(4*(C+1))<=1/(4*(C+1))*(4*(C+1)):=by gcongr;exact aI _ _
   _=1:=by field_simp
 set c:ℂ:=x-s•G
 set R:ℝ:=s*‖G‖
 have hR:0<R:=by positivity
 have hxc:‖x-c‖=R:=by simp only[c,sub_sub_cancel,fo,ad,ax hs,R]
 have hout:∀y∈closure D,y≠x->R<‖y-c‖:=by
  intro y hy hne
  by_contra hle
  push Not at hle
  have hyx:‖y-x‖<=2*R:=by
   calc
    ‖y-x‖=‖(y-c)-(x-c)‖:=by congr 1;ring
    _<=‖y-c‖+‖x-c‖:=a8 _ _
    _<=2*R:=by rw[hxc];linarith
  have hyb:y∈ball x ε:=by rw[bV,aq];linarith
  obtain⟨-,h2,h3⟩:=hb y hyb
  have hgy:0<=g y:=by
   by_contra hlt
   push Not at hlt
   have:∀ᶠ w in 𝓝 y,w∉D:=by
    filter_upwards[h3.continuousAt.eventually_lt_const hlt,bt.mem_nhds hyb] with w a b hw
    exact absurd ((hb w b).1.1 hw) (iO.2 a.le)
   exact(dP.1 hy) this
  have hexp:‖y-c‖^2=‖y-x‖^2+2*s*A (y-x)+R^2:=by
   have:y-c=(y-x)+s•G:=by simp only[c];ring
   rw[this,@norm_add_sq_real,inner_smul_right,real_inner_comm,<-hG,fo,ad,
    ax hs]
   ring
  have h4:‖y-c‖^2<=R^2:=by gcongr
  have h5:0<‖y-x‖^2:=by
   have:0<‖y-x‖:=aE.2 (iy.2 hne)
   positivity
  have h6:=(a9.1 h2).2
  rw[hgx] at h6
  have h7:-(C*‖y-x‖^2)<=A (y-x):=by linarith
  have h8:2*s*(C*‖y-x‖^2)<=‖y-x‖^2/2:=by
   have:s*C<=1/4:=by nlinarith
   nlinarith
  have h9:-(2*s*(C*‖y-x‖^2))<=2*s*A (y-x):=by nlinarith
  linarith
 have hge:∀y∈closure D,R<=‖y-c‖:=λy hy=>by
  by_cases h:y=x
  ·rw[h,hxc]
  ·exact(hout y hy h).le
 refine⟨λy=>Real.log ‖y-c‖+(-Real.log R),?_,by simp[hxc],?_⟩
 ·refine HarmonicOnNhd.harmonicContOnCl λy hy=>?_
  have h1:y-c≠0:=aE.1 (hR.trans_le (hge y hy))
  exact(AnalyticAt.harmonicAt_log_norm (f:=λz=>z-c) (by fun_prop) h1).add (harmonicAt_const _)
 ·intro y hy hne
  have:=Real.log_lt_log hR (hout y hy hne)
  linarith
lemma mR {D:Set ℂ} {U:ℕ->ℂ->ℝ} {u:ℂ->ℝ} (hU:∀n,HarmonicContOnCl (U n) D)
  (hu:TendstoUniformlyOn U u atTop (closure D)) (hDo:IsOpen D):HarmonicContOnCl u D:=by
 have hc:ContinuousOn u (closure D):=
  hu.continuousOn (ac λn=>(hU n).continuousOn).frequently
 refine⟨λx hx=>?_,hc⟩
 obtain⟨r,hr,hrD⟩:=ef.mem_iff.1 (hDo.mem_nhds hx)
 have hcl:closedBall x r⊆closure D:=hrD.trans ag
 have hcs:sphere x r⊆closure D:=bT.trans hcl
 have hci:=(hc.mono hcs).circleIntegrable hr.le
 refine(cE ?_).2 (gn hr hci x (bO hr))
 filter_upwards[bm x hr] with w hw
 have hUi:∀n,CircleIntegrable (U n) x r:=λn=>((hU n).continuousOn.mono hcs).circleIntegrable hr.le
 have t1:Tendsto (λn=>U n w) atTop (𝓝 (u w)):=
  hu.tendsto_at (hcl (aS hw))
 have e1:∀n,PI x r (U n) w=U n w:=λn=>
  f0 hw ((hU n).mono (aS.trans hrD))
 have t2:Tendsto (λn=>PI x r (U n) w) atTop (𝓝 (PI x r u w)):=by
  rw[el]
  intro ε hε
  filter_upwards[Metric.tendstoUniformlyOn_iff.1 hu (ε/2) (by linarith)] with n hn
  have hcst:∀a:ℝ,HarmonicContOnCl (λ_:ℂ=>a) (ball x r):=λa=>bI
  have cadd:∀(f:ℂ->ℝ) (a:ℝ),CircleIntegrable f x r->PI x r (λz=>f z+a) w=PI x r f w+a:=by
   intro f a hf
   have h1:CircleIntegrable (λ_:ℂ=>a) x r:=jz a x r
   have h2:PI x r (λ_:ℂ=>a) w=a:=f0 hw (hcst a)
   have h3:PI x r (λz=>f z+a) w=PI x r f w+PI x r (λ_:ℂ=>a) w:=by
    simp only[PI]
    rw[<-circleAverage_add (kq hw hf) (kq hw h1)]
    congr 1;ext z;simp[mul_add]
   rw[h3,h2]
  have hle:∀z∈sphere x |r|,|u z-U n z| < ε/2:=λz hz=>by rw[ax hr] at hz;exact hn z (hcs hz)
  have a1:=ke hw hci ((hUi n).add (jz (ε/2) x r))
   (g:=λz=>U n z+ε/2) λz hz=>by linarith[(fF.1 (hle z hz)).2]
  have a2:=ke hw (hUi n) (hci.add (jz (ε/2) x r))
   (g:=λz=>u z+ε/2) λz hz=>by linarith[(fF.1 (hle z hz)).1]
  rw[cadd _ _ (hUi n)] at a1
  rw[cadd _ _ hci] at a2
  rw[aP,fF];constructor<;>linarith
 exact bx t1 (by simpa only[e1] using t2)
lemma gY {D:Set ℂ} (hD:IsOpen D) (hb:Bornology.IsBounded D)
  (hbar:∀x∈frontier D,jq D x) {f:ℂ->ℝ} (hf:ContinuousOn f (frontier D)) :
  ∃u:ℂ->ℝ,HarmonicContOnCl u D/\∀x∈frontier D,u x=f x:=by
 classical
 have hK:IsCompact (closure D):=hb.isCompact_closure
 have hKf:IsCompact (frontier D):=hK.of_isClosed_subset eY aL
 have:CompactSpace (frontier D):=fg.1 hKf
 let S:Subalgebra ℝ C(frontier D,ℝ):=
  {
   carrier:={φ |∃F:ℂ->ℝ,ContDiff ℝ 2 F/\∀x,φ x=F x}
   mul_mem':=by
    rintro _ _ ⟨F,hF,h1⟩ ⟨G,hG,h2⟩
    exact⟨λx=>F x*G x,hF.mul hG,λx=>by simp[h1,h2]⟩
   add_mem':=by
    rintro _ _ ⟨F,hF,h1⟩ ⟨G,hG,h2⟩
    exact⟨λx=>F x+G x,hF.add hG,λx=>by simp[h1,h2]⟩
   algebraMap_mem':=λr=>⟨λ_=>r,am,λx=>rfl⟩ }
 have hsep:S.SeparatesPoints:=by
  intro x y hxy
  by_cases h:(x:ℂ).re=(y:ℂ).re
  ·have him:(x:ℂ).im≠(y:ℂ).im:=λh'=>hxy (Subtype.ext (dF h h'))
   exact⟨λz=>(z:ℂ).im,⟨⟨λz=>(z:ℂ).im,by fun_prop⟩,
    ⟨λz=>z.im,imCLM.contDiff,λz=>rfl⟩,rfl⟩,him⟩
  ·exact⟨λz=>(z:ℂ).re,⟨⟨λz=>(z:ℂ).re,by fun_prop⟩,
    ⟨λz=>z.re,reCLM.contDiff,λz=>rfl⟩,rfl⟩,h⟩
 let f':C(frontier D,ℝ):=⟨λx=>f x,j9.1 hf⟩
 have hap:∀n:ℕ,∃F:ℂ->ℝ,ContDiff ℝ 2 F/\∀x∈frontier D,|F x-f x| < 1/((n:ℝ)+1):=by
  intro n
  obtain⟨⟨G,F,hF,hGF⟩,hG⟩:=
   fn S hsep f' (1/((n:ℝ)+1))
    (by positivity)
  refine⟨F,hF,λx hx=>?_⟩
  have:=(ContinuousMap.norm_coe_le_norm (G-f') ⟨x,hx⟩).trans_lt hG
  rw[fO,ad] at this
  have e:G ⟨x,hx⟩=F x:=hGF ⟨x,hx⟩
  rw[e] at this
  exact this
 choose F hF hFf using hap
 choose U hU hUF using λn=>oj hD hb hbar (hF n)
 have hdiff:∀m n,∀z∈closure D,U m z<=U n z+(1/((m:ℝ)+1)+1/((n:ℝ)+1)):=by
  intro m n z hz
  refine eQ hD hb (hU m) (h2:=λz=>U n z+(1/((m:ℝ)+1)+1/((n:ℝ)+1)))
   ((hU n).add_const _) (λx hx=>?_) z hz
  rw[hUF m x hx,hUF n x hx]
  have a:=(fF.1 (hFf m x hx)).2
  have b:=(fF.1 (hFf n x hx)).1
  linarith
 have hsmall:∀ε > (0:ℝ),∃N:ℕ,∀n≥N,1/((n:ℝ)+1)<ε:=λε hε=>by
  have:=fc (𝕜:=ℝ)
  obtain⟨N,hN⟩:=(Metric.tendsto_atTop.1 this) ε hε
  refine⟨N,λn hn=>?_⟩
  have h1:=hN n hn
  rw[aP,cH,ax (by positivity)] at h1
  exact h1
 have hcau:UniformCauchySeqOn U atTop (closure D):=by
  rw[Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain⟨N,hN⟩:=hsmall (ε/2) (by linarith)
  refine⟨N,λm hm n hn z hz=>?_⟩
  have a:=hdiff m n z hz
  have b:=hdiff n m z hz
  have:=hN m hm;have:=hN n hn
  rw[aP,fF];constructor<;>linarith
 have hlim:∀z∈closure D,∃l,Tendsto (λn=>U n z) atTop (𝓝 l):=λz hz=>
  nH (hcau.cauchySeq hz)
 let u:ℂ->ℝ:=λz=>if h:z∈closure D then(hlim z h).choose else 0
 have hu:∀z∈closure D,Tendsto (λn=>U n z) atTop (𝓝 (u z)):=λz hz=>by simp only[u,dif_pos hz];exact(hlim z hz).choose_spec
 refine⟨u,mR hU (hcau.tendstoUniformlyOn_of_tendsto hu) hD,λx hx=>?_⟩
 refine bx (hu x (aL hx)) ?_
 simp only[hUF _ x hx]
 rw[Metric.tendsto_atTop]
 intro ε hε
 obtain⟨N,hN⟩:=hsmall ε hε
 exact⟨N,λn hn=>(hFf n x hx).trans (hN n hn)⟩
lemma iY {D:Set ℂ} (hD:IsOpen D) (hb:Bornology.IsBounded D)
  (hw:∀x∈frontier D,lw D x) {f:ℂ->ℝ}
  (hf:∀x∈frontier D,∃F:ℂ->ℝ,AnalyticAt ℝ F x/\∀ᶠ y in 𝓝 x,y∈frontier D->f y=F y) :
  ∃u:ℂ->ℝ,HarmonicContOnCl u D/\(∀x∈frontier D,u x=f x) /\
   ∀x∈closure D,∃w:ℂ->ℝ,HarmonicAt w x/\∀ᶠ y in 𝓝 x,y∈closure D->w y=u y:=by
 have hfc:ContinuousOn f (frontier D):=by
  intro x hx
  obtain⟨F,hF,he⟩:=hf x hx
  refine(hF.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ (he.self_of_nhds hx)
  exact pQ.2 he
 obtain⟨u,hu,hub⟩:=gY hD hb (λx hx=>gH (hw x hx)) hfc
 refine⟨u,hu,hub,λx hx=>?_⟩
 by_cases h:x∈D
 ·exact⟨u,hu.harmonicOnNhd x h,ac λ_ _=>rfl⟩
 ·have hxf:x∈frontier D:=by rw[hD.frontier_eq];exact⟨hx,h⟩
  obtain⟨F,hF,he⟩:=hf x hxf
  exact k7 (hw x hxf) hu hF (he.mono λy hy h=>(hub y h).trans (hy h))
end
section
open Complex Metric Set MeasureTheory Real InnerProductSpace Filter Topology ComplexConjugate Laplacian
open scoped ContDiff Manifold
lemma glue {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t:ℂ→Set E}
  (ht:∀x,Convex ℝ (t x))
  (H:∀x:ℂ,∃U∈𝓝 x,∃g:ℂ->E,ContDiffOn ℝ ∞ g U/\∀y∈U,g y∈t y) :
  ∃g:ℂ->E,ContDiff ℝ ∞ g/\∀x,g x∈t x:=by
 obtain⟨g,hg⟩:=exists_contMDiffMap_forall_mem_convex_of_local (n:=(⊤:ℕ∞)) 𝓘(ℝ,ℂ) ht
  (λx=>by
   obtain⟨U,hU,g,h1,h2⟩:=H x
   exact⟨U,hU,g,h1.contMDiffOn,h2⟩)
 exact⟨g,g.contMDiff.contDiff,hg⟩
lemma AnalyticAt.smooth_nhds {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {g:ℂ->E} {x:ℂ} (h:AnalyticAt ℝ g x):∃U∈𝓝 x,ContDiffOn ℝ ∞ g U:=
 ⟨{y | AnalyticAt ℝ g y},h.eventually_analyticAt,
  λy hy=>(hy.contDiffAt:ContDiffAt ℝ ∞ g y).contDiffWithinAt⟩
lemma lF {D:Set ℂ} {x:ℂ} {g:ℂ->ℝ} (hg:AnalyticAt ℝ g x) (hgx:g x=0)
  (hd:fderiv ℝ g x≠0) (hD:∀ᶠ y in 𝓝 x,(y∈D↔0<g y)) :
  ∃C > (0:ℝ),∀ᶠ y in 𝓝 x,y∈D->infDist y Dᶜ<=C*g y:=by
 obtain⟨w0,hw0⟩:∃w,fderiv ℝ g x w≠0:=by by_contra h;push Not at h;exact hd (bp h)
 set w:ℂ:=(fderiv ℝ g x w0)⁻¹•w0
 have hw:fderiv ℝ g x w=1:=by simp only[w,bc,ap];exact eZ hw0
 have hc:ContinuousAt (λy=>fderiv ℝ g y w) x:=by
  have:ContinuousAt (fderiv ℝ g) x:=hg.fderiv.continuousAt
  exact this.clm_apply bL
 have h1:∀ᶠ y in 𝓝 x,1/2<fderiv ℝ g y w:=by refine hc.eventually_const_lt ?_;show 1/2<fderiv ℝ g x w;rw[hw];norm_num
 obtain⟨ε,hε,hb⟩:=ba.1 (hD.and (h1.and hg.eventually_analyticAt))
 have hsm:∀ᶠ y in 𝓝 x,g y<ε/(4*(‖w‖+1)):=by refine hg.continuousAt.eventually_lt_const ?_;rw[hgx];positivity
 refine⟨2*(‖w‖+1),by positivity,?_⟩
 filter_upwards[hsm,bm x (bF hε)] with y hy hyb hyD
 have hyε:y∈ball x ε:=qQ (by linarith) hyb
 have hgy:0<g y:=(hb y hyε).1.1 hyD
 have hlt:2*g y*‖w‖<ε/2:=by
  have:g y*(4*(‖w‖+1))<ε:=by rwa [pW (by positivity)] at hy
  nlinarith[ah w]
 have hin:∀t∈Icc (0:ℝ) (2*g y),y-t•w∈ball x ε:=by
  intro t ht
  rw[bV,aq]
  calc
   ‖y-t•w-x‖=‖(y-x)-t•w‖:=by congr 1;ring
   _<=‖y-x‖+‖t•w‖:=a8 _ _
   _<ε/2+ε/2:=by
    rw[bV,aq] at hyb
    refine add_lt_add hyb (dl ?_ hlt)
    rw[fo,ad,al ht.1]
    exact af ht.2 (ah _)
   _=ε:=by ring
 have hder:∀t∈Icc (0:ℝ) (2*g y),HasDerivAt (λt:ℝ=>g (y-t•w)+t/2)
   (-(fderiv ℝ g (y-t•w) w)+1/2) t:=by
  intro t ht
  have a:=(hb _ (hin t ht)).2.2.differentiableAt.hasFDerivAt
  have b:HasDerivAt (λt:ℝ=>y-t•w) (-w) t:=by simpa using((bu t).smul_const w).const_sub y
  have:=(a.comp_hasDerivAt t b).add ((bu t).div_const 2)
  rw[c7] at this
  exact this
 have hanti:AntitoneOn (λt:ℝ=>g (y-t•w)+t/2) (Icc 0 (2*g y)):=by
  refine gZ (po _ _) (λt ht=>(hder t ht).continuousAt.continuousWithinAt)
   (λt ht=>((hder t (bY ht)).differentiableAt).differentiableWithinAt) λt ht=>?_
  rw[(hder t (bY ht)).deriv]
  linarith[(hb _ (hin t (bY ht))).2.1]
 have h2:=hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
 simp only[dH,cH,zero_div,bG] at h2
 have h3:y-(2*g y)•w∉D:=by
  intro h
  have:=(hb _ (hin _ (right_mem_Icc.2 (by linarith)))).1.1 h
  linarith
 calc
  infDist y Dᶜ<=dist y (y-(2*g y)•w):=ls h3
  _=2*g y*‖w‖:=by rw[aq,sub_sub_cancel,fo,ad,ax (by linarith)]
  _<=_:=by nlinarith[ah w]
structure Room where
 D:Set ℂ
 ρ:ℂ->ℝ
 op:IsOpen D
 conn:IsConnected D
 bdd:Bornology.IsBounded D
 wall:∀x∈frontier D,lw D x
 smooth:ContDiff ℝ ∞ ρ
 low:∀x∈D,infDist x Dᶜ<=ρ x
 zero:∀x∈frontier D,ρ x=0
lemma mb {D:Set ℂ} (h1:IsOpen D) (h2:IsConnected D) (h3:Bornology.IsBounded D)
  (h4:∀x∈frontier D,lw D x):∃R:Room,R.D=D:=by
 obtain⟨ρ,hρ,h⟩:=glue (t:=λx=>{v:ℝ | (x∈D->infDist x Dᶜ<=v)/\(x∈frontier D->v=0)})
  (λx=>by
   intro a ha b hb s t hs ht hst
   refine⟨λhx=>?_,λhx=>?_⟩
   ·have a1:=ha.1 hx;have b1:=hb.1 hx
    simp only[ap]
    calc
     infDist x Dᶜ=s*infDist x Dᶜ+t*infDist x Dᶜ:=by rw[<-kZ,hst,bz]
     _<=_:=by gcongr
   ·rw[ha.2 hx,hb.2 hx];simp)
  (λx=>by
   by_cases hxD:x∈D
   ·refine⟨D∩ball x 1,gS (h1.mem_nhds hxD) (bm x eX),
     λ_=>infDist x Dᶜ+1,gk,λy hy=>⟨λ_=>?_,λhf=>?_⟩⟩
    ·have:=infDist_le_infDist_add_dist (s:=Dᶜ) (x:=y) (y:=x)
     have:=bV.1 hy.2
     linarith
    ·rw[h1.frontier_eq] at hf;exact absurd hy.1 hf.2
   ·by_cases hxf:x∈frontier D
    ·obtain⟨g,hg,hgx,hdg,hD⟩:=h4 x hxf
     obtain⟨C,hC,hle⟩:=lF hg hgx hdg hD
     obtain⟨U,hU,hUg⟩:=AnalyticAt.smooth_nhds hg
     obtain⟨V,hV,hVo,hxV⟩:=eI.1 (hD.and (hle.and hg.eventually_analyticAt))
     refine⟨U∩V,gS hU (hVo.mem_nhds hxV),λy=>C*g y,
      gk.mul (hUg.mono au),λy hy=>⟨(hV y hy.2).2.1,λhf=>?_⟩⟩
     have hyD:y∉D:=by rw[h1.frontier_eq] at hf;exact hf.2
     have h0:g y<=0:=iO.1 λh=>hyD ((hV y hy.2).1.2 h)
     have h5:¬ g y<0:=by
      intro hlt
      have:∀ᶠ w in 𝓝 y,w∉D:=by
       filter_upwards[(hV y hy.2).2.2.continuousAt.eventually_lt_const hlt,hVo.mem_nhds hy.2] with w a b hw
       exact absurd ((hV w b).1.1 hw) (iO.2 a.le)
      exact(dP.1 (aL hf)) this
     have:g y=0:=cZ h0 (iO.1 h5)
     simp[this]
    ·have hxc:x∉closure D:=λh=>hxf (by rw[h1.frontier_eq];exact⟨h,hxD⟩)
     refine⟨(closure D)ᶜ,et.isOpen_compl.mem_nhds hxc,λ_=>0,gk,
      λy hy=>⟨λh=>absurd (ag h) hy,λh=>rfl⟩⟩)
 exact⟨⟨D,ρ,h1,h2,h3,h4,hρ,λx hx=>(h x).1 hx,λx hx=>(h x).2 hx⟩,rfl⟩
end
section
open Complex Metric Set MeasureTheory Real InnerProductSpace Filter Topology ComplexConjugate Laplacian
open scoped ContDiff NNReal
section
variable(R:Room)
lemma Room.cpt:IsCompact (closure R.D):=R.bdd.isCompact_closure
lemma Room.fr_sub {x:ℂ} (h:x∈frontier R.D):x∈closure R.D:=aL h
lemma Room.fr_notin {x:ℂ} (h:x∈frontier R.D):x∉R.D:=by rw[R.op.frontier_eq] at h;exact h.2
lemma Room.cl_cases {x:ℂ} (h:x∈closure R.D):x∈R.D∨x∈frontier R.D:=by
 by_cases h':x∈R.D
 ·exact Or.inl h'
 ·right;rw[R.op.frontier_eq];exact⟨h,h'⟩
lemma Room.compl_ne:(R.Dᶜ).Nonempty:=by
 by_contra h
 rw[not_nonempty_iff_eq_empty,compl_empty_iff] at h
 have:=R.bdd;rw[h] at this
 exact NormedSpace.unbounded_univ ℝ ℂ this
lemma Room.cl_isClosed:IsClosed (R.Dᶜ):=R.op.isClosed_compl
lemma Room.infDist_pos {x:ℂ} (h:x∈R.D):0< infDist x R.Dᶜ:=
 (R.cl_isClosed.notMem_iff_infDist_pos R.compl_ne).1 (λh'=>h' h)
lemma Room.pos {x:ℂ} (h:x∈R.D):0<R.ρ x:=(R.infDist_pos h).trans_le (R.low x h)
lemma Room.nonneg {x:ℂ} (h:x∈closure R.D):0<=R.ρ x:=by
 rcases R.cl_cases h with h | h
 ·exact(R.pos h).le
 ·exact(R.zero x h).ge
lemma Room.cdf (x:ℂ):ContDiffAt ℝ ∞ R.ρ x:=R.smooth.contDiffAt
lemma Room.diff (x:ℂ):DifferentiableAt ℝ R.ρ x:=(R.cdf x).differentiableAt (by simp)
lemma Room.nearest {y:ℂ} (h:y∈R.D):∃z∈frontier R.D,dist y z<=R.ρ y /\
  ∀w∉R.D,dist y z<=dist y w:=by
 obtain⟨z,hz,hd⟩:=R.cl_isClosed.exists_infDist_eq_dist R.compl_ne y
 refine⟨z,?_,hd ▸ R.low y h,λw hw=>hd ▸ ls hw⟩
 rw[R.op.frontier_eq]
 refine⟨?_,hz⟩
 have h1:ball y (infDist y R.Dᶜ)⊆R.D:=λw hw=>by
  by_contra h'
  have:=ls (x:=y) (s:=R.Dᶜ) h'
  rw[bV,jk] at hw;linarith
 have h2:=closure_mono h1
 rw[closure_ball _ (R.infDist_pos h).ne'] at h2
 exact h2 (by rw[cy,jk,hd])
lemma Room.le_rho {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h:ℂ->E}
  (hC:∀x∈closure R.D,ContDiffAt ℝ 1 h x) (h0:∀x∈frontier R.D,h x=0) :
  ∃C≥(0:ℝ),∀x∈closure R.D,‖h x‖<=C*R.ρ x:=by
 suffices∃C≥(0:ℝ),∀x∈closure R.D,x∈R.D->‖h x‖<=C*R.ρ x by
  obtain⟨C,hC0,hh⟩:=this
  refine⟨C,hC0,λx hx=>?_⟩
  rcases R.cl_cases hx with h' | h'
  ·exact hh x hx h'
  ·rw[h0 x h',R.zero x h'];simp
 refine R.cpt.induction_on (p:=λs=>∃C≥(0:ℝ),∀x∈s,x∈R.D->‖h x‖<=C*R.ρ x)
  ⟨0,aJ,by simp⟩ (λs t hst ⟨C,a,b⟩=>⟨C,a,λx hx=>b x (hst hx)⟩) ?_ ?_
 ·rintro s t ⟨C,a,b⟩ ⟨C',a',b'⟩
  refine⟨max C C',le_max_of_le_left a,λx hx hxD=>?_⟩
  have:=(R.pos hxD).le
  rcases hx with hx | hx
  ·exact(b x hx hxD).trans (af (cP _ _) this)
  ·exact(b' x hx hxD).trans (af (cW _ _) this)
 ·intro x hx
  rcases R.cl_cases hx with hxD | hxf
  ·have hp:=R.pos hxD
   have e1:∀ᶠ y in 𝓝 x,‖h y‖<‖h x‖+1:=
    (hC x hx).continuousAt.norm.eventually_lt_const (by linarith)
   have e2:∀ᶠ y in 𝓝 x,R.ρ x/2<R.ρ y:=
    (R.diff x).continuousAt.eventually_const_lt (by linarith)
   refine⟨_,dO (e1.and e2),(‖h x‖+1)*(2/R.ρ x),by positivity,?_⟩
   rintro y ⟨h1,h2⟩ -
   have:1<=2/R.ρ x*R.ρ y:=by rw[da,df hp];linarith
   calc
    ‖h y‖<=(‖h x‖+1)*1:=by linarith
    _<=(‖h x‖+1)*(2/R.ρ x*R.ρ y):=by gcongr
    _=_:=by ring
  ·obtain⟨K,t,ht,hK⟩:=(hC x hx).exists_lipschitzOnWith
   obtain⟨ε,hε,hb⟩:=lb.1 ht
   refine⟨_,dO (bm x (bF hε)),K,K.2,?_⟩
   intro y hy hyD
   obtain⟨z,hz,h1,h2⟩:=R.nearest hyD
   have h3:=h2 x (R.fr_notin hxf)
   rw[bV] at hy
   have hzb:z∈ball x ε:=by
    rw[bV]
    calc
     dist z x<=dist z y+dist y x:=ll _ _ _
     _<ε:=by rw[jk z y];linarith
   have h4:=hK.dist_le_mul y (hb (qQ (by linarith) hy)) z (hb hzb)
   rw[h0 z hz,dist_zero_right] at h4
   exact h4.trans (ab h1 K.2)
lemma Room.curve {x:ℂ} (hx:x∈frontier R.D):∃c:ℝ->ℂ,AnalyticAt ℝ c 0/\c 0=x /\
  deriv c 0≠0/\∀ᶠ t in 𝓝 (0:ℝ),c t∈frontier R.D:=by
 obtain⟨φ,hφ,h0,hd,he⟩:=iL (R.wall x hx)
 have hr:AnalyticAt ℝ (λt:ℝ=>(t:ℂ)) 0:=ofRealCLM.analyticAt _
 have hφ':AnalyticAt ℝ φ ((0:ℝ):ℂ):=by simpa using hφ.restrictScalars
 refine⟨λt=>φ t,hφ'.comp hr,by simpa using h0,?_,?_⟩
 ·have a:HasDerivAt φ (deriv φ 0) ((0:ℝ):ℂ):=by simpa using hφ.differentiableAt.hasDerivAt
  rw[a.comp_ofReal.deriv];exact hd
 ·have:Tendsto (λt:ℝ=>(t:ℂ)) (𝓝 0) (𝓝 0):=by
   simpa using kj.tendsto (0:ℝ)
  filter_upwards[this.eventually he] with t ht
  exact ht.2.2 (by simp)
lemma Room.dir_in {x:ℂ} (hx:x∈frontier R.D):∃L:ℂ →L[ℝ] ℝ,L≠0 /\
  (∀v,0<L v->0<fderiv ℝ R.ρ x v)/\(∀v,0<L v->∀ᶠ t in 𝓝[>] (0:ℝ),x+t•v∈R.D):=by
 obtain⟨g,hg,hgx,hdg,hD⟩:=R.wall x hx
 obtain⟨K,t,ht,hK⟩:=(hg.contDiffAt (n:=1)).exists_lipschitzOnWith
 have key:∀v,0<fderiv ℝ g x v->∀ᶠ s in 𝓝[>] (0:ℝ),
   fderiv ℝ g x v/2*s<g (x+s•v)/\x+s•v∈R.D:=by
  intro v hv
  have hl:HasDerivAt (λs:ℝ=>g (x+s•v)) (fderiv ℝ g x v) 0:=by
   have b:HasDerivAt (λs:ℝ=>x+s•v) v 0:=by simpa using((bu (0:ℝ)).smul_const v).const_add x
   have a:HasFDerivAt g (fderiv ℝ g x) (x+(0:ℝ)•v):=by simpa using hg.differentiableAt.hasFDerivAt
   exact a.comp_hasDerivAt 0 b
  have h1:=hl.hasDerivWithinAt (s:=Ioi 0)
  rw[fz (by simp)] at h1
  have h2:=h1.eventually_const_lt (show fderiv ℝ g x v/2<fderiv ℝ g x v by linarith)
  have h3:Tendsto (λs:ℝ=>x+s•v) (𝓝[>] 0) (𝓝 x):=by
   have:Continuous λs:ℝ=>x+s•v:=by fun_prop
   have:=this.tendsto 0
   simp only[dH,bG] at this
   exact this.mono_left aZ
  filter_upwards[h2,h3.eventually hD,aQ] with s hs hsD hs0
  have hs0':(0:ℝ)<s:=hs0
  have h4:fderiv ℝ g x v/2*s<g (x+s•v):=by
   rw[n7,pW (by simpa using hs0')] at hs
   simpa[hgx] using hs
  exact⟨h4,hsD.2 (lt_trans (by positivity) h4)⟩
 refine⟨fderiv ℝ g x,hdg,λv hv=>?_,λv hv=>(key v hv).mono λs h=>h.2⟩
 have hl:HasDerivAt (λs:ℝ=>R.ρ (x+s•v)) (fderiv ℝ R.ρ x v) 0:=by
  have b:HasDerivAt (λs:ℝ=>x+s•v) v 0:=by simpa using((bu (0:ℝ)).smul_const v).const_add x
  have a:HasFDerivAt R.ρ (fderiv ℝ R.ρ x) (x+(0:ℝ)•v):=by simpa using(R.diff x).hasFDerivAt
  exact a.comp_hasDerivAt 0 b
 have h1:=hl.hasDerivWithinAt (s:=Ioi 0)
 rw[fz (by simp)] at h1
 have hv0:(0:ℝ)<fderiv ℝ g x v/(2*(K+1)):=by have:=K.2;positivity
 refine hv0.trans_le (ge_of_tendsto h1 ?_)
 obtain⟨ε,hε,hb⟩:=lb.1 (gS ht hD)
 have h3:Tendsto (λs:ℝ=>x+s•v) (𝓝[>] 0) (𝓝 x):=by
  have:Continuous λs:ℝ=>x+s•v:=by fun_prop
  have:=this.tendsto 0
  simp only[dH,bG] at this
  exact this.mono_left aZ
 filter_upwards[key v hv,h3.eventually (bm x (bF hε)),aQ] with s hs hsb hs0
 have hs0':(0:ℝ)<s:=hs0
 obtain⟨z,hz,h5,h6⟩:=R.nearest hs.2
 have h7:=h6 x (R.fr_notin hx)
 have hsb':=bV.1 hsb
 have hzb:z∈ball x ε:=by
  rw[bV]
  calc
   dist z x<=dist z (x+s•v)+dist (x+s•v) x:=ll _ _ _
   _<ε:=by rw[jk z];linarith
 have h8:=hK.dist_le_mul _ (hb (qQ (by linarith) hsb:x+s•v∈ball x ε)).1 z (hb hzb).1
 have h9:g z<=0:=iO.1 λh=>R.fr_notin hz ((hb hzb).2.2 h)
 rw[aP] at h8
 have h10:=(aD _).trans h8
 have h11:fderiv ℝ g x v/2*s<=(K+1)*R.ρ (x+s•v):=by
  have:(0:ℝ)<=R.ρ (x+s•v):=(R.pos hs.2).le
  have hK0:(0:ℝ)<=K:=K.2
  calc
   _<=g (x+s•v):=hs.1.le
   _<=K*dist (x+s•v) z:=by linarith
   _<=K*R.ρ (x+s•v):=by gcongr
   _<=_:=by linarith
 rw[n7]
 simp only[dH,bG,R.zero x hx,cH]
 have hK0:(0:ℝ)<=K:=K.2
 rw[iD (by positivity) hs0']
 linarith
lemma Room.grad_ne {x:ℂ} (hx:x∈frontier R.D):∃v,0<fderiv ℝ R.ρ x v:=by
 obtain⟨L,h0,h1,-⟩:=R.dir_in hx
 obtain⟨w,hw⟩:∃w,L w≠0:=by by_contra h;push Not at h;exact h0 (bp h)
 refine⟨(L w)⁻¹•w,h1 _ ?_⟩
 rw[bc,ap,eZ hw];exact eX
lemma jJ {A:ℂ →L[ℝ] ℝ} (hA:A≠0) {c v:ℂ} (hc:c≠0) (h1:A c=0) (h2:A v=0) :
  ∃l:ℝ,v=l•c:=by
 have hd:∀w:ℂ,w=(w/c).re•c+(w/c).im•(I*c):=λw=>by
  have:w=(w/c)*c:=by field_simp
  conv_lhs=>rw[this,<-ft (w/c)]
  simp only[ie];ring
 have h3:A (I*c)≠0:=by
  intro h
  refine hA (bp λw=>?_)
  rw[hd w,d8,bc,bc,h1,h];simp
 refine⟨(v/c).re,?_⟩
 have h4:=h2
 rw[hd v,d8,bc,bc,h1] at h4
 have h5:(v/c).im=0:=by simpa[h3] using h4
 conv_lhs=>rw[hd v,h5]
 simp
lemma mE {S:Set ℂ} {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f:ℂ->F} {c:ℝ->ℂ} {x:ℂ}
  (hc:DifferentiableAt ℝ c 0) (hc0:c 0=x) (hcf:∀ᶠ t in 𝓝 (0:ℝ),c t∈S)
  (hf:DifferentiableAt ℝ f x) (hf0:∀ᶠ y in 𝓝 x,y∈S->f y=0):fderiv ℝ f x (deriv c 0)=0:=by
 have h1:HasDerivAt (λt=>f (c t)) (fderiv ℝ f x (deriv c 0)) 0:=by
  have a:HasFDerivAt f (fderiv ℝ f x) (c 0):=by rw[hc0];exact hf.hasFDerivAt
  exact a.comp_hasDerivAt 0 hc.hasDerivAt
 have h2:HasDerivAt (λt=>f (c t)) 0 0:=by
  refine(fq (0:ℝ) (0:F)).congr_of_eventuallyEq ?_
  have hct:Tendsto c (𝓝 0) (𝓝 x):=hc0 ▸ hc.continuousAt
  filter_upwards[hcf,hct.eventually hf0] with t ht h using h ht
 exact h1.unique h2
lemma Room.tang' {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u:ℂ->E} {x v:ℂ}
  (hx:x∈frontier R.D) (hu:DifferentiableAt ℝ u x) (h0:∀ᶠ y in 𝓝 x,y∈frontier R.D->u y=0)
  (hv:fderiv ℝ R.ρ x v=0):fderiv ℝ u x v=0:=by
 obtain⟨c,hc,hc0,hcd,hcf⟩:=R.curve hx
 have hA:fderiv ℝ R.ρ x≠0:=by intro h;obtain⟨w,hw⟩:=R.grad_ne hx;rw[h] at hw;simp at hw
 obtain⟨l,hl⟩:=jJ hA hcd (mE hc.differentiableAt hc0 hcf (R.diff x) (ac R.zero)) hv
 rw[hl,bc,mE hc.differentiableAt hc0 hcf hu h0,qw]
lemma Room.tang {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u:ℂ->E} {x v:ℂ}
 (hx:x∈frontier R.D) (hu:DifferentiableAt ℝ u x) (h0:∀y∈frontier R.D,u y=0)
 (hv:fderiv ℝ R.ρ x v=0):fderiv ℝ u x v=0:=R.tang' hx hu (ac h0) hv
lemma Room.tang_eq {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u w:ℂ->E} {x v:ℂ}
  (hx:x∈frontier R.D) (hu:DifferentiableAt ℝ u x) (hw:DifferentiableAt ℝ w x)
  (h0:∀y∈frontier R.D,u y=w y)
  (hv:fderiv ℝ R.ρ x v=0):fderiv ℝ u x v=fderiv ℝ w x v:=by
 have:=R.tang hx (hu.sub hw) (λy hy=>by simp[h0 y hy]) hv
 rw[fderiv_sub hu hw] at this
 exact dD.1 this
def dvg (V:ℂ->ℂ) (x:ℂ):ℝ:=(fderiv ℝ V x 1).re+(fderiv ℝ V x I).im
lemma bj {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:ℂ->E} {x:ℂ}
  (hf:ContDiffAt ℝ 1 f x) (v:ℂ):ContinuousAt (λy=>fderiv ℝ f y v) x:=
 (hf.continuousAt_fderiv (by simp)).clm_apply bL
lemma jg {V:ℂ->ℂ} {x:ℂ} (h:ContDiffAt ℝ 1 V x):ContinuousAt (dvg V) x:=
 (lv.continuousAt.comp (bj h 1)).add
  (dG.continuousAt.comp (bj h I))
lemma jS {W:ℂ->ℂ} (hW:ContDiff ℝ 1 W) (hs:HasCompactSupport W) (v:ℂ) :
  ∫x,fderiv ℝ W x v=0:=by
 have h1:Continuous λx=>fderiv ℝ W x v:=(hW.continuous_fderiv (by simp)).clm_apply ai
 have h2:HasCompactSupport λx=>fderiv ℝ W x v:=hs.fderiv_apply ℝ v
 have:=integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ:=(volume:Measure ℂ))
  (f:=λ_:ℂ=>(1:ℝ)) (g:=W) (v:=v) (by simp)
  (by simpa using h1.integrable_of_hasCompactSupport h2)
  (by simpa using hW.continuous.integrable_of_hasCompactSupport hs)
  (λ_ _=>differentiableAt_const _) (λx _=>hW.differentiable (by simp) x)
 simpa using this
lemma lE {W:ℂ->ℂ} (hW:ContDiff ℝ 1 W) (hs:HasCompactSupport W):∫x,dvg W x=0:=by
 have h1:∀v,Integrable λx=>fderiv ℝ W x v:=λv=>
  ((hW.continuous_fderiv (by simp)).clm_apply ai).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v)
 unfold dvg
 have e1:Integrable λx=>(fderiv ℝ W x 1).re:=reCLM.integrable_comp (h1 1)
 have e2:Integrable λx=>(fderiv ℝ W x I).im:=imCLM.integrable_comp (h1 I)
 rw[aY e1 e2]
 have a:=reCLM.integral_comp_comm (h1 1)
 have b:=imCLM.integral_comp_comm (h1 I)
 rw[jS hW hs] at a b
 simpa using congrArg₂ (· + ·) a b
lemma fk {f:ℂ->ℝ} {V:ℂ->ℂ} {x:ℂ} (hf:DifferentiableAt ℝ f x) (hV:DifferentiableAt ℝ V x) :
  dvg (λy=>f y•V y) x=f x*dvg V x+fderiv ℝ f x (V x):=by
 have h:=(hf.hasFDerivAt.smul hV.hasFDerivAt).fderiv
 have h2:fderiv ℝ f x (V x)=(V x).re*fderiv ℝ f x 1+(V x).im*fderiv ℝ f x I:=by
  conv_lhs=>rw[<-ft (V x)]
  have:((V x).re:ℂ)+(V x).im*I=(V x).re•(1:ℂ)+(V x).im•I:=by simp
  rw[this,d8,bc,bc];simp
 unfold dvg
 have e:(λy=>f y•V y)=f•V:=rfl
 rw[e,h,h2]
 simp
 ring
lemma Room.green0 {V:ℂ->ℂ} (hV:∀x∈closure R.D,ContDiffAt ℝ 1 V x)
  (hn:∀x∈frontier R.D,fderiv ℝ R.ρ x (V x)=0):∫x in R.D,dvg V x=0:=by
 classical
 obtain⟨C,hC0,hC⟩:=R.le_rho (h:=λx=>fderiv ℝ R.ρ x (V x))
  (λx hx=>((az.1 R.smooth).2.contDiffAt.of_le (by simp)).clm_apply (hV x hx)) hn
 obtain⟨M,hM⟩:=R.cpt.exists_bound_of_continuousOn
  (f:=dvg V) (λx hx=>(jg (hV x hx)).continuousWithinAt)
 let s:ℝ->ℝ:=Real.smoothTransition
 have hs:ContDiff ℝ ∞ s:=Real.smoothTransition.contDiff
 obtain⟨S,hS⟩:∃S:ℝ,∀t,|deriv s t|<=S:=by
  have hc:Continuous (deriv s):=hs.continuous_deriv (by simp)
  obtain⟨S,hS⟩:=du.exists_bound_of_continuousOn (hc.continuousOn (s:=Icc (0:ℝ) 1))
  refine⟨max S 0,λt=>?_⟩
  by_cases ht:t∈Icc (0:ℝ) 1
  ·exact(hS t ht).trans (cP _ _)
  ·have:deriv s t=0:=by
    rw[mem_Icc,not_and_or,kr,kr] at ht
    rcases ht with ht | ht
    ·have:s =ᶠ[𝓝 t] λ_=>0:=by
      filter_upwards[Iio_mem_nhds ht] with y hy using k8 (fy hy)
     rw[this.deriv_eq];simp
    ·have:s =ᶠ[𝓝 t] λ_=>1:=by
      filter_upwards[mq ht] with y hy using dE (fy hy)
     rw[this.deriv_eq];simp
   rw[this,mf];exact cW _ _
 have hS0:0<=S:=(ar _).trans (hS 0)
 let χ:ℕ->ℂ->ℝ:=λn x=>s ((n+1:ℝ)*R.ρ x-1)
 have hχ:∀n,ContDiff ℝ ∞ (χ n):=λn=>hs.comp ((am.mul R.smooth).sub am)
 let W:ℕ->ℂ->ℂ:=λn x=>if x∈R.D then χ n x•V x else 0
 have hWD:∀n,∀x∈R.D,W n =ᶠ[𝓝 x] λy=>χ n y•V y:=λn x hx=>by
  filter_upwards[R.op.mem_nhds hx] with y hy
  simp[W,hy]
 have hW0:∀n,∀x∉R.D,W n =ᶠ[𝓝 x] λ_=>0:=λn x hx=>by
  by_cases hc:x∈closure R.D
  ·have hf:x∈frontier R.D:=(R.cl_cases hc).resolve_left hx
   have:∀ᶠ y in 𝓝 x,R.ρ y<1/(n+1:ℝ):=
    (R.diff x).continuousAt.eventually_lt_const (by rw[R.zero x hf];positivity)
   filter_upwards[this] with y hy
   by_cases hyD:y∈R.D
   ·have:(n+1:ℝ)*R.ρ y-1<=0:=by
     rw[pW (by positivity)] at hy;linarith
    simp[W,hyD,χ,s,k8 this]
   ·simp[W,hyD]
  ·filter_upwards[et.isOpen_compl.mem_nhds hc] with y hy
   have:y∉R.D:=λh=>hy (ag h)
   simp[W,this]
 have hWc:∀n,ContDiff ℝ 1 (W n):=λn=>by
  rw[qL]
  intro x
  by_cases hx:x∈R.D
  ·exact((((hχ n).contDiffAt).of_le (by simp)).smul (hV x (ag hx))).congr_of_eventuallyEq (hWD n x hx)
  ·exact bd.congr_of_eventuallyEq (hW0 n x hx)
 have hWs:∀n,HasCompactSupport (W n):=λn=>
  ds R.cpt λx hx=>by
   have:x∉R.D:=λh=>hx (ag h)
   simp[W,this]
 have hd:∀n,∀x∈R.D,dvg (W n) x=χ n x*dvg V x+(n+1)*deriv s ((n+1:ℝ)*R.ρ x-1)*fderiv ℝ R.ρ x (V x):=by
  intro n x hx
  have e:dvg (W n) x=dvg (λy=>χ n y•V y) x:=by unfold dvg;rw[(hWD n x hx).fderiv_eq]
  rw[e,fk (((hχ n).differentiable (by simp)) x) ((hV x (ag hx)).differentiableAt (by simp))]
  congr 1
  have h1:HasFDerivAt (λy=>(n+1:ℝ)*R.ρ y-1) ((n+1:ℝ)•fderiv ℝ R.ρ x) x:=
   ((R.diff x).hasFDerivAt.const_mul _).sub_const _
  have h2:=((hs.differentiable (by simp)) ((n+1:ℝ)*R.ρ x-1)).hasDerivAt.comp_hasFDerivAt x h1
  have h3:fderiv ℝ (χ n) x=deriv s ((n+1:ℝ)*R.ρ x-1)•((n+1:ℝ)•fderiv ℝ R.ρ x):=h2.fderiv
  rw[h3];simp;ring
 have hint:∀n,∫x in R.D,dvg (W n) x=0:=λn=>by
  rw[<-lE (hWc n) (hWs n)]
  refine aK λx hx=>?_
  unfold dvg;rw[(hW0 n x hx).fderiv_eq];simp
 have hfin:volume R.D < ⊤:=(iu ag).trans_lt R.cpt.measure_lt_top
 have hlim:Tendsto (λn=>∫x in R.D,dvg (W n) x) atTop (𝓝 (∫x in R.D,dvg V x)):=by
  refine fJ (λ_=>M+S*(2*C)) ?_ ?_ ?_ ?_
  ·intro n
   have:Continuous (dvg (W n)):=cS.2 λx=>jg (hWc n).contDiffAt
   exact this.aestronglyMeasurable
  ·exact dL hfin.ne
  ·intro n
   refine(eA R.op.measurableSet).2 (ac λx hx=>?_)
   rw[hd n x hx,ad]
   have h1:|χ n x*dvg V x|<=M:=by
    rw[aB]
    have a:|χ n x|<=1:=by rw[al (Real.smoothTransition.nonneg _)];exact Real.smoothTransition.le_one _
    calc
     _<=1 * |dvg V x|:=by gcongr
     _<=M:=by rw[bz];exact hM x (ag hx)
   have h2:|(n+1)*deriv s ((n+1:ℝ)*R.ρ x-1)*fderiv ℝ R.ρ x (V x)|<=S*(2*C):=by
    by_cases hb:(n+1:ℝ)*R.ρ x<=2
    ·have a:=hC x (ag hx)
     rw[ad] at a
     rw[aB,aB,ax (by positivity:(0:ℝ)<n+1)]
     calc
      _<=(n+1:ℝ)*S*(C*R.ρ x):=by gcongr;exact hS _
      _=S*(((n+1:ℝ)*R.ρ x)*C):=by ring
      _<=_:=by gcongr
    ·have:deriv s ((n+1:ℝ)*R.ρ x-1)=0:=by
      push Not at hb
      have:s =ᶠ[𝓝 ((n+1:ℝ)*R.ρ x-1)] λ_=>1:=by
       filter_upwards[mq (by linarith:(1:ℝ)<(n+1:ℝ)*R.ρ x-1)] with y hy
        using dE (fy hy)
      rw[this.deriv_eq];simp
     rw[this];simp;positivity
   exact(gl _ _).trans (g0 h1 h2)
  ·refine(eA R.op.measurableSet).2 (ac λx hx=>?_)
   refine c8.congr' ?_
   have hp:=R.pos hx
   obtain⟨N,hN⟩:=eR (2/R.ρ x)
   filter_upwards[nS N] with n hn
   have h1:(2:ℝ)<(n+1:ℝ)*R.ρ x:=by
    rw[dh hp] at hN
    have:(N:ℝ)<=n:=by exact_mod_cast hn
    nlinarith
   have h2:deriv s ((n+1:ℝ)*R.ρ x-1)=0:=by
    have:s =ᶠ[𝓝 ((n+1:ℝ)*R.ρ x-1)] λ_=>1:=by
     filter_upwards[mq (by linarith:(1:ℝ)<(n+1:ℝ)*R.ρ x-1)] with y hy
      using dE (fy hy)
    rw[this.deriv_eq];simp
   have h3:χ n x=1:=dE (by linarith)
   rw[hd n x hx,h2,h3];ring
 exact(bx hlim (by simpa only[hint] using c8))
lemma Room.int_on {f:ℂ->ℝ} (hf:ContinuousOn f (closure R.D)):IntegrableOn f R.D:=
 (hf.integrableOn_compact R.cpt).mono_set ag
def gd (u:ℂ->ℝ) (x:ℂ):ℂ:=⟨fderiv ℝ u x 1,fderiv ℝ u x I⟩
def jac (u v:ℂ->ℝ) (x:ℂ):ℝ:=
 fderiv ℝ u x 1*fderiv ℝ v x I-fderiv ℝ u x I*fderiv ℝ v x 1
lemma kz (u:ℂ->ℝ) (x:ℂ):gd u x=fderiv ℝ u x 1•(1:ℂ)+fderiv ℝ u x I•I:=by apply dF<;>simp[gd]
lemma eT (A:ℂ →L[ℝ] ℝ) (v:ℂ):A v=v.re*A 1+v.im*A I:=by
 conv_lhs=>rw[<-ft v]
 have:(v.re:ℂ)+v.im*I=v.re•(1:ℂ)+v.im•I:=by simp
 rw[this,d8,bc,bc];simp
lemma jf (u w:ℂ->ℝ) (x:ℂ):fderiv ℝ u x (gd w x) =
  fderiv ℝ u x 1*fderiv ℝ w x 1+fderiv ℝ u x I*fderiv ℝ w x I:=by
 rw[eT];simp[gd];ring
lemma fW (u w:ℂ->ℝ) (x:ℂ):fderiv ℝ u x (I*gd w x) = - jac u w x:=by rw[eT];simp[gd,jac];ring
lemma fj {u:ℂ->ℝ} {x:ℂ} (h:ContDiffAt ℝ 2 u x):ContDiffAt ℝ 1 (gd u) x:=by
 have h1:ContDiffAt ℝ 1 (fderiv ℝ u) x:=h.fderiv_right (by norm_num)
 have e:gd u=λx=>fderiv ℝ u x 1•(1:ℂ)+fderiv ℝ u x I•I:=funext (kz u)
 rw[e]
 exact((h1.clm_apply bd).smul bd).add
  ((h1.clm_apply bd).smul bd)
lemma gy {u:ℂ->ℝ} {x:ℂ} (h:ContDiffAt ℝ 2 u x) (v:ℂ):fderiv ℝ (gd u) x v =
  ⟨fderiv ℝ (fderiv ℝ u) x v 1,fderiv ℝ (fderiv ℝ u) x v I⟩:=by
 have h1:DifferentiableAt ℝ (fderiv ℝ u) x:=(h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
 have e:gd u=λx=>fderiv ℝ u x 1•(1:ℂ)+fderiv ℝ u x I•I:=funext (kz u)
 have a:∀w:ℂ,HasFDerivAt (λy=>fderiv ℝ u y w) ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ u) x)) x:=
  λw=>(ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x h1.hasFDerivAt
 have b:=((a 1).smul_const (1:ℂ)).add ((a I).smul_const I)
 rw[e]
 have c:=b.fderiv
 have:(λx=>fderiv ℝ u x 1•(1:ℂ)+fderiv ℝ u x I•I) =
  ((λy=>(fderiv ℝ u y 1)•(1:ℂ))+λy=>(fderiv ℝ u y I)•I):=rfl
 rw[this,c]
 apply dF<;>simp
lemma gB {u:ℂ->ℝ} {x:ℂ} (h:ContDiffAt ℝ 2 u x):dvg (gd u) x=Δ u x:=by
 unfold dvg
 rw[gy h,gy h,dS]
 simp[iT]
lemma jh {u:ℂ->ℝ} {x:ℂ} (h:ContDiffAt ℝ 2 u x):dvg (λy=>I*gd u y) x=0:=by
 have hd:DifferentiableAt ℝ (gd u) x:=(fj h).differentiableAt (by simp)
 have e:fderiv ℝ (λy=>I*gd u y) x=I•fderiv ℝ (gd u) x:=by
  have:=hd.hasFDerivAt.const_smul I
  exact this.fderiv
 have hs:fderiv ℝ (fderiv ℝ u) x 1 I=fderiv ℝ (fderiv ℝ u) x I 1:=
  (h.isSymmSndFDerivAt (by simp)).eq 1 I
 unfold dvg
 rw[e]
 simp only[aF,gy h,ap]
 simp[hs]
lemma rG {u w:ℂ->ℝ} {x:ℂ} (h:u =ᶠ[𝓝 x] w):gd u x=gd w x:=by unfold gd;rw[h.fderiv_eq]
lemma tdir (u ρ:ℂ->ℝ) (x:ℂ):fderiv ℝ ρ x (I*gd u x)=fderiv ℝ u x (-(I*gd ρ x)):=by rw[fW,c7,fW];unfold jac;ring
lemma fR (ρ:ℂ->ℝ) (x:ℂ):fderiv ℝ ρ x (-(I*gd ρ x))=0:=by rw[c7,fW];unfold jac;ring
lemma be {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u:ℂ->E} {x:ℂ}
 (h:ContDiffAt ℝ 2 u x):ContDiffAt ℝ 1 u x:=h.of_le (by norm_num)
lemma Room.dirichlet_principle {t w:ℂ->ℝ} (ht:∀x∈closure R.D,ContDiffAt ℝ 2 t x)
  (hw:∀x∈closure R.D,ContDiffAt ℝ 1 w x) (hh:∀x∈R.D,Δ t x=0)
  (hb:∀x∈frontier R.D,w x=t x) :
  ∫x in R.D,‖gd t x‖^2<=∫x in R.D,‖gd w x‖^2:=by
 have h0:=R.green0 (V:=λx=>(w x-t x)•gd t x)
  (λx hx=>((hw x hx).sub (be (ht x hx))).smul (fj (ht x hx)))
  (λx hx=>by simp[hb x hx])
 have cg:∀{u:ℂ->ℝ},(∀x∈closure R.D,ContDiffAt ℝ 1 u x)->ContinuousOn (gd u) (closure R.D):=by
  intro u hu x hx
  have e:gd u=λx=>fderiv ℝ u x 1•(1:ℂ)+fderiv ℝ u x I•I:=funext (kz u)
  rw[e]
  exact(((bj (hu x hx) 1).smul bL).add
   ((bj (hu x hx) I).smul bL)).continuousWithinAt
 have ct:=cg (λx hx=>be (ht x hx))
 have cw:=cg hw
 have i1:IntegrableOn (λx=>‖gd t x‖^2) R.D:=R.int_on (ct.norm.pow 2)
 have i2:IntegrableOn (λx=>‖gd w x‖^2) R.D:=R.int_on (cw.norm.pow 2)
 have i3:IntegrableOn (λx=>dvg (λx=>(w x-t x)•gd t x) x) R.D:=by
  refine R.int_on λx hx=>(jg ?_).continuousWithinAt
  exact((hw x hx).sub (be (ht x hx))).smul (fj (ht x hx))
 have h2:∫x in R.D,(‖gd t x‖^2+2*dvg (λx=>(w x-t x)•gd t x) x)<=∫x in R.D,‖gd w x‖^2:=by
  refine dq (i1.add (i3.const_mul 2)) i2 R.op.measurableSet λx hx=>?_
  have hx':=ag hx
  rw[fk ((hw x hx').sub (be (ht x hx')) |>.differentiableAt (by simp))
   ((fj (ht x hx')).differentiableAt (by simp)),gB (ht x hx'),hh x hx,cx,eo]
  have e:fderiv ℝ (λy=>w y-t y) x=fderiv ℝ w x-fderiv ℝ t x:=
   fderiv_sub ((hw x hx').differentiableAt (by simp)) ((ht x hx').differentiableAt (by simp))
  rw[e,cF,jf,jf,<-ak,<-ak]
  simp only[aH,gd]
  nlinarith[ao (fderiv ℝ w x 1-fderiv ℝ t x 1),ao (fderiv ℝ w x I-fderiv ℝ t x I)]
 rw[aY i1 (i3.const_mul 2),aj,h0] at h2
 simpa using h2
lemma gV {u w:ℂ->ℝ} {x:ℂ} (hu:ContDiffAt ℝ 1 u x) (hw:ContDiffAt ℝ 1 w x) :
  ContinuousAt (jac u w) x:=
 ((bj hu 1).mul (bj hw I)).sub ((bj hu I).mul (bj hw 1))
lemma oY {P1 P2 Q1 Q2:ℂ->ℝ} (h1:∀x∈closure R.D,ContDiffAt ℝ 2 P1 x)
  (h2:∀x∈closure R.D,ContDiffAt ℝ 2 P2 x) (h3:∀x∈closure R.D,ContDiffAt ℝ 2 Q1 x)
  (h4:∀x∈closure R.D,ContDiffAt ℝ 2 Q2 x) (e1:∀x∈frontier R.D,P1 x=Q1 x)
  (e2:∀x∈frontier R.D,P2 x=Q2 x) (i j:ℕ) :
  ∫x in R.D,(P1 x^i*P2 x^j)*jac P1 P2 x =∫x in R.D,(Q1 x^i*Q2 x^j)*jac Q1 Q2 x:=by
 have key:∀{A B:ℂ->ℝ},(∀x∈closure R.D,ContDiffAt ℝ 2 A x)->(∀x∈closure R.D,ContDiffAt ℝ 2 B x) ->
   (∀x∈closure R.D,ContDiffAt ℝ 1 (λx=>(A x^(i+1)*B x^j)•(I*gd B x)) x) /\
   ∀x∈closure R.D,dvg (λx=>(A x^(i+1)*B x^j)•(I*gd B x)) x =
    -((i+1)*((A x^i*B x^j)*jac A B x)):=by
  intro A B hA hB
  have a1:∀x∈closure R.D,ContDiffAt ℝ 1 (λx=>A x^(i+1)*B x^j) x:=λx hx=>
   ((be (hA x hx)).pow _).mul ((be (hB x hx)).pow _)
  have a2:∀x∈closure R.D,ContDiffAt ℝ 1 (λx=>I*gd B x) x:=λx hx=>
   bd.mul (fj (hB x hx))
  refine⟨λx hx=>(a1 x hx).smul (a2 x hx),λx hx=>?_⟩
  rw[fk ((a1 x hx).differentiableAt (by simp)) ((a2 x hx).differentiableAt (by simp)),
   jh (hB x hx),cx,eo]
  have dA:=((be (hA x hx)).differentiableAt (by simp)).hasFDerivAt
  have dB:=((be (hB x hx)).differentiableAt (by simp)).hasFDerivAt
  have:=((dA.pow (i+1)).mul (dB.pow j)).fderiv
  have e:(λx=>A x^(i+1)*B x^j)=((λx=>A x^(i+1))*λx=>B x^j):=rfl
  rw[e,this]
  simp only[cG,aF,fW,ap]
  have:jac B B x=0:=by unfold jac;ring
  rw[this];simp;ring
 obtain⟨p1,p2⟩:=key h1 h2
 obtain⟨q1,q2⟩:=key h3 h4
 have h0:=R.green0 (V:=λx=>(P1 x^(i+1)*P2 x^j)•(I*gd P2 x)-(Q1 x^(i+1)*Q2 x^j)•(I*gd Q2 x))
  (λx hx=>(p1 x hx).sub (q1 x hx)) (λx hx=>by
   have hx':=R.fr_sub hx
   rw[fp,bc,bc,tdir,tdir,e1 x hx,e2 x hx,
    R.tang_eq hx ((h2 x hx').differentiableAt (by simp)) ((h4 x hx').differentiableAt (by simp)) e2 (fR _ _),bR])
 have cj:∀{A B:ℂ->ℝ},(∀x∈closure R.D,ContDiffAt ℝ 2 A x)->(∀x∈closure R.D,ContDiffAt ℝ 2 B x) ->
   IntegrableOn (λx=>(A x^i*B x^j)*jac A B x) R.D:=λhA hB=>
  R.int_on λx hx=>((((hA x hx).continuousAt.pow i).mul ((hB x hx).continuousAt.pow j)).mul
   (gV (be (hA x hx)) (be (hB x hx)))).continuousWithinAt
 have h5:∫x in R.D,((i+1:ℝ)*((Q1 x^i*Q2 x^j)*jac Q1 Q2 x)-(i+1:ℝ)*((P1 x^i*P2 x^j)*jac P1 P2 x))=0:=by
  rw[<-h0]
  refine bh R.op.measurableSet λx hx=>?_
  have hx':=ag hx
  have e:dvg (λx=>(P1 x^(i+1)*P2 x^j)•(I*gd P2 x)-(Q1 x^(i+1)*Q2 x^j)•(I*gd Q2 x)) x =
    dvg (λx=>(P1 x^(i+1)*P2 x^j)•(I*gd P2 x)) x-dvg (λx=>(Q1 x^(i+1)*Q2 x^j)•(I*gd Q2 x)) x:=by
   unfold dvg
   rw[dQ ((p1 x hx').differentiableAt (by simp)) ((q1 x hx').differentiableAt (by simp))]
   simp;ring
  rw[e,p2 x hx',q2 x hx'];ring
 rw[eh ((cj h3 h4).const_mul _) ((cj h1 h2).const_mul _),aj,aj] at h5
 have:((i:ℝ)+1)≠0:=by positivity
 refine lB this ?_
 linarith
lemma Room.inv {P1 P2 Q1 Q2:ℂ->ℝ} (h1:∀x∈closure R.D,ContDiffAt ℝ 2 P1 x)
  (h2:∀x∈closure R.D,ContDiffAt ℝ 2 P2 x) (h3:∀x∈closure R.D,ContDiffAt ℝ 2 Q1 x)
  (h4:∀x∈closure R.D,ContDiffAt ℝ 2 Q2 x) (e1:∀x∈frontier R.D,P1 x=Q1 x)
  (e2:∀x∈frontier R.D,P2 x=Q2 x) {K:Set (ℝ×ℝ)} (hK:IsCompact K)
  (k1:∀x∈closure R.D,(P1 x,P2 x)∈K) (k2:∀x∈closure R.D,(Q1 x,Q2 x)∈K)
  {w:ℝ×ℝ->ℝ} (hw:ContinuousOn w K) :
  ∫x in R.D,w (P1 x,P2 x)*jac P1 P2 x =∫x in R.D,w (Q1 x,Q2 x)*jac Q1 Q2 x:=by
 classical
 have:CompactSpace K:=fg.1 hK
 have cj:∀{A B:ℂ->ℝ},(∀x∈closure R.D,ContDiffAt ℝ 2 A x)->(∀x∈closure R.D,ContDiffAt ℝ 2 B x) ->
   IntegrableOn (jac A B) R.D:=λhA hB=>
  R.int_on λx hx=>(gV (be (hA x hx)) (be (hB x hx))).continuousWithinAt
 have ci:∀{A B:ℂ->ℝ},(∀x∈closure R.D,ContDiffAt ℝ 2 A x)->(∀x∈closure R.D,ContDiffAt ℝ 2 B x) ->
   (∀x∈closure R.D,(A x,B x)∈K)->∀φ:ℝ×ℝ->ℝ,ContinuousOn φ K ->
   IntegrableOn (λx=>φ (A x,B x)*jac A B x) R.D:=λhA hB hk φ hφ=>
  R.int_on (ContinuousOn.mul (hφ.comp (λx hx=>((hA x hx).continuousAt.prodMk (hB x hx).continuousAt).continuousWithinAt) hk)
   λx hx=>(gV (be (hA x hx)) (be (hB x hx))).continuousWithinAt)
 let X:C(K,ℝ):=⟨λp=>p.1.1,by fun_prop⟩
 let Y:C(K,ℝ):=⟨λp=>p.1.2,by fun_prop⟩
 let S:Subalgebra ℝ C(K,ℝ):=Algebra.adjoin ℝ {X,Y}
 have hsep:S.SeparatesPoints:=by
  intro p q hpq
  by_cases h:p.1.1=q.1.1
  ·have h':p.1.2≠q.1.2:=λh'=>hpq (Subtype.ext (Prod.ext h h'))
   exact⟨Y,⟨Y,Algebra.subset_adjoin (by simp),rfl⟩,h'⟩
  ·exact⟨X,⟨X,Algebra.subset_adjoin (by simp),rfl⟩,h⟩
 have hS:∀p∈S,∃φ:ℝ×ℝ->ℝ,Continuous φ/\(∀k:K,p k=φ k) /\
   ∫x in R.D,φ (P1 x,P2 x)*jac P1 P2 x =∫x in R.D,φ (Q1 x,Q2 x)*jac Q1 Q2 x:=by
  intro p hp
  have hp':p∈Submodule.span ℝ (Submonoid.closure {X,Y}:Set C(K,ℝ)):=by rw[<-Algebra.adjoin_eq_span];exact hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp'
  ·intro m hm
   have:∃i j:ℕ,m=X^i*Y^j:=by
    refine Submonoid.closure_induction ?_ ⟨0,0,by simp⟩ ?_ hm
    ·rintro a (rfl | rfl)
     ·exact⟨1,0,by simp⟩
     ·exact⟨0,1,by simp⟩
    ·rintro a b - - ⟨i,j,rfl⟩ ⟨i',j',rfl⟩
     exact⟨i+i',j+j',by ring⟩
   obtain⟨i,j,rfl⟩:=this
   exact⟨λp=>p.1^i*p.2^j,by fun_prop,λk=>rfl,oY R h1 h2 h3 h4 e1 e2 i j⟩
  ·exact⟨λ_=>0,ai,λk=>rfl,by simp⟩
  ·rintro a b - - ⟨φ,c,d,e⟩ ⟨φ',c',d',e'⟩
   refine⟨λp=>φ p+φ' p,c.add c',λk=>by simp[d,d'],?_⟩
   simp only[kZ]
   rw[aY (ci h1 h2 k1 φ c.continuousOn) (ci h1 h2 k1 φ' c'.continuousOn),
    aY (ci h3 h4 k2 φ c.continuousOn) (ci h3 h4 k2 φ' c'.continuousOn),e,e']
  ·rintro r a-⟨φ,c,d,e⟩
   refine⟨λp=>r*φ p,by fun_prop,λk=>by simp[d],?_⟩
   simp only[eP]
   rw[aj,aj,e]
 let wK:C(K,ℝ):=⟨λk=>w k,j9.1 hw⟩
 set M:=(∫x in R.D,|jac P1 P2 x|) +∫x in R.D,|jac Q1 Q2 x|
 have hM:0<=M:=add_nonneg (dw λ_=>ar _) (dw λ_=>ar _)
 refine eq_of_forall_dist_le λε hε=>?_
 obtain⟨⟨p,hp⟩,hpε⟩:=fn S hsep wK
  (ε/(M+1)) (by positivity)
 obtain⟨φ,hφ,hpφ,he⟩:=hS p hp
 have hap:∀k∈K,|w k-φ k|<=ε/(M+1):=λk hk=>by
  have:=((p-wK).norm_coe_le_norm ⟨k,hk⟩).trans hpε.le
  rw[fO,ad,hpφ ⟨k,hk⟩,abs_sub_comm] at this
  exact this
 have est:∀{A B:ℂ->ℝ},(∀x∈closure R.D,ContDiffAt ℝ 2 A x)->(∀x∈closure R.D,ContDiffAt ℝ 2 B x) ->
   (∀x∈closure R.D,(A x,B x)∈K) ->
   |(∫x in R.D,w (A x,B x)*jac A B x) -∫x in R.D,φ (A x,B x)*jac A B x|<=ε/(M+1) *∫x in R.D,|jac A B x|:=by
  intro A B hA hB hk
  rw[<-eh (ci hA hB hk w hw) (ci hA hB hk φ hφ.continuousOn),<-aj]
  refine(jX).trans (dq
   ((ci hA hB hk w hw).sub (ci hA hB hk φ hφ.continuousOn)).abs ((cj hA hB).abs.const_mul _) R.op.measurableSet λx hx=>?_)
  rw[<-sub_mul,aB]
  exact af (hap _ (hk x (ag hx))) (ar _)
 have a:=est h1 h2 k1
 have b:=est h3 h4 k2
 rw[he] at a
 rw[aP]
 calc
  _ = |((∫x in R.D,w (P1 x,P2 x)*jac P1 P2 x) -∫x in R.D,φ (Q1 x,Q2 x)*jac Q1 Q2 x) -
   ((∫x in R.D,w (Q1 x,Q2 x)*jac Q1 Q2 x) -∫x in R.D,φ (Q1 x,Q2 x)*jac Q1 Q2 x)|:=by congr 1;ring
  _<=_:=abs_sub _ _
  _<=ε/(M+1)*M:=by rw[mul_add];exact g0 a b
  _<=ε:=by rw[da,fA (by positivity)];nlinarith
end
lemma alg4 {x u1 u2 v1 v2 cu su cv sv S:ℝ} (hx0:0<x) (hx1:x<1) (h1:cu^2+su^2=1)
  (h2:cv^2+sv^2=1) (hS:0<S) (h3:S^2=1-((1-x)*cu-x*cv)^2) (h4:0<cu+cv) :
  2*(x*(1-x)*(cu+cv)/S) * |u1*v2-u2*v1| <=
  (1-x)*(u1^2+u2^2)+x*(v1^2+v2^2) -
   ((((1-x)*su*u1-x*sv*v1)/S)^2+(((1-x)*su*u2-x*sv*v2)/S)^2):=by
 set p:=(1-x)*su with hp
 set q:=x*sv with hq
 set m:=x*(1-x)*(cu+cv) with hm
 have hm0:0< m:=by
  have:0<1-x:=by linarith
  positivity
 set H1:=(1-x)*S^2-p^2 with hH1
 set H2:=x*S^2-q^2 with hH2
 have e1:H1=(1-x)*(x*sv^2+x*(1-x)*(cu+cv)^2):=by rw[hH1,h3,hp];linear_combination -(1-x)^2*h1-(1-x)*x*h2
 have e2:H1*H2=m^2*S^2+(p*q)^2:=by
  have:S^2-(1-x)*su^2-x*sv^2=x*(1-x)*(cu+cv)^2:=by rw[h3];linear_combination -(1-x)*h1-x*h2
  have h5:H1*H2=S^2*(x*(1-x)*(S^2-(1-x)*su^2-x*sv^2))+(p*q)^2:=by rw[hH1,hH2,hp,hq];ring
  rw[h5,this,hm];ring
 have hH1p:0<H1:=by
  rw[e1];have:0<1-x:=by linarith
  positivity
 have key:∀e:ℝ,e^2=1->2*m*S*(e*(u1*v2-u2*v1)) <=
   H1*(u1^2+u2^2)+2*(p*q)*(u1*v1+u2*v2)+H2*(v1^2+v2^2):=by
  intro e he
  have:0<=H1*(H1*(u1^2+u2^2)+2*(p*q)*(u1*v1+u2*v2)+H2*(v1^2+v2^2) -
    2*m*S*(e*(u1*v2-u2*v1))):=by
   have:H1*(H1*(u1^2+u2^2)+2*(p*q)*(u1*v1+u2*v2)+H2*(v1^2+v2^2) -
    2*m*S*(e*(u1*v2-u2*v1))) =
    (H1*u1+p*q*v1-e*(m*S*v2))^2+(H1*u2+p*q*v2+e*(m*S*v1))^2:=by
    linear_combination (v1^2+v2^2)*e2-(m*S)^2*(v1^2+v2^2)*he
   rw[this];positivity
  have:=oI this hH1p
  linarith
 have h6:2*m*S * |u1*v2-u2*v1| <=
   H1*(u1^2+u2^2)+2*(p*q)*(u1*v1+u2*v2)+H2*(v1^2+v2^2):=by
  rcases abs_choice (u1*v2-u2*v1) with h | h
  ·rw[h];simpa using key 1 (by norm_num)
  ·rw[h];simpa using key (-1) (by norm_num)
 have h7:2*(m/S) * |u1*v2-u2*v1| = (2*m*S * |u1*v2-u2*v1|)/S^2:=by field_simp
 have h8:(1-x)*(u1^2+u2^2)+x*(v1^2+v2^2) -
   (((p*u1-q*v1)/S)^2+((p*u2-q*v2)/S)^2) =
   (H1*(u1^2+u2^2)+2*(p*q)*(u1*v1+u2*v2)+H2*(v1^2+v2^2))/S^2:=by
  rw[hH1,hH2];field_simp;ring
 rw[h7,h8]
 exact div_le_div_of_nonneg_right h6 (by positivity)
def om (x:ℝ) (p:ℝ×ℝ):ℝ:=
 x*(1-x)*(Real.cos p.1+Real.cos p.2)/√(1-((1-x)*Real.cos p.1-x*Real.cos p.2)^2)
lemma four {x a1 a2 a3 a4:ℝ} (hx0:0<x) (hx1:x<1) (h1:0<a1) (h2:0<a2) (h3:0<a3) (h4:0<a4)
  (hs:a1+a2+a3+a4=π) :
  0<Real.cos (a1-a3)+Real.cos (a2-a4) /\
  -1<(1-x)*Real.cos (a1-a3)-x*Real.cos (a2-a4) /\
  (1-x)*Real.cos (a1-a3)-x*Real.cos (a2-a4)<1 /\
  Real.cos (a1-a3)+Real.cos (a2-a4)=2*Real.sin (a3+a4)*Real.sin (a2+a3):=by
 have e:Real.cos (a1-a3)+Real.cos (a2-a4)=2*Real.sin (a3+a4)*Real.sin (a2+a3):=by
  have e1:a1-a3=π-((a3+a4)+(a2+a3)):=by linarith
  have e2:a2-a4=(a2+a3)-(a3+a4):=by ring
  rw[e1,e2,Real.cos_pi_sub,gR,jC];ring
 have n1:∀t,|t| < π->-1<Real.cos t:=λt ht=>by
  have:=fG (ar t) aJ ht
  rwa [Real.cos_pi,Real.cos_abs] at this
 have u:|a1-a3| < π:=by rw[fF];constructor<;>linarith
 have v:|a2-a4| < π:=by rw[fF];constructor<;>linarith
 have a:=n1 _ u;have b:=n1 _ v
 have a':=fE (a1-a3);have b':=fE (a2-a4)
 refine⟨?_,by nlinarith,by nlinarith,e⟩
 rw[e]
 have s1:=cM (show 0<a3+a4 by linarith) (by linarith)
 have s2:=cM (show 0<a2+a3 by linarith) (by linarith)
 positivity
lemma o0 {x a1 a2 a3 a4:ℝ} (h1:0<a1) (h2:0<a2) (h3:0<a3) (h4:0<a4)
  (hs:a1+a2+a3+a4=π)
  (hr:(1-x)*(Real.sin a1*Real.sin a3)=x*(Real.sin a2*Real.sin a4)) :
  Real.arccos ((1-x)*Real.cos (a1-a3)-x*Real.cos (a2-a4))=a1+a3:=by
 have e:(1-x)*Real.cos (a1-a3)-x*Real.cos (a2-a4)=Real.cos (a1+a3):=by
  have e1:a2+a4=π-(a1+a3):=by linarith
  have e2:=Real.cos_pi_sub (a1+a3)
  rw[<-e1,gR] at e2
  rw[jC,jC]
  have e3:=gR a1 a3
  linear_combination 2*hr-x*e2-(1-x)*e3
 rw[e,Real.arccos_cos (by linarith) (by linarith)]
variable(R:Room)
lemma Room.pos_ext {u:ℂ->ℝ} (hu:HarmonicContOnCl u R.D) (h:∀x∈frontier R.D,0<u x) :
  ∀x∈closure R.D,0<u x:=by
 by_cases hne:(frontier R.D).Nonempty
 ·have hK:IsCompact (frontier R.D):=R.cpt.of_isClosed_subset eY aL
  obtain⟨z,hz,hm⟩:=hK.exists_isMinOn hne (hu.continuousOn.mono aL)
  intro x hx
  have:=eQ R.op R.bdd (h1:=λ_=>u z) (h2:=u) bI hu
   (λy hy=>hm hy) x hx
  exact(h z hz).trans_le this
 ·exfalso
  obtain⟨y,hy⟩:=R.conn.nonempty
  obtain⟨z,hz,-⟩:=R.nearest hy
  exact hne ⟨z,hz⟩
lemma Room.one_arc {x:ℝ} (hx0:0<x) (hx1:x<1) {a1 a2 a3 a4 Q1 Q2:ℂ->ℝ}
  (s1:∀y∈closure R.D,ContDiffAt ℝ 2 a1 y) (s2:∀y∈closure R.D,ContDiffAt ℝ 2 a2 y)
  (s3:∀y∈closure R.D,ContDiffAt ℝ 2 a3 y) (s4:∀y∈closure R.D,ContDiffAt ℝ 2 a4 y)
  (sQ1:∀y∈closure R.D,ContDiffAt ℝ 2 Q1 y) (sQ2:∀y∈closure R.D,ContDiffAt ℝ 2 Q2 y)
  (hh:∀y∈R.D,Δ (λz=>a1 z+a3 z) y=0)
  (p1:∀y∈closure R.D,0<a1 y) (p2:∀y∈closure R.D,0<a2 y)
  (p3:∀y∈closure R.D,0<a3 y) (p4:∀y∈closure R.D,0<a4 y)
  (hs:∀y∈closure R.D,a1 y+a2 y+a3 y+a4 y=π)
  (hr:∀y∈frontier R.D,(1-x)*(Real.sin (a1 y)*Real.sin (a3 y))=x*(Real.sin (a2 y)*Real.sin (a4 y)))
  (e1:∀y∈frontier R.D,a1 y-a3 y=Q1 y) (e2:∀y∈frontier R.D,a2 y-a4 y=Q2 y)
  (hQ:∀y∈closure R.D,|Q1 y| + |Q2 y| < π) :
  -(2 *∫y in R.D,om x (Q1 y,Q2 y)*jac Q1 Q2 y) +
   4 *∫y in R.D,om x (a1 y-a3 y,a2 y-a4 y)*max (jac (λz=>a1 z-a3 z) (λz=>a2 z-a4 z) y) 0 <=
  (1-x)*(∫y in R.D,‖gd (λz=>a1 z-a3 z) y‖^2)+x*(∫y in R.D,‖gd (λz=>a2 z-a4 z) y‖^2)
   -∫y in R.D,‖gd (λz=>a1 z+a3 z) y‖^2:=by
 set U:ℂ->ℝ:=λz=>a1 z-a3 z with hU
 set V:ℂ->ℝ:=λz=>a2 z-a4 z with hV
 set T:ℂ->ℝ:=λz=>a1 z+a3 z with hT
 have sU:∀y∈closure R.D,ContDiffAt ℝ 2 U y:=λy hy=>(s1 y hy).sub (s3 y hy)
 have sV:∀y∈closure R.D,ContDiffAt ℝ 2 V y:=λy hy=>(s2 y hy).sub (s4 y hy)
 have sT:∀y∈closure R.D,ContDiffAt ℝ 2 T y:=λy hy=>(s1 y hy).add (s3 y hy)
 let c:ℂ->ℝ:=λy=>(1-x)*Real.cos (U y)-x*Real.cos (V y)
 have fr:=λy hy=>four hx0 hx1 (p1 y hy) (p2 y hy) (p3 y hy) (p4 y hy) (hs y hy)
 have hc1:∀y∈closure R.D,-1<c y:=λy hy=>(fr y hy).2.1
 have hc2:∀y∈closure R.D,c y<1:=λy hy=>(fr y hy).2.2.1
 have sc:∀y∈closure R.D,ContDiffAt ℝ 1 c y:=λy hy=>
  (bd.mul (Real.contDiff_cos.contDiffAt.comp y (be (sU y hy)))).sub
   (bd.mul (Real.contDiff_cos.contDiffAt.comp y (be (sV y hy))))
 let W:ℂ->ℝ:=λy=>Real.arccos (c y)
 have sW:∀y∈closure R.D,ContDiffAt ℝ 1 W y:=λy hy=>
  (Real.contDiffAt_arccos (hc1 y hy).ne' (hc2 y hy).ne).comp y (sc y hy)
 have hWb:∀y∈frontier R.D,W y=T y:=λy hy=>by
  have hy':=R.fr_sub hy
  exact o0 (p1 y hy') (p2 y hy') (p3 y hy') (p4 y hy') (hs y hy') (hr y hy)
 have DP:=R.dirichlet_principle sT sW hh hWb
 have gW:∀y∈closure R.D,∀v,fderiv ℝ W y v =
   ((1-x)*Real.sin (U y)*fderiv ℝ U y v-x*Real.sin (V y)*fderiv ℝ V y v)/√(1-c y^2):=by
  intro y hy v
  have dU:=((be (sU y hy)).differentiableAt (by simp)).hasFDerivAt
  have dV:=((be (sV y hy)).differentiableAt (by simp)).hasFDerivAt
  have dc:=(dU.cos.const_mul (1-x)).sub (dV.cos.const_mul x)
  have:=(Real.hasDerivAt_arccos (hc1 y hy).ne' (hc2 y hy).ne).comp_hasFDerivAt y dc
  have e:fderiv ℝ W y=_:=this.fderiv
  rw[e]
  simp;ring
 have Spos:∀y∈closure R.D,0<1-c y^2:=λy hy=>by have:=hc1 y hy;have:=hc2 y hy;nlinarith
 have pw:∀y∈closure R.D,2*om x (U y,V y) * |jac U V y| <=
   (1-x)*‖gd U y‖^2+x*‖gd V y‖^2-‖gd W y‖^2:=by
  intro y hy
  have hS:=gu.2 (Spos y hy)
  have:=alg4 (u1:=fderiv ℝ U y 1) (u2:=fderiv ℝ U y I) (v1:=fderiv ℝ V y 1) (v2:=fderiv ℝ V y I)
   hx0 hx1 (Real.cos_sq_add_sin_sq (U y)) (Real.cos_sq_add_sin_sq (V y)) hS (Real.sq_sqrt (Spos y hy).le) (fr y hy).1
  rw[<-gW y hy,<-gW y hy] at this
  simp only[<-ak,aH]
  unfold om jac gd
  simp only
  convert this using 1
  ring
 have co:∀{A B:ℂ->ℝ},ContinuousOn A (closure R.D)->ContinuousOn B (closure R.D) ->
   (∀y∈closure R.D,|A y| + |B y| < π)->ContinuousOn (λy=>om x (A y,B y)) (closure R.D):=by
  intro A B hA hB hAB
  unfold om
  refine ContinuousOn.div ?_ ?_ ?_
  ·exact aA.mul ((gI.comp_continuousOn hA).add (gI.comp_continuousOn hB))
  ·exact(aA.sub (((aA.mul (gI.comp_continuousOn hA)).sub
    (aA.mul (gI.comp_continuousOn hB))).pow 2)).sqrt
  ·intro y hy
   have n1:∀t,|t| < π->-1<Real.cos t:=λt ht=>by
    have:=fG (ar t) aJ ht
    rwa [Real.cos_pi,Real.cos_abs] at this
   have a:=n1 (A y) (by linarith[hAB y hy,ar (B y)])
   have b:=n1 (B y) (by linarith[hAB y hy,ar (A y)])
   have a':=fE (A y);have b':=fE (B y)
   refine(gu.2 ?_).ne'
   have l1:-1<(1-x)*Real.cos (A y)-x*Real.cos (B y):=by nlinarith
   have l2:(1-x)*Real.cos (A y)-x*Real.cos (B y)<1:=by nlinarith
   nlinarith
 have hUV:∀y∈closure R.D,|U y| + |V y| < π:=λy hy=>by
  have:=p1 y hy;have:=p2 y hy;have:=p3 y hy;have:=p4 y hy;have:=hs y hy
  simp only[hU,hV]
  rcases qM (a1 y-a3 y) with h | h<;>rcases qM (a2 y-a4 y) with h' | h'<;>linarith
 have cU:ContinuousOn U (closure R.D):=λy hy=>(sU y hy).continuousAt.continuousWithinAt
 have cV:ContinuousOn V (closure R.D):=λy hy=>(sV y hy).continuousAt.continuousWithinAt
 have cQ1:ContinuousOn Q1 (closure R.D):=λy hy=>(sQ1 y hy).continuousAt.continuousWithinAt
 have cQ2:ContinuousOn Q2 (closure R.D):=λy hy=>(sQ2 y hy).continuousAt.continuousWithinAt
 have com:=co cU cV hUV
 have cJ:ContinuousOn (jac U V) (closure R.D):=λy hy=>
  (gV (be (sU y hy)) (be (sV y hy))).continuousWithinAt
 have cg:∀{u:ℂ->ℝ},(∀y∈closure R.D,ContDiffAt ℝ 1 u y)->ContinuousOn (gd u) (closure R.D):=by
  intro u hu y hy
  have e:gd u=λx=>fderiv ℝ u x 1•(1:ℂ)+fderiv ℝ u x I•I:=funext (kz u)
  rw[e]
  exact(((bj (hu y hy) 1).smul bL).add
   ((bj (hu y hy) I).smul bL)).continuousWithinAt
 have iU:IntegrableOn (λy=>‖gd U y‖^2) R.D:=R.int_on ((cg λy hy=>be (sU y hy)).norm.pow 2)
 have iV:IntegrableOn (λy=>‖gd V y‖^2) R.D:=R.int_on ((cg λy hy=>be (sV y hy)).norm.pow 2)
 have iW:IntegrableOn (λy=>‖gd W y‖^2) R.D:=R.int_on ((cg sW).norm.pow 2)
 let K:Set (ℝ×ℝ):=((λy=>(U y,V y)) '' closure R.D)∪((λy=>(Q1 y,Q2 y)) '' closure R.D)
 have hK:IsCompact K:=(R.cpt.image_of_continuousOn (cU.prodMk cV)).union (R.cpt.image_of_continuousOn (cQ1.prodMk cQ2))
 have hom:ContinuousOn (om x) K:=by
  have hK':∀p∈K,|p.1| + |p.2| < π:=by
   rintro p (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
   ·exact hUV y hy
   ·exact hQ y hy
  intro p hp
  unfold om
  have n1:∀t,|t| < π->-1<Real.cos t:=λt ht=>by
   have:=fG (ar t) aJ ht
   rwa [Real.cos_pi,Real.cos_abs] at this
  have a:=n1 p.1 (by linarith[hK' p hp,ar p.2])
  have b:=n1 p.2 (by linarith[hK' p hp,ar p.1])
  have a':=fE p.1;have b':=fE p.2
  have l1:-1<(1-x)*Real.cos p.1-x*Real.cos p.2:=by nlinarith
  have l2:(1-x)*Real.cos p.1-x*Real.cos p.2<1:=by nlinarith
  refine f8 (ContinuousAt.div (by fun_prop) (by fun_prop) (gu.2 ?_).ne')
  nlinarith
 have INV:=R.inv sU sV sQ1 sQ2 e1 e2 hK (λy hy=>Or.inl ⟨y,hy,rfl⟩) (λy hy=>Or.inr ⟨y,hy,rfl⟩) hom
 have i1:IntegrableOn (λy=>om x (U y,V y)*jac U V y) R.D:=R.int_on (com.mul cJ)
 have i2:IntegrableOn (λy=>om x (U y,V y)*max (jac U V y) 0) R.D:=
  R.int_on (com.mul (cJ.sup aA))
 have main:∫y in R.D,(4*(om x (U y,V y)*max (jac U V y) 0)-2*(om x (U y,V y)*jac U V y)) <=
   ∫y in R.D,((1-x)*‖gd U y‖^2+x*‖gd V y‖^2-‖gd W y‖^2):=by
  refine dq ((i2.const_mul 4).sub (i1.const_mul 2))
   (((iU.const_mul _).add (iV.const_mul _)).sub iW) R.op.measurableSet λy hy=>?_
  have:=pw y (ag hy)
  have h1:|jac U V y| = -(jac U V y)+2*max (jac U V y) 0:=by
   rcases fe 0 (jac U V y) with h | h
   ·rw[al h,iC h];ring
   ·rw[abs_of_nonpos h,gM h];ring
  rw[h1] at this
  linarith
 have E1:∫y in R.D,((1-x)*‖gd U y‖^2+x*‖gd V y‖^2) =
   (1-x)*(∫y in R.D,‖gd U y‖^2)+x *∫y in R.D,‖gd V y‖^2:=by
  rw[<-aj,<-aj]
  exact aY (iU.const_mul _) (iV.const_mul _)
 have E2:∫y in R.D,((1-x)*‖gd U y‖^2+x*‖gd V y‖^2-‖gd W y‖^2) =
   (∫y in R.D,((1-x)*‖gd U y‖^2+x*‖gd V y‖^2)) -∫y in R.D,‖gd W y‖^2:=
  eh ((iU.const_mul _).add (iV.const_mul _)) iW
 rw[eh (i2.const_mul 4) (i1.const_mul 2),aj,aj,E2,E1,INV] at main
 linarith
def ex (t:ℝ):ℂ:=Complex.exp (t*I)
lemma o8 (t:ℝ):(ex t).re=Real.cos t:=by simp[ex,Complex.exp_ofReal_mul_I_re]
lemma lk (t:ℝ):(ex t).im=Real.sin t:=by simp[ex,Complex.exp_ofReal_mul_I_im]
lemma eG (s t:ℝ):ex (s+t)=ex s*ex t:=by simp only[ex];push_cast;rw[kZ,oq]
lemma cs (t:ℝ):‖ex t‖=1:=nU t
lemma lJ (t:ℝ):ex (-t)=conj (ex t):=by apply dF<;>simp[o8,lk]
lemma kD (t:ℝ):ex t*ex (-t)=1:=by rw[<-eG];simp[ex]
lemma kC (t:ℝ):ex (t+π) = - ex t:=by rw[eG];simp[ex]
lemma rH (t:ℝ):ex t≠0:=Complex.exp_ne_zero _
def sg (t:ℝ) (z:ℂ):ℝ:=arg (1-z*ex (-t))
lemma fS {z:ℂ} (hz:‖z‖<1) (t:ℝ):0<(1-z*ex (-t)).re:=by
 have h1:(z*ex (-t)).re<=‖z*ex (-t)‖:=re_le_norm _
 rw[aw,cs,bf] at h1
 simp only[gF,one_re];linarith
lemma c6 {z:ℂ} (hz:‖z‖<1) (t:ℝ):1-z*ex (-t)≠0:=λh=>by have:=fS hz t;rw[h] at this;simp at this
lemma oz {z:ℂ} (hz:‖z‖<1) (t:ℝ):|sg t z| < π/2:=
 abs_arg_lt_pi_div_two_iff.2 (Or.inl (fS hz t))
def aa (s t:ℝ) (z:ℂ):ℝ:=(t-s)/2+sg t z-sg s z
lemma kM {z:ℂ} (hz:‖z‖<1) (s t:ℝ) :
  ((‖1-z*ex (-s)‖*‖1-z*ex (-t)‖:ℝ):ℂ)*ex (aa s t z) =
   ex ((t-s)/2)*(1-z*ex (-t))*conj (1-z*ex (-s)):=by
 have h:∀u,(‖1-z*ex (-u)‖:ℂ)*ex (sg u z)=1-z*ex (-u):=λu=>by simpa[ex,sg] using norm_mul_exp_arg_mul_I (1-z*ex (-u))
 have e:ex (aa s t z)=ex ((t-s)/2)*ex (sg t z)*conj (ex (sg s z)):=by unfold aa;rw[ou,eG,eG,lJ]
 conv_rhs=>rw[<-h t,<-h s]
 rw[e,gp,conj_ofReal];push_cast;ring
lemma iZ {z:ℂ} (hz:‖z‖<1) (s t:ℝ) :
  (‖1-z*ex (-s)‖*‖1-z*ex (-t)‖)*Real.sin (aa s t z)=(1-‖z‖^2)*Real.sin ((t-s)/2):=by
 have h:=eK Complex.im (kM hz s t)
 rw[cD,lk] at h
 rw[h]
 have e1:ex (-t)=ex (-((s+t)/2))*conj (ex ((t-s)/2)):=by rw[<-lJ,<-eG];congr 1;ring
 have e2:ex (-s)=ex (-((s+t)/2))*ex ((t-s)/2):=by rw[<-eG];congr 1;ring
 set w:=z*ex (-((s+t)/2)) with hw
 set e:=ex ((t-s)/2) with he
 have hn:‖z‖^2=normSq w:=by rw[ak,hw,aw,cs,bf]
 have hee:e*conj e=1:=by rw[he,eD,ak,cs];simp
 have e3:e*(1-z*ex (-t))*conj (1-z*ex (-s))=(e-w)*(1-conj w*conj e):=by
  rw[e1,e2,<-eP,<-eP,<-hw,fp,map_one,gp]
  linear_combination (-w*(1-conj w*conj e))*hee
 have e4:(e-w)*(1-conj w*conj e)=e-w-conj w+(normSq w:ℂ)*conj e:=by rw[<-eD];linear_combination (-conj w)*hee
 rw[e3,e4,hn,<-lk,<-he]
 simp;ring
lemma kL {z:ℂ} (hz:‖z‖<1) {s t:ℝ} (h1:s<t) (h2:t<s+2*π):0<aa s t z/\aa s t z<π:=by
 have h3:0<Real.sin (aa s t z):=by
  have h:=iZ hz s t
  have p1:=aE.2 (c6 hz s);have p2:=aE.2 (c6 hz t)
  have p3:0<Real.sin ((t-s)/2):=cM (by linarith) (by linarith)
  have p4:0<1-‖z‖^2:=by nlinarith[ah z]
  refine pos_of_mul_pos_right (b:=Real.sin (aa s t z)) (a:=‖1-z*ex (-s)‖*‖1-z*ex (-t)‖) ?_ (by positivity)
  rw[h];positivity
 have a:=fF.1 (oz hz s);have b:=fF.1 (oz hz t)
 have h4:-π<aa s t z:=by unfold aa;linarith
 have h5:aa s t z<2*π:=by unfold aa;linarith
 constructor
 ·by_contra h;push Not at h
  have:=kQ h h4.le;linarith
 ·by_contra h;push Not at h
  have:Real.sin (aa s t z)<=0:=by
   rw[<-Real.sin_sub_two_pi]
   exact kQ (by linarith) (by linarith)
  linarith
lemma lS (t:ℝ) (z:ℂ):sg (t+2*π) z=sg t z:=by
 unfold sg;congr 3
 simp only[ex];push_cast
 rw[show(-((t:ℂ)+2*π))*I = -t*I-2*π*I by ring,oo,i9,div_one]
lemma pz (z:ℂ) (a s:ℝ) :
  aa a (a+s) z+aa (a+s) (a+π) z+aa (a+π) (a+π+s) z+aa (a+π+s) (a+2*π) z=π:=by
 unfold aa;rw[lS];ring
lemma pC {z:ℂ} (hz:‖z‖<1) (a s:ℝ) :
  (1-Real.sin (s/2)^2)*(Real.sin (aa a (a+s) z)*Real.sin (aa (a+π) (a+π+s) z)) =
  Real.sin (s/2)^2*(Real.sin (aa (a+s) (a+π) z)*Real.sin (aa (a+π+s) (a+2*π) z)):=by
 have h1:=iZ hz a (a+s);have h2:=iZ hz (a+s) (a+π)
 have h3:=iZ hz (a+π) (a+π+s);have h4:=iZ hz (a+π+s) (a+2*π)
 have e:ex (-(a+2*π))=ex (-a):=by
  simp only[ex];push_cast
  rw[show(-((a:ℂ)+2*π))*I = -a*I-2*π*I by ring,oo,i9,div_one]
 rw[e] at h4
 rw[show(a+s-a)/2=s/2 by ring] at h1
 rw[show(a+π-(a+s))/2=π/2-s/2 by ring,qP] at h2
 rw[show(a+π+s-(a+π))/2=s/2 by ring] at h3
 rw[show(a+2*π-(a+π+s))/2=π/2-s/2 by ring,qP] at h4
 have p1:=aE.2 (c6 hz a);have p2:=aE.2 (c6 hz (a+s))
 have p3:=aE.2 (c6 hz (a+π));have p4:=aE.2 (c6 hz (a+π+s))
 set n1:=‖1-z*ex (-a)‖;set n2:=‖1-z*ex (-(a+s))‖
 set n3:=‖1-z*ex (-(a+π))‖;set n4:=‖1-z*ex (-(a+π+s))‖
 set S1:=Real.sin (aa a (a+s) z);set S2:=Real.sin (aa (a+s) (a+π) z)
 set S3:=Real.sin (aa (a+π) (a+π+s) z);set S4:=Real.sin (aa (a+π+s) (a+2*π) z)
 have hc:=bq (s/2)
 have hp:n1*n2*n3*n4≠0:=by positivity
 refine lB hp ?_
 calc
  _=(1-Real.sin (s/2)^2)*((n1*n2*S1)*(n3*n4*S3)):=by ring
  _=Real.sin (s/2)^2*((n2*n3*S2)*(n4*n1*S4)):=by rw[h1,h2,h3,h4];linear_combination (-(1-‖z‖^2)^2*Real.sin (s/2)^2)*hc
  _=_:=by ring
lemma fQ {z:ℂ} (hz:‖z‖<1) (t:ℝ) :
  HasFDerivAt (sg t) (imCLM.comp (((1/(z-ex t))•(1:ℂ →L[ℂ] ℂ)).restrictScalars ℝ)) z:=by
 have h1:HasDerivAt (λw:ℂ=>Complex.log (1-w*ex (-t))) (1/(z-ex t)) z:=by
  have a:HasDerivAt (λw:ℂ=>1-w*ex (-t)) (-ex (-t)) z:=by simpa using((bu z).mul_const (ex (-t))).const_sub 1
  have:=a.clog (Or.inl (fS hz t))
  convert this using 1
  have h2:z-ex t≠0:=by
   intro h
   have:z=ex t:=dD.1 h
   rw[this,cs] at hz;exact kY _ hz
  have h3:=c6 hz t
  rw[pk h2 h3]
  linear_combination (-1:ℂ)*kD t
 have h2:=h1.hasFDerivAt.restrictScalars ℝ
 have h3:=imCLM.hasFDerivAt.comp z h2
 refine h3.congr_fderiv ?_ |>.congr_of_eventuallyEq (ac λw=>?_)
 ·ext<;>simp<;>ring
 ·simp[sg,log_im]
lemma gw {z:ℂ} (hz:‖z‖<1) (t:ℝ):AnalyticAt ℝ (sg t) z:=by
 have h1:AnalyticAt ℂ (λw:ℂ=>Complex.log (1-w*ex (-t))) z:=
  (bC.sub (gt.mul bC)).clog (Or.inl (fS hz t))
 exact((imCLM.analyticAt _).comp h1.restrictScalars).congr (ac λw=>by simp[sg,log_im])
def ImD (u:ℂ->ℝ) (d z:ℂ):Prop:=
 HasFDerivAt u (imCLM.comp ((d•(1:ℂ →L[ℂ] ℂ)).restrictScalars ℝ)) z
lemma ImD.add {u v:ℂ->ℝ} {d e z:ℂ} (h:ImD u d z) (h':ImD v e z):ImD (λw=>u w+v w) (d+e) z:=by
 have:=HasFDerivAt.add h h'
 refine this.congr_fderiv ?_
 ext<;>simp<;>ring
lemma ImD.sub {u v:ℂ->ℝ} {d e z:ℂ} (h:ImD u d z) (h':ImD v e z):ImD (λw=>u w-v w) (d-e) z:=by
 have:=HasFDerivAt.sub h h'
 refine this.congr_fderiv ?_
 ext<;>simp<;>ring
lemma ImD.const_add {u:ℂ->ℝ} {d z:ℂ} (h:ImD u d z) (c:ℝ):ImD (λw=>c+u w) d z:=
 HasFDerivAt.const_add c h
lemma ImD.f1 {u:ℂ->ℝ} {d z:ℂ} (h:ImD u d z):fderiv ℝ u z 1=d.im:=by rw[HasFDerivAt.fderiv h];simp
lemma ImD.fI {u:ℂ->ℝ} {d z:ℂ} (h:ImD u d z):fderiv ℝ u z I=d.re:=by rw[HasFDerivAt.fderiv h];simp
lemma ImD.nsq {u:ℂ->ℝ} {d z:ℂ} (h:ImD u d z):‖gd u z‖^2=normSq d:=by rw[<-ak,gd,h.f1,h.fI,aH,aH];ring
lemma ImD.jac {u v:ℂ->ℝ} {d e z:ℂ} (h:ImD u d z) (h':ImD v e z):jac u v z=(d*conj e).im:=by unfold TW.jac;rw[h.f1,h.fI,h'.f1,h'.fI];simp;ring
lemma fZ {z:ℂ} (hz:‖z‖<1) (s t:ℝ):ImD (aa s t) (1/(z-ex t)-1/(z-ex s)) z:=by
 have h1:ImD (sg t) (1/(z-ex t)) z:=fQ hz t
 have h2:ImD (sg s) (1/(z-ex s)) z:=fQ hz s
 exact(h1.const_add ((t-s)/2)).sub h2
lemma rI (t:ℝ):ex t=(Real.cos t:ℂ)+(Real.sin t:ℂ)*I:=by rw[ex,Complex.exp_mul_I];push_cast;rfl
lemma qk (a b:ℝ):conj ((a:ℂ)+b*I)=a-b*I:=by rw[d8,gp,conj_ofReal,conj_ofReal,conj_I];ring
def mU (a s:ℝ) (z:ℂ):ℝ:=aa a (a+s) z-aa (a+π) (a+π+s) z
def mV (a s:ℝ) (z:ℂ):ℝ:=aa (a+s) (a+π) z-aa (a+π+s) (a+2*π) z
def mT (a s:ℝ) (z:ℂ):ℝ:=aa a (a+s) z+aa (a+π) (a+π+s) z
lemma mpos {z:ℂ} (hz:‖z‖<1) (a:ℝ) {s:ℝ} (h0:0<s) (h1:s<π) :
  0<aa a (a+s) z/\0<aa (a+s) (a+π) z/\0<aa (a+π) (a+π+s) z/\0<aa (a+π+s) (a+2*π) z:=
 ⟨(kL hz (by linarith) (by linarith)).1,(kL hz (by linarith) (by linarith)).1,
  (kL hz (by linarith) (by linarith)).1,(kL hz (by linarith) (by linarith)).1⟩
lemma sinx {s:ℝ} (h0:0<s) (h1:s<π):0<Real.sin (s/2)/\0<Real.cos (s/2) /\
  0<Real.sin (s/2)^2/\Real.sin (s/2)^2<1:=by
 have a:=cM (show 0<s/2 by linarith) (by linarith)
 have b:=Real.cos_pos_of_mem_Ioo (x:=s/2) ⟨by linarith,by linarith⟩
 have c:=bq (s/2)
 exact⟨a,b,by positivity,by nlinarith⟩
lemma oE {z:ℂ} (hz:‖z‖<1) (a:ℝ) {s:ℝ} (h0:0<s) (h1:s<π) :
  om (Real.sin (s/2)^2) (mU a s z,mV a s z)*(1+‖z‖^2)=Real.sin (s/2)*Real.cos (s/2)*(1-‖z‖^2):=by
 obtain⟨p1,p2,p3,p4⟩:=mpos hz a h0 h1
 obtain⟨s1,s2,s3,s4⟩:=sinx h0 h1
 have hs:=pz z a s
 have hh:=o0 p1 p2 p3 p4 hs (pC hz a s)
 have hcc:=(four s3 s4 p1 p2 p3 p4 hs).2.2.2
 set a1:=aa a (a+s) z with ha1
 set a2:=aa (a+s) (a+π) z with ha2
 set a3:=aa (a+π) (a+π+s) z with ha3
 set a4:=aa (a+π+s) (a+2*π) z with ha4
 have e2:ex (-(a+2*π))=ex (-a):=by
  simp only[ex];push_cast
  rw[show(-((a:ℂ)+2*π))*I = -a*I-2*π*I by ring,oo,i9,div_one]
 have n0:=aE.2 (c6 hz a);have n1:=aE.2 (c6 hz (a+s))
 have n2:=aE.2 (c6 hz (a+π));have n3:=aE.2 (c6 hz (a+π+s))
 have b1:a3+a4=aa (a+π) (a+2*π) z:=by simp only[ha3,ha4];unfold aa;ring
 have b2:a2+a3=aa (a+s) (a+π+s) z:=by simp only[ha2,ha3];unfold aa;ring
 have c1:=iZ hz (a+π) (a+2*π)
 have c2:=iZ hz (a+s) (a+π+s)
 rw[e2,show(a+2*π-(a+π))/2=π/2 by ring,Real.sin_pi_div_two,<-b1] at c1
 rw[show(a+π+s-(a+s))/2=π/2 by ring,Real.sin_pi_div_two,<-b2] at c2
 have c3:(‖1-z*ex (-a)‖*‖1-z*ex (-(a+s))‖*(‖1-z*ex (-(a+π))‖*‖1-z*ex (-(a+π+s))‖)) *
   Real.sin (a1+a3)=(1-‖z‖^4)*(2*Real.sin (s/2)*Real.cos (s/2)):=by
  have q1:=kM hz a (a+s);have q3:=kM hz (a+π) (a+π+s)
  rw[show(a+s-a)/2=s/2 by ring] at q1
  rw[show(a+π+s-(a+π))/2=s/2 by ring] at q3
  have q:=congrArg₂ (· * ·) q1 q3
  simp only[<-ha1,<-ha3] at q
  have q':((‖1-z*ex (-a)‖*‖1-z*ex (-(a+s))‖*(‖1-z*ex (-(a+π))‖*‖1-z*ex (-(a+π+s))‖):ℝ):ℂ) *
    ex (a1+a3)=ex (s/2)*(1-z*ex (-(a+s)))*conj (1-z*ex (-a)) *
     (ex (s/2)*(1-z*ex (-(a+π+s)))*conj (1-z*ex (-(a+π)))):=by
   rw[<-q,eG];push_cast;ring
  have h:=eK Complex.im q'
  rw[cD,lk] at h
  rw[h]
  have f1:ex (-(a+π)) = - ex (-a):=by have:=kC (-(a+π));rw[show -(a+π)+π = -a by ring] at this;rw[this];ring
  have f2:ex (-(a+π+s)) = - ex (-(a+s)):=by have:=kC (-(a+π+s));rw[show -(a+π+s)+π = -(a+s) by ring] at this;rw[this];ring
  have f3:ex (-(a+s))=ex (-(a+s/2))*conj (ex (s/2)):=by rw[<-lJ,<-eG];congr 1;ring
  have f4:ex (-a)=ex (-(a+s/2))*ex (s/2):=by rw[<-eG];congr 1;ring
  set w:=z*ex (-(a+s/2)) with hw
  set e:=ex (s/2) with he
  have hee:e*conj e=1:=by rw[he,eD,ak,cs];simp
  have hn:‖z‖^4=normSq w^2:=by rw[ak,hw,aw,cs,bf];ring
  have g:e*(1-z*ex (-(a+s)))*conj (1-z*ex (-a))*(e*(1-z*ex (-(a+π+s)))*conj (1-z*ex (-(a+π)))) =
    e^2-w^2-(conj w)^2+((normSq w^2:ℝ):ℂ)*(conj e)^2:=by
   rw[f1,f2,f3,f4]
   have k1:z*(ex (-(a+s/2))*conj e)=w*conj e:=by rw[hw];ring
   have k2:z*(ex (-(a+s/2))*e)=w*e:=by rw[hw];ring
   have k3:z * -(ex (-(a+s/2))*conj e) = -(w*conj e):=by rw[hw];ring
   have k4:z * -(ex (-(a+s/2))*e) = -(w*e):=by rw[hw];ring
   rw[k1,k2,k3,k4]
   push_cast
   rw[<-eD]
   simp only[fp,map_one,gp,c7]
   linear_combination (-w^2*(e*conj e+1)-(conj w)^2*(e*conj e+1)+w^2*(conj w)^2*(conj e)^2*(e*conj e+1))*hee
  rw[g,hn]
  have t1:(e^2).im=2*Real.sin (s/2)*Real.cos (s/2):=by rw[pow_two,jI,he,o8,lk];ring
  have t2:((conj e)^2).im = -(2*Real.sin (s/2)*Real.cos (s/2)):=by rw[<-map_pow,qv,t1]
  have t3:((conj w)^2).im = -(w^2).im:=by rw[<-map_pow,qv]
  rw[add_im,fm,fm,cD,t1,t2,t3];ring
 have hsT:0<Real.sin (a1+a3):=cM (by linarith) (by linarith)
 have hcT:√(1-((1-Real.sin (s/2)^2)*Real.cos (a1-a3)-Real.sin (s/2)^2*Real.cos (a2-a4))^2)=Real.sin (a1+a3):=by rw[<-hh,Real.sin_arccos]
 have hom:om (Real.sin (s/2)^2) (mU a s z,mV a s z) =
   Real.sin (s/2)^2*(1-Real.sin (s/2)^2)*(2*Real.sin (a3+a4)*Real.sin (a2+a3))/Real.sin (a1+a3):=by
  rw[<-hcT,<-hcc];rfl
 rw[hom,da,div_eq_iff hsT.ne']
 have hz2:‖z‖^2<1:=by nlinarith[ah z]
 set P:=‖1-z*ex (-a)‖*‖1-z*ex (-(a+s))‖*(‖1-z*ex (-(a+π))‖*‖1-z*ex (-(a+π+s))‖) with hP
 have hP0:P≠0:=by positivity
 have c4:P*(Real.sin (a3+a4)*Real.sin (a2+a3))=(1-‖z‖^2)^2:=by rw[hP];linear_combination (‖1-z*ex (-(a+s))‖*‖1-z*ex (-(a+π+s))‖*Real.sin (a2+a3))*c1+(1-‖z‖^2)*c2
 have c5:=bq (s/2)
 refine lB hP0 ?_
 linear_combination (2*Real.sin (s/2)^2*(1-Real.sin (s/2)^2)*(1+‖z‖^2))*c4 -
  Real.sin (s/2)*Real.cos (s/2)*(1-‖z‖^2)*c3-2*Real.sin (s/2)^2*(1-‖z‖^2)^2*(1+‖z‖^2)*c5
lemma rz {z:ℂ} (hz:‖z‖<1) (a:ℝ) {s:ℝ} (h0:0<s) (h1:s<π) :
  2*(om (Real.sin (s/2)^2) (mU a s z,mV a s z)*jac (mU a s) (mV a s) z) =
  (1-Real.sin (s/2)^2)*‖gd (mU a s) z‖^2+Real.sin (s/2)^2*‖gd (mV a s) z‖^2-‖gd (mT a s) z‖^2:=by
 have hU:ImD (mU a s) _ z:=(fZ hz a (a+s)).sub (fZ hz (a+π) (a+π+s))
 have hV:ImD (mV a s) _ z:=(fZ hz (a+s) (a+π)).sub (fZ hz (a+π+s) (a+2*π))
 have hT:ImD (mT a s) _ z:=(fZ hz a (a+s)).add (fZ hz (a+π) (a+π+s))
 rw[hU.nsq,hV.nsq,hT.nsq,hU.jac hV]
 have hom:=oE hz a h0 h1
 obtain⟨s1,s2,s3,s4⟩:=sinx h0 h1
 set m:=ex (a+s/2) with hm
 set e:=ex (s/2) with he
 have hmm:m*conj m=1:=by rw[hm,eD,ak,cs];simp
 have hee:e*conj e=1:=by rw[he,eD,ak,cs];simp
 have hm0:m≠0:=rH _
 set w:=z*conj m with hw
 have hzw:z=w*m:=by rw[hw,eP,bX (conj m),hmm,bf]
 have hwz:‖w‖=‖z‖:=by rw[hw,aw,jl,hm,cs,bf]
 have p1:ex (a+s)=m*e:=by rw[hm,he,<-eG];congr 1;ring
 have p0:ex a=m*conj e:=by rw[hm,he,<-lJ,<-eG];congr 1;ring
 have p2:ex (a+π) = -(m*conj e):=by rw[kC,p0]
 have p3:ex (a+π+s) = -(m*e):=by rw[show a+π+s=(a+s)+π by ring,kC,p1]
 have p4:ex (a+2*π)=m*conj e:=by rw[show a+2*π=(a+π)+π by ring,kC,p2,os]
 rw[p0,p1,p2,p3,p4]
 have hne:∀u:ℂ,‖u‖=1->w-u≠0:=λu hu h=>by rw[dD.1 h,hu] at hwz;linarith
 have ue:‖e‖=1:=cs _
 have ue':‖conj e‖=1:=by rw[jl,ue]
 have d1:=hne e ue
 have d2:=hne (conj e) ue'
 have d3:=hne (-e) (by rw[dN,ue])
 have d4:=hne (-conj e) (by rw[dN,ue'])
 rw[kl] at d3 d4
 set N:=(w^2-e^2)*(w^2-(conj e)^2) with hN
 have hN0:N≠0:=by
  have:N=(w-e)*(w+e)*((w-conj e)*(w+conj e)):=by rw[hN];ring
  rw[this];exact cN (cN d1 d3) (cN d2 d4)
 have k:∀u:ℂ,z-m*u=m*(w-u):=λu=>by rw[hzw];ring
 have k':∀u:ℂ,z - -(m*u)=m*(w+u):=λu=>by rw[hzw];ring
 rw[k,k,k',k']
 have E1:1/(m*(w-e))-1/(m*(w-conj e))-(1/(m*(w+e))-1/(m*(w+conj e))) =
   conj m*(2*(e-conj e)*(w^2+1))/N:=by
  rw[hN,show w^2-e^2=(w-e)*(w+e) by ring,show w^2-(conj e)^2=(w-conj e)*(w+conj e) by ring]
  field_simp
  linear_combination (-(2*(e-conj e)*(w^2+1)))*hmm+2*(e-conj e)*hee
 have E2:1/(m*(w+conj e))-1/(m*(w-e))-(1/(m*(w-conj e))-1/(m*(w+e))) =
   conj m*(-2*(e+conj e)*(w^2-1))/N:=by
  rw[hN,show w^2-e^2=(w-e)*(w+e) by ring,show w^2-(conj e)^2=(w-conj e)*(w+conj e) by ring]
  field_simp
  linear_combination (2*(e+conj e)*(w^2-1))*hmm+2*(e+conj e)*hee
 have E3:1/(m*(w-e))-1/(m*(w-conj e))+(1/(m*(w+e))-1/(m*(w+conj e))) =
   conj m*(2*w*(e^2-(conj e)^2))/N:=by
  rw[hN,show w^2-e^2=(w-e)*(w+e) by ring,show w^2-(conj e)^2=(w-conj e)*(w+conj e) by ring]
  field_simp
  linear_combination (-(2*w*(e^2-(conj e)^2)))*hmm
 rw[E1,E2,E3]
 have hNs:0<normSq N:=normSq_pos.2 hN0
 have nm:normSq (conj m)=1:=by rw[normSq_conj,ak,hm,cs];norm_num
 have ec:e=Real.cos (s/2)+Real.sin (s/2)*I:=rI _
 have ecc:conj e=Real.cos (s/2)-Real.sin (s/2)*I:=by rw[ec,qk]
 set σ:=Real.sin (s/2)
 set c:=Real.cos (s/2)
 have hsc:σ^2+c^2=1:=bq _
 have f1:e-conj e=(2*σ:ℝ)*I:=by rw[ecc,ec];push_cast;ring
 have f2:e+conj e=(2*c:ℝ):=by rw[ecc,ec];push_cast;ring
 have f3:e^2-conj e^2=(4*σ*c:ℝ)*I:=by rw[show e^2-conj e^2=(e-conj e)*(e+conj e) by ring,f1,f2];push_cast;ring
 rw[f1,f2,f3]
 have hw2:‖z‖^2=normSq w:=by rw[ak,hwz]
 rw[hw2] at hom
 have g:∀A:ℂ,normSq (conj m*A/N)=normSq A/normSq N:=λA=>by rw[normSq_div,bQ,nm,bz]
 have g2:∀A B:ℂ,(conj m*A/N*conj (conj m*B/N)).im=(A*conj B).im/normSq N:=λA B=>by
  have:conj m*A/N*conj (conj m*B/N)=(A*conj B)/((normSq N:ℝ):ℂ):=by
   rw[<-eD,oN,gp,jr,div_mul_div_comm]
   congr 1;linear_combination (A*conj B)*hmm
  rw[this,div_ofReal_im]
 rw[g,g,g,g2]
 have hρ:normSq w<1:=by rw[<-hw2];nlinarith[ah z]
 have hρ0:0<=normSq w:=f9 _
 have hom':om (σ^2) (mU a s z,mV a s z)=σ*c*(1-normSq w)/(1+normSq w):=by rw[eq_div_iff (by positivity)];exact hom
 rw[hom']
 clear_value N w
 have n2:normSq (2:ℂ)=4:=by norm_num[aH]
 have n2':normSq (-2:ℂ)=4:=by norm_num[aH]
 have J1:(2*((2*σ:ℝ)*I)*(w^2+1)*conj (-2*((2*c:ℝ):ℂ)*(w^2-1))).im=16*σ*c*(1-normSq w^2):=by simp[aH,pow_two];ring
 have J2:normSq (2*((2*σ:ℝ)*I)*(w^2+1))=16*σ^2*normSq (w^2+1):=by rw[bQ,bQ,bQ,kX,normSq_I,n2];ring
 have J3:normSq (-2*((2*c:ℝ):ℂ)*(w^2-1))=16*c^2*normSq (w^2-1):=by rw[bQ,bQ,kX,n2'];ring
 have J4:normSq (2*w*((4*σ*c:ℝ)*I))=64*σ^2*c^2*normSq w:=by rw[bQ,bQ,bQ,kX,normSq_I,n2];ring
 have J5:normSq (w^2+1)+normSq (w^2-1)=2*normSq w^2+2:=by simp[aH,pow_two];ring
 rw[J1,J2,J3,J4]
 have h1n:(1+normSq w)≠0:=by positivity
 have hcc:1-σ^2=c^2:=by linarith
 have key:2*(σ*c*(1-normSq w)/(1+normSq w)*(16*σ*c*(1-normSq w^2)/normSq N)) =
   (16*σ^2*c^2*(2*normSq w^2+2)-64*σ^2*c^2*normSq w)/normSq N:=by
  field_simp;ring
 rw[key,<-J5,hcc];ring
section
variable(R:Room)
lemma kw {u:ℂ->ℝ} {x:ℂ} (h:HarmonicAt u x):Δ u x=0:=h.2.self_of_nhds
def Room.AW (f:ℂ->ℝ):Prop:=
 ∀x∈frontier R.D,∃F:ℂ->ℝ,AnalyticAt ℝ F x/\∀ᶠ y in 𝓝 x,y∈frontier R.D->f y=F y
lemma Room.exists_ext {f:ℂ->ℝ} (hf:R.AW f) :
  ∃u:ℂ->ℝ,ContDiff ℝ ∞ u/\HarmonicContOnCl u R.D/\∀x∈frontier R.D,u x=f x:=by
 obtain⟨u,hu,hb,hl⟩:=iY R.op R.bdd R.wall hf
 obtain⟨w,hw,hwu⟩:=glue (t:=λx=>{v:ℝ | x∈closure R.D->v=u x})
  (λx=>by
   intro a ha b hb s t hs ht hst hx
   rw[ha hx,hb hx,<-add_smul,hst,one_smul])
  (λx=>by
   by_cases hx:x∈closure R.D
   ·obtain⟨v,hv,he⟩:=hl x hx
    obtain⟨U,hU,hUv⟩:=AnalyticAt.smooth_nhds (HarmonicAt.analyticAt hv)
    exact⟨U∩{y | y∈closure R.D->v y=u y},gS hU he,v,hUv.mono au,λy hy=>hy.2⟩
   ·exact⟨(closure R.D)ᶜ,et.isOpen_compl.mem_nhds hx,λ_=>0,gk,
     λy hy h=>absurd h hy⟩)
 refine⟨w,hw,?_,λx hx=>(hwu x (R.fr_sub hx)).trans (hb x hx)⟩
 refine⟨λx hx=>(cE ?_).2 (hu.harmonicOnNhd x hx),hw.continuous.continuousOn⟩
 filter_upwards[R.op.mem_nhds hx] with y hy using hwu y (ag hy)
open Classical in
def Room.hx (f:ℂ->ℝ):ℂ->ℝ:=
 if h:R.AW f then(R.exists_ext h).choose else 0
lemma Room.hx_smooth {f:ℂ->ℝ} (h:R.AW f):ContDiff ℝ ∞ (R.hx f):=by rw[Room.hx,dif_pos h];exact(R.exists_ext h).choose_spec.1
lemma Room.hx_harm {f:ℂ->ℝ} (h:R.AW f):HarmonicContOnCl (R.hx f) R.D:=by rw[Room.hx,dif_pos h];exact(R.exists_ext h).choose_spec.2.1
lemma Room.hx_wall {f:ℂ->ℝ} (h:R.AW f) {x:ℂ} (hx:x∈frontier R.D):R.hx f x=f x:=by rw[Room.hx,dif_pos h];exact(R.exists_ext h).choose_spec.2.2 x hx
lemma Room.cmp {u v:ℂ->ℝ} (hu:HarmonicContOnCl u R.D) (hv:HarmonicContOnCl v R.D) {ε:ℝ}
  (h:∀x∈frontier R.D,|u x-v x|<=ε):∀x∈closure R.D,|u x-v x|<=ε:=by
 intro x hx
 have a:=eQ R.op R.bdd hu (hv.add_const ε) (λy hy=>by have:=(a9.1 (h y hy)).2;show u y<=v y+ε;linarith) x hx
 have b:=eQ R.op R.bdd hv (hu.add_const ε) (λy hy=>by have:=(a9.1 (h y hy)).1;show v y<=u y+ε;linarith) x hx
 change u x<=v x+ε at a
 change v x<=u x+ε at b
 rw[a9];constructor<;>linarith
lemma Room.uniq {u v:ℂ->ℝ} (hu:HarmonicContOnCl u R.D) (hv:HarmonicContOnCl v R.D)
  (h:∀x∈frontier R.D,u x=v x):∀x∈closure R.D,u x=v x:=λx hx=>by
 have:=R.cmp hu hv (ε:=0) (λy hy=>by simp[h y hy]) x hx
 exact dD.1 (abs_nonpos_iff.1 this)
lemma je {u:ℂ->ℝ} {x:ℂ} {δ M:ℝ} (hδ:0<δ) (hM:0<M) (hu:HarmonicOnNhd u (ball x δ))
  (hb:∀y∈ball x δ,|u y|<=M) (v:ℂ):|fderiv ℝ u x v|<=16*M/δ*‖v‖:=by
 obtain⟨f,hf,hfu⟩:=hu.exists_analyticOnNhd_ball_re_eq
 have hx:x∈ball x δ:=bO hδ
 have hd:HasFDerivAt u (reCLM.comp ((deriv f x•(1:ℂ →L[ℂ] ℂ)).restrictScalars ℝ)) x:=by
  have h1:=(hf x hx).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h2:=reCLM.hasFDerivAt.comp x h1
  refine(h2.congr_fderiv ?_).congr_of_eventuallyEq ?_
  ·ext<;>simp<;>ring
  ·filter_upwards[bt.mem_nhds hx] with y hy
   exact(hfu hy).symm
 have h1:|fderiv ℝ u x v|<=‖deriv f x‖*‖v‖:=by
  rw[hd.fderiv]
  have:(reCLM.comp ((deriv f x•(1:ℂ →L[ℂ] ℂ)).restrictScalars ℝ)) v=(deriv f x*v).re:=by simp
  rw[this,<-aw];exact aM _
 let h:ℂ->ℂ:=λy=>Complex.exp (f y/M)
 have hh:DifferentiableOn ℂ h (ball x δ):=λy hy=>
  (((hf y hy).differentiableAt.div_const _).cexp).differentiableWithinAt
 have hn:∀y∈ball x δ,‖h y‖=Real.exp (u y/M):=λy hy=>by simp only[h,Complex.norm_exp,div_ofReal_re];congr 2;exact hfu hy
 have h2:‖deriv h x‖<=Real.exp 1/(δ/2):=by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ λy hy=>?_
  ·refine(hh.mono ?_).diffContOnCl
   rw[closure_ball _ (by linarith)];exact dZ (by linarith)
  ·have hy':y∈ball x δ:=(bT.trans (dZ (by linarith))) hy
   rw[hn y hy']
   refine gD.2 ?_
   rw[fl hM];exact(aD _).trans (hb y hy')
 have h3:deriv h x=h x*(deriv f x/M):=by
  have:=((hf x hx).differentiableAt.hasDerivAt.div_const (M:ℂ)).cexp
  exact this.deriv
 rw[h3,aw,hn x hx,gx,dv,ad,ax hM] at h2
 have h4:Real.exp (-1)<=Real.exp (u x/M):=by
  refine gD.2 ?_
  rw[df hM];linarith[(a9.1 (hb x hx)).1]
 have h5:‖deriv f x‖<=16*M/δ:=by
  have e1:Real.exp 1*Real.exp (-1)=1:=by rw[<-Real.exp_add];simp
  have e2:Real.exp 1<2.7182818286:=Real.exp_one_lt_d9
  have a:Real.exp (-1)*(‖deriv f x‖/M)<=Real.exp 1/(δ/2):=
   (af h4 (by positivity)).trans h2
  have b:‖deriv f x‖/M<=Real.exp 1*(Real.exp 1/(δ/2)):=by
   calc
    ‖deriv f x‖/M=Real.exp 1*(Real.exp (-1)*(‖deriv f x‖/M)):=by rw[<-eP,e1,bz]
    _<=_:=by gcongr
  have c:Real.exp 1*(Real.exp 1/(δ/2))<=16/δ:=by
   rw[show Real.exp 1*(Real.exp 1/(δ/2))=2*Real.exp 1^2/δ by field_simp]
   gcongr
   nlinarith[Real.exp_pos 1]
  have d:=b.trans c
  rw[fA hM] at d
  calc
   _<=_:=d
   _=_:=by ring
 exact h1.trans (af h5 (ah _))
def Room.g (x:ℂ):ℂ:=-(gd R.ρ x)/conj (gd R.ρ x)
lemma Room.gd_ne {x:ℂ} (hx:x∈frontier R.D):gd R.ρ x≠0:=by
 obtain⟨v,hv⟩:=R.grad_ne hx
 intro h
 rw[eT] at hv
 have h1:fderiv ℝ R.ρ x 1=0:=eK Complex.re h
 have h2:fderiv ℝ R.ρ x I=0:=eK Complex.im h
 rw[h1,h2] at hv;simp at hv
lemma Room.g_norm {x:ℂ} (hx:x∈frontier R.D):‖R.g x‖=1:=by
 have:=aE.2 (R.gd_ne hx)
 rw[Room.g,gx,dN,jl,div_self this.ne']
lemma Room.g_local {x:ℂ} (hx:x∈frontier R.D) :
  ∃G:ℂ->ℂ,AnalyticAt ℝ G x/\∀ᶠ y in 𝓝 x,y∈frontier R.D->R.g y=G y:=by
 obtain⟨g,hg,hgx,hdg,hD⟩:=R.wall x hx
 have hG:AnalyticAt ℝ (gd g) x:=by
  have e:gd g=λx=>fderiv ℝ g x 1•(1:ℂ)+fderiv ℝ g x I•I:=funext (kz g)
  rw[e]
  have a:∀v:ℂ,AnalyticAt ℝ (λy=>fderiv ℝ g y v) x:=λv=>
   ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp hg.fderiv
  exact((a 1).smul bC).add ((a I).smul bC)
 have hG0:gd g x≠0:=by
  intro h
  refine hdg (bp λv=>?_)
  rw[eT]
  have h1:fderiv ℝ g x 1=0:=eK Complex.re h
  have h2:fderiv ℝ g x I=0:=eK Complex.im h
  rw[h1,h2];simp
 refine⟨λy=>-(gd g y)/conj (gd g y),?_,?_⟩
 ·refine hG.neg.div ((conjCLE.toContinuousLinearMap.analyticAt _).comp hG) ?_
  simpa using hG0
 ·obtain⟨V,hV,hVo,hxV⟩:=eI.1
   (hD.and (hg.eventually_analyticAt.and (hG.continuousAt.eventually_ne hG0)))
  filter_upwards[hVo.mem_nhds hxV] with y hyV hy
  obtain⟨h1,h2,h3⟩:=hV y hyV
  have h0:∀ᶠ w in 𝓝 y,w∈frontier R.D->g w=0:=by
   filter_upwards[hVo.mem_nhds hyV] with w hw hwf
   have a:g w<=0:=iO.1 λh=>R.fr_notin hwf ((hV w hw).1.2 h)
   by_contra hne
   have hlt:g w<0:=fd a hne
   have:∀ᶠ z in 𝓝 w,z∉R.D:=by
    filter_upwards[(hV w hw).2.1.continuousAt.eventually_lt_const hlt,hVo.mem_nhds hw] with z a b hz
    exact absurd ((hV z b).1.1 hz) (iO.2 a.le)
   exact(dP.1 (R.fr_sub hwf)) this
  have h4:fderiv ℝ g y (-(I*gd R.ρ y))=0:=R.tang' hy h2.differentiableAt h0 (fR _ _)
  rw[c7,fW,os] at h4
  have h5:=R.gd_ne hy
  have h6:gd g y*conj (gd R.ρ y)=conj (gd g y)*gd R.ρ y:=by
   unfold jac at h4
   apply dF<;>simp[gd]<;>linarith
  have h7:conj (gd R.ρ y)≠0:=by simpa using h5
  have h8:conj (gd g y)≠0:=by simpa using h3
  rw[Room.g,pk h7 h8]
  linear_combination h6
lemma Room.AW_comp {φ:ℂ->ℝ} (hφ:∀z:ℂ,‖z‖=1->AnalyticAt ℝ φ z):R.AW (λy=>φ (R.g y)):=by
 intro x hx
 obtain⟨G,hG,he⟩:=R.g_local hx
 have h1:G x=R.g x:=(he.self_of_nhds hx).symm
 refine⟨λy=>φ (G y),?_,he.mono λy h hy=>eK φ (h hy)⟩
 exact(hφ (G x) (by rw[h1];exact R.g_norm hx)).comp hG
def Room.A (k:ℕ):ℂ->ℝ:=R.hx λy=>(R.g y^k).re
def Room.B (k:ℕ):ℂ->ℝ:=R.hx λy=>(R.g y^k).im
lemma Room.awA (k:ℕ):R.AW λy=>(R.g y^k).re:=
 R.AW_comp (φ:=λz=>(z^k).re) λ_ _=>(reCLM.analyticAt _).comp (gt.pow k)
lemma Room.awB (k:ℕ):R.AW λy=>(R.g y^k).im:=
 R.AW_comp (φ:=λz=>(z^k).im) λ_ _=>(imCLM.analyticAt _).comp (gt.pow k)
lemma Room.A_s (k:ℕ):ContDiff ℝ ∞ (R.A k):=R.hx_smooth (R.awA k)
lemma Room.B_s (k:ℕ):ContDiff ℝ ∞ (R.B k):=R.hx_smooth (R.awB k)
lemma Room.A_h (k:ℕ):HarmonicContOnCl (R.A k) R.D:=R.hx_harm (R.awA k)
lemma Room.B_h (k:ℕ):HarmonicContOnCl (R.B k) R.D:=R.hx_harm (R.awB k)
lemma Room.A_w (k:ℕ) {x:ℂ} (hx:x∈frontier R.D):R.A k x=(R.g x^k).re:=R.hx_wall (R.awA k) hx
lemma Room.B_w (k:ℕ) {x:ℂ} (hx:x∈frontier R.D):R.B k x=(R.g x^k).im:=R.hx_wall (R.awB k) hx
lemma Room.gk_norm (k:ℕ) {x:ℂ} (hx:x∈frontier R.D):‖R.g x^k‖=1:=by rw[dM,R.g_norm hx,dW]
lemma Room.A_le (k:ℕ) {x:ℂ} (hx:x∈closure R.D):|R.A k x|<=1:=by
 have:=R.cmp (R.A_h k) (v:=λ_=>0) bI (ε:=1) (λy hy=>by rw[cH,R.A_w k hy,<-R.gk_norm k hy];exact aM _) x hx
 simpa using this
lemma Room.B_le (k:ℕ) {x:ℂ} (hx:x∈closure R.D):|R.B k x|<=1:=by
 have:=R.cmp (R.B_h k) (v:=λ_=>0) bI (ε:=1) (λy hy=>by rw[cH,R.B_w k hy,<-R.gk_norm k hy];exact aN _) x hx
 simpa using this
def Room.F (x:ℂ):ℂ:=(R.A 1 x:ℂ)+R.B 1 x*I
lemma Room.F_s:ContDiff ℝ ∞ R.F:=
 (ofRealCLM.contDiff.comp (R.A_s 1)).add ((ofRealCLM.contDiff.comp (R.B_s 1)).mul am)
lemma Room.F_w {x:ℂ} (hx:x∈frontier R.D):R.F x=R.g x:=by rw[Room.F,R.A_w 1 hx,R.B_w 1 hx,pow_one,ft]
lemma Room.F_le {x:ℂ} (hx:x∈closure R.D):‖R.F x‖<=1:=by
 by_contra h;push Not at h
 have hn:0<‖R.F x‖:=by linarith
 set u:ℂ:=conj (R.F x)/‖R.F x‖ with hu
 have hun:‖u‖=1:=by rw[hu,gx,jl,dv,gg,div_self hn.ne']
 have h1:HarmonicContOnCl (λy=>u.re•R.A 1 y+(-u.im)•R.B 1 y) R.D:=
  ((R.A_h 1).const_smul _).add ((R.B_h 1).const_smul _)
 have h2:=eQ R.op R.bdd h1 (h2:=λ_=>(1:ℝ)) bI (λy hy=>by
  have:u.re•R.A 1 y+(-u.im)•R.B 1 y=(u*R.g y).re:=by rw[R.A_w 1 hy,R.B_w 1 hy,pow_one,mul_re];simp;ring
  rw[this]
  calc
   _<=‖u*R.g y‖:=re_le_norm _
   _=1:=by rw[aw,hun,R.g_norm hy,bz]) x hx
 have h3:u.re•R.A 1 x+(-u.im)•R.B 1 x=(u*R.F x).re:=by rw[Room.F,mul_re];simp;ring
 have h4:u*R.F x=(‖R.F x‖:ℂ):=by
  have:(‖R.F x‖:ℂ)≠0:=by exact_mod_cast hn.ne'
  rw[hu,da,bX,eD,ak,div_eq_iff this];push_cast;ring
 have h2':u.re•R.A 1 x+(-u.im)•R.B 1 x<=1:=h2
 rw[h3,h4,ofReal_re] at h2';linarith
def Room.Fd (k:ℕ) (v x:ℂ):ℂ:=(fderiv ℝ (R.A k) x v:ℂ)+fderiv ℝ (R.B k) x v*I
lemma cdf1 {u:ℂ->ℝ} (h:ContDiff ℝ ∞ u) (x:ℂ):ContDiffAt ℝ 1 u x:=h.contDiffAt.of_le (by simp)
lemma cdf2 {u:ℂ->ℝ} (h:ContDiff ℝ ∞ u) (x:ℂ):ContDiffAt ℝ 2 u x:=(fY.1 h 2).contDiffAt
lemma cdd {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u:ℂ->E} (h:ContDiff ℝ ∞ u) (x:ℂ) :
 DifferentiableAt ℝ u x:=h.contDiffAt.differentiableAt (by simp)
lemma Room.Fd_cont (k:ℕ) (v:ℂ):Continuous (R.Fd k v):=by
 have a:Continuous λx=>fderiv ℝ (R.A k) x v:=
  ((R.A_s k).continuous_fderiv (by simp)).clm_apply ai
 have b:Continuous λx=>fderiv ℝ (R.B k) x v:=
  ((R.B_s k).continuous_fderiv (by simp)).clm_apply ai
 unfold Room.Fd;fun_prop
lemma Room.ball_in {x:ℂ} (hx:x∈R.D):∃δ > 0,ball x (2*δ)⊆R.D:=by
 obtain⟨ε,hε,h⟩:=ed.1 R.op x hx
 exact⟨ε/2,by linarith,by rwa [show 2*(ε/2)=ε by ring]⟩
lemma Room.Fd_bound {x:ℂ} (hx:x∈R.D) (v:ℂ):∃C,∀k,‖R.Fd k v x‖<=C:=by
 obtain⟨δ,hδ,h⟩:=R.ball_in hx
 refine⟨2*(16*1/(2*δ)*‖v‖),λk=>?_⟩
 have a:=je (by linarith) eX ((R.A_h k).harmonicOnNhd.mono h) (λy hy=>R.A_le k (ag (h hy))) v
 have b:=je (by linarith) eX ((R.B_h k).harmonicOnNhd.mono h) (λy hy=>R.B_le k (ag (h hy))) v
 unfold Room.Fd
 calc
  _<=‖(fderiv ℝ (R.A k) x v:ℂ)‖+‖(fderiv ℝ (R.B k) x v:ℂ)*I‖:=aU _ _
  _<=_:=by rw[aw,norm_I,bf,dv,dv,ad,ad];linarith
def Room.S (r t:ℝ):ℂ->ℝ:=R.hx λy=>sg t (r*R.g y)
variable{R}
variable{r:ℝ}
lemma lf (h0:0<r) (h1:r<1) {z:ℂ} (hz:‖z‖<=1):‖(r:ℂ)*z‖<1:=by
 rw[aw,dv,ad,ax h0]
 nlinarith[ah z]
lemma awS (h0:0<r) (h1:r<1) (t:ℝ):R.AW λy=>sg t (r*R.g y):=
 R.AW_comp (φ:=λz=>sg t (r*z)) λz hz=>
  (gw (lf h0 h1 hz.le) t).comp (f:=λz:ℂ=>(r:ℂ)*z) (bC.mul gt)
lemma S_s (h0:0<r) (h1:r<1) (t:ℝ):ContDiff ℝ ∞ (R.S r t):=R.hx_smooth (awS h0 h1 t)
lemma S_h (h0:0<r) (h1:r<1) (t:ℝ):HarmonicContOnCl (R.S r t) R.D:=R.hx_harm (awS h0 h1 t)
lemma S_w (h0:0<r) (h1:r<1) (t:ℝ) {x:ℂ} (hx:x∈frontier R.D) :
 R.S r t x=sg t (r*R.g x):=R.hx_wall (awS h0 h1 t) hx
lemma m8 (t:ℝ) (k:ℕ):ex t^k=ex (k*t):=by simp only[ex];rw[<-Complex.exp_nat_mul];congr 1;push_cast;ring
def TN (R:Room) (r t:ℝ) (N:ℕ) (x:ℂ):ℝ:=
 ∑k∈Finset.range N,-(r^k/k)*(ex (-(k*t))*((R.A k x:ℂ)+R.B k x*I)).im
lemma qm (h0:0<r) (h1:r<1) (t:ℝ) (N:ℕ) {x:ℂ} (hx:x∈frontier R.D) :
  |sg t (r*R.g x)-TN R r t N x|<=r^N/(1-r):=by
 set w:ℂ:=r*R.g x*ex (-t) with hw
 have hwn:‖w‖=r:=by rw[hw,aw,aw,cs,R.g_norm hx,dv,ad,ax h0];ring
 have hs:=Complex.hasSum_taylorSeries_neg_log (z:=w) (by rw[hwn];exact h1)
 have h2:=norm_sub_le_of_geometric_bound_of_hasSum (C:=1) (r:=r) h1 (f:=λn:ℕ=>w^n/n) (λn=>by
  rw[gx,dM,hwn,bz]
  rcases eH n with h | h
  ·subst h;simp
  ·refine kG (by positivity) ?_
   rw[kW];exact_mod_cast h) hs N
 rw[bz] at h2
 refine dm ?_ h2
 refine dm (cO ?_) (aN _)
 congr 1
 rw[fm,neg_im,im_sum,TN]
 have e1:sg t (r*R.g x)=(Complex.log (1-w)).im:=by simp[sg,log_im,hw]
 rw[e1,kl,add_comm,ou,<-Finset.sum_neg_distrib]
 congr 1
 refine bP rfl λk _=>?_
 have e2:w^k/k=((r^k/k:ℝ):ℂ)*(ex (-(k*t))*R.g x^k):=by
  rw[hw,go,go,m8];push_cast
  rw[show(k:ℝ) * -t = -(k*t) by ring];ring
 rw[e2,cD,R.A_w k hx,R.B_w k hx,ft];ring
lemma nJ (t:ℝ) (N:ℕ):HarmonicContOnCl (TN R r t N) R.D:=by
 have:TN R r t N=λx=>∑k∈Finset.range N,
   ((-(r^k/k)*(ex (-(k*t))).im)•R.A k x+(-(r^k/k)*(ex (-(k*t))).re)•R.B k x):=by
  funext x;unfold TN
  refine bP rfl λk _=>?_
  simp[jI];ring
 rw[this]
 induction N with
 | zero=>simpa using bI
 | succ N ih=>
  simp only[jY]
  refine HarmonicContOnCl.add (ih ?_) (((R.A_h N).const_smul _).add ((R.B_h N).const_smul _))
  funext x;unfold TN
  refine bP rfl λk _=>?_
  simp[jI];ring
lemma qN (t:ℝ) (N:ℕ) (x v:ℂ):HasFDerivAt (TN R r t N) (fderiv ℝ (TN R r t N) x) x /\
  fderiv ℝ (TN R r t N) x v =∑k∈Finset.range N,-(r^k/k)*(ex (-(k*t))*R.Fd k v x).im:=by
 have h:HasFDerivAt (TN R r t N) (∑k∈Finset.range N,
   ((-(r^k/k)*(ex (-(k*t))).im)•fderiv ℝ (R.A k) x+(-(r^k/k)*(ex (-(k*t))).re)•fderiv ℝ (R.B k) x)) x:=by
  have:TN R r t N=λx=>∑k∈Finset.range N,
    ((-(r^k/k)*(ex (-(k*t))).im)•R.A k x+(-(r^k/k)*(ex (-(k*t))).re)•R.B k x):=by
   funext x;unfold TN
   refine bP rfl λk _=>?_
   simp[jI];ring
  rw[this]
  exact HasFDerivAt.fun_sum λk _=>((cdd (R.A_s k) x).hasFDerivAt.fun_const_smul _).fun_add ((cdd (R.B_s k) x).hasFDerivAt.fun_const_smul _)
 refine⟨h.fderiv ▸ h,?_⟩
 rw[h.fderiv,ContinuousLinearMap.sum_apply]
 refine bP rfl λk _=>?_
 simp[Room.Fd,jI];ring
lemma me (h0:0<r) (k:ℕ):0<=r^k/k/\r^k/k<=r^k:=by
 refine⟨by positivity,?_⟩
 rcases eH k with h | h
 ·subst h;simp
 ·exact kG (by positivity) (by exact_mod_cast h)
lemma jO (h0:0<r) (h1:r<1) {x:ℂ} (hx:x∈R.D) (v:ℂ) :
  Summable λk:ℕ=>(r^k/k)*‖R.Fd k v x‖:=by
 obtain⟨C,hC⟩:=R.Fd_bound hx v
 refine bw (λk=>bW (me h0 k).1 (ah _)) (λk=>?_)
  ((eJ h0.le h1).mul_right C)
 exact aV (me h0 k).2 (hC k) (ah _) (by positivity)
lemma pE (h0:0<r) (h1:r<1) (t:ℝ) {x:ℂ} (hx:x∈R.D) (v:ℂ) :
  HasSum (λk:ℕ=>-(r^k/k)*(ex (-(k*t))*R.Fd k v x).im) (fderiv ℝ (R.S r t) x v):=by
 have hs:Summable (λk:ℕ=>-(r^k/k)*(ex (-(k*t))*R.Fd k v x).im):=by
  refine qn (jO h0 h1 hx v) λk=>?_
  rw[aw,dN,ad,al (me h0 k).1]
  refine ab ?_ (me h0 k).1
  rw[ad]
  calc
   _<=‖ex (-(k*t))*R.Fd k v x‖:=aN _
   _=_:=by rw[aw,cs,bz]
 refine(hs.hasSum_iff_tendsto_nat).2 ?_
 obtain⟨δ,hδ,hb⟩:=R.ball_in hx
 have hr:0<1-r:=by linarith
 have key:∀N,|(∑k∈Finset.range N,-(r^k/k)*(ex (-(k*t))*R.Fd k v x).im)-fderiv ℝ (R.S r t) x v| <=
   16*(r^N/(1-r))/(2*δ)*‖v‖:=by
  intro N
  have hh:HarmonicContOnCl (λy=>TN R r t N y-R.S r t y) R.D:=(nJ t N).sub (S_h h0 h1 t)
  have a:=je (u:=λy=>TN R r t N y-R.S r t y) (M:=r^N/(1-r)) (by linarith:0<2*δ)
   (by positivity) (hh.harmonicOnNhd.mono hb) (λy hy=>by
    refine R.cmp (nJ t N) (S_h h0 h1 t) (λz hz=>?_) y (ag (hb hy))
    rw[S_w h0 h1 t hz,abs_sub_comm];exact qm h0 h1 t N hz) v
  rw[dQ (qN t N x v).1.differentiableAt (cdd (S_s h0 h1 t) x),cF,(qN t N x v).2] at a
  exact a
 rw[tendsto_iff_dist_tendsto_zero]
 have hz:Tendsto (λN:ℕ=>16*(r^N/(1-r))/(2*δ)*‖v‖) atTop (𝓝 0):=by
  have:=tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1
  have:=(((this.div_const (1-r)).const_mul 16).div_const (2*δ)).mul_const ‖v‖
  simpa using this
 exact squeeze_zero (λ_=>dist_nonneg) (λN=>key N) hz
end
end
section
open Complex Set MeasureTheory Real Filter Topology ComplexConjugate intervalIntegral
def ek (s:ℝ) (k:ℕ):ℂ:=ex (-(k*s))
def uk (s:ℝ) (k:ℕ):ℂ:=(ek s k-1)*(1-(-1)^k)
def vk (s:ℝ) (k:ℕ):ℂ:=-(ek s k+1)*(1-(-1)^k)
def tk (s:ℝ) (k:ℕ):ℂ:=(ek s k-1)*(1+(-1)^k)
def mu (s:ℝ) (k:ℕ):ℝ:=
 (1-Real.sin (s/2)^2)*normSq (uk s k)+Real.sin (s/2)^2*normSq (vk s k)-normSq (tk s k)
structure OS (D:ℝ->ℝ) (β:ℕ->ℂ):Prop where
 z:β 0=0
 sm:Summable λk=>‖β k‖
 hs:∀t,HasSum (λk:ℕ=>-(ex (-(k*t))*β k).im) (D t)
def dU (D:ℝ->ℝ) (s a:ℝ):ℝ:=D (a+s)-D a-(D (a+π+s)-D (a+π))
def dV (D:ℝ->ℝ) (s a:ℝ):ℝ:=D (a+π)-D (a+s)-(D a-D (a+π+s))
def dT (D:ℝ->ℝ) (s a:ℝ):ℝ:=D (a+s)-D a+(D (a+π+s)-D (a+π))
lemma nB (k:ℕ):ex (-(k*π))=(-1)^k:=by
 rw[show -((k:ℝ)*π)=k*(-π) by ring,<-m8]
 congr 1
 have:=kC (-π);rw[neg_add_cancel] at this
 have h0:ex 0=1:=by simp[ex]
 rw[h0] at this;rw[<-neg_eq_iff_eq_neg] at this;rw[<-this]
lemma kB (k:ℕ) (a s:ℝ):ex (-(k*(a+s)))=ex (-(k*a))*ek s k:=by rw[ek,<-eG];congr 1;ring
lemma jv (k:ℕ) (a:ℝ):ex (-(k*(a+π)))=ex (-(k*a))*(-1)^k:=by rw[<-nB,<-eG];congr 1;ring
lemma ju (k:ℕ) (a s:ℝ):ex (-(k*(a+π+s)))=ex (-(k*a))*((-1)^k*ek s k):=by rw[<-nB,ek,<-eG,<-eG];congr 1;ring
lemma lK (k:ℕ) (a:ℝ):ex (-(k*a))=Complex.exp (-(k*a)*I):=by simp only[ex];push_cast;rfl
lemma ek_n (s:ℝ) (k:ℕ):‖ek s k‖=1:=cs _
lemma m1_n (k:ℕ):‖((-1:ℂ))^k‖=1:=by simp
lemma uk_n (s:ℝ) (k:ℕ):‖uk s k‖<=4:=by
 rw[uk,aw]
 have a:‖ek s k-1‖<=2:=(a8 _ _).trans (by rw[ek_n,gA];norm_num)
 have b:‖(1:ℂ)-(-1)^k‖<=2:=(a8 _ _).trans (by rw[m1_n,gA];norm_num)
 nlinarith[ah (ek s k-1),ah ((1:ℂ)-(-1)^k)]
lemma vk_n (s:ℝ) (k:ℕ):‖vk s k‖<=4:=by
 rw[vk,aw,dN]
 have a:‖ek s k+1‖<=2:=(aU _ _).trans (by rw[ek_n,gA];norm_num)
 have b:‖(1:ℂ)-(-1)^k‖<=2:=(a8 _ _).trans (by rw[m1_n,gA];norm_num)
 nlinarith[ah (ek s k+1),ah ((1:ℂ)-(-1)^k)]
lemma tk_n (s:ℝ) (k:ℕ):‖tk s k‖<=4:=by
 rw[tk,aw]
 have a:‖ek s k-1‖<=2:=(a8 _ _).trans (by rw[ek_n,gA];norm_num)
 have b:‖(1:ℂ)+(-1)^k‖<=2:=(aU _ _).trans (by rw[m1_n,gA];norm_num)
 nlinarith[ah (ek s k-1),ah ((1:ℂ)+(-1)^k)]
lemma HasSum.cv {f g:ℕ->ℝ} {a b:ℝ} (h:HasSum f a) (h1:∀k,g k=f k) (h2:b=a):HasSum g b:=by rw[h2,funext h1];exact h
variable{D D':ℝ->ℝ} {β β':ℕ->ℂ}
lemma OS.cont (h:OS D β):Continuous D:=by
 have:D=λt=>∑' k:ℕ,-(ex (-(k*t))*β k).im:=funext λt=>(h.hs t).tsum_eq.symm
 rw[this]
 refine continuous_tsum (λk=>?_) h.sm λk a=>?_
 ·unfold ex;fun_prop
 ·rw[dN,ad]
  refine(aN _).trans ?_
  rw[aw,cs,bz]
lemma OS.sU (h:OS D β) (s a:ℝ):HasSum (λk:ℕ=>(Complex.exp (-(k*a)*I)*(-(β k*uk s k))).im) (dU D s a):=by
 refine HasSum.cv (((h.hs (a+s)).sub (h.hs a)).sub ((h.hs (a+π+s)).sub (h.hs (a+π)))) (λk=>?_) rfl
 rw[<-lK,kB,jv,ju]
 simp only[<-neg_im,<-fm]
 congr 1;unfold uk;ring
lemma OS.sV (h:OS D β) (s a:ℝ):HasSum (λk:ℕ=>(Complex.exp (-(k*a)*I)*(-(β k*vk s k))).im) (dV D s a):=by
 refine HasSum.cv (((h.hs (a+π)).sub (h.hs (a+s))).sub ((h.hs a).sub (h.hs (a+π+s)))) (λk=>?_) rfl
 rw[<-lK,jv,ju,kB]
 simp only[<-neg_im,<-fm]
 congr 1;unfold vk;ring
lemma OS.sT (h:OS D β) (s a:ℝ):HasSum (λk:ℕ=>(Complex.exp (-(k*a)*I)*(-(β k*tk s k))).im) (dT D s a):=by
 refine HasSum.cv (((h.hs (a+s)).sub (h.hs a)).add ((h.hs (a+π+s)).sub (h.hs (a+π)))) (λk=>?_) rfl
 rw[<-lK,kB,jv,ju]
 simp only[<-neg_im,<-fm,<-add_im]
 congr 1;unfold tk;ring
lemma OS.sm' (h:OS D β) {w:ℕ->ℂ} (hw:∀k,‖w k‖<=4):Summable λk=>‖-(β k*w k)‖:=by
 refine bw (λ_=>ah _) (λk=>?_) (h.sm.mul_right 4)
 rw[dN,aw];exact ab (hw k) (ah _)
lemma lZ (z w:ℂ):((-(z*w))*conj (-(z*w))).re=normSq z*normSq w:=by rw[eD,normSq_neg,bQ,ofReal_re]
lemma OS.energy (h:OS D β) (s:ℝ):HasSum (λk=>π*(mu s k*normSq (β k)))
  (∫a in(0:ℝ)..2*π,((1-Real.sin (s/2)^2)*dU D s a^2+Real.sin (s/2)^2*dV D s a^2-dT D s a^2)):=by
 have hz:∀w:ℕ->ℂ,-(β 0*w 0)=0:=λw=>by rw[h.z];simp
 have p1:=gU (hz _) (h.sm' (uk_n s)) (h.sm' (uk_n s)) (h.sU s) (h.sU s)
 have p2:=gU (hz _) (h.sm' (vk_n s)) (h.sm' (vk_n s)) (h.sV s) (h.sV s)
 have p3:=gU (hz _) (h.sm' (tk_n s)) (h.sm' (tk_n s)) (h.sT s) (h.sT s)
 have hc:=h.cont
 have cU:Continuous (dU D s):=by unfold dU;fun_prop
 have cV:Continuous (dV D s):=by unfold dV;fun_prop
 have cT:Continuous (dT D s):=by unfold dT;fun_prop
 refine HasSum.cv (((p1.mul_left (1-Real.sin (s/2)^2)).add (p2.mul_left (Real.sin (s/2)^2))).sub p3) (λk=>?_) ?_
 ·simp only[lZ];unfold mu;ring
 ·rw[<-ay,<-ay,
   <-aX ((by fun_prop:Continuous _).intervalIntegrable _ _) ((by fun_prop:Continuous _).intervalIntegrable _ _),
   <-cC ((by fun_prop:Continuous _).intervalIntegrable _ _) ((by fun_prop:Continuous _).intervalIntegrable _ _)]
  refine f7 λa _=>?_
  ring
lemma qe (s:ℝ) (k:ℕ):ek s k*conj (ek s k)=1:=by rw[eD,ak,ek_n];simp
lemma qJ (s:ℝ) (k:ℕ):(ek s k).re=Real.cos (k*s):=by rw[ek,o8,Real.cos_neg]
lemma pc (s:ℝ) (k:ℕ):(ek s k).im = -Real.sin (k*s):=by rw[ek,lk,Real.sin_neg]
lemma OS.jacobian (h:OS D β) (h':OS D' β') (s:ℝ) :
  HasSum (λk:ℕ=>π*(if Odd k then -(16*Real.sin (k*s)*(β k*conj (β' k)).im) else 0))
  (∫a in(0:ℝ)..2*π,(dU D s a*dV D' s a-dU D' s a*dV D s a)):=by
 have hz:∀w:ℕ->ℂ,-(β 0*w 0)=0:=λw=>by rw[h.z];simp
 have hz':∀w:ℕ->ℂ,-(β' 0*w 0)=0:=λw=>by rw[h'.z];simp
 have p1:=gU (hz _) (h.sm' (uk_n s)) (h'.sm' (vk_n s)) (h.sU s) (h'.sV s)
 have p2:=gU (hz' _) (h'.sm' (uk_n s)) (h.sm' (vk_n s)) (h'.sU s) (h.sV s)
 have hc:=h.cont
 have hc':=h'.cont
 have cU:Continuous (dU D s):=by unfold dU;fun_prop
 have cV:Continuous (dV D s):=by unfold dV;fun_prop
 have cU':Continuous (dU D' s):=by unfold dU;fun_prop
 have cV':Continuous (dV D' s):=by unfold dV;fun_prop
 have:=p1.sub p2
 rw[<-cC ((by fun_prop:Continuous _).intervalIntegrable _ _) ((by fun_prop:Continuous _).intervalIntegrable _ _)] at this
 refine HasSum.cv this (λk=>?_) rfl
 rw[<-lY];congr 1
 have e:∀b c:ℂ,-(b*uk s k)*conj (-(c*vk s k))=(b*conj c)*(uk s k*conj (vk s k)):=λb c=>by simp only[c7,gp];ring
 rw[e,e]
 split_ifs with hk
 ·have e1:uk s k*conj (vk s k)=8*(Real.sin (k*s):ℂ)*I:=by
   unfold uk vk
   rw[hk.neg_one_pow]
   have:(ek s k-1)*(1 - -1)*conj (-(ek s k+1)*(1 - -1)) = -4*(ek s k*conj (ek s k)+ek s k-conj (ek s k)-1):=by simp only[gp,c7,d8,fp,map_one];ring
   rw[this,qe]
   have:ek s k-conj (ek s k)=((2*(ek s k).im:ℝ):ℂ)*I:=sub_conj _
   rw[show(1:ℂ)+ek s k-conj (ek s k)-1=ek s k-conj (ek s k) by ring,this,pc];push_cast;ring
  rw[e1]
  have f:∀z:ℂ,(z*(8*(Real.sin (k*s):ℂ)*I)).re = -(8*Real.sin (k*s)*z.im):=λz=>by
   have:z*(8*(Real.sin (k*s):ℂ)*I)=((8*Real.sin (k*s):ℝ):ℂ)*(z*I):=by push_cast;ring
   rw[this,iq,mul_I_re];ring
  rw[f,f]
  have:(β' k*conj (β k)).im = -(β k*conj (β' k)).im:=by rw[<-qv,gp,jr,bX]
  rw[this];ring
 ·have:uk s k=0:=by
   unfold uk;rw[(Nat.not_odd_iff_even.1 hk).neg_one_pow];simp
  rw[this];simp
lemma nu1 (s:ℝ) (k:ℕ):normSq (ek s k-1)=(Real.cos (k*s)-1)^2+Real.sin (k*s)^2:=by rw[aH,gF,fm,one_re,one_im,qJ,pc];ring
lemma nu2 (s:ℝ) (k:ℕ):normSq (-(ek s k+1))=(Real.cos (k*s)+1)^2+Real.sin (k*s)^2:=by rw[normSq_neg,aH,add_re,add_im,one_re,one_im,qJ,pc];ring
lemma cc1:normSq ((1:ℂ) - -1)=4:=by norm_num[aH]
lemma cc2:normSq ((1:ℂ) + -1)=0:=by norm_num[aH]
lemma cc3:normSq ((1:ℂ)-1)=0:=by norm_num[aH]
lemma cc4:normSq ((1:ℂ)+1)=4:=by norm_num[aH]
lemma oJ (s:ℝ) (j:ℕ):mu s (2*j+1)=8*(Real.sin ((j+1:ℕ)*s)^2+Real.sin (j*s)^2):=by
 have hk:Odd (2*j+1):=⟨j,rfl⟩
 unfold mu uk vk tk
 rw[hk.neg_one_pow]
 rw[bQ,bQ,bQ,nu1,nu2,cc1,cc2]
 push_cast
 have e1:(2*(j:ℝ)+1)*s=(j+1)*s+j*s:=by ring
 have e2:s/2=((j+1)*s-j*s)/2:=by ring
 have e3:Real.sin (s/2)^2=(1-Real.cos s)/2:=by
  have:=Real.cos_sq (s/2);rw[show 2*(s/2)=s by ring] at this
  have:=bq (s/2);linarith
 have e4:Real.cos s=Real.cos ((j+1)*s)*Real.cos (j*s)+Real.sin ((j+1)*s)*Real.sin (j*s):=by rw[<-jC];congr 1;ring
 rw[e3,e4,e1,gR,jB]
 have a:=bq ((j+1)*s)
 have b:=bq (j*s)
 set S:=Real.sin ((j+1)*s);set C:=Real.cos ((j+1)*s)
 set S':=Real.sin (j*s);set C':=Real.cos (j*s)
 have a':S^2=1-C^2:=by linarith
 have b':S'^2=1-C'^2:=by linarith
 have k1:(C*C'-S*S')^2+(S*C'+C*S')^2=1:=by
  have:(C*C'-S*S')^2+(S*C'+C*S')^2=(S^2+C^2)*(S'^2+C'^2):=by ring
  rw[this,a,b];ring
 have k2:(C*C'+S*S')*(C*C'-S*S')=C^2+C'^2-1:=by
  have:(C*C'+S*S')*(C*C'-S*S')=C^2*C'^2-S^2*S'^2:=by ring
  rw[this,a',b'];ring
 linear_combination 4*k1-8*k2-8*a'-8*b'
lemma nt (s:ℝ) (j:ℕ):mu s (2*j) = -(16*Real.sin (j*s)^2):=by
 have hk:Even (2*j):=⟨j,by ring⟩
 unfold mu uk vk tk
 rw[hk.neg_one_pow]
 rw[bQ,bQ,bQ,nu1,nu2,cc3,cc4]
 push_cast
 have e1:(2*(j:ℝ))*s=2*(j*s):=by ring
 rw[e1,Real.cos_two_mul,Real.sin_two_mul]
 have b:=bq (j*s)
 set S':=Real.sin (j*s);set C':=Real.cos (j*s)
 have b':C'^2=1-S'^2:=by linarith
 have k:(2*C'^2-1-1)^2+(2*S'*C')^2=4*S'^2:=by
  have:(2*C'^2-1-1)^2+(2*S'*C')^2=4*(C'^2-1)^2+4*S'^2*C'^2:=by ring
  rw[this,b'];ring
 linear_combination -4*k
lemma mZ:∃φ:ℕ->ℝ->ℝ,(∀k,Continuous (φ k))/\(∀k s,φ k s*Real.sin s^2=mu s k) /\
  (∀k,∫s in(0:ℝ)..π,φ k s = -((-1)^k*(8*π*k))) /\
  (∀k,∀s∈Ioo 0 π,|φ k s|<=16*(k:ℝ)^2):=by
 choose f f1 f2 f3 using oe
 have fb:∀j:ℕ,∀s∈Ioo 0 π,0<=f j s/\f j s<=(j:ℝ)^2:=by
  intro j s hs
  have hp:0<Real.sin s:=qO hs
  have h1:∀j:ℕ,|Real.sin (j*s)|<=j * |Real.sin s|:=by
   intro j;induction j with
   | zero=>simp
   | succ j ih=>
    push_cast;rw[kZ,bz,jB]
    calc
     _<=|Real.sin (j*s)*Real.cos s| + |Real.cos (j*s)*Real.sin s|:=gl _ _
     _<=|Real.sin (j*s)| * 1+1 * |Real.sin s|:=by rw[aB,aB];gcongr<;>exact Real.abs_cos_le_one _
     _<=_:=by linarith
  have h2:=f2 j s
  have h3:Real.sin (j*s)^2<=(j:ℝ)^2*Real.sin s^2:=by
   rw[<-go,<-ow (Real.sin (j*s))]
   have:=h1 j;rw[ax hp] at this
   gcongr
  rw[<-h2] at h3
  have hp2:0<Real.sin s^2:=by positivity
  exact⟨ir (by rw[h2];positivity) hp2,le_of_mul_le_mul_right h3 hp2⟩
 refine⟨λk s=>if Even k then -(16*f (k/2) s) else 8*(f (k/2+1) s+f (k/2) s),λk=>?_,λk s=>?_,λk=>?_,λk s hs=>?_⟩
 ·by_cases h:Even k
  ·simp only[h,if_true];have:=f1 (k/2);fun_prop
  ·simp only[h,if_false];have:=f1 (k/2);have:=f1 (k/2+1);fun_prop
 ·by_cases h:Even k
  ·simp only[h,if_true]
   obtain⟨j,rfl⟩:=h
   rw[show(j+j)/2=j by omega,show j+j=2*j by ring,nt,<-f2];ring
  ·simp only[h,if_false]
   obtain⟨j,rfl⟩:=kS.1 h
   rw[show(2*j+1)/2=j by omega,oJ,<-f2,<-f2];ring
 ·by_cases h:Even k
  ·simp only[h,if_true]
   obtain⟨j,rfl⟩:=h
   rw[show(j+j)/2=j by omega,intervalIntegral.integral_neg,ay,f3,
    (show Even (j+j) from⟨j,rfl⟩).neg_one_pow];push_cast;ring
  ·simp only[h,if_false]
   have ho:=kS.1 h
   rw[ho.neg_one_pow]
   obtain⟨j,rfl⟩:=ho
   rw[show(2*j+1)/2=j by omega,ay,
    aX ((f1 _).intervalIntegrable _ _) ((f1 _).intervalIntegrable _ _),f3,f3];push_cast;ring
 ·by_cases h:Even k
  ·simp only[h,if_true]
   obtain⟨j,rfl⟩:=h
   rw[show(j+j)/2=j by omega,gN,al (by have:=(fb j s hs).1;positivity)]
   have:=(fb j s hs).2;push_cast;nlinarith
  ·simp only[h,if_false]
   obtain⟨j,rfl⟩:=kS.1 h
   rw[show(2*j+1)/2=j by omega,al (by have:=(fb j s hs).1;have:=(fb (j+1) s hs).1;positivity)]
   have:=(fb j s hs).2;have:=(fb (j+1) s hs).2;push_cast at *;nlinarith[bZ (α:=ℝ) j]
end
section
open Complex Metric Set MeasureTheory Real InnerProductSpace Filter Topology ComplexConjugate Laplacian
open scoped ContDiff NNReal
section
variable{R:Room} {r:ℝ}
def bk (R:Room) (r:ℝ) (v x:ℂ) (k:ℕ):ℂ:=((r^k/k:ℝ):ℂ)*R.Fd k v x
lemma kf (h0:0<r) (h1:r<1) {x:ℂ} (hx:x∈R.D) (v:ℂ) :
  OS (λt=>fderiv ℝ (R.S r t) x v) (bk R r v x):=by
 refine⟨by simp[bk],?_,λt=>?_⟩
 ·refine(jO h0 h1 hx v).congr λk=>?_
  rw[bk,aw,dv,ad,al (me h0 k).1]
 ·refine HasSum.cv (pE h0 h1 t hx v) (λk=>?_) rfl
  have:ex (-(k*t))*bk R r v x k=((r^k/k:ℝ):ℂ)*(ex (-(k*t))*R.Fd k v x):=by rw[bk];ring
  rw[this,cD];ring
def mk (z v:ℂ) (k:ℕ):ℂ:=if k=0 then 0 else z^(k-1)*v
lemma nl {z:ℂ} (hz:‖z‖<1) (t:ℝ) (v:ℂ):fderiv ℝ (sg t) z v=(v/(z-ex t)).im:=by
 rw[(fQ hz t).fderiv]
 simp only[cn,fM]
 congr 1
 simp;ring
lemma mn {z:ℂ} (hz:‖z‖<1) (v:ℂ):OS (λt=>fderiv ℝ (sg t) z v) (mk z v):=by
 have hsum:Summable λk=>‖mk z v k‖:=by
  refine(d6 1).1 ?_
  have:(λk=>‖mk z v (k+1)‖)=λk=>‖z‖^k*‖v‖:=by funext k;simp[mk]
  rw[this]
  exact(eJ (ah _) hz).mul_right _
 refine⟨by simp[mk],hsum,λt=>?_⟩
 have hw:‖z*ex (-t)‖<1:=by rw[aw,cs,bf];exact hz
 have h1:=((mB hw).mul_left (ex (-t)*v)).mapL imCLM
 have h2:HasSum (λk:ℕ=>-(ex (-((k+1:ℕ)*t))*mk z v (k+1)).im) (fderiv ℝ (sg t) z v):=by
  refine HasSum.cv h1.neg (λk=>?_) ?_
  ·simp only[fM]
   congr 2
   have:ex (-((k+1:ℕ)*t))=ex (-t)*ex (-t)^k:=by rw[<-pow_succ',m8];congr 1;ring
   rw[this,mk,gj (Nat.succ_ne_zero k),dR,go];ring
  ·rw[nl hz,fM,<-neg_im]
   congr 1
   have e1:=c6 hz t
   have e2:z-ex t≠0:=λh=>by rw[dD.1 h,cs] at hz;exact kY _ hz
   rw[<-pj,<-neg_div,pk e2 e1]
   linear_combination (-v)*kD t
 have h3:=(hasSum_nat_add_iff (f:=λk:ℕ=>-(ex (-(k*t))*mk z v k).im) 1).1 h2
 refine HasSum.cv h3 (λk=>rfl) ?_
 simp[mk]
lemma rN (h0:0<r) (h1:r<1):∃L > 0,∀t t':ℝ,∀x∈closure R.D,|R.S r t x-R.S r t' x|<=L * |t-t'|:=by
 refine⟨1/(1-r),by
  have:0<1-r:=by linarith
  positivity,λt t'=>R.cmp (S_h h0 h1 t) (S_h h0 h1 t') λy hy=>?_⟩
 rw[S_w h0 h1 t hy,S_w h0 h1 t' hy]
 set z:ℂ:=r*R.g y
 have hz:‖z‖=r:=by simp only[z];rw[aw,R.g_norm hy,dv,ad,ax h0,bf]
 have e:∀u,sg u z=sg 0 (z*ex (-u)):=λu=>by
  have:ex (-0)=1:=by simp[ex]
  unfold sg;rw[this,bf]
 rw[e t,e t']
 have hin:∀u,z*ex (-u)∈closedBall (0:ℂ) r:=λu=>by rw[ep,aw,cs,hz,bf]
 have hb:=(fX (0:ℂ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le (f:=sg 0) (C:=1/(1-r))
  (λw hw=>(fQ (dl (ep.1 hw) h1) 0).hasFDerivWithinAt)
  (λw hw=>by
   have hw':‖w‖<=r:=ep.1 hw
   refine ContinuousLinearMap.opNorm_le_bound _ (by
    have:0<1-r:=by linarith
    positivity) λv=>?_
   rw[<-(fQ (dl hw' h1) 0).fderiv,nl (dl hw' h1),ad]
   refine(aN _).trans ?_
   rw[gx,div_eq_mul_one_div,bX]
   refine af ?_ (ah _)
   refine one_div_le_one_div_of_le (by linarith) ?_
   have:=norm_sub_norm_le (ex 0) w
   rw[cs,de] at this;linarith) (hin t') (hin t)
 rw[ad] at hb
 refine hb.trans (ab ?_ (by
  have:0<1-r:=by linarith
  positivity))
 rw[<-lY,aw,hz]
 have:‖ex (-t)-ex (-t')‖<=|t-t'|:=by
  have h:=Real.norm_exp_I_mul_ofReal_sub_one_le (x:=-t+t')
  have e:ex (-t)-ex (-t')=ex (-t')*(Complex.exp (I*((-t+t':ℝ):ℂ))-1):=by
   have:Complex.exp (I*((-t+t':ℝ):ℂ))=ex (-t+t'):=by rw[ex,bX]
   rw[this,lY,<-eG];congr 2<;>ring_nf
  rw[e,aw,cs,bz]
  refine h.trans (cO ?_)
  rw[ad,show -t+t' = -(t-t') by ring,gN]
 calc
  r*‖ex (-t)-ex (-t')‖<=1 * |t-t'|:=aV h1.le this (ah _) aW
  _=_:=bz _
lemma qo (h0:0<r) (h1:r<1) (v:ℂ) :
  ContinuousOn (λp:ℝ× ℂ=>fderiv ℝ (R.S r p.1) p.2 v) (univ ×ˢ R.D):=by
 rintro⟨t0,x0⟩ ⟨-,hx0⟩
 refine f8 ?_
 obtain⟨L,hL,hl⟩:=rN (R:=R) h0 h1
 obtain⟨δ,hδ,hb⟩:=R.ball_in hx0
 have key:∀t,∀x∈ball x0 δ,|fderiv ℝ (R.S r t) x v-fderiv ℝ (R.S r t0) x v|<=16*(L * |t-t0|)/δ*‖v‖:=by
  intro t x hx
  have hb':ball x δ⊆R.D:=λy hy=>hb (by
   rw[bV] at *;linarith[ll y x x0])
  have hh:HarmonicContOnCl (λy=>R.S r t y-R.S r t0 y) R.D:=(S_h h0 h1 t).sub (S_h h0 h1 t0)
  have fs:fderiv ℝ (λy=>R.S r t y-R.S r t0 y) x v=fderiv ℝ (R.S r t) x v-fderiv ℝ (R.S r t0) x v:=by rw[dQ (cdd (S_s h0 h1 t) x) (cdd (S_s h0 h1 t0) x),cF]
  rw[<-fs]
  refine es λε hε=>?_
  have hc:0<16/δ*‖v‖+1:=by positivity
  have:=je (M:=L * |t-t0| + ε/(16/δ*‖v‖+1)) hδ (by positivity) (hh.harmonicOnNhd.mono hb')
   (λy hy=>(hl t t0 y (ag (hb' hy))).trans (by linarith[show 0<ε/(16/δ*‖v‖+1) by positivity])) v
  refine this.trans ?_
  have e:16*(L * |t-t0| + ε/(16/δ*‖v‖+1))/δ*‖v‖ =
   16*(L * |t-t0|)/δ*‖v‖+ε*((16/δ*‖v‖)/(16/δ*‖v‖+1)):=by field_simp
  rw[e]
  have:(16/δ*‖v‖)/(16/δ*‖v‖+1)<=1:=by rw[fl hc];linarith
  nlinarith
 have c2:ContinuousAt (λp:ℝ× ℂ=>fderiv ℝ (R.S r t0) p.2 v) (t0,x0):=by
  have:Continuous λx=>fderiv ℝ (R.S r t0) x v:=
   ((S_s h0 h1 t0).continuous_fderiv (by simp)).clm_apply ai
  exact(this.comp ey).continuousAt
 have c1:Tendsto (λp:ℝ× ℂ=>fderiv ℝ (R.S r p.1) p.2 v-fderiv ℝ (R.S r t0) p.2 v) (𝓝 (t0,x0)) (𝓝 0):=by
  have c3:Tendsto (λp:ℝ× ℂ=>16*(L * |p.1-t0|)/δ*‖v‖) (𝓝 (t0,x0)) (𝓝 0):=by
   have:Continuous λp:ℝ× ℂ=>16*(L * |p.1-t0|)/δ*‖v‖:=by fun_prop
   have:=this.tendsto (t0,x0)
   simpa using this
  refine squeeze_zero_norm' ?_ c3
  have:∀ᶠ p:ℝ× ℂ in 𝓝 (t0,x0),p.2∈ball x0 δ:=ey.continuousAt.eventually (bm x0 hδ)
  filter_upwards[this] with p hp using key p.1 p.2 hp
 have:=c1.add c2
 simp only[km,eo] at this
 exact this
lemma c9 (u:ℂ->ℝ) (x:ℂ):‖gd u x‖^2=fderiv ℝ u x 1^2+fderiv ℝ u x I ^2:=by rw[<-ak,aH,gd];ring
lemma fd_c (u:ℂ->ℝ) (h:ContDiff ℝ ∞ u) (v:ℂ):Continuous λx=>fderiv ℝ u x v:=
 (h.continuous_fderiv (by simp)).clm_apply ai
lemma ik (R:Room):volume R.D < ⊤:=(iu ag).trans_lt R.cpt.measure_lt_top
lemma F_bd (R:Room):∃K≥(0:ℝ),∀x∈closure R.D,‖fderiv ℝ R.F x‖<=K:=by
 obtain⟨K,hK⟩:=R.cpt.exists_bound_of_continuousOn (f:=fderiv ℝ R.F) ((R.F_s.continuous_fderiv (by simp)).continuousOn)
 obtain⟨y,hy⟩:=R.conn.nonempty
 exact⟨K,(ah _).trans (hK y (ag hy)),hK⟩
lemma kF {u w:ℂ->ℝ} (hu:ContDiff ℝ ∞ u) (hh:HarmonicContOnCl u R.D) (hw:∀x∈closure R.D,ContDiffAt ℝ 1 w x)
  (hb:∀x∈frontier R.D,w x=u x) {K:ℝ} (hK:∀x∈closure R.D,∀v:ℂ,|fderiv ℝ w x v|<=K*‖v‖) :
  ∫x in R.D,‖gd u x‖^2<=2*K^2*volume.real R.D:=by
 refine(R.dirichlet_principle (λx _=>cdf2 hu x) hw (λx hx=>kw (hh.harmonicOnNhd x hx)) hb).trans ?_
 have:∫x in R.D,‖gd w x‖^2<=∫x in R.D,(2*K^2:ℝ):=by
  refine dq ?_ (dL (ik R).ne) R.op.measurableSet λx hx=>?_
  ·refine R.int_on (ContinuousOn.pow (ContinuousOn.norm λx hx=>?_) 2)
   have e:gd w=λx=>fderiv ℝ w x 1•(1:ℂ)+fderiv ℝ w x I•I:=funext (kz w)
   rw[e]
   exact(((bj (hw x hx) 1).smul bL).add
    ((bj (hw x hx) I).smul bL)).continuousWithinAt
  ·have a:=hK x (ag hx) 1;have b:=hK x (ag hx) I
   rw[gA,bf] at a;rw[norm_I,bf] at b
   rw[c9]
   have a':=sq_le_sq' (by linarith[(a9.1 a).1]) (a9.1 a).2
   have b':=sq_le_sq' (by linarith[(a9.1 b).1]) (a9.1 b).2
   linarith
 refine this.trans (cO ?_)
 rw[bD,ap,bX]
lemma pF (h0:0<r) (h1:r<1):∃C,∀t,∫x in R.D,‖gd (R.S r t) x‖^2<=C:=by
 obtain⟨K,hK0,hK⟩:=F_bd R
 refine⟨2*(1/(1-r)*K)^2*volume.real R.D,λt=>?_⟩
 have hlt:∀x∈closure R.D,‖(r:ℂ)*R.F x‖<=r:=λx hx=>by
  rw[aw,dv,ad,ax h0]
  exact bK h0.le (R.F_le hx)
 have hd:∀x∈closure R.D,HasFDerivAt (λx=>sg t (r*R.F x))
   ((fderiv ℝ (sg t) (r*R.F x)).comp ((r:ℂ)•fderiv ℝ R.F x)) x:=λx hx=>
  HasFDerivAt.comp (g:=sg t) (f:=λx=>(r:ℂ)*R.F x) x
   ((gw ((hlt x hx).trans_lt h1) t).differentiableAt.hasFDerivAt) ((cdd R.F_s x).hasFDerivAt.const_smul (r:ℂ))
 refine kF (S_s h0 h1 t) (S_h h0 h1 t) (w:=λx=>sg t (r*R.F x)) (λx hx=>?_) (λx hx=>?_) λx hx v=>?_
 ·exact(gw ((hlt x hx).trans_lt h1) t).contDiffAt.comp (f:=λx:ℂ=>(r:ℂ)*R.F x) x
   (bd.mul (R.F_s.contDiffAt.of_le (by simp)))
 ·rw[S_w h0 h1 t hx,R.F_w hx]
 ·have h1r:0<1-r:=by linarith
  rw[(hd x hx).fderiv,cn,nl ((hlt x hx).trans_lt h1)]
  refine(aN _).trans ?_
  rw[gx]
  have a:‖((r:ℂ)•fderiv ℝ R.F x) v‖<=K*‖v‖:=by
   rw[aF,ap,aw,dv,ad,ax h0]
   calc
    _<=1*(‖fderiv ℝ R.F x‖*‖v‖):=aV h1.le (eF _ _) (ah _) aW
    _<=_:=by rw[bz];exact af (hK x hx) (ah _)
  have b:1-r<=‖(r:ℂ)*R.F x-ex t‖:=by
   have:=norm_sub_norm_le (ex t) ((r:ℂ)*R.F x)
   rw[cs,de] at this;linarith[hlt x hx]
  calc
   _<=K*‖v‖/(1-r):=by gcongr
   _=_:=by ring
lemma kV (R:Room):∃C,∀k:ℕ,∫x in R.D,(‖gd (R.A k) x‖^2+‖gd (R.B k) x‖^2)<=C*(k:ℝ)^2:=by
 obtain⟨K,hK0,hK⟩:=F_bd R
 refine⟨4*K^2*volume.real R.D,λk=>?_⟩
 have hd:∀x,HasFDerivAt (λx=>R.F x^k) ((k*R.F x^(k-1))•fderiv ℝ R.F x) x:=λx=>by
  have:=(cdd R.F_s x).hasFDerivAt.pow k
  refine this.congr_fderiv ?_
  ext<;>simp
 have hb:∀x∈closure R.D,∀v:ℂ,‖((k*R.F x^(k-1))•fderiv ℝ R.F x) v‖<=k*K*‖v‖:=λx hx v=>by
  rw[aF,ap,aw,aw,kW,dM]
  have a:‖R.F x‖^(k-1)<=1:=lh (ah _) (R.F_le hx)
  have b:‖fderiv ℝ R.F x v‖<=K*‖v‖:=(eF _ _).trans (af (hK x hx) (ah _))
  calc
   _<=(k:ℝ)*1*(K*‖v‖):=by gcongr
   _=_:=by ring
 have sm:∀x,ContDiffAt ℝ 1 (λx=>R.F x^k) x:=λx=>(R.F_s.contDiffAt.of_le (by simp)).pow k
 have p1:=kF (R.A_s k) (R.A_h k) (w:=λx=>(R.F x^k).re) (K:=k*K)
  (λx hx=>reCLM.contDiff.contDiffAt.comp x (sm x)) (λx hx=>by rw[R.A_w k hx,R.F_w hx]) λx hx v=>by
   have:=(reCLM.hasFDerivAt.comp x (hd x)).fderiv
   have e:fderiv ℝ (λx=>(R.F x^k).re) x=_:=this
   rw[e];exact(aM _).trans (hb x hx v)
 have p2:=kF (R.B_s k) (R.B_h k) (w:=λx=>(R.F x^k).im) (K:=k*K)
  (λx hx=>imCLM.contDiff.contDiffAt.comp x (sm x)) (λx hx=>by rw[R.B_w k hx,R.F_w hx]) λx hx v=>by
   have:=(imCLM.hasFDerivAt.comp x (hd x)).fderiv
   have e:fderiv ℝ (λx=>(R.F x^k).im) x=_:=this
   rw[e];exact(aN _).trans (hb x hx v)
 have ci:∀u:ℂ->ℝ,ContDiff ℝ ∞ u->IntegrableOn (λx=>‖gd u x‖^2) R.D:=λu hu=>by
  simp only[c9]
  exact R.int_on (((fd_c u hu 1).pow 2).add ((fd_c u hu I).pow 2)).continuousOn
 rw[aY (ci _ (R.A_s k)) (ci _ (R.B_s k))]
 refine(g0 p1 p2).trans (cO (by ring))
def p1 (R:Room) (r s a:ℝ) (y:ℂ):ℝ:=s/2+(R.S r (a+s) y-R.S r a y)
def p2 (R:Room) (r s a:ℝ) (y:ℂ):ℝ:=(π-s)/2+(R.S r (a+π) y-R.S r (a+s) y)
def p3 (R:Room) (r s a:ℝ) (y:ℂ):ℝ:=s/2+(R.S r (a+π+s) y-R.S r (a+π) y)
def p4 (R:Room) (r s a:ℝ) (y:ℂ):ℝ:=(π-s)/2+(R.S r a y-R.S r (a+π+s) y)
def Dv (R:Room) (r:ℝ) (v y:ℂ) (t:ℝ):ℝ:=fderiv ℝ (R.S r t) y v
lemma pw1 (h0:0<r) (h1:r<1) (s a:ℝ) {y:ℂ} (hy:y∈frontier R.D):p1 R r s a y=aa a (a+s) (r*R.g y):=by unfold p1 aa;rw[S_w h0 h1 _ hy,S_w h0 h1 _ hy];ring
lemma pw2 (h0:0<r) (h1:r<1) (s a:ℝ) {y:ℂ} (hy:y∈frontier R.D):p2 R r s a y=aa (a+s) (a+π) (r*R.g y):=by unfold p2 aa;rw[S_w h0 h1 _ hy,S_w h0 h1 _ hy];ring
lemma pw3 (h0:0<r) (h1:r<1) (s a:ℝ) {y:ℂ} (hy:y∈frontier R.D):p3 R r s a y=aa (a+π) (a+π+s) (r*R.g y):=by unfold p3 aa;rw[S_w h0 h1 _ hy,S_w h0 h1 _ hy];ring
lemma pw4 (h0:0<r) (h1:r<1) (s a:ℝ) {y:ℂ} (hy:y∈frontier R.D):p4 R r s a y=aa (a+π+s) (a+2*π) (r*R.g y):=by unfold p4 aa;rw[S_w h0 h1 _ hy,S_w h0 h1 _ hy,lS];ring
lemma ps (h0:0<r) (h1:r<1) (c t t':ℝ) :
  ContDiff ℝ ∞ (λy=>c+(R.S r t y-R.S r t' y))/\HarmonicContOnCl (λy=>c+(R.S r t y-R.S r t' y)) R.D:=
 ⟨am.add ((S_s h0 h1 t).sub (S_s h0 h1 t')),bI.add ((S_h h0 h1 t).sub (S_h h0 h1 t'))⟩
lemma lg (h0:0<r) (h1:r<1) (c t t':ℝ) (y v:ℂ) :
  fderiv ℝ (λy=>c+(R.S r t y-R.S r t' y)) y v=Dv R r v y t-Dv R r v y t':=by
 have:=(((cdd (S_s (R:=R) h0 h1 t) y).hasFDerivAt.fun_sub (cdd (S_s (R:=R) h0 h1 t') y).hasFDerivAt).const_add c).fderiv
 rw[this];rfl
lemma U_fd (h0:0<r) (h1:r<1) (s a:ℝ) (y v:ℂ) :
  fderiv ℝ (λz=>p1 R r s a z-p3 R r s a z) y v=dU (Dv R r v y) s a:=by
 have:=dQ (𝕜:=ℝ) (cdd (ps (R:=R) h0 h1 (s/2) (a+s) a).1 y) (cdd (ps (R:=R) h0 h1 (s/2) (a+π+s) (a+π)).1 y)
 have e:fderiv ℝ (λz=>p1 R r s a z-p3 R r s a z) y=_:=this
 rw[e,cF,lg h0 h1,lg h0 h1];rfl
lemma V_fd (h0:0<r) (h1:r<1) (s a:ℝ) (y v:ℂ) :
  fderiv ℝ (λz=>p2 R r s a z-p4 R r s a z) y v=dV (Dv R r v y) s a:=by
 have:=dQ (𝕜:=ℝ) (cdd (ps (R:=R) h0 h1 ((π-s)/2) (a+π) (a+s)).1 y) (cdd (ps (R:=R) h0 h1 ((π-s)/2) a (a+π+s)).1 y)
 have e:fderiv ℝ (λz=>p2 R r s a z-p4 R r s a z) y=_:=this
 rw[e,cF,lg h0 h1,lg h0 h1];rfl
lemma T_fd (h0:0<r) (h1:r<1) (s a:ℝ) (y v:ℂ) :
  fderiv ℝ (λz=>p1 R r s a z+p3 R r s a z) y v=dT (Dv R r v y) s a:=by
 have:=kA (𝕜:=ℝ) (cdd (ps (R:=R) h0 h1 (s/2) (a+s) a).1 y) (cdd (ps (R:=R) h0 h1 (s/2) (a+π+s) (a+π)).1 y)
 have e:fderiv ℝ (λz=>p1 R r s a z+p3 R r s a z) y=_:=this
 rw[e,cG,lg h0 h1,lg h0 h1];rfl
def EF (D1 DI:ℝ->ℝ) (s a:ℝ):ℝ:=
 ((1-Real.sin (s/2)^2)*dU D1 s a^2+Real.sin (s/2)^2*dV D1 s a^2-dT D1 s a^2) +
 ((1-Real.sin (s/2)^2)*dU DI s a^2+Real.sin (s/2)^2*dV DI s a^2-dT DI s a^2)
def JF (D1 DI:ℝ->ℝ) (s a:ℝ):ℝ:=dU D1 s a*dV DI s a-dU DI s a*dV D1 s a
def Dm (v z:ℂ) (t:ℝ):ℝ:=fderiv ℝ (sg t) z v
lemma lm {z:ℂ} (hz:‖z‖<1) (s t:ℝ) (v:ℂ):fderiv ℝ (aa s t) z v=Dm v z t-Dm v z s:=by
 have:=(((fQ hz t).differentiableAt.hasFDerivAt.const_add ((t-s)/2)).fun_sub (fQ hz s).differentiableAt.hasFDerivAt).fderiv
 have e:fderiv ℝ (aa s t) z=_:=this
 rw[e];rfl
lemma fw {z:ℂ} (hz:‖z‖<1) (s t:ℝ):DifferentiableAt ℝ (aa s t) z:=
 HasFDerivAt.differentiableAt (fZ hz s t)
lemma ru (v z:ℂ) (t:ℝ):Dm v z (t+2*π)=Dm v z t:=by unfold Dm;rw[show sg (t+2*π)=sg t from funext (lS t)]
lemma rD {z:ℂ} (hz:‖z‖<1) (a s:ℝ) (v:ℂ):fderiv ℝ (mU a s) z v=dU (Dm v z) s a:=by
 have:=dQ (𝕜:=ℝ) (fw hz a (a+s)) (fw hz (a+π) (a+π+s))
 have e:fderiv ℝ (mU a s) z=_:=this
 rw[e,cF,lm hz,lm hz];rfl
lemma rC {z:ℂ} (hz:‖z‖<1) (a s:ℝ) (v:ℂ):fderiv ℝ (mV a s) z v=dV (Dm v z) s a:=by
 have:=dQ (𝕜:=ℝ) (fw hz (a+s) (a+π)) (fw hz (a+π+s) (a+2*π))
 have e:fderiv ℝ (mV a s) z=_:=this
 rw[e,cF,lm hz,lm hz,ru];rfl
lemma rE {z:ℂ} (hz:‖z‖<1) (a s:ℝ) (v:ℂ):fderiv ℝ (mT a s) z v=dT (Dm v z) s a:=by
 have:=kA (𝕜:=ℝ) (fw hz a (a+s)) (fw hz (a+π) (a+π+s))
 have e:fderiv ℝ (mT a s) z=_:=this
 rw[e,cG,lm hz,lm hz];rfl
lemma qZ {z:ℂ} (hz:‖z‖<1) (a:ℝ) {s:ℝ} (hs0:0<s) (hs1:s<π) :
  2*(om (Real.sin (s/2)^2) (mU a s z,mV a s z)*jac (mU a s) (mV a s) z)=EF (Dm 1 z) (Dm I z) s a:=by
 rw[rz hz a hs0 hs1,c9,c9,c9]
 simp only[rD hz,rC hz,rE hz];unfold EF;ring
lemma oX {u v:ℂ->ℝ} {G:ℂ->ℂ} {y:ℂ} (hu:DifferentiableAt ℝ u (G y)) (hv:DifferentiableAt ℝ v (G y))
  (hG:DifferentiableAt ℝ G y):jac (λz=>u (G z)) (λz=>v (G z)) y =
   jac u v (G y)*jac (λz=>(G z).re) (λz=>(G z).im) y:=by
 have cu:=(hu.hasFDerivAt.comp y hG.hasFDerivAt).fderiv
 have cv:=(hv.hasFDerivAt.comp y hG.hasFDerivAt).fderiv
 have cr:=(reCLM.hasFDerivAt.comp y hG.hasFDerivAt).fderiv
 have ci:=(imCLM.hasFDerivAt.comp y hG.hasFDerivAt).fderiv
 have eu:fderiv ℝ (λz=>u (G z)) y=_:=cu
 have ev:fderiv ℝ (λz=>v (G z)) y=_:=cv
 have er:fderiv ℝ (λz=>(G z).re) y=_:=cr
 have ei:fderiv ℝ (λz=>(G z).im) y=_:=ci
 unfold jac
 rw[eu,ev,er,ei]
 simp only[cn,ki,fM]
 rw[eT (fderiv ℝ u (G y)),eT (fderiv ℝ v (G y)),eT (fderiv ℝ u (G y)) (fderiv ℝ G y I),eT (fderiv ℝ v (G y)) (fderiv ℝ G y 1)]
 ring
def JJ (R:Room) (y:ℂ):ℝ:=jac (R.A 1) (R.B 1) y
lemma gf (R:Room):Continuous (JJ R):=
 ((fd_c _ (R.A_s 1) 1).mul (fd_c _ (R.B_s 1) I)).sub ((fd_c _ (R.A_s 1) I).mul (fd_c _ (R.B_s 1) 1))
lemma qW (r:ℝ) (y:ℂ):jac (λz=>((r:ℂ)*R.F z).re) (λz=>((r:ℂ)*R.F z).im) y=r^2*JJ R y:=by
 have e1:(λz=>((r:ℂ)*R.F z).re)=λz=>r*R.A 1 z:=by funext z;rw[iq];simp[Room.F]
 have e2:(λz=>((r:ℂ)*R.F z).im)=λz=>r*R.B 1 z:=by funext z;rw[cD];simp[Room.F]
 rw[e1,e2]
 unfold JJ jac
 rw[ew (cdd (R.A_s 1) y),ew (cdd (R.B_s 1) y)]
 simp;ring
lemma jb (h0:0<r) (h1:r<1) {y:ℂ} (hy:y∈closure R.D):‖(r:ℂ)*R.F y‖<1:=lf h0 h1 (R.F_le hy)
lemma py (h0:0<r) (h1:r<1) {s:ℝ} (hs0:0<s) (hs1:s<π) (a:ℝ) {K:Set ℂ} (hK:MeasurableSet K) (hKD:K⊆R.D)
  {c:ℝ} (hc:0<=c) (hcK:∀y∈K,c<=om (Real.sin (s/2)^2) (p1 R r s a y-p3 R r s a y,p2 R r s a y-p4 R r s a y)) :
  -(∫y in R.D,EF (Dm 1 (r*R.F y)) (Dm I (r*R.F y)) s a*(r^2*JJ R y))+4*c *∫y in K,JF (Dv R r 1 y) (Dv R r I y) s a <=
  ∫y in R.D,EF (Dv R r 1 y) (Dv R r I y) s a:=by
 obtain⟨-,-,x0,x1⟩:=sinx hs0 hs1
 set x:=Real.sin (s/2)^2 with hx
 have w:=λ(y:ℂ) (hy:y∈frontier R.D)=>mpos (lf h0 h1 (R.g_norm hy).le) a hs0 hs1
 have q1:=R.pos_ext (ps (R:=R) h0 h1 (s/2) (a+s) a).2 (λy hy=>by have e:=pw1 h0 h1 s a hy;unfold p1 at e;rw[e];exact(w y hy).1)
 have q2:=R.pos_ext (ps (R:=R) h0 h1 ((π-s)/2) (a+π) (a+s)).2 (λy hy=>by have e:=pw2 h0 h1 s a hy;unfold p2 at e;rw[e];exact(w y hy).2.1)
 have q3:=R.pos_ext (ps (R:=R) h0 h1 (s/2) (a+π+s) (a+π)).2 (λy hy=>by have e:=pw3 h0 h1 s a hy;unfold p3 at e;rw[e];exact(w y hy).2.2.1)
 have q4:=R.pos_ext (ps (R:=R) h0 h1 ((π-s)/2) a (a+π+s)).2 (λy hy=>by have e:=pw4 h0 h1 s a hy;unfold p4 at e;rw[e];exact(w y hy).2.2.2)
 have hsum:∀y,p1 R r s a y+p2 R r s a y+p3 R r s a y+p4 R r s a y=π:=λy=>by unfold p1 p2 p3 p4;ring
 have sm:=λc t t' (y:ℂ)=>cdf2 (ps (R:=R) h0 h1 c t t').1 y
 have hrF:ContDiff ℝ ∞ λy=>(r:ℂ)*R.F y:=am.mul R.F_s
 have aas:∀{z:ℂ},‖z‖<1->∀s t,AnalyticAt ℝ (aa s t) z:=λhz s t=>
  (bC.add (gw hz t)).sub (gw hz s)
 have key:=R.one_arc x0 x1 (a1:=p1 R r s a) (a2:=p2 R r s a) (a3:=p3 R r s a) (a4:=p4 R r s a)
  (Q1:=λy=>mU a s (r*R.F y)) (Q2:=λy=>mV a s (r*R.F y))
  (λy _=>sm _ _ _ y) (λy _=>sm _ _ _ y) (λy _=>sm _ _ _ y) (λy _=>sm _ _ _ y)
  (λy hy=>((aas (jb h0 h1 hy) _ _).sub (aas (jb h0 h1 hy) _ _)).contDiffAt.comp (f:=λy=>(r:ℂ)*R.F y) y ((fY.1 hrF 2).contDiffAt))
  (λy hy=>((aas (jb h0 h1 hy) _ _).sub (aas (jb h0 h1 hy) _ _)).contDiffAt.comp (f:=λy=>(r:ℂ)*R.F y) y ((fY.1 hrF 2).contDiffAt))
  (λy hy=>kw (((ps (R:=R) h0 h1 (s/2) (a+s) a).2.add (ps (R:=R) h0 h1 (s/2) (a+π+s) (a+π)).2).harmonicOnNhd y hy))
  q1 q2 q3 q4 (λy _=>hsum y)
  (λy hy=>by rw[pw1 h0 h1 s a hy,pw2 h0 h1 s a hy,pw3 h0 h1 s a hy,pw4 h0 h1 s a hy];exact pC (lf h0 h1 (R.g_norm hy).le) a s)
  (λy hy=>by rw[pw1 h0 h1 s a hy,pw3 h0 h1 s a hy,R.F_w hy];rfl)
  (λy hy=>by rw[pw2 h0 h1 s a hy,pw4 h0 h1 s a hy,R.F_w hy];rfl)
  (λy hy=>by
   have hz:=jb h0 h1 hy
   obtain⟨m1,m2,m3,m4⟩:=mpos hz a hs0 hs1
   have m5:=pz ((r:ℂ)*R.F y) a s
   unfold mU mV
   rcases qM (aa a (a+s) (r*R.F y)-aa (a+π) (a+π+s) (r*R.F y)) with h | h <;>
   rcases qM (aa (a+s) (a+π) (r*R.F y)-aa (a+π+s) (a+2*π) (r*R.F y)) with h' | h'<;>linarith)
 have cU:ContDiff ℝ ∞ (λz=>p1 R r s a z-p3 R r s a z):=(ps h0 h1 _ _ _).1.sub (ps h0 h1 _ _ _).1
 have cV:ContDiff ℝ ∞ (λz=>p2 R r s a z-p4 R r s a z):=(ps h0 h1 _ _ _).1.sub (ps h0 h1 _ _ _).1
 have cT:ContDiff ℝ ∞ (λz=>p1 R r s a z+p3 R r s a z):=(ps h0 h1 _ _ _).1.add (ps h0 h1 _ _ _).1
 have ci:∀u:ℂ->ℝ,ContDiff ℝ ∞ u->IntegrableOn (λx=>‖gd u x‖^2) R.D:=λu hu=>by
  simp only[c9]
  exact R.int_on (((fd_c u hu 1).pow 2).add ((fd_c u hu I).pow 2)).continuousOn
 have r1:∫y in R.D,EF (Dv R r 1 y) (Dv R r I y) s a =
   (1-x)*(∫y in R.D,‖gd (λz=>p1 R r s a z-p3 R r s a z) y‖^2)+x*(∫y in R.D,‖gd (λz=>p2 R r s a z-p4 R r s a z) y‖^2)
   -∫y in R.D,‖gd (λz=>p1 R r s a z+p3 R r s a z) y‖^2:=by
  rw[<-aj,<-aj]
  refine jo ?_ ((eh (((ci _ cU).const_mul (1-x)).add ((ci _ cV).const_mul x)) (ci _ cT)).trans
   (congrArg₂ _ (aY ((ci _ cU).const_mul (1-x)) ((ci _ cV).const_mul x)) rfl))
  refine cz (ac λy=>?_)
  simp only[Pi.add_apply,c9,U_fd h0 h1,V_fd h0 h1,T_fd h0 h1];unfold EF;ring
 have r2:2 *∫y in R.D,om x (mU a s (r*R.F y),mV a s (r*R.F y))*jac (λy=>mU a s (r*R.F y)) (λy=>mV a s (r*R.F y)) y =
   ∫y in R.D,EF (Dm 1 (r*R.F y)) (Dm I (r*R.F y)) s a*(r^2*JJ R y):=by
  rw[<-aj]
  refine bh R.op.measurableSet λy hy=>?_
  have hz:=jb h0 h1 (ag hy)
  have:=oX (u:=mU a s) (v:=mV a s) (G:=λy=>(r:ℂ)*R.F y) (y:=y)
   ((fw hz _ _).sub (fw hz _ _)) ((fw hz _ _).sub (fw hz _ _)) (cdd hrF y)
  rw[this,qW,<-qZ hz a hs0 hs1];ring
 have cJ:ContinuousOn (λy=>jac (λz=>p1 R r s a z-p3 R r s a z) (λz=>p2 R r s a z-p4 R r s a z) y) (closure R.D):=
  λy _=>(gV (cdf1 cU y) (cdf1 cV y)).continuousWithinAt
 have com:ContinuousOn (λy=>om x (p1 R r s a y-p3 R r s a y,p2 R r s a y-p4 R r s a y)) (closure R.D):=by
  intro y hy
  have fr:=four x0 x1 (q1 y hy) (q2 y hy) (q3 y hy) (q4 y hy) (hsum y)
  unfold om
  have c1:=cU.continuous;have c2:=cV.continuous
  refine f8 (ContinuousAt.div (by fun_prop) (by fun_prop) (gu.2 ?_).ne')
  have l1:=fr.2.1;have l2:=fr.2.2.1
  change -1<(1-x)*Real.cos (p1 R r s a y-p3 R r s a y)-x*Real.cos (p2 R r s a y-p4 R r s a y) at l1
  change(1-x)*Real.cos (p1 R r s a y-p3 R r s a y)-x*Real.cos (p2 R r s a y-p4 R r s a y)<1 at l2
  nlinarith
 have hom0:∀y∈closure R.D,0<=om x (p1 R r s a y-p3 R r s a y,p2 R r s a y-p4 R r s a y):=λy hy=>by
  have fr:=(four x0 x1 (q1 y hy) (q2 y hy) (q3 y hy) (q4 y hy) (hsum y)).1
  unfold om
  have:0<1-x:=by linarith
  exact gX (bW (by positivity) fr.le) (Real.sqrt_nonneg _)
 have ig:IntegrableOn (λy=>om x (p1 R r s a y-p3 R r s a y,p2 R r s a y-p4 R r s a y) *
   max (jac (λz=>p1 R r s a z-p3 R r s a z) (λz=>p2 R r s a z-p4 R r s a z) y) 0) R.D:=
  R.int_on (com.mul (cJ.sup aA))
 have r3:c *∫y in K,JF (Dv R r 1 y) (Dv R r I y) s a<=∫y in R.D,om x (p1 R r s a y-p3 R r s a y,p2 R r s a y-p4 R r s a y) *
   max (jac (λz=>p1 R r s a z-p3 R r s a z) (λz=>p2 R r s a z-p4 R r s a z) y) 0:=by
  refine dm ?_ (jD ig ?_ (ac hKD))
  ·rw[<-aj]
   have e:∀y,JF (Dv R r 1 y) (Dv R r I y) s a=jac (λz=>p1 R r s a z-p3 R r s a z) (λz=>p2 R r s a z-p4 R r s a z) y:=λy=>by unfold JF jac;rw[U_fd h0 h1,U_fd h0 h1,V_fd h0 h1,V_fd h0 h1]
   simp only[e]
   refine dq (((R.int_on cJ).mono_set hKD).const_mul c) (ig.mono_set hKD) hK λy hy=>?_
   calc
    _<=c*max (jac (λz=>p1 R r s a z-p3 R r s a z) (λz=>p2 R r s a z-p4 R r s a z) y) 0:=
     ab (cP _ _) hc
    _<=_:=af (hcK y hy) (cW _ _)
  ·refine(eA R.op.measurableSet).2 (ac λy hy=>?_)
   exact bW (hom0 y (ag hy)) (cW _ _)
 rw[r2,<-r1] at key
 linarith
def ck (r:ℝ) (k:ℕ):ℝ:=r^k/k
def Lam (R:Room) (k:ℕ):ℝ:=∫x in R.D,(‖gd (R.A k) x‖^2+‖gd (R.B k) x‖^2)
def mm (R:Room) (r:ℝ) (k:ℕ):ℝ:=∫x in R.D,normSq (r*R.F x)^(k-1)*(r^2*JJ R x)
def jj (R:Room) (K:Set ℂ) (k:ℕ):ℝ:=∫x in K,jac (R.A k) (R.B k) x
def SQ (R:Room) (r s a:ℝ) (y:ℂ):ℝ:=
 ‖gd (R.S r a) y‖^2+‖gd (R.S r (a+s)) y‖^2+‖gd (R.S r (a+π)) y‖^2+‖gd (R.S r (a+π+s)) y‖^2
lemma rn {x a b c d a' b' c' d':ℝ} (h0:0<=x) (h1:x<=1) :
  |((1-x)*(b-a-(d-c))^2+x*(c-b-(a-d))^2-(b-a+(d-c))^2) +
   ((1-x)*(b'-a'-(d'-c'))^2+x*(c'-b'-(a'-d'))^2-(b'-a'+(d'-c'))^2)| <=
  8*((a^2+a'^2)+(b^2+b'^2)+(c^2+c'^2)+(d^2+d'^2)):=by
 have key:∀a b c d:ℝ,(a+b+c+d)^2<=4*(a^2+b^2+c^2+d^2):=λa b c d=>by nlinarith[ao (a-b),ao (a-c),ao (a-d),ao (b-c),ao (b-d),ao (c-d)]
 have k:∀a b c d:ℝ,0<=(1-x)*(b-a-(d-c))^2+x*(c-b-(a-d))^2 /\
   (1-x)*(b-a-(d-c))^2+x*(c-b-(a-d))^2<=4*(a^2+b^2+c^2+d^2) /\
   (b-a+(d-c))^2<=4*(a^2+b^2+c^2+d^2):=λa b c d=>by
  have e1:=key (-a) b c (-d);have e2:=key (-a) (-b) c d;have e3:=key (-a) b (-c) d
  have hx:0<=1-x:=by linarith
  refine⟨by positivity,?_,by nlinarith⟩
  have f1:(b-a-(d-c))^2<=4*(a^2+b^2+c^2+d^2):=by nlinarith
  have f2:(c-b-(a-d))^2<=4*(a^2+b^2+c^2+d^2):=by nlinarith
  nlinarith[ab f1 hx,ab f2 h0]
 obtain⟨p1,p2,p3⟩:=k a b c d
 obtain⟨q1,q2,q3⟩:=k a' b' c' d'
 rw[a9]
 constructor<;>nlinarith[ao (b-a+(d-c)),ao (b'-a'+(d'-c'))]
lemma rm {a b c d a' b' c' d':ℝ} :
  |(b-a-(d-c))*(c'-b'-(a'-d'))-(b'-a'-(d'-c'))*(c-b-(a-d))| <=
  8*((a^2+a'^2)+(b^2+b'^2)+(c^2+c'^2)+(d^2+d'^2)):=by
 have key:∀a b c d:ℝ,(a+b+c+d)^2<=4*(a^2+b^2+c^2+d^2):=λa b c d=>by nlinarith[ao (a-b),ao (a-c),ao (a-d),ao (b-c),ao (b-d),ao (c-d)]
 have f1:(b-a-(d-c))^2<=4*(a^2+b^2+c^2+d^2):=by nlinarith[key (-a) b c (-d)]
 have f2:(c-b-(a-d))^2<=4*(a^2+b^2+c^2+d^2):=by nlinarith[key (-a) (-b) c d]
 have g1:(b'-a'-(d'-c'))^2<=4*(a'^2+b'^2+c'^2+d'^2):=by nlinarith[key (-a') b' c' (-d')]
 have g2:(c'-b'-(a'-d'))^2<=4*(a'^2+b'^2+c'^2+d'^2):=by nlinarith[key (-a') (-b') c' d']
 generalize (b-a-(d-c))=p at *
 generalize (c-b-(a-d))=q at *
 generalize (b'-a'-(d'-c'))=p' at *
 generalize (c'-b'-(a'-d'))=q' at *
 rw[a9]
 constructor<;>nlinarith[ao (p+q'),ao (p-q'),ao (p'+q),ao (p'-q)]
lemma rS {s a:ℝ} (y:ℂ):|EF (Dv R r 1 y) (Dv R r I y) s a|<=8*SQ R r s a y:=by
 unfold SQ;simp only[c9]
 exact rn (ao _) (Real.sin_sq_le_one _)
lemma rR {s a:ℝ} (y:ℂ):|JF (Dv R r 1 y) (Dv R r I y) s a|<=8*SQ R r s a y:=by
 unfold SQ;simp only[c9]
 exact rm
def AA:Measure ℝ:=volume.restrict (Ioc 0 (2*π))
instance:IsFiniteMeasure AA:=by unfold AA;infer_instance
lemma mQ (f:ℝ->ℝ):∫a in(0:ℝ)..2*π,f a =∫a,f a∂AA:=
 f6 (by positivity)
lemma iP {f:ℝ× ℂ->ℝ} (hf:ContinuousOn f (univ ×ˢ R.D)):AEStronglyMeasurable f (AA.prod (volume.restrict R.D)):=by
 have h:=hf.aestronglyMeasurable (μ:=AA.prod volume) (hI.prod R.op.measurableSet)
 rwa [<-Measure.prod_restrict,Measure.restrict_univ] at h
lemma Dv_c (h0:0<r) (h1:r<1) (v:ℂ) (c:ℝ):ContinuousOn (λp:ℝ× ℂ=>Dv R r v p.2 (p.1+c)) (univ ×ˢ R.D):=
 (qo h0 h1 v).comp (f:=λp:ℝ× ℂ=>(p.1+c,p.2)) (by fun_prop) λp hp=>⟨mem_univ _,hp.2⟩
lemma j6 (h0:0<r) (h1:r<1) (c:ℝ):Integrable (λp:ℝ× ℂ=>‖gd (R.S r (p.1+c)) p.2‖^2) (AA.prod (volume.restrict R.D)):=by
 obtain⟨C,hC⟩:=pF (R:=R) h0 h1
 have hm:AEStronglyMeasurable (λp:ℝ× ℂ=>‖gd (R.S r (p.1+c)) p.2‖^2) (AA.prod (volume.restrict R.D)):=by
  refine iP ?_
  simp only[c9]
  exact((Dv_c h0 h1 1 c).pow 2).add ((Dv_c h0 h1 I c).pow 2)
 refine(integrable_prod_iff hm).2 ⟨ac λa=>?_,?_⟩
 ·simp only[c9]
  exact R.int_on (((fd_c _ (S_s h0 h1 _) 1).pow 2).add ((fd_c _ (S_s h0 h1 _) I).pow 2)).continuousOn
 ·refine Integrable.mono' (ce C) hm.norm.integral_prod_right' (ac λa=>?_)
  simp only[dM,gg]
  rw[ad,al (dw λ_=>by positivity)]
  exact hC _
lemma pG (h0:0<r) (h1:r<1) (s:ℝ):Integrable (λp:ℝ× ℂ=>8*SQ R r s p.1 p.2) (AA.prod (volume.restrict R.D)):=by
 refine jE ?_ 8
 have a:=j6 (R:=R) h0 h1 0
 simp only[bG] at a
 have b:=j6 (R:=R) h0 h1 (π+s)
 simp only[<-add_assoc] at b
 exact((a.add (j6 h0 h1 s)).add (j6 h0 h1 π)).add b
lemma dU_c {F:ℝ->ℂ->ℝ} {S:Set (ℝ× ℂ)} (h:∀c:ℝ,ContinuousOn (λp:ℝ× ℂ=>F (p.1+c) p.2) S) (s:ℝ) :
  ContinuousOn (λp:ℝ× ℂ=>dU (λt=>F t p.2) s p.1) S/\ContinuousOn (λp:ℝ× ℂ=>dV (λt=>F t p.2) s p.1) S /\
  ContinuousOn (λp:ℝ× ℂ=>dT (λt=>F t p.2) s p.1) S:=by
 have a:=h 0
 simp only[bG] at a
 have b:=h (π+s)
 simp only[<-add_assoc] at b
 exact⟨((h s).sub a).sub (b.sub (h π)),((h π).sub (h s)).sub (a.sub b),((h s).sub a).add (b.sub (h π))⟩
lemma EF_c {F G:ℝ->ℂ->ℝ} {S:Set (ℝ× ℂ)} (h:∀c:ℝ,ContinuousOn (λp:ℝ× ℂ=>F (p.1+c) p.2) S)
  (h':∀c:ℝ,ContinuousOn (λp:ℝ× ℂ=>G (p.1+c) p.2) S) (s:ℝ) :
  ContinuousOn (λp:ℝ× ℂ=>EF (λt=>F t p.2) (λt=>G t p.2) s p.1) S:=by
 obtain⟨a,b,c⟩:=dU_c h s
 obtain⟨a',b',c'⟩:=dU_c h' s
 unfold EF
 exact(((aA.mul (a.pow 2)).add (aA.mul (b.pow 2))).sub (c.pow 2)).add
  (((aA.mul (a'.pow 2)).add (aA.mul (b'.pow 2))).sub (c'.pow 2))
lemma pO (h0:0<r) (h1:r<1) (s:ℝ) :
  Integrable (λp:ℝ× ℂ=>EF (Dv R r 1 p.2) (Dv R r I p.2) s p.1) (AA.prod (volume.restrict R.D)):=
 (pG h0 h1 s).mono' (iP (EF_c (F:=λt y=>Dv R r 1 y t) (G:=λt y=>Dv R r I y t)
  (Dv_c h0 h1 1) (Dv_c h0 h1 I) s)) (ac λp=>rS p.2)
lemma pL (h0:0<r) (h1:r<1) (s:ℝ) :
  Integrable (λp:ℝ× ℂ=>JF (Dv R r 1 p.2) (Dv R r I p.2) s p.1) (AA.prod (volume.restrict R.D)):=by
 refine(pG h0 h1 s).mono' (iP ?_) (ac λp=>rR p.2)
 obtain⟨a,b,c⟩:=dU_c (F:=λt y=>Dv R r 1 y t) (Dv_c h0 h1 1) s
 obtain⟨a',b',c'⟩:=dU_c (F:=λt y=>Dv R r I y t) (Dv_c h0 h1 I) s
 exact(a.mul b').sub (a'.mul b)
lemma pI (h0:0<r) (h1:r<1) (s:ℝ) :
  Integrable (λp:ℝ× ℂ=>EF (Dm 1 (r*R.F p.2)) (Dm I (r*R.F p.2)) s p.1*(r^2*JJ R p.2)) (AA.prod (volume.restrict R.D)):=by
 have hc:∀v:ℂ,∀c:ℝ,ContinuousOn (λp:ℝ× ℂ=>Dm v (r*R.F p.2) (p.1+c)) (Icc 0 (2*π) ×ˢ closure R.D):=by
  intro v c
  have:ContinuousOn (λp:ℝ× ℂ=>(v/(r*R.F p.2-ex (p.1+c))).im) (Icc 0 (2*π) ×ˢ closure R.D):=by
   refine dG.comp_continuousOn (aA.div ?_ λp hp=>?_)
   ·have:=R.F_s.continuous
    unfold ex;fun_prop
   ·intro h
    have:=jb h0 h1 hp.2
    rw[dD.1 h,cs] at this;exact kY _ this
  exact this.congr λp hp=>nl (jb h0 h1 hp.2) _ _
 have h:=(EF_c (F:=λt y=>Dm 1 (r*R.F y) t) (G:=λt y=>Dm I (r*R.F y) t) (hc 1) (hc I) s).mul
  ((ai.mul ((gf R).comp ey)).continuousOn (f:=λp:ℝ× ℂ=>r^2*JJ R p.2))
 have h2:=h.integrableOn_compact (μ:=(volume:Measure ℝ).prod (volume:Measure ℂ)) (du.prod R.cpt)
 have h3:=h2.mono_set (t:=Icc 0 (2*π) ×ˢ closure R.D) (s:=Ioc 0 (2*π) ×ˢ R.D) (prod_mono cK ag)
 rw[IntegrableOn,<-Measure.prod_restrict] at h3
 exact h3
lemma qA (s:ℝ) (k:ℕ):|mu s k|<=16:=by
 have h:∀t,0<=Real.sin t^2/\Real.sin t^2<=1:=λt=>⟨ao _,Real.sin_sq_le_one t⟩
 rcases Nat.even_or_odd' k with⟨j,rfl | rfl⟩
 ·rw[nt,gN,al (by positivity)];linarith[(h (j*s)).2]
 ·rw[oJ,al (by positivity)];linarith[(h (j*s)).2,(h ((j+1:ℕ)*s)).2]
lemma rh (h0:0<r) (h1:r<1):Summable λk:ℕ=>r^k*(k:ℝ)^2:=by
 have:=aR 2 (r:=r) (by rwa [ad,ax h0])
 exact this.congr λk=>bX _ _
lemma ck_b (h0:0<r) (h1:r<1) (k:ℕ):0<=ck r k/\ck r k^2<=r^k:=by
 have a:0<=r^k:=by positivity
 have b:ck r k<=r^k:=by
  unfold ck
  rcases eH k with rfl | hk
  ·simp
  ·exact kG a (by exact_mod_cast hk)
 have c:0<=ck r k:=by unfold ck;positivity
 have d:r^k<=1:=lh h0.le h1.le
 exact⟨c,by nlinarith⟩
lemma lG (R:Room) (k:ℕ):IntegrableOn (λx=>‖gd (R.A k) x‖^2+‖gd (R.B k) x‖^2) R.D:=by
 simp only[c9]
 have:=fd_c _ (R.A_s k);have:=fd_c _ (R.B_s k)
 exact R.int_on (by fun_prop)
lemma gE (R:Room) (k:ℕ):0<=Lam R k:=dw λ_=>by positivity
lemma lP (h0:0<r) (h1:r<1):Summable λk=>ck r k^2*Lam R k:=by
 obtain⟨C,hC⟩:=kV R
 refine bw (λk=>bW (ao _) (gE R k)) (λk=>?_) ((rh h0 h1).mul_left C)
 have:=hC k
 calc
  _<=r^k*(C*(k:ℝ)^2):=aV (ck_b h0 h1 k).2 this (gE R k) (by positivity)
  _=_:=by ring
lemma rk (R:Room) (r:ℝ) (x:ℂ) (k:ℕ):normSq (bk R r 1 x k)+normSq (bk R r I x k) =
  ck r k^2*(‖gd (R.A k) x‖^2+‖gd (R.B k) x‖^2):=by
 rw[bk,bk,bQ,bQ,kX,c9,c9]
 have:∀a b:ℝ,normSq ((a:ℂ)+b*I)=a^2+b^2:=λa b=>by rw[eW]
 unfold Room.Fd ck;rw[this,this];ring
lemma rL (R:Room) (r:ℝ) (x:ℂ) (k:ℕ):(bk R r 1 x k*conj (bk R r I x k)).im = -(ck r k^2*jac (R.A k) (R.B k) x):=by
 unfold bk Room.Fd ck jac
 generalize r^k/(k:ℝ)=c
 simp[jI,mul_re]
 ring
lemma ser1 (h0:0<r) (h1:r<1) (s:ℝ):HasSum (λk=>π*(mu s k*(ck r k^2*Lam R k)))
  (∫a,(∫y in R.D,EF (Dv R r 1 y) (Dv R r I y) s a)∂AA):=by
 rw[iw (f:=λa y=>EF (Dv R r 1 y) (Dv R r I y) s a) (pO h0 h1 s)]
 have h:=b8 (μ:=volume.restrict R.D)
  (F:=λk y=>π*(mu s k*(ck r k^2*(‖gd (R.A k) y‖^2+‖gd (R.B k) y‖^2))))
  (λk=>(((lG R k).const_mul _).const_mul _).const_mul _) (by
   refine bw (λk=>dw λ_=>ah _) (λk=>?_) ((lP (R:=R) h0 h1).mul_left (π*16))
   have e:∀y,‖π*(mu s k*(ck r k^2*(‖gd (R.A k) y‖^2+‖gd (R.B k) y‖^2)))‖ =
     π * |mu s k| * ck r k^2*(‖gd (R.A k) y‖^2+‖gd (R.B k) y‖^2):=λy=>by
    rw[ad,aB,aB,ax cQ,
     al (a:=ck r k^2*(‖gd (R.A k) y‖^2+‖gd (R.B k) y‖^2)) (by positivity)];ring
   simp only[e]
   rw[aj]
   change _*Lam R k<=_
   have a:=qA s k
   have b:0<=π*(ck r k^2*Lam R k):=bW cQ.le (bW (ao _) (gE R k))
   nlinarith)
 refine HasSum.cv h (λk=>?_) (bh R.op.measurableSet λy hy=>?_)
 ·rw[aj,aj,aj];rfl
 ·have o1:=kf h0 h1 hy 1
  have o2:=kf h0 h1 hy I
  have e:=(o1.energy s).add (o2.energy s)
  rw[<-mQ]
  refine jo ?_ (HasSum.cv e (λk=>?_) rfl).tsum_eq.symm
  ·refine jo rfl (aX ?_ ?_)
   all_goals
    refine dn ?_ _ _
    have c1:=o1.cont;have c2:=o2.cont
    change Continuous (Dv R r 1 y) at c1;change Continuous (Dv R r I y) at c2
    unfold dU dV dT;fun_prop
  ·have:=rk R r y k
   linear_combination (-π*mu s k)*this
lemma q8 (z:ℂ) (k:ℕ):normSq (mk z 1 k)+normSq (mk z I k)=if k=0 then 0 else 2*normSq z^(k-1):=by
 unfold mk
 split_ifs
 ·simp
 ·rw[bQ,bQ,map_pow];simp;ring
lemma ns (h0:0<r) (h1:r<1) {y:ℂ} (hy:y∈closure R.D):normSq (r*R.F y)<=r^2:=by
 rw[ak,aw,dv,ad,ax h0,go]
 have:=R.F_le hy
 have:‖R.F y‖^2<=1:=lh (ah _) this
 nlinarith[ao r]
lemma pK (R:Room):∃C≥(0:ℝ),∀y∈closure R.D,|JJ R y|<=C:=by
 obtain⟨K,hK⟩:=R.cpt.exists_bound_of_continuousOn (gf R).continuousOn
 obtain⟨y,hy⟩:=R.conn.nonempty
 exact⟨K,(ah _).trans (hK y (ag hy)),hK⟩
lemma zk_c (R:Room) (r:ℝ) (k:ℕ):Continuous λy=>normSq (r*R.F y)^(k-1)*(r^2*JJ R y):=by
 have:=R.F_s.continuous;have:=gf R
 have:Continuous λy=>normSq (r*R.F y):=qu.comp (by fun_prop)
 fun_prop
lemma ser2 (h0:0<r) (h1:r<1) (s:ℝ):HasSum (λk=>π*(mu s k*(if k=0 then 0 else 2*mm R r k)))
  (∫a,(∫y in R.D,EF (Dm 1 (r*R.F y)) (Dm I (r*R.F y)) s a*(r^2*JJ R y))∂AA):=by
 rw[iw (f:=λa y=>EF (Dm 1 (r*R.F y)) (Dm I (r*R.F y)) s a*(r^2*JJ R y)) (pI h0 h1 s)]
 obtain⟨C,hC0,hC⟩:=pK R
 have hr2:r^2<1:=by nlinarith
 have h:=b8 (μ:=volume.restrict R.D)
  (F:=λk y=>π*(mu s k*(if k=0 then 0 else 2*(normSq (r*R.F y)^(k-1)*(r^2*JJ R y)))))
  (λk=>by
   refine jE (jE ?_ _) _
   split_ifs
   ·exact integrable_zero _ _ _
   ·exact(R.int_on (zk_c R r k).continuousOn).const_mul _) (by
   have hs:Summable λk:ℕ=>(π*16*2*C*volume.real R.D)*(r^2)^(k-1):=by
    refine iF _ ((d6 1).1 ?_)
    simpa using eJ (ao r) hr2
   refine bw (λk=>dw λ_=>ah _) (λk=>?_) hs
   have:=bM (μ:=volume) (s:=R.D) (ik R)
    (f:=λy=>‖π*(mu s k*(if k=0 then 0 else 2*(normSq (r*R.F y)^(k-1)*(r^2*JJ R y))))‖)
    (C:=(π*16*2*C)*(r^2)^(k-1)) (λy hy=>by
     rw[gg,ad,aB,aB,ax cQ]
     have a:=qA s k
     have n0:=f9 ((r:ℂ)*R.F y)
     have b:|if k=0 then(0:ℝ) else 2*(normSq (r*R.F y)^(k-1)*(r^2*JJ R y))|<=2*((r^2)^(k-1)*C):=by
      split_ifs
      ·rw[mf];positivity
      ·rw[aB,aB,aB,al (pow_nonneg n0 _),al (ao r),mg]
       have c1:normSq (r*R.F y)^(k-1)<=(r^2)^(k-1):=aG n0 (ns h0 h1 (ag hy)) _
       have c2:r^2 * |JJ R y|<=1*C:=aV hr2.le (hC y (ag hy)) (ar _) aW
       rw[bz] at c2
       exact ab (aV c1 c2 (by positivity) (by positivity)) zero_le_two
     calc
      _<=π*(16*(2*((r^2)^(k-1)*C))):=
       ab (aV a b (ar _) (by norm_num)) cQ.le
      _=_:=by ring)
   refine(aD _).trans (this.trans (cO (by ring))))
 refine HasSum.cv h (λk=>?_) (bh R.op.measurableSet λy hy=>?_)
 ·rw[aj,aj]
  split_ifs
  ·simp
  ·rw[aj];rfl
 ·have hz:=jb h0 h1 (ag hy)
  have o1:=mn hz 1
  have o2:=mn hz I
  have e:=((o1.energy s).add (o2.energy s)).mul_right (r^2*JJ R y)
  rw[integral_mul_const,<-mQ]
  refine jo ?_ (HasSum.cv e (λk=>?_) rfl).tsum_eq.symm
  ·congr 1
   refine jo rfl (aX ?_ ?_)
   all_goals
    refine dn ?_ _ _
    have c1:=o1.cont;have c2:=o2.cont
    change Continuous (Dm 1 (r*R.F y)) at c1;change Continuous (Dm I (r*R.F y)) at c2
    unfold dU dV dT;fun_prop
  ·have:=q8 (r*R.F y) k
   have e2:(if k=0 then 0 else 2*(normSq (r*R.F y)^(k-1)*(r^2*JJ R y))) =
    (if k=0 then 0 else 2*normSq (r*R.F y)^(k-1))*(r^2*JJ R y):=by split_ifs<;>ring
   rw[e2,<-this];ring
lemma oV (u v:ℂ->ℝ) (x:ℂ):|jac u v x|<=‖gd u x‖^2+‖gd v x‖^2:=by
 rw[c9,c9];unfold jac
 set a:=fderiv ℝ u x 1;set b:=fderiv ℝ u x I;set c:=fderiv ℝ v x 1;set d:=fderiv ℝ v x I
 rw[a9]
 constructor<;>nlinarith[ao (a+d),ao (a-d),ao (b+c),ao (b-c)]
lemma ser3 (h0:0<r) (h1:r<1) (s:ℝ) {K:Set ℂ} (hK:MeasurableSet K) (hKD:K⊆R.D) :
  HasSum (λk:ℕ=>π*(if Odd k then 16*Real.sin (k*s)*(ck r k^2*jj R K k) else 0))
  (∫a,(∫y in K,JF (Dv R r 1 y) (Dv R r I y) s a)∂AA):=by
 have hle:volume.restrict K<=volume.restrict R.D:=Measure.restrict_mono hKD aJ
 have hi:Integrable (λp:ℝ× ℂ=>JF (Dv R r 1 p.2) (Dv R r I p.2) s p.1) (AA.prod (volume.restrict K)):=
  (pL h0 h1 s).mono_measure (Measure.prod_mono aJ hle)
 rw[iw (f:=λa y=>JF (Dv R r 1 y) (Dv R r I y) s a) hi]
 have ji:∀k,IntegrableOn (λy=>jac (R.A k) (R.B k) y) K:=λk=>
  (R.int_on (((fd_c _ (R.A_s k) 1).mul (fd_c _ (R.B_s k) I)).sub ((fd_c _ (R.A_s k) I).mul (fd_c _ (R.B_s k) 1))).continuousOn).mono_set hKD
 have h:=b8 (μ:=volume.restrict K)
  (F:=λ(k:ℕ) y=>π*(if Odd k then 16*Real.sin (k*s)*(ck r k^2*jac (R.A k) (R.B k) y) else 0))
  (λk=>by
   refine jE ?_ _
   split_ifs
   ·exact((ji k).const_mul _).const_mul _
   ·exact integrable_zero _ _ _) (by
   refine bw (λk=>dw λ_=>ah _) (λk=>?_) ((lP (R:=R) h0 h1).mul_left (π*16))
   have e:∀y,‖π*(if Odd k then 16*Real.sin (k*s)*(ck r k^2*jac (R.A k) (R.B k) y) else 0)‖ <=
     π*16*ck r k^2*(‖gd (R.A k) y‖^2+‖gd (R.B k) y‖^2):=λy=>by
    rw[ad,aB,ax cQ]
    have p:=cQ
    split_ifs
    ·rw[aB,aB,aB,al (ao (ck r k))]
     have a:=la (k*s)
     have b:=oV (R.A k) (R.B k) y
     have c:|(16:ℝ)| = 16:=by norm_num
     rw[c]
     calc
      _<=π*(16*1*(ck r k^2*(‖gd (R.A k) y‖^2+‖gd (R.B k) y‖^2))):=by gcongr
      _=_:=by ring
    ·rw[mf,cx];positivity
   have g:IntegrableOn (λy=>π*16*ck r k^2*(‖gd (R.A k) y‖^2+‖gd (R.B k) y‖^2)) R.D:=(lG R k).const_mul (π*16*ck r k^2)
   refine(nd (ac λ_=>ah _) (g.mono_set hKD) (ac e)).trans ?_
   refine(jD g (ac λ_=>by simp only[lq];have:=cQ;positivity) (ac hKD)).trans ?_
   rw[aj]
   exact cO (by unfold Lam;ring))
 refine HasSum.cv h (λk=>?_) (bh hK λy hy=>?_)
 ·rw[aj]
  split_ifs
  ·rw[aj,aj];rfl
  ·simp
 ·have o1:=kf h0 h1 (hKD hy) 1
  have o2:=kf h0 h1 (hKD hy) I
  rw[<-mQ]
  refine jo rfl (HasSum.cv (o1.jacobian o2 s) (λk=>?_) rfl).tsum_eq.symm
  rw[rL];split_ifs<;>ring
lemma px (h0:0<r) (h1:r<1) {s:ℝ} (hs0:0<s) (hs1:s<π) {K:Set ℂ} (hK:MeasurableSet K) (hKD:K⊆R.D)
  {c:ℝ} (hc:0<=c) (hcK:∀a,∀y∈K,c<=om (Real.sin (s/2)^2) (p1 R r s a y-p3 R r s a y,p2 R r s a y-p4 R r s a y)) :
  -(∫a,(∫y in R.D,EF (Dm 1 (r*R.F y)) (Dm I (r*R.F y)) s a*(r^2*JJ R y))∂AA) +
   4*c*(∫a,(∫y in K,JF (Dv R r 1 y) (Dv R r I y) s a)∂AA)<=∫a,(∫y in R.D,EF (Dv R r 1 y) (Dv R r I y) s a)∂AA:=by
 have hle:volume.restrict K<=volume.restrict R.D:=Measure.restrict_mono hKD aJ
 have hi:Integrable (λp:ℝ× ℂ=>JF (Dv R r 1 p.2) (Dv R r I p.2) s p.1) (AA.prod (volume.restrict K)):=
  (pL h0 h1 s).mono_measure (Measure.prod_mono aJ hle)
 have i1:=(pI (R:=R) h0 h1 s).integral_prod_left
 have i2:=(pO (R:=R) h0 h1 s).integral_prod_left
 have i3:=hi.integral_prod_left
 rw[<-integral_neg,<-aj]
 refine(aY (f:=λa=>-∫y in R.D,EF (Dm 1 (r*R.F y)) (Dm I (r*R.F y)) s a*(r^2*JJ R y))
  (g:=λa=>4*c *∫y in K,JF (Dv R r 1 y) (Dv R r I y) s a) i1.neg (i3.const_mul _)).symm.le.trans ?_
 exact integral_mono (i1.neg.add (i3.const_mul _)) i2 λa=>py h0 h1 hs0 hs1 a hK hKD hc (hcK a)
lemma nj (k:ℕ):∫s in(0:ℝ)..π,Real.sin (k*s)*Real.sin s=if k=1 then π/2 else 0:=by
 have e:∀s:ℝ,Real.sin (k*s)*Real.sin s=(Real.cos (((k:ℤ)-1:ℤ)*s)-Real.cos (((k:ℤ)+1:ℤ)*s))/2:=λs=>by
  push_cast
  rw[show((k:ℝ)-1)*s=k*s-s by ring,show((k:ℝ)+1)*s=k*s+s by ring,jC,gR];ring
 have c:∀n:ℤ,∫s in(0:ℝ)..π,Real.cos (n*s)=if n=0 then π else 0:=λn=>by
  split_ifs with h
  ·simp[h]
  ·have hn:(n:ℝ)≠0:=by exact_mod_cast h
   rw[j8 (λx=>Real.cos x) hn,integral_cos,Real.sin_int_mul_pi];simp
 simp only[e]
 rw[nA,cC (dn (by fun_prop) _ _) (dn (by fun_prop) _ _),c,c]
 have h1:((k:ℤ)-1=0)↔k=1:=by omega
 have h2:¬ ((k:ℤ)+1=0):=by omega
 rw[gj h2]
 by_cases h:k=1
 ·rw[iX (h1.2 h),iX h];ring
 ·rw[gj (λg=>h (h1.1 g)),gj h];ring
def ell (R:Room) (r:ℝ) (k:ℕ):ℝ:=-((-1)^k*(r^2)^k/k*Lam R k)
lemma nC (h0:0<r) (h1:r<1):Summable (ell R r):=by
 obtain⟨C,hC⟩:=kV R
 have hr2:r^2<1:=by nlinarith
 refine qn ((aR 2 (r:=r^2) (by
  rwa [ad,al (ao r)])).mul_left C) λk=>?_
 have a:(0:ℝ)<=(r^2)^k:=by positivity
 have h:=hC k
 unfold ell
 rw[dN,aw,gx,aw,dM,dN,gA,dW,bz,ad,ad,
  ad,al a,al (gE R k),al (bZ k)]
 have b:(r^2)^k/k<=(r^2)^k:=by
  rcases eH k with rfl | hk
  ·simp
  ·exact kG a (by exact_mod_cast hk)
 calc
  _<=(r^2)^k*(C*(k:ℝ)^2):=aV b h (gE R k) a
  _=_:=by ring
def EE (R:Room) (r:ℝ):ℝ:=∑' k,ell R r k
lemma rA (h0:0<r) (h1:r<1):∃C≥(0:ℝ),∀k,|mm R r k|<=C*(r^2)^(k-1):=by
 obtain⟨C,hC0,hC⟩:=pK R
 have hr2:r^2<1:=by nlinarith
 refine⟨C*volume.real R.D,by positivity,λk=>?_⟩
 have key:=bM (μ:=volume) (s:=R.D) (f:=λx=>normSq (r*R.F x)^(k-1)*(r^2*JJ R x))
  (ik R) (C:=(r^2)^(k-1)*C) λy hy=>?_
 ·exact key.trans (cO (by ring))
 have n0:=f9 ((r:ℂ)*R.F y)
 rw[ad,aB,aB,al (pow_nonneg n0 _),al (ao r)]
 have c1:normSq (r*R.F y)^(k-1)<=(r^2)^(k-1):=aG n0 (ns h0 h1 (ag hy)) _
 have c2:r^2 * |JJ R y|<=1*C:=aV hr2.le (hC y (ag hy)) (ar _) aW
 rw[bz] at c2
 exact aV c1 c2 (by positivity) (by positivity)
lemma geo2 {t:ℝ} (ht0:0<=t) (ht:t<1):HasSum (λk:ℕ=>-((-1)^k*(k*t^(k-1)))) (1/(1+t)^2):=by
 have h:=hasSum_choose_mul_geometric_of_norm_lt_one 1 (r:=-t) (by rwa [dN,ad,al ht0])
 have h2:HasSum (λk:ℕ=>-((-1)^(k+1)*(((k+1:ℕ):ℝ)*t^(k+1-1)))) (1/(1+t)^2):=by
  refine HasSum.cv h (λk=>?_) (by rw[kl])
  rw[Nat.choose_one_right,dR,neg_pow];ring
 refine HasSum.cv ((hasSum_nat_add_iff (f:=λk:ℕ=>-((-1)^k*((k:ℝ)*t^(k-1)))) 1).1 h2) (λk=>rfl) ?_
 simp
def MQ (R:Room) (r:ℝ):ℝ:=∫y in R.D,r^2*JJ R y/(1+normSq (r*R.F y))^2
lemma q6 (h0:0<r) (h1:r<1):HasSum (λk:ℕ=>-((-1)^k*(k*mm R r k))) (MQ R r):=by
 obtain⟨C,hC0,hC⟩:=pK R
 have hr2:r^2<1:=by nlinarith
 have h:=b8 (μ:=volume.restrict R.D)
  (F:=λ(k:ℕ) y=>-((-1)^k*(k*(normSq (r*R.F y)^(k-1)*(r^2*JJ R y)))))
  (λk=>(((R.int_on (zk_c R r k).continuousOn).const_mul _).const_mul _).neg) (by
   have hs:Summable λk:ℕ=>(C*volume.real R.D)*(k*(r^2)^(k-1)):=by
    refine iF _ ((d6 1).1 ?_)
    have:=aR 1 (r:=r^2) (by rwa [ad,al (ao r)])
    refine(this.add (eJ (ao r) hr2)).congr λk=>?_
    rw[dR];push_cast;ring
   refine bw (λk=>dw λ_=>ah _) (λk=>?_) hs
   have:=bM (μ:=volume) (s:=R.D) (ik R)
    (f:=λy=>‖-((-1)^k*(k*(normSq (r*R.F y)^(k-1)*(r^2*JJ R y))))‖)
    (C:=C*(k*(r^2)^(k-1))) (λy hy=>by
     rw[gg,dN,aw,dM,dN,gA,dW,bz,ad,aB,aB,aB]
     have n0:=f9 ((r:ℂ)*R.F y)
     rw[al (pow_nonneg n0 _),al (ao r),al (bZ k)]
     have c1:normSq (r*R.F y)^(k-1)<=(r^2)^(k-1):=aG n0 (ns h0 h1 (ag hy)) _
     have c2:r^2 * |JJ R y|<=1*C:=aV hr2.le (hC y (ag hy)) (ar _) aW
     rw[bz] at c2
     calc
      _<=(k:ℝ)*((r^2)^(k-1)*C):=
       ab (aV c1 c2 (by positivity) (by positivity)) (bZ k)
      _=_:=by ring)
   refine(aD _).trans (this.trans (cO (by ring))))
 refine HasSum.cv h (λk=>?_) (bh R.op.measurableSet λy hy=>?_)
 ·rw[integral_neg,aj,aj];rfl
 ·have n1:normSq (r*R.F y)<1:=(ns h0 h1 (ag hy)).trans_lt hr2
  refine(HasSum.cv ((geo2 (f9 _) n1).mul_right (r^2*JJ R y)) (λk=>?_) ?_).tsum_eq.symm
  ·ring
  ·ring
lemma rF {K:Set ℂ} (hKD:K⊆R.D) (k:ℕ):|jj R K k|<=Lam R k:=by
 refine(jX).trans ?_
 refine(nd (ac λ_=>ar _) ((lG R k).mono_set hKD)
  (ac λy=>oV _ _ _)).trans ?_
 exact jD (lG R k) (ac λ_=>by simp only[lq];positivity) (ac hKD)
lemma rt (h0:0<r) (h1:r<1) {K:Set ℂ} (hK:MeasurableSet K) (hKD:K⊆R.D) {c:ℝ} (hc:0<=c)
  (hcK:∀s∈Ioo 0 π,∀a,∀y∈K,c*Real.sin s^2<=om (Real.sin (s/2)^2) (p1 R r s a y-p3 R r s a y,p2 R r s a y-p4 R r s a y)) :
  4*c*(r^2*jj R K 1)<=EE R r+2*MQ R r:=by
 obtain⟨φ,p1,p2,p3,p4⟩:=mZ
 set X:ℕ->ℝ:=λk=>ck r k^2*Lam R k+(if k=0 then 0 else 2*mm R r k) with hX
 set Y:ℕ->ℝ:=λk=>ck r k^2*jj R K k with hY
 set G:ℕ->ℝ->ℝ:=λk s=>π*(φ k s*X k)-64*π*c*(if Odd k then Y k*(Real.sin (k*s)*Real.sin s) else 0) with hG
 have hpt:∀s∈Ioo 0 π,∃T≥(0:ℝ),HasSum (λk=>G k s) T:=by
  intro s hs
  have hsin:=qO hs
  have a1:=ser1 (R:=R) h0 h1 s
  have a2:=ser2 (R:=R) h0 h1 s
  have a3:=ser3 (R:=R) h0 h1 s hK hKD
  have a4:=px (R:=R) h0 h1 hs.1 hs.2 hK hKD (c:=c*Real.sin s^3) (by positivity) λa y hy=>
   dm (ab (by nlinarith[Real.sin_le_one s,ao (Real.sin s)]) hc) (hcK s hs a y hy)
  set A1:=∫a,(∫y in R.D,EF (Dv R r 1 y) (Dv R r I y) s a)∂AA
  set A2:=∫a,(∫y in R.D,EF (Dm 1 (r*R.F y)) (Dm I (r*R.F y)) s a*(r^2*JJ R y))∂AA
  set A3:=∫a,(∫y in K,JF (Dv R r 1 y) (Dv R r I y) s a)∂AA
  refine⟨(A1+A2-4*(c*Real.sin s^3)*A3)/Real.sin s^2,gX (by linarith) (ao _),?_⟩
  refine HasSum.cv (((a1.add a2).sub (a3.mul_left (4*(c*Real.sin s^3)))).div_const (Real.sin s^2)) (λk=>?_) rfl
  simp only[hG,hX,hY]
  rw[<-p2 k s]
  field_simp
  split_ifs<;>ring
 obtain⟨C,hC0,hC⟩:=rA (R:=R) h0 h1
 have hr2:r^2<1:=by nlinarith
 have gc:∀k,Continuous (G k):=λk=>by
  have:=p1 k
  simp only[hG]
  split_ifs<;>fun_prop
 have hb:∀k,∀s∈Ioo 0 π,‖G k s‖<=16*π*(k^2*(ck r k^2*Lam R k))+32*π*C*(k^2*(r^2)^(k-1)) +
   64*π*c*(ck r k^2*Lam R k):=by
  intro k s hs
  have h4:=p4 k s hs
  have hπ:=cQ
  have x1:|X k|<=ck r k^2*Lam R k+2*(C*(r^2)^(k-1)):=by
   simp only[hX]
   refine(gl _ _).trans (g0 (al (bW (ao _) (gE R k))).le ?_)
   split_ifs
   ·rw[mf];positivity
   ·rw[aB,mg];linarith[hC k]
  have y1:|if Odd k then Y k*(Real.sin (k*s)*Real.sin s) else 0|<=ck r k^2*Lam R k:=by
   split_ifs
   ·simp only[hY]
    rw[aB,aB,aB,al (ao (ck r k))]
    have:|Real.sin (k*s)| * |Real.sin s|<=1:=by
     have:=aV (la (k*s)) (la s) (ar _) aW
     rwa [bz] at this
    have q:=ab (rF (R:=R) hKD k) (ao (ck r k))
    have q0:0<=ck r k^2 * |jj R K k|:=by positivity
    nlinarith
   ·rw[mf];exact bW (ao _) (gE R k)
  simp only[hG]
  rw[ad]
  refine(abs_sub _ _).trans ?_
  rw[aB,aB,aB (64*π*c),ax hπ,al (show 0<=64*π*c by positivity)]
  have t1:|φ k s| * |X k|<=16*(k:ℝ)^2*(ck r k^2*Lam R k+2*(C*(r^2)^(k-1))):=
   aV h4 x1 (ar _) (by positivity)
  have t2:=ab t1 hπ.le
  have t3:=ab y1 (show 0<=64*π*c by positivity)
  refine(g0 t2 t3).trans (cO (by ring))
 have sb:Summable λk:ℕ=>16*π*(k^2*(ck r k^2*Lam R k))+32*π*C*(k^2*(r^2)^(k-1)) +
   64*π*c*(ck r k^2*Lam R k):=by
  refine((iF _ ?_).add (iF _ ?_)).add ((lP h0 h1).mul_left _)
  ·obtain⟨C',hC'⟩:=kV R
   have:=(aR 4 (r:=r) (by rwa [ad,ax h0])).mul_left C'
   refine bw (λk=>bW (ao _) (bW (ao _) (gE R k))) (λk=>?_) this
   have z:=aV (ck_b h0 h1 k).2 (hC' k) (gE R k) (by positivity)
   refine(ab z (ao _)).trans (cO ?_)
   ring
  ·refine(d6 1).1 ?_
   have hn:‖r^2‖<1:=by rwa [ad,al (ao r)]
   refine(((aR 2 hn).add ((aR 1 hn).mul_left 2)).add
    (summable_geometric_of_norm_lt_one hn)).congr λk=>?_
   rw[dR];push_cast;ring
 have hv:volume (Ioo 0 π) < ⊤:=measure_Ioo_lt_top
 have h:=b8 (μ:=volume.restrict (Ioo 0 π)) (F:=G)
  (λk=>((gc k).integrableOn_Icc (a:=0) (b:=π)).mono_set Ioo_subset_Icc_self) (by
   refine bw (λk=>dw λ_=>ah _) (λk=>?_) (sb.mul_right (volume.real (Ioo 0 π)))
   have:=bM (μ:=volume) hv (f:=λs=>‖G k s‖) (λs hs=>by rw[gg];exact hb k s hs)
   exact(aD _).trans this)
 have hpos:0<=∫s in Ioo 0 π,∑' k,G k s:=lc measurableSet_Ioo λs hs=>by
  obtain⟨T,hT,hT'⟩:=hpt s hs
  rw[hT'.tsum_eq];exact hT
 have hint:∀k:ℕ,∫s in Ioo 0 π,G k s=π*(-((-1)^k*(8*π*k))*X k)-64*π*c*(if k=1 then Y 1*(π/2) else 0):=by
  intro k
  rw[<-integral_Ioc_eq_integral_Ioo,<-f6 cQ.le]
  simp only[hG]
  have ci:IntervalIntegrable (λs=>if Odd k then Y k*(Real.sin (k*s)*Real.sin s) else 0) volume 0 π:=by
   refine dn ?_ _ _
   split_ifs<;>fun_prop
  rw[cC ((((p1 k).intervalIntegrable _ _).mul_const _).const_mul _) (ci.const_mul _),
   ay,ay,intervalIntegral.integral_mul_const,p3 k]
  congr 2
  split_ifs with o e e
  ·subst e;rw[ay,nj,iX rfl]
  ·rw[ay,nj,gj e,cx]
  ·subst e;exact absurd (by decide) o
  ·simp
 have fin:HasSum (λk:ℕ=>π*(-((-1)^k*(8*π*k))*X k)-64*π*c*(if k=1 then Y 1*(π/2) else 0))
   (8*π^2*EE R r+16*π^2*MQ R r-64*π*c*(Y 1*(π/2))):=by
  have b1:=(nC (R:=R) h0 h1).hasSum.mul_left (8*π^2)
  have b2:=(q6 (R:=R) h0 h1).mul_left (16*π^2)
  have b3:=(hasSum_ite_eq (1:ℕ) (Y 1*(π/2))).mul_left (64*π*c)
  refine HasSum.cv ((b1.add b2).sub b3) (λk=>?_) rfl
  congr 1
  simp only[hX,ell,ck]
  rcases eH k with rfl | hk
  ·simp
  ·rw[gj hk.ne']
   have:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
   field_simp;ring
 have:=h.unique (HasSum.cv fin hint rfl)
 rw[this] at hpos
 have y1:Y 1=r^2*jj R K 1:=by simp[hY,ck]
 rw[y1] at hpos
 have:0<=8*π^2*(EE R r+2*MQ R r-4*c*(r^2*jj R K 1)):=by refine hpos.trans (cO (by ring))
 have:=oI this (by positivity)
 linarith
end
section
variable{R:Room}
lemma fV {u:ℂ->ℝ} {c:ℂ} (hu:HarmonicAt u c) (h0:u c=0) (hm:∀ᶠ y in 𝓝 c,0<=u y):∀ᶠ y in 𝓝 c,u y=0:=by
 obtain⟨ε,hε,hb⟩:=ba.1 (HarmonicAt.eventually hu)
 obtain⟨G,hG,hGe⟩:=ej (f:=u) (z:=c) (R:=ε) λy hy=>hb y hy
 have hc:=bO (x:=c) hε
 have key:∀y∈ball c ε,‖Complex.exp (-G y)‖=Real.exp (-u y):=λy hy=>by rw[Complex.norm_exp,neg_re];congr 2;exact hGe hy
 have hmax:IsLocalMax (norm∘λy=>Complex.exp (-G y)) c:=by
  filter_upwards[hm,bm c hε] with y h1 h2
  simp only[Function.comp]
  rw[key y h2,key c hc,h0]
  exact gD.2 (by linarith)
 have hd:∀ᶠ y in 𝓝 c,DifferentiableAt ℂ (λy=>Complex.exp (-G y)) y:=by filter_upwards[bm c hε] with y hy using((hG y hy).differentiableAt.neg).cexp
 filter_upwards[Complex.norm_eventually_eq_of_isLocalMax hd hmax,bm c hε] with y h1 h2
 rw[key y h2,key c hc,h0] at h1
 have:=Real.exp_injective h1
 linarith
lemma Room.smp {u:ℂ->ℝ} (hu:HarmonicContOnCl u R.D) (h:∀x∈frontier R.D,0<=u x) {P:ℂ} (hP:P∈frontier R.D) (hPu:0<u P) :
  ∀x∈R.D,0<u x:=by
 have hnn:∀x∈closure R.D,0<=u x:=eQ R.op R.bdd (h1:=λ_=>0) (h2:=u) bI hu h
 by_contra hcon
 push Not at hcon
 obtain⟨x0,hx0,h0⟩:=hcon
 have hx00:u x0=0:=cZ h0 (hnn x0 (ag hx0))
 have hZ:∀x∈R.D,u x=0:=by
  have hpre:=R.conn.isPreconnected
  set A:={x |∀ᶠ y in 𝓝 x,u y=0}
  have hA:IsOpen A:=od
  have hloc:∀x∈R.D,u x=0->x∈A:=λx hx h0=>
   fV (hu.harmonicOnNhd x hx) h0 (by filter_upwards[R.op.mem_nhds hx] with y hy using hnn y (ag hy))
  set B:=R.D∩{x | u x≠0}
  have hB:IsOpen B:=(hu.continuousOn.mono ag).isOpen_inter_preimage R.op isOpen_ne
  intro x hx
  by_contra hne
  obtain⟨z,hz,hz1,hz2⟩:=hpre A B hA hB (λy hy=>by
   by_cases h:u y=0
   ·exact Or.inl (hloc y hy h)
   ·exact Or.inr ⟨hy,h⟩) ⟨x0,hx0,hloc x0 hx0 hx00⟩ ⟨x,hx,hx,hne⟩
  exact hz2.2 hz1.self_of_nhds
 have hPc:=R.fr_sub hP
 have:u P=0:=by
  haveI:=mem_closure_iff_nhdsWithin_neBot.1 hPc
  have t1:Tendsto u (𝓝[R.D] P) (𝓝 (u P)):=(hu.continuousOn P hPc).mono ag
  refine bx t1 (c8.congr' ?_)
  filter_upwards[aQ] with x hx using(hZ x hx).symm
 linarith
lemma Room.nrm_low (R:Room):∃ε > 0,∃m > 0,∀x∈closure R.D,R.ρ x<=ε->m<=‖gd R.ρ x‖^2:=by
 have cg:Continuous λx=>‖gd R.ρ x‖^2:=by simp only[c9];have:=fd_c _ R.smooth;fun_prop
 have cρ:=R.smooth.continuous
 have h1:∃ε > 0,∀x∈closure R.D,R.ρ x<=ε->0<‖gd R.ρ x‖^2:=by
  set Z:=closure R.D∩{x | ‖gd R.ρ x‖^2=0}
  have hZ:IsCompact Z:=R.cpt.inter_right (nz cg ai)
  rcases Z.eq_empty_or_nonempty with he | hne
  ·exact⟨1,eX,λx hx _=>fd (ao _) λh=>by
    have:x∈Z:=⟨hx,h.symm⟩
    rw[he] at this;exact this⟩
  ·obtain⟨z,hz,hm⟩:=hZ.exists_isMinOn hne cρ.continuousOn
   have hzD:z∈R.D:=(R.cl_cases hz.1).resolve_right λhf=>R.gd_ne hf (by
    have:=hz.2;simpa using this)
   have hp:=R.pos hzD
   refine⟨R.ρ z/2,by positivity,λx hx hle=>fd (ao _) λh=>?_⟩
   have:R.ρ z<=R.ρ x:=hm ⟨hx,h.symm⟩
   linarith
 obtain⟨ε,hε,h⟩:=h1
 set S:=closure R.D∩{x | R.ρ x<=ε}
 have hS:IsCompact S:=R.cpt.inter_right (ea cρ ai)
 rcases S.eq_empty_or_nonempty with he | hne
 ·exact⟨ε,hε,1,eX,λx hx hle=>by
   have:x∈S:=⟨hx,hle⟩
   rw[he] at this;exact this.elim⟩
 ·obtain⟨z,hz,hm⟩:=hS.exists_isMinOn hne cg.continuousOn
  exact⟨ε,hε,_,h z hz.1 hz.2,λx hx hle=>hm ⟨hx,hle⟩⟩
lemma d9 {u:ℂ->ℝ} (h:ContDiff ℝ ∞ u):Continuous (Δ u):=by
 have:Δ u=dvg (gd u):=funext λx=>(gB (cdf2 h x)).symm
 rw[this]
 exact cS.2 λx=>jg (fj (cdf2 h x))
lemma jK {ρ:ℂ->ℝ} (h:ContDiff ℝ ∞ ρ) (M:ℝ) (x:ℂ) :
  Δ (λy=>ρ y+M*ρ y^2) x=(1+2*M*ρ x)*Δ ρ x+2*M*‖gd ρ x‖^2:=by
 have hs:ContDiff ℝ ∞ λy=>ρ y+M*ρ y^2:=h.add (am.mul (h.pow 2))
 have hf:∀y,HasFDerivAt (λy=>ρ y+M*ρ y^2) ((1+2*M*ρ y)•fderiv ℝ ρ y) y:=λy=>by
  have a:=(cdd h y).hasFDerivAt
  have:=a.fun_add ((a.pow 2).const_mul M)
  refine this.congr_fderiv ?_
  ext<;>simp<;>ring
 have hg:gd (λy=>ρ y+M*ρ y^2)=λy=>(1+2*M*ρ y)•gd ρ y:=by funext y;rw[gd,gd,(hf y).fderiv];apply dF<;>simp
 rw[<-gB (cdf2 hs x),hg,fk (by have:=cdd h x;fun_prop) ((fj (cdf2 h x)).differentiableAt fN),gB (cdf2 h x)]
 have:fderiv ℝ (λy=>1+2*M*ρ y) x=(2*M)•fderiv ℝ ρ x:=by rw[fderiv_const_add,ew (cdd h x)]
 rw[this,aF,jf,c9,ap];ring
lemma Room.hopf {u:ℂ->ℝ} (hu:HarmonicContOnCl u R.D) (h:∀x∈frontier R.D,0<=u x) (hp:∀x∈R.D,0<u x) :
  ∃ε > 0,∃c > 0,∀x∈R.D,R.ρ x<ε->c*R.ρ x<=u x:=by
 obtain⟨ε,hε,m,hm,hlow⟩:=R.nrm_low
 obtain⟨C0,hC0⟩:=R.cpt.exists_bound_of_continuousOn (d9 R.smooth).continuousOn
 set C:=max C0 0
 have hC:∀x∈closure R.D,|Δ R.ρ x|<=C:=λx hx=>(hC0 x hx).trans (cP _ _)
 have hC':0<=C:=cW _ _
 set M:=(C+1)/m
 have hM:0<M:=by positivity
 have hMm:M*m=C+1:=by simp only[M];field_simp
 set δ:=min ε (1/(2*M))
 have hδ:0<δ:=iR hε (by positivity)
 have cρ:=R.smooth.continuous
 have bs:ContDiff ℝ ∞ λy=>R.ρ y+M*R.ρ y^2:=R.smooth.add (am.mul (R.smooth.pow 2))
 set U:=R.D∩{x | R.ρ x<δ}
 have hU:IsOpen U:=R.op.inter (qD cρ ai)
 have h2M:∀x,R.ρ x<=δ->2*M*R.ρ x<=1:=λx hx=>by
  have:=hx.trans (aI _ _)
  rw[df (by positivity)] at this;linarith
 have hsub:∀c > 0,Sub U λy=>c*(R.ρ y+M*R.ρ y^2):=λc hc=>by
  refine iK (fY.1 (am.mul bs) 2) λx hx=>?_
  have e:Δ (λy=>c*(R.ρ y+M*R.ρ y^2)) x=c*Δ (λy=>R.ρ y+M*R.ρ y^2) x:=
   laplacian_smul c (cdf2 bs x)
  rw[e,jK R.smooth]
  refine iA hc ?_
  have a:=(a9.1 (hC x (ag hx.1))).1
  have b:=h2M x (fy hx.2)
  have b0:0<R.ρ x:=R.pos hx.1
  have d:=hlow x (ag hx.1) ((fy hx.2).trans (aO _ _))
  have b1:0<=2*M*R.ρ x:=by positivity
  have e1:-(2*C)<=(1+2*M*R.ρ x)*Δ R.ρ x:=by nlinarith
  have e2:M*m<=M*‖gd R.ρ x‖^2:=ab d hM.le
  linarith
 set S:=closure R.D∩{x | R.ρ x=δ}
 have hS:IsCompact S:=R.cpt.inter_right (nz cρ ai)
 have hSD:∀x∈S,x∈R.D:=λx hx=>(R.cl_cases hx.1).resolve_right λhf=>by have:=R.zero x hf;have h2:R.ρ x=δ:=hx.2;linarith
 obtain⟨μ,hμ,hμS⟩:∃μ > 0,∀x∈S,μ<=u x:=by
  rcases S.eq_empty_or_nonempty with he | hne
  ·exact⟨1,eX,λx hx=>by rw[he] at hx;exact hx.elim⟩
  ·obtain⟨z,hz,hmin⟩:=hS.exists_isMinOn hne (hu.continuousOn.mono au)
   exact⟨u z,hp z (hSD z hz),λx hx=>hmin hx⟩
 set c:=μ/(2*δ)
 have hc:0<c:=by positivity
 have hUb:Bornology.IsBounded U:=R.bdd.subset au
 have hUc:closure U⊆closure R.D:=closure_mono au
 have key:=(hsub c hc).le_harm hU hUb (h:=u) ⟨λx hx=>hu.harmonicOnNhd x hx.1,hu.continuousOn.mono hUc⟩ λx hx=>by
  have hxc:=hUc (aL hx)
  have hle:R.ρ x<=δ:=by
   have:closure U⊆{x | R.ρ x<=δ}:=cL (λy (hy:y∈R.D/\R.ρ y<δ)=>fy hy.2) (ea cρ ai)
   exact this (aL hx)
  rcases R.cl_cases hxc with hxD | hxf
  ·have he:R.ρ x=δ:=by
    by_contra hne
    have:x∈U:=⟨hxD,fd hle hne⟩
    rw[hU.frontier_eq] at hx;exact hx.2 this
   refine dm ?_ (hμS x ⟨hxc,he⟩)
   have:=h2M x hle
   rw[he] at this ⊢
   have e:c*(δ+M*δ^2)=c*δ*(1+M*δ):=by ring
   have e2:c*δ=μ/2:=by simp only[c];field_simp
   rw[e,e2];nlinarith
  ·rw[R.zero x hxf];simpa using h x hxf
 refine⟨δ,hδ,c,hc,λx hx hlt=>?_⟩
 have:=key x (ag ⟨hx,hlt⟩)
 have:0<=c*(M*R.ρ x^2):=by positivity
 linarith
lemma oD {f:ℂ->ℝ} {S:Set ℂ} {x v:ℂ} (hf:DifferentiableAt ℝ f x) (hm:∀ᶠ y in 𝓝 x,y∈S->f y<=f x)
  (hv:∀ᶠ t in 𝓝[>] (0:ℝ),x+t•v∈S):fderiv ℝ f x v<=0:=by
 have hl:HasDerivAt (λt:ℝ=>f (x+t•v)) (fderiv ℝ f x v) 0:=by
  have h1:HasDerivAt (λt:ℝ=>x+t•v) v 0:=by simpa using((bu (0:ℝ)).smul_const v).const_add x
  have h2:HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ)•v):=by simpa using hf.hasFDerivAt
  exact h2.comp_hasDerivAt (0:ℝ) h1
 have ht:=hl.tendsto_slope_zero_right
 refine gq ht ?_
 have hc:Tendsto (λt:ℝ=>x+t•v) (𝓝[>] 0) (𝓝 x):=by
  have:Continuous λt:ℝ=>x+t•v:=by fun_prop
  simpa using(this.tendsto 0).mono_left aZ
 filter_upwards[hc.eventually hm,hv,aQ] with t h1 h2 h3
 have h3':0<t:=h3
 have:=h1 h2
 simp only[eo,dH,bG,ap]
 exact mK (by positivity) (by linarith)
lemma Room.side {f:ℂ->ℝ} {x:ℂ} (hx:x∈frontier R.D) (hf:DifferentiableAt ℝ f x)
  (hm:∀ᶠ y in 𝓝 x,y∈R.D->f y<=f x) :
  (∀v,0<fderiv ℝ R.ρ x v->fderiv ℝ f x v<=0)/\(∀v,fderiv ℝ R.ρ x v=0->fderiv ℝ f x v=0):=by
 obtain⟨L,hL0,h1,h2⟩:=R.dir_in hx
 obtain⟨w,hw⟩:∃w,0<L w:=by
  by_contra h;push Not at h
  refine hL0 (bp λv=>?_)
  have a:=h v;have b:=h (-v)
  rw[c7] at b
  simp only[pS];linarith
 have h3:∀v,0<L v->fderiv ℝ f x v<=0:=λv hv=>oD hf hm (h2 v hv)
 have h0:∀v,L v=0->fderiv ℝ R.ρ x v=0/\fderiv ℝ f x v=0:=λv hv=>by
  have key:∀s:ℝ,0<L (w+s•v):=λs=>by rw[d8,bc,hv,qw,bG];exact hw
  constructor
  ·by_contra hne
   have:=h1 _ (key (-(fderiv ℝ R.ρ x w)/fderiv ℝ R.ρ x v))
   rw[d8,bc,ap,bS _ hne] at this;linarith
  ·by_contra hne
   have:=h3 _ (key ((1-fderiv ℝ f x w)/fderiv ℝ f x v))
   rw[d8,bc,ap,bS _ hne] at this;linarith
 constructor
 ·intro v hv
  rcases iQ (L v) 0 with h | h | h
  ·have:=h1 (-v) (by rw[c7];linarith)
   rw[c7] at this;linarith
  ·rw[(h0 v h).1] at hv;exact(kY _ hv).elim
  ·exact h3 v h
 ·intro v hv
  refine(h0 v ?_).2
  rcases iQ (L v) 0 with h | h | h
  ·have:=h1 (-v) (by rw[c7];linarith)
   rw[c7,hv] at this;linarith
  ·exact h
  ·have:=h1 v h;linarith
lemma n8 {h:ℝ->ℝ} (hc:ContDiffAt ℝ 2 h 0) (hm:IsLocalMax h 0):deriv (deriv h) 0<=0:=by
 by_contra hp;push Not at hp
 have hmin:=nw hp hm.deriv_eq_zero hc.continuousAt
 have he:h =ᶠ[𝓝 0] λ_=>h 0:=by filter_upwards[hm,hmin] with t a b using cZ a b
 have:deriv (deriv h) 0=0:=by rw[he.deriv.deriv_eq];simp
 linarith
lemma lz {Φ:ℂ->ℝ} {c:ℝ->ℂ} {x:ℂ} (hΦ:ContDiff ℝ ∞ Φ) (hc:AnalyticAt ℝ c 0) (h0:c 0=x)
  (hd:fderiv ℝ Φ x=0) (hm:∀ᶠ t in 𝓝 (0:ℝ),Φ (c t)<=Φ x):fderiv ℝ (fderiv ℝ Φ) x (deriv c 0) (deriv c 0)<=0:=by
 have h1:ContDiffAt ℝ 2 (λt=>Φ (c t)) 0:=(cdf2 hΦ (c 0)).comp (0:ℝ) (hc.contDiffAt)
 have hle:=n8 h1 (by change∀ᶠ t in 𝓝 (0:ℝ),Φ (c t)<=Φ (c 0);rw[h0];exact hm)
 have e1:deriv (λt=>Φ (c t)) =ᶠ[𝓝 0] λt=>fderiv ℝ Φ (c t) (deriv c t):=by
  filter_upwards[hc.eventually_analyticAt] with t ht
  exact((cdd hΦ (c t)).hasFDerivAt.comp_hasDerivAt t ht.differentiableAt.hasDerivAt).deriv
 rw[e1.deriv_eq] at hle
 have s2:ContDiff ℝ ∞ (fderiv ℝ Φ):=(az.1 hΦ).2
 have hD:HasDerivAt (λt=>fderiv ℝ Φ (c t)) (fderiv ℝ (fderiv ℝ Φ) x (deriv c 0)) 0:=by
  rw[<-h0]
  exact((s2.differentiable (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hc.differentiableAt.hasDerivAt)
 have h3:=(hD.clm_apply hc.deriv.differentiableAt.hasDerivAt).deriv
 rw[h3,h0,hd] at hle
 simpa using hle
lemma Room.far:∃x∈frontier R.D,∃T:ℂ,fderiv ℝ R.ρ x T=0/\T≠0/\fderiv ℝ (fderiv ℝ R.ρ) x T T<0:=by
 have hne:(closure R.D).Nonempty:=R.conn.nonempty.closure
 have sq:ContDiff ℝ ∞ λz:ℂ=>‖z‖^2:=contDiff_norm_sq ℝ
 obtain⟨x,hx,hm⟩:=R.cpt.exists_isMaxOn hne sq.continuous.continuousOn
 have hxf:x∈frontier R.D:=(R.cl_cases hx).resolve_left λhD=>by
  have:IsLocalMax (λz:ℂ=>‖z‖^2) x:=by filter_upwards[R.op.mem_nhds hD] with y hy using hm (ag hy)
  have:=kx (cdf2 sq x) this
  rw[mO] at this;norm_num at this
 obtain⟨c,hc,hc0,hc1,hcf⟩:=R.curve hxf
 set T:=deriv c 0
 have hT:fderiv ℝ R.ρ x T=0:=
  mE hc.differentiableAt hc0 hcf (R.diff x) (ac λy hy=>R.zero y hy)
 refine⟨x,hxf,T,hT,hc1,?_⟩
 set q:ℂ->ℝ:=λz=>‖z‖^2
 obtain⟨s1,s2⟩:=R.side hxf (cdd sq x) (ac λy hy=>hm (ag hy))
 have hN:R.D.Nonempty:=R.conn.nonempty
 set N:=gd R.ρ x
 have hN0:0<‖N‖^2:=by have:=R.gd_ne hxf;positivity
 have hNN:fderiv ℝ R.ρ x N=‖N‖^2:=by rw[jf,c9];ring
 have a1:=s1 N (by rw[hNN];exact hN0)
 set K:=-(fderiv ℝ q x N)/‖N‖^2
 have hK:0<=K:=gX (by linarith) hN0.le
 have hΦ:ContDiff ℝ ∞ λy=>q y+K*R.ρ y:=sq.add (am.mul R.smooth)
 have hD:∀y,fderiv ℝ (λy=>q y+K*R.ρ y) y=fderiv ℝ q y+K•fderiv ℝ R.ρ y:=λy=>by rw[kA (cdd sq y) ((cdd R.smooth y).const_mul K),ew (cdd R.smooth y)]
 have hD0:fderiv ℝ (λy=>q y+K*R.ρ y) x=0:=by
  refine bp λv=>?_
  rw[hD]
  set l:=fderiv ℝ R.ρ x v/‖N‖^2
  have h0:fderiv ℝ R.ρ x (v-l•N)=0:=by rw[fp,bc,hNN,ap];simp only[l];rw[bS _ hN0.ne',bR]
  have h1:=s2 _ h0
  rw[fp,bc,ap] at h1
  simp only[cG,aF,ap,pS]
  have:fderiv ℝ q x v=l*fderiv ℝ q x N:=by linarith
  rw[this];simp only[l,K];field_simp;ring
 have h2:=lz hΦ hc hc0 hD0 (by
  filter_upwards[hcf] with t ht
  rw[R.zero _ ht,R.zero _ hxf]
  have:=hm (R.fr_sub ht)
  simpa[q] using this)
 have hDD:fderiv ℝ (fderiv ℝ (λy=>q y+K*R.ρ y)) x=fderiv ℝ (fderiv ℝ q) x+K•fderiv ℝ (fderiv ℝ R.ρ) x:=by
  have e:fderiv ℝ (λy=>q y+K*R.ρ y)=λy=>fderiv ℝ q y+K•fderiv ℝ R.ρ y:=funext hD
  have d1:DifferentiableAt ℝ (fderiv ℝ q) x:=(az.1 sq).2.differentiable (by simp) x
  have d2:DifferentiableAt ℝ (fderiv ℝ R.ρ) x:=(az.1 R.smooth).2.differentiable (by simp) x
  exact e ▸ ((d1.hasFDerivAt.fun_add (d2.hasFDerivAt.fun_const_smul K)).fderiv)
 have hq2:fderiv ℝ (fderiv ℝ q) x T T=2*‖T‖^2:=by
  have e:fderiv ℝ q=λy=>(2:ℝ)•innerSL ℝ y:=funext λy=>by
   have:=(it (F:=ℂ) y).hasFDerivAt.fderiv
   rw[show q=λz=>‖z‖^2 from rfl,this]
   ext<;>simp<;>ring
  rw[e,fderiv_fun_const_smul (innerSL ℝ).differentiableAt,ContinuousLinearMap.fderiv]
  simp only[aF,ap]
  rw[k6,gT]
 rw[hDD] at h2
 simp only[cG,aF,ap] at h2
 rw[hq2] at h2
 have hT0:0<‖T‖^2:=by have:T≠0:=hc1;positivity
 by_contra hcon;push Not at hcon
 have:=bW hK hcon
 linarith
lemma nG (A:ℂ →L[ℝ] ℂ) (v:ℂ):A v=v.re*A 1+v.im*A I:=by
 conv_lhs=>rw[show v=v.re•(1:ℂ)+v.im•I by simp[ft]]
 rw[d8,bc,bc];simp
lemma F_fd (R:Room) (x v:ℂ):fderiv ℝ R.F x v=fderiv ℝ (R.A 1) x v+fderiv ℝ (R.B 1) x v*I:=by
 have a:=ofRealCLM.hasFDerivAt.comp x (cdd (R.A_s 1) x).hasFDerivAt
 have b:=(ofRealCLM.hasFDerivAt.comp x (cdd (R.B_s 1) x).hasFDerivAt).mul_const I
 have e:fderiv ℝ R.F x=_:=(a.fun_add b).fderiv
 rw[e];simp;ring
lemma Room.g_tang {x T:ℂ} (hx:x∈frontier R.D) (hT:fderiv ℝ R.ρ x T=0) (hT0:T≠0) :
  ∃l:ℝ,l≠0/\T=l•(I*gd R.ρ x) /\
   fderiv ℝ R.F x (I*gd R.ρ x)=(2*fderiv ℝ (fderiv ℝ R.ρ) x T T/(l^2*‖gd R.ρ x‖^2):ℝ)*I*R.F x:=by
 set N:=gd R.ρ x
 have hN:=R.gd_ne hx
 have hN':N≠0:=hN
 have hNc:conj N≠0:=by simpa using hN'
 have hIN:fderiv ℝ R.ρ x (I*N)=0:=by have:=fR R.ρ x;rw[c7,kt] at this;exact this
 obtain⟨l,hl⟩:=jJ (A:=fderiv ℝ R.ρ x) (λh=>by obtain⟨v,hv⟩:=R.grad_ne hx;rw[h] at hv;simp at hv) (cN I_ne_zero hN') hIN hT
 have hl0:l≠0:=λh=>hT0 (by rw[hl,h,dH])
 refine⟨l,hl0,hl,?_⟩
 set A:=fderiv ℝ (gd R.ρ) x T
 have hA:A=⟨fderiv ℝ (fderiv ℝ R.ρ) x T 1,fderiv ℝ (fderiv ℝ R.ρ) x T I⟩:=gy (cdf2 R.smooth x) T
 have hH:fderiv ℝ (fderiv ℝ R.ρ) x T T=l*(conj N*A).im:=by
  rw[eT (fderiv ℝ (fderiv ℝ R.ρ) x T) T,hA,jI,conj_re,qv]
  rw[hl];simp[N];ring
 have dg:HasFDerivAt (gd R.ρ) (fderiv ℝ (gd R.ρ) x) x:=((fj (cdf2 R.smooth x)).differentiableAt fN).hasFDerivAt
 have dgc:HasFDerivAt (λy=>conj (gd R.ρ y)) (conjCLE.toContinuousLinearMap.comp (fderiv ℝ (gd R.ρ) x)) x:=
  conjCLE.toContinuousLinearMap.hasFDerivAt.comp x dg
 have hu:=(((cdd R.F_s x).hasFDerivAt).mul dgc).fun_add dg
 have hz:fderiv ℝ (λy=>R.F y*conj (gd R.ρ y)+gd R.ρ y) x T=0:=R.tang' hx hu.differentiableAt
  (ac λy hy=>by
   have:conj (gd R.ρ y)≠0:=by simpa using R.gd_ne hy
   rw[R.F_w hy,Room.g,bS _ this];ring) hT
 have hFx:R.F x*conj N = -N:=by rw[R.F_w hx,Room.g,bS _ hNc]
 have e:fderiv ℝ (λy=>R.F y*conj (gd R.ρ y)+gd R.ρ y) x=_:=hu.fderiv
 rw[e] at hz
 have hz':R.F x*conj A+conj N*fderiv ℝ R.F x T+A=0:=by simpa[A] using hz
 have hFT:fderiv ℝ R.F x T=l*fderiv ℝ R.F x (I*N):=by rw[hl,bc,ie]
 have im1:A*conj N-N*conj A=2*((conj N*A).im:ℂ)*I:=by
  have:=Complex.sub_conj (conj N*A)
  rw[gp,jr] at this
  push_cast at this
  linear_combination this
 have hnn:N*conj N=((‖N‖^2:ℝ):ℂ):=by rw[eD,ak]
 have hn0:((‖N‖^2:ℝ):ℂ)≠0:=by rw[<-hnn];exact cN hN' hNc
 have hl':(l:ℂ)≠0:=by exact_mod_cast hl0
 rw[hH]
 have goal:(l:ℂ)*fderiv ℝ R.F x (I*N)*(N*conj N)=2*((conj N*A).im:ℂ)*I*R.F x:=by
  rw[<-hFT,<-im1]
  linear_combination N*hz'-A*hFx
 have e3:((2*(l*(conj N*A).im)/(l^2*‖N‖^2):ℝ):ℂ)=2*((conj N*A).im:ℂ)/(l*((‖N‖^2:ℝ):ℂ)):=by push_cast;field_simp
 rw[e3,da,da,eq_div_iff (cN hl' hn0),<-hnn]
 linear_combination goal
lemma Room.JJ_pos:∃K,IsCompact K/\K⊆R.D/\0<jj R K 1:=by
 obtain⟨x,hx,T,hT,hT0,hH⟩:=R.far
 obtain⟨l,hl0,hl,hF⟩:=R.g_tang hx hT hT0
 set N:=gd R.ρ x
 have hN:N≠0:=R.gd_ne hx
 set κ:=2*fderiv ℝ (fderiv ℝ R.ρ) x T T/(l^2*‖N‖^2)
 have hκ:κ<0:=div_neg_of_neg_of_pos (by linarith) (by positivity)
 have hF1:‖R.F x‖=1:=by rw[R.F_w hx,R.g_norm hx]
 have hF0:R.F x≠0:=aE.1 (by rw[hF1];exact eX)
 set p:=R.A 1 x
 set q:=R.B 1 x
 have hFx:R.F x=p+q*I:=rfl
 have hpq:p^2+q^2=1:=by
  have:normSq (R.F x)=1:=by rw[ak,hF1,dW]
  rwa [hFx,eW] at this
 set u:ℂ->ℝ:=λy=>1+(-p*R.A 1 y + -q*R.B 1 y)
 have hus:ContDiff ℝ ∞ u:=am.add ((am.mul (R.A_s 1)).add (am.mul (R.B_s 1)))
 have hsm:∀(c:ℝ) {f:ℂ->ℝ},HarmonicContOnCl f R.D->HarmonicContOnCl (λy=>c*f y) R.D:=λc f h=>by exact⟨λy hy=>(h.harmonicOnNhd y hy).const_smul (c:=c),aA.mul h.continuousOn⟩
 have huh:HarmonicContOnCl u R.D:=bI.add ((hsm _ (R.A_h 1)).add (hsm _ (R.B_h 1)))
 have hFd:∀v,fderiv ℝ u x v = -(conj (R.F x)*fderiv ℝ R.F x v).re:=λv=>by
  have:=(((cdd (R.A_s 1) x).hasFDerivAt.const_mul (-p)).fun_add ((cdd (R.B_s 1) x).hasFDerivAt.const_mul (-q))).const_add 1
  have e:fderiv ℝ u x=_:=this.fderiv
  rw[e,F_fd,hFx];simp;ring
 have hu0:u x=0:=by simp only[u];linarith
 have hunn:∀y∈frontier R.D,0<=u y:=λy hy=>by
  have:normSq (R.F y)=1:=by rw[ak,R.F_w hy,R.g_norm hy,dW]
  rw[show R.F y=R.A 1 y+R.B 1 y*I from rfl,eW] at this
  simp only[u];nlinarith[ao (p-R.A 1 y),ao (q-R.B 1 y)]
 have hupos:∃y∈frontier R.D,0<u y:=by
  by_contra hcon;push Not at hcon
  have hc:∀y∈frontier R.D,R.F y-R.F x=0:=λy hy=>by
   have h0:=cZ (hcon y hy) (hunn y hy)
   have:normSq (R.F y)=1:=by rw[ak,R.F_w hy,R.g_norm hy,dW]
   rw[show R.F y=R.A 1 y+R.B 1 y*I from rfl,eW] at this
   simp only[u] at h0
   have h2:(p-R.A 1 y)^2+(q-R.B 1 y)^2=0:=by nlinarith
   have h3:p-R.A 1 y=0:=by nlinarith[ao (p-R.A 1 y),ao (q-R.B 1 y)]
   have h4:q-R.B 1 y=0:=by nlinarith[ao (p-R.A 1 y),ao (q-R.B 1 y)]
   rw[hFx,show R.F y=R.A 1 y+R.B 1 y*I from rfl,<-dD.1 h3,<-dD.1 h4,bR]
  have h1:=R.tang hx ((cdd R.F_s x).sub_const (R.F x)) hc (v:=I*N) (by
   have:=fR R.ρ x;rw[c7,kt] at this;exact this)
  rw[fderiv_sub_const,hF] at h1
  exact cN (cN (by exact_mod_cast hκ.ne) I_ne_zero) hF0 h1
 obtain⟨P,hP,hPu⟩:=hupos
 obtain⟨ε,hε,c,hc,hh⟩:=R.hopf huh hunn (R.smp huh hunn hP hPu)
 have hNN:fderiv ℝ R.ρ x N=‖N‖^2:=by rw[jf,c9];ring
 have hN2:0<‖N‖^2:=by positivity
 have hd:=(R.side (f:=λy=>c*R.ρ y-u y) hx (((R.diff x).const_mul c).sub (cdd hus x)) (by
  have:∀ᶠ y in 𝓝 x,R.ρ y<ε:=R.smooth.continuous.continuousAt.eventually_lt_const (by rw[R.zero x hx];exact hε)
  filter_upwards[this] with y hy hyD
  rw[hu0,R.zero x hx];linarith[hh y hyD hy])).1 N (by rw[hNN];exact hN2)
 rw[dQ ((R.diff x).const_mul c) (cdd hus x),ew (R.diff x),cF,aF,hNN,hFd,ap] at hd
 have hre:(conj (R.F x)*fderiv ℝ R.F x N).re<0:=by nlinarith[iA hc hN2]
 have hJ:(conj (fderiv ℝ R.F x N)*fderiv ℝ R.F x (I*N)).im=‖N‖^2*JJ R x:=by
  rw[nG _ N,nG _ (I*N),F_fd,F_fd,<-ak,aH];unfold JJ jac
  simp;ring
 have hJpos:0<JJ R x:=by
  have:0<‖N‖^2*JJ R x:=by
   rw[<-hJ,hF]
   have e:conj (fderiv ℝ R.F x N)*(κ*I*R.F x)=κ*(I*conj (conj (R.F x)*fderiv ℝ R.F x N)):=by rw[gp,jr];ring
   rw[e,cD,I_mul_im,conj_re]
   exact mul_pos_of_neg_of_neg hκ hre
  exact pos_of_mul_pos_right this hN2.le
 have hev:∀ᶠ y in 𝓝 x,0<JJ R y:=(gf R).continuousAt.eventually_const_lt hJpos
 obtain⟨y,hy,hyD⟩:=mem_closure_iff_nhds.1 (R.fr_sub hx) _ hev
 have:R.D∩{y | 0<JJ R y}∈𝓝 y:=(R.op.inter (qD ai (gf R))).mem_nhds ⟨hyD,hy⟩
 obtain⟨δ,hδ,hb⟩:=ef.mem_iff.1 this
 refine⟨closedBall y δ,eL y δ,λz hz=>(hb hz).1,?_⟩
 unfold jj
 refine(setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).2 ?_
 ·refine(eA measurableSet_closedBall).2 (ac λz hz=>fy (hb hz).2)
 ·exact(gf R).continuousOn.integrableOn_compact (eL y δ)
 ·refine lt_of_lt_of_le (measure_ball_pos volume y hδ) (iu λz hz=>?_)
  exact⟨ne_of_gt (hb (aS hz)).2,aS hz⟩
end
section
variable{R:Room} {r:ℝ}
lemma Room.all_dir {e:ℂ} (he:‖e‖=1):∃P∈frontier R.D,0<(R.g P*e).im:=by
 obtain⟨d,hd⟩:=IsAlgClosed.exists_pow_nat_eq (-I*conj e) (n:=2) (by norm_num)
 have hdn:‖d‖=1:=by
  have:‖d‖^2=1:=by rw[<-dM,hd];simp[he]
  exact(pow_eq_one_iff_of_nonneg (ah _) two_ne_zero).1 this
 have hdd:d*conj d=1:=by rw[eD,ak,hdn];simp
 have hee:conj e*e=1:=by rw[bX,eD,ak,he];simp
 set A:ℂ →L[ℝ] ℝ:=innerSL ℝ d
 have hA:∀y,A y=(conj d*y).re:=λy=>by simp[A,inner];ring
 obtain⟨P,hP,hm⟩:=R.cpt.exists_isMaxOn R.conn.nonempty.closure A.continuous.continuousOn
 have hPf:P∈frontier R.D:=(R.cl_cases hP).resolve_left λhD=>by
  have:IsLocalMax A P:=by filter_upwards[R.op.mem_nhds hD] with y hy using hm (ag hy)
  have:=this.fderiv_eq_zero
  rw[A.fderiv] at this
  have h1:=hA d
  rw[this,bX,hdd] at h1;simp at h1
 refine⟨P,hPf,?_⟩
 set N:=gd R.ρ P
 have hN:N≠0:=R.gd_ne hPf
 have h2:=(R.side hPf A.differentiableAt (ac λy hy=>hm (ag hy))).2 (I*N) (by
  have:=fR R.ρ P;rw[c7,kt] at this;exact this)
 rw[A.fderiv,hA] at h2
 have h3:(conj d*N).im=0:=by
  have:(conj d*(I*N)).re = -(conj d*N).im:=by simp;ring
  linarith
 have h4:conj d*N=((conj d*N).re:ℂ):=dF (by simp) (by simp[h3])
 set c:=(conj d*N).re
 have h5:N=c*d:=by rw[<-h4];linear_combination (-N)*hdd
 have hc:(c:ℂ)≠0:=λh=>hN (by rw[h5,h,eC])
 have hd0:conj d≠0:=λh=>by rw[h,cx] at hdd;exact zero_ne_one hdd
 have h6:R.g P = -d^2:=by
  unfold Room.g
  change -N/conj N=_
  rw[h5,gp,conj_ofReal,div_eq_iff (cN hc hd0)]
  linear_combination ((c:ℂ)*d)*hdd
 have:R.g P*e=I:=by rw[h6,hd];linear_combination I*hee
 rw[this,I_im];exact eX
lemma Room.g_cont:ContinuousOn R.g (frontier R.D):=λx hx=>by
 have hN:gd R.ρ x≠0:=R.gd_ne hx
 have c1:ContinuousAt (gd R.ρ) x:=(fj (cdf2 R.smooth x)).continuousAt
 exact(c1.neg.div (dj.continuousAt.comp c1) (by simpa using hN)).continuousWithinAt
lemma Room.exists_low {K:Set ℂ} (hK:IsCompact K) (hKD:K⊆R.D):∃m > (0:ℝ),∀e:ℂ,‖e‖=1 ->
  ∃h:ℂ->ℝ,HarmonicContOnCl h R.D/\(∀x∈frontier R.D,h x=max 0 (R.g x*e).im)/\∀y∈K,m<=h y:=by
 have hb:∀x∈frontier R.D,jq R.D x:=λx hx=>gH (R.wall x hx)
 have hex:∀e:ℂ,∃u:ℂ->ℝ,HarmonicContOnCl u R.D/\∀x∈frontier R.D,u x=max 0 (R.g x*e).im:=λe=>
  gY R.op R.bdd hb (aA.sup (dG.comp_continuousOn (R.g_cont.mul aA)))
 choose h h1 h2 using hex
 have hlip:∀e e':ℂ,∀x∈closure R.D,|h e x-h e' x|<=‖e-e'‖:=λe e'=>R.cmp (h1 e) (h1 e') λx hx=>by
  rw[h2 e x hx,h2 e' x hx]
  refine(abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw[bR,mf,gM (ar _),<-fm,<-lY]
  refine(aN _).trans ?_
  rw[aw,R.g_norm hx,bz]
 have hcl:K⊆closure R.D:=hKD.trans ag
 have hcont:ContinuousOn (λp:ℂ× ℂ=>h p.1 p.2) (sphere 0 1 ×ˢ K):=by
  rintro⟨e0,x0⟩ ⟨-,hx0⟩
  have t2:Tendsto (λp:ℂ× ℂ=>h e0 p.2) (𝓝[sphere 0 1 ×ˢ K] (e0,x0)) (𝓝 (h e0 x0)):=by
   have:=((h1 e0).continuousOn.mono hcl) x0 hx0
   exact this.tendsto.comp (ey.continuousWithinAt.tendsto_nhdsWithin λp hp=>hp.2)
  have t1:Tendsto (λp:ℂ× ℂ=>h p.1 p.2-h e0 p.2) (𝓝[sphere 0 1 ×ˢ K] (e0,x0)) (𝓝 0):=by
   have t3:Tendsto (λp:ℂ× ℂ=>‖p.1-e0‖) (𝓝[sphere 0 1 ×ˢ K] (e0,x0)) (𝓝 0):=by
    have:Continuous λp:ℂ× ℂ=>‖p.1-e0‖:=by fun_prop
    simpa using(this.tendsto (e0,x0)).mono_left aZ
   refine squeeze_zero_norm' ?_ t3
   filter_upwards[aQ] with p hp using hlip _ _ _ (hcl hp.2)
  have:=t1.add t2
  simp only[km,eo] at this
  exact this
 have hpos:∀e:ℂ,‖e‖=1->∀y∈R.D,0<h e y:=λe he=>by
  obtain⟨P,hP,hPe⟩:=R.all_dir he
  exact R.smp (h1 e) (λx hx=>by rw[h2 e x hx];exact cP _ _) hP (by rw[h2 e P hP];exact lt_max_of_lt_right hPe)
 rcases K.eq_empty_or_nonempty with rfl | hne
 ·exact⟨1,eX,λe he=>⟨h e,h1 e,h2 e,λy hy=>hy.elim⟩⟩
 ·obtain⟨p,hp,hmin⟩:=((jc (0:ℂ) 1).prod hK).exists_isMinOn
   ((NormedSpace.sphere_nonempty.2 aW).prod hne) hcont
  refine⟨h p.1 p.2,hpos _ (by simpa using hp.1) _ (hKD hp.2),λe he=>⟨h e,h1 e,h2 e,λy hy=>?_⟩⟩
  exact hmin (show(e,y)∈sphere (0:ℂ) 1 ×ˢ K from⟨by simpa using he,hy⟩)
lemma ql {z:ℂ} (hz:‖z‖<1) (b:ℝ):π/2*max 0 (z*ex (-b)).im<=aa b (b+π) z:=by
 have hp:=(kL hz (s:=b) (t:=b+π) (by linarith[cQ]) (by linarith[cQ])).1
 have hn:‖z*ex (-b)‖<1:=by rw[aw,cs,bf];exact hz
 rcases fe 0 (z*ex (-b)).im with h | h
 ·rw[gM h]
  have e1:ex (-(b+π)) = -ex (-b):=by have:=kC (-(b+π));rw[show -(b+π)+π = -b by ring] at this;rw[this,os]
  have a1:0<=sg (b+π) z:=by unfold sg;rw[Complex.arg_nonneg_iff,e1,mul_neg,kl,add_im,one_im,eo];exact h
  have a2:sg b z<=0:=by
   unfold sg
   have:(1-z*ex (-b)).im<=0:=by rw[fm,one_im,zero_sub];linarith
   rcases this.lt_or_eq with h' | h'
   ·exact(Complex.arg_neg_iff.2 h').le
   ·refine cO (Complex.arg_eq_zero_iff.2 ⟨(fS hz b).le,h'⟩)
  have:(z*ex (-b)).im<=1:=(aD _).trans ((aN _).trans hn.le)
  unfold aa
  nlinarith[cQ]
 ·rw[iC h,cx];exact hp.le
def hf (R:Room) (r a:ℝ) (y:ℂ):ℝ:=π/2+(R.S r a y-R.S r (a+π) y)
lemma rd (h0:0<r) (h1:r<1) {m:ℝ} {K:Set ℂ} (hKD:K⊆R.D) (hm:∀e:ℂ,‖e‖=1 ->
  ∃h:ℂ->ℝ,HarmonicContOnCl h R.D/\(∀x∈frontier R.D,h x=max 0 (R.g x*e).im)/\∀y∈K,m<=h y) (a:ℝ) :
  ∀y∈K,π/2*r*m<=hf R r a y:=by
 obtain⟨h,hh,hw,hK⟩:=hm (ex (-(a+π))) (cs _)
 have hc:HarmonicContOnCl (λy=>π/2*r*h y) R.D:=
  ⟨λy hy=>(hh.harmonicOnNhd y hy).const_smul (c:=π/2*r),aA.mul hh.continuousOn⟩
 intro y hy
 have:=eQ R.op R.bdd hc (ps (R:=R) h0 h1 (π/2) a (a+π)).2 (λx hx=>by
  have e:π/2+(R.S r a x-R.S r (a+π) x)=aa (a+π) (a+π+π) (r*R.g x):=by unfold aa;rw[S_w h0 h1 _ hx,S_w h0 h1 _ hx,show a+π+π=a+2*π by ring,lS];ring
  rw[e,hw x hx]
  refine dm (cO ?_) (ql (lf h0 h1 (R.g_norm hx).le) (a+π))
  rw[eP (r:ℂ),cD,eP,mul_max_of_nonneg _ _ h0.le,cx]) y (ag (hKD hy))
 exact(ab (hK y hy) (by positivity)).trans this
lemma ry (h0:0<r) (h1:r<1) {s:ℝ} (hs0:0<s) (hs1:s<π) (a:ℝ) {y:ℂ} (hy:y∈closure R.D) :
  0<p1 R r s a y/\0<p2 R r s a y/\0<p3 R r s a y/\0<p4 R r s a y:=by
 have w:=λ(y:ℂ) (hy:y∈frontier R.D)=>mpos (lf h0 h1 (R.g_norm hy).le) a hs0 hs1
 exact⟨R.pos_ext (ps (R:=R) h0 h1 (s/2) (a+s) a).2 (λy hy=>by have e:=pw1 h0 h1 s a hy;unfold p1 at e;rw[e];exact(w y hy).1) y hy,
  R.pos_ext (ps (R:=R) h0 h1 ((π-s)/2) (a+π) (a+s)).2 (λy hy=>by have e:=pw2 h0 h1 s a hy;unfold p2 at e;rw[e];exact(w y hy).2.1) y hy,
  R.pos_ext (ps (R:=R) h0 h1 (s/2) (a+π+s) (a+π)).2 (λy hy=>by have e:=pw3 h0 h1 s a hy;unfold p3 at e;rw[e];exact(w y hy).2.2.1) y hy,
  R.pos_ext (ps (R:=R) h0 h1 ((π-s)/2) a (a+π+s)).2 (λy hy=>by have e:=pw4 h0 h1 s a hy;unfold p4 at e;rw[e];exact(w y hy).2.2.2) y hy⟩
lemma nk {μ H:ℝ} (h0:0<μ) (h1:μ<=H) (h2:H<=π-μ):Real.sin μ<=Real.sin H:=by
 rcases fe H (π/2) with h | h
 ·exact kR (by linarith[cQ]) h h1
 ·rw[<-Real.sin_pi_sub H]
  exact kR (by linarith[cQ]) (by linarith) (by linarith)
lemma Room.om_low {K:Set ℂ} (hK:IsCompact K) (hKD:K⊆R.D):∃c > (0:ℝ),∀r,1/2<=r->r<1 ->
  ∀s∈Ioo 0 π,∀a,∀y∈K,c*Real.sin s^2<=om (Real.sin (s/2)^2) (p1 R r s a y-p3 R r s a y,p2 R r s a y-p4 R r s a y):=by
 obtain⟨m,hm,hlow⟩:=R.exists_low hK hKD
 set μ:=min (π/4*m) (π/2)
 have hμ:0<μ:=iR (by positivity) (by positivity)
 have hsμ:0<Real.sin μ:=cM hμ (by linarith[aI (π/4*m) (π/2),cQ])
 refine⟨Real.sin μ^2/2,by positivity,λr hr0 h1 s hs a y hy=>?_⟩
 have h0:0<r:=by linarith
 have hyc:=ag (hKD hy)
 have hH:∀a,μ<=hf R r a y:=λa=>by
  refine dm ((aO _ _).trans ?_) (rd h0 h1 hKD hlow a y hy)
  have:0<=π*m:=by positivity
  nlinarith
 have hH2:∀a,hf R r a y<=π-μ:=λa=>by
  have:=hH (a+π)
  have e:hf R r (a+π) y=π-hf R r a y:=by
   unfold hf
   have:R.S r (a+π+π) y=R.S r a y:=R.uniq (S_h h0 h1 _) (S_h h0 h1 _) (λx hx=>by rw[S_w h0 h1 _ hx,S_w h0 h1 _ hx,show a+π+π=a+2*π by ring,lS]) y hyc
   rw[this];ring
  linarith
 obtain⟨q1,q2,q3,q4⟩:=ry (R:=R) h0 h1 hs.1 hs.2 a hyc
 obtain⟨sp,cp,x0,x1⟩:=sinx hs.1 hs.2
 have hsum:p1 R r s a y+p2 R r s a y+p3 R r s a y+p4 R r s a y=π:=by unfold p1 p2 p3 p4;ring
 obtain⟨f1,f2,f3,f4⟩:=four x0 x1 q1 q2 q3 q4 hsum
 have e1:p3 R r s a y+p4 R r s a y=hf R r a y:=by unfold p3 p4 hf;ring
 have e2:p2 R r s a y+p3 R r s a y=π-hf R r (a+s) y:=by unfold p2 p3 hf;rw[show a+s+π=a+π+s by ring];ring
 have s1:Real.sin μ<=Real.sin (p3 R r s a y+p4 R r s a y):=by rw[e1];exact nk hμ (hH a) (hH2 a)
 have s2:Real.sin μ<=Real.sin (p2 R r s a y+p3 R r s a y):=by rw[e2,Real.sin_pi_sub];exact nk hμ (hH _) (hH2 _)
 have e3:Real.sin s^2=4*(Real.sin (s/2)^2*(1-Real.sin (s/2)^2)):=by
  have a1:=Real.sin_two_mul (s/2);rw[show 2*(s/2)=s by ring] at a1
  have a2:=bq (s/2)
  rw[a1];linear_combination (4*Real.sin (s/2)^2)*a2
 set x:=Real.sin (s/2)^2
 have hx1:0<x*(1-x):=iA x0 (by linarith)
 unfold om
 simp only
 set W:=(1-x)*Real.cos (p1 R r s a y-p3 R r s a y)-x*Real.cos (p2 R r s a y-p4 R r s a y)
 have hW:0<1-W^2:=by nlinarith
 have hq:√(1-W^2)<=1:=Real.sqrt_le_one.2 (by nlinarith[ao W])
 have hq0:0<√(1-W^2):=gu.2 hW
 have hnum:x*(1-x)*(2*Real.sin μ^2)<=x*(1-x)*(Real.cos (p1 R r s a y-p3 R r s a y)+Real.cos (p2 R r s a y-p4 R r s a y)):=by
  refine ab ?_ hx1.le
  rw[f4]
  have:=aV s1 s2 hsμ.le (hsμ.le.trans s1)
  nlinarith
 rw[e3,df hq0]
 have hz:0<=x*(1-x)*(2*Real.sin μ^2):=by positivity
 calc
  _=x*(1-x)*(2*Real.sin μ^2)*√(1-W^2):=by ring
  _<=x*(1-x)*(2*Real.sin μ^2)*1:=ab hq hz
  _<=_:=by rw[bf];exact hnum
lemma Room.radial (h0:0<r):2*MQ R r=2*r^2/(1+r^2) *∫y in R.D,JJ R y:=by
 set q:=r^2
 have hq:0<q:=by positivity
 set u:=R.A 1
 set v:=R.B 1
 have us:ContDiff ℝ ∞ u:=R.A_s 1
 have vs:ContDiff ℝ ∞ v:=R.B_s 1
 set t:ℂ->ℝ:=λy=>u y^2+v y^2
 have ts:ContDiff ℝ ∞ t:=(us.pow 2).add (vs.pow 2)
 have tn:∀y,0<1+q*t y:=λy=>by simp only[t];positivity
 set k:ℂ->ℝ:=λy=>q/(1+q*t y)-q/(1+q)
 have ks:ContDiff ℝ ∞ k:=(am.div (am.add (am.mul ts)) λy=>(tn y).ne').sub am
 have kd:∀y w,fderiv ℝ k y w = -(q^2/(1+q*t y)^2)*(2*u y*fderiv ℝ u y w+2*v y*fderiv ℝ v y w):=λy w=>by
  have a1:HasFDerivAt t _ y:=((cdd us y).hasFDerivAt.pow 2).fun_add ((cdd vs y).hasFDerivAt.pow 2)
  have a2:=((hasDerivAt_inv (tn y).ne').comp_hasFDerivAt y ((a1.const_mul q).const_add 1)).const_mul q
  have a3:HasFDerivAt k _ y:=(a2.sub_const (q/(1+q)))
  rw[a3.fderiv]
  simp;field_simp;ring
 set V:ℂ->ℂ:=λy=>(k y*v y)•(I*gd u y)-(k y*u y)•(I*gd v y)
 have c1:∀y,ContDiffAt ℝ 1 (λy=>(k y*v y)•(I*gd u y)) y:=λy=>
  (cdf1 (ks.mul vs) y).smul (bd.mul (fj (cdf2 us y)))
 have c2:∀y,ContDiffAt ℝ 1 (λy=>(k y*u y)•(I*gd v y)) y:=λy=>
  (cdf1 (ks.mul us) y).smul (bd.mul (fj (cdf2 vs y)))
 have hdv:∀y,dvg V y=2*(q*JJ R y/(1+q*t y)^2)-2*q/(1+q)*JJ R y:=λy=>by
  have e:dvg V y=dvg (λy=>(k y*v y)•(I*gd u y)) y-dvg (λy=>(k y*u y)•(I*gd v y)) y:=by
   unfold dvg
   have:fderiv ℝ V y=_:=dQ ((c1 y).differentiableAt fN) ((c2 y).differentiableAt fN)
   rw[this];simp;ring
  have m1:∀w,fderiv ℝ (λy=>k y*v y) y w=k y*fderiv ℝ v y w+v y*fderiv ℝ k y w:=λw=>by rw[fderiv_fun_mul (cdd ks y) (cdd vs y)];simp
  have m2:∀w,fderiv ℝ (λy=>k y*u y) y w=k y*fderiv ℝ u y w+u y*fderiv ℝ k y w:=λw=>by rw[fderiv_fun_mul (cdd ks y) (cdd us y)];simp
  have g1:DifferentiableAt ℝ (λy=>I*gd u y) y:=((fj (cdf2 us y)).differentiableAt fN).const_mul I
  have g2:DifferentiableAt ℝ (λy=>I*gd v y) y:=((fj (cdf2 vs y)).differentiableAt fN).const_mul I
  rw[e,fk (cdd (ks.mul vs) y) g1,fk (cdd (ks.mul us) y) g2,jh (cdf2 us y),jh (cdf2 vs y),m1,m2,kd,kd]
  have j1:fderiv ℝ u y (I*gd u y)=0:=by rw[fW];unfold jac;ring
  have j2:fderiv ℝ v y (I*gd v y)=0:=by rw[fW];unfold jac;ring
  have j3:fderiv ℝ v y (I*gd u y)=JJ R y:=by rw[fW];unfold JJ jac;simp only[u,v];ring
  have j4:fderiv ℝ u y (I*gd v y) = -JJ R y:=by rw[fW];rfl
  rw[j1,j2,j3,j4]
  have:=(tn y).ne'
  have h1q:1+q≠0:=by positivity
  have ht:v y^2=t y-u y^2:=by simp only[t];ring
  simp only[k]
  field_simp
  ring_nf
  simp only[ht]
  ring
 have hg:=R.green0 (V:=V) (λx _=>(c1 x).sub (c2 x)) λx hx=>by
  have:t x=1:=by
   have:normSq (R.F x)=1:=by rw[ak,R.F_w hx,R.g_norm hx,dW]
   rwa [show R.F x=R.A 1 x+R.B 1 x*I from rfl,eW] at this
  have:k x=0:=by simp only[k];rw[this,bf,bR]
  simp[V,this]
 simp only[hdv] at hg
 have cJ:=gf R
 have ct:=ts.continuous
 have i1:IntegrableOn (λy=>q*JJ R y/(1+q*t y)^2) R.D:=by
  refine R.int_on (jp ?_)
  exact(ai.mul cJ).div (by fun_prop) λy=>(pow_pos (tn y) 2).ne'
 have i2:IntegrableOn (JJ R) R.D:=R.int_on cJ.continuousOn
 have hg':(∫y in R.D,2*(q*JJ R y/(1+q*t y)^2)) -∫y in R.D,2*q/(1+q)*JJ R y=0:=
  (eh (i1.const_mul 2) (i2.const_mul _)).symm.trans hg
 rw[aj,aj] at hg'
 have e:MQ R r =∫y in R.D,q*JJ R y/(1+q*t y)^2:=by
  unfold MQ
  congr 1;funext y
  rw[show R.F y=R.A 1 y+R.B 1 y*I from rfl,bQ,kX,eW]
  simp only[q,t];congr 3;ring
 rw[e];linarith
lemma Room.pull_pos (R:Room):∃r,0<r/\r<1/\0<EE R r +∫y in R.D,JJ R y:=by
 obtain⟨K,hK,hKD,hj⟩:=R.JJ_pos
 obtain⟨c,hc,hom⟩:=R.om_low hK hKD
 set J:=∫y in R.D,JJ R y
 set j:=jj R K 1
 have hcj:0<c*j:=iA hc hj
 have hlim:Tendsto (λr:ℝ=>4*c*(r^2*j)+(1-r^2)/(1+r^2)*J) (𝓝[<] 1) (𝓝 (4*c*(1^2*j)+(1-1^2)/(1+1^2)*J)):=by
  refine Tendsto.mono_left (ContinuousAt.tendsto ?_) aZ
  have:(1:ℝ)+1^2≠0:=by norm_num
  fun_prop (disch:=assumption)
 have hev:=hlim.eventually_const_lt (u:=0) (by norm_num;linarith)
 have hev2:∀ᶠ r:ℝ in 𝓝[<] 1,r∈Ioo (1/2:ℝ) 1:=Ioo_mem_nhdsLT (by norm_num)
 obtain⟨r,h1,h2⟩:=(hev.and hev2).exists
 have h0:0<r:=by linarith[h2.1]
 refine⟨r,h0,h2.2,?_⟩
 have hE:=rt h0 h2.2 hK.measurableSet hKD hc.le (hom r h2.1.le h2.2)
 rw[R.radial h0] at hE
 have e:(1-r^2)/(1+r^2)*J=J-2*r^2/(1+r^2)*J:=by
  have:1+r^2≠0:=by positivity
  field_simp;ring
 rw[e] at h1
 linarith
end
def PP (t:ℝ):ℝ:=-expNegInvGlue (1-t)
def ph (t:ℝ):ℝ:=deriv PP t
lemma PP_s:ContDiff ℝ ∞ PP:=(expNegInvGlue.contDiff.comp (am.sub kI)).neg
lemma ph_s:ContDiff ℝ ∞ ph:=(qj.1 PP_s).2
lemma PP_d (t:ℝ):HasDerivAt PP (ph t) t:=(PP_s.differentiable (by simp) t).hasDerivAt
lemma ph_d (t:ℝ):HasDerivAt ph (deriv ph t) t:=(ph_s.differentiable (by simp) t).hasDerivAt
lemma qp:Monotone PP:=λa b h=>neg_le_neg (expNegInvGlue.monotone (by linarith))
lemma qx (t:ℝ):0<=ph t:=qp.deriv_nonneg
lemma PP_z {t:ℝ} (h:1<=t):PP t=0:=by unfold PP;rw[expNegInvGlue.zero_of_nonpos (by linarith),neg_zero]
lemma ph_z {t:ℝ} (h:1<=t):ph t=0:=by
 rcases h.eq_or_lt with rfl | h
 ·have h1:HasDerivWithinAt PP (ph 1) (Ici 1) 1:=(PP_d 1).hasDerivWithinAt
  have h2:HasDerivWithinAt PP 0 (Ici 1) 1:=
   (hasDerivWithinAt_const (1:ℝ) (Ici 1) (0:ℝ)).congr (λx hx=>PP_z hx) (PP_z aJ)
  exact(uniqueDiffWithinAt_Ici 1).eq_deriv _ h1 h2
 ·have:PP =ᶠ[𝓝 t] λ_=>0:=by filter_upwards[lt_mem_nhds h] with x hx using PP_z hx.le
  unfold ph;rw[this.deriv_eq];simp
def kk (ε:ℝ) (c x:ℂ):ℝ:=(ε^2)⁻¹*ph (‖x-c‖^2/ε^2)
def GG (ε:ℝ) (c x:ℂ):ℝ:=PP (‖x-c‖^2/ε^2)
lemma oF (c:ℂ) (ε:ℝ):ContDiff ℝ ∞ λx:ℂ=>‖x-c‖^2/ε^2:=
 ((kI.sub am).norm_sq ℝ).div_const _
lemma kk_s (ε:ℝ) (c:ℂ):ContDiff ℝ ∞ (kk ε c):=am.mul (ph_s.comp (oF c ε))
lemma GG_s (ε:ℝ) (c:ℂ):ContDiff ℝ ∞ (GG ε c):=PP_s.comp (oF c ε)
lemma ge1 {ε:ℝ} (hε:0<ε) {c x:ℂ} (h:x∉closedBall c ε):1<=‖x-c‖^2/ε^2:=by
 rw[cy,aq,kr] at h
 rw[one_le_div (by positivity)]
 exact aG hε.le h.le 2
lemma kk_z {ε:ℝ} (hε:0<ε) {c x:ℂ} (h:x∉closedBall c ε):kk ε c x=0:=by unfold kk;rw[ph_z (ge1 hε h),cx]
lemma GG_z {ε:ℝ} (hε:0<ε) {c x:ℂ} (h:x∉closedBall c ε):GG ε c x=0:=PP_z (ge1 hε h)
lemma ni {f:ℂ->ℝ} {c:ℂ} {ε:ℝ} (h:∀x∉closedBall c ε,f x=0):tsupport f⊆closedBall c ε:=
 cL (λx hx=>by_contra λhn=>hx (h x hn)) eN
lemma js {f:ℂ->ℝ} {c:ℂ} {ε:ℝ} (h:∀x∉closedBall c ε,f x=0):HasCompactSupport f:=
 ds (eL c ε) h
lemma oG (c x:ℂ) (ε:ℝ) (v:ℂ):fderiv ℝ (λx:ℂ=>‖x-c‖^2/ε^2) x v=2*((x-c).re*v.re+(x-c).im*v.im)/ε^2:=by
 have h1:HasFDerivAt (λx:ℂ=>‖x-c‖^2/ε^2) ((ε^2)⁻¹•(2•innerSL ℝ (x-c)).comp (ContinuousLinearMap.id ℝ ℂ)) x:=by
  have h0:HasFDerivAt (λx:ℂ=>x-c) (ContinuousLinearMap.id ℝ ℂ) x:=(fh x).sub_const c
  have:=(((it (F:=ℂ) (x-c)).hasFDerivAt.comp x h0)).mul_const (ε^2)⁻¹
  simpa only[pj,ms] using this
 rw[h1.fderiv];simp[inner];ring
lemma oU {ε:ℝ} (hε:0<ε) (c x:ℂ):Δ (GG ε c) x=4*(ε^2)⁻¹*(ph (‖x-c‖^2/ε^2)+‖x-c‖^2/ε^2*deriv ph (‖x-c‖^2/ε^2)):=by
 have hs:=λy=>cdd (oF c ε) y
 have hg:gd (GG ε c)=λy=>(2*(ε^2)⁻¹*ph (‖y-c‖^2/ε^2))•(y-c):=by
  funext y
  have:fderiv ℝ (GG ε c) y=_:=((PP_d _).comp_hasFDerivAt y (hs y).hasFDerivAt).fderiv
  rw[gd,this]
  simp only[aF,oG]
  rw[ie]
  apply dF
  ·rw[iq];simp;ring
  ·rw[cD];simp;ring
 have h2:HasFDerivAt (λy=>2*(ε^2)⁻¹*ph (‖y-c‖^2/ε^2)) _ x:=((ph_d _).comp_hasFDerivAt x (hs x).hasFDerivAt).const_mul _
 rw[<-gB (cdf2 (GG_s ε c) x),hg,fk h2.differentiableAt (by fun_prop),h2.fderiv]
 have:dvg (λy=>y-c) x=2:=by unfold dvg;rw[fderiv_sub_const];simp;norm_num
 rw[this]
 simp only[aF,oG,ap]
 rw[<-ak,aH];field_simp;ring
lemma ra {ε:ℝ} (hε:0<ε) (c x:ℂ):HasDerivAt (λε=>kk ε c x) (-(1/(2*ε))*Δ (GG ε c) x) ε:=by
 have a:HasDerivAt (λε:ℝ=>(ε^2)⁻¹) (-(2*ε)/(ε^2)^2) ε:=by exact((hasDerivAt_pow 2 ε).fun_inv (by positivity)).congr_deriv (by simp)
 have b:HasDerivAt (λε:ℝ=>‖x-c‖^2/ε^2) (‖x-c‖^2*(-(2*ε)/(ε^2)^2)) ε:=a.const_mul _
 have:=a.mul ((ph_d _).comp ε b)
 refine this.congr_deriv ?_
 rw[oU hε];simp only[Function.comp];field_simp;ring
lemma rx:∃C,∀t≥0,|ph t+t*deriv ph t|<=C:=by
 have hc:Continuous λt=>ph t+t*deriv ph t:=
  ph_s.continuous.add (gs.mul (qj.1 ph_s).2.continuous)
 obtain⟨C,hC⟩:=(du (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hc.continuousOn
 refine⟨max C 0,λt ht=>?_⟩
 rcases kv t 1 with h | h
 ·exact(hC t ⟨ht,h⟩).trans (cP _ _)
 ·have:ph =ᶠ[𝓝 t] λ_=>0:=by filter_upwards[lt_mem_nhds h] with x hx using ph_z hx.le
  rw[ph_z h.le,this.deriv_eq];simp
def Ann (m:Measure ℂ) (U:Set ℂ):Prop:=∀χ:ℂ->ℝ,ContDiff ℝ ∞ χ->HasCompactSupport χ->tsupport χ⊆U->∫x,Δ χ x∂m=0
variable{m:Measure ℂ} [IsFiniteMeasure m] {U:Set ℂ}
def ff (m:Measure ℂ) (ε:ℝ) (c:ℂ):ℝ:=∫x,kk ε c x∂m
lemma ma (hA:Ann m U) {c:ℂ} {a b:ℝ} (ha:0<a) (hab:a<=b) (hb:closedBall c b⊆U):ff m b c=ff m a c:=by
 obtain⟨C,hC⟩:=rx
 have hC0:0<=C:=(ar _).trans (hC 0 aJ)
 have hd:∀ε∈Icc a b,HasDerivAt (λε=>ff m ε c) 0 ε:=by
  intro ε hε
  have hε0:0<ε:=ha.trans_le hε.1
  have key:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=m) (F:=λε x=>kk ε c x)
   (F':=λε x=>-(1/(2*ε))*Δ (GG ε c) x) (x₀:=ε) (s:=Ioi (ε/2)) (bound:=λ_=>2/(ε/2)^3*C)
   (mq (by linarith)) (ac λe=>(kk_s e c).continuous.aestronglyMeasurable)
   ((kk_s ε c).continuous.integrable_of_hasCompactSupport (js λx hx=>kk_z hε0 hx))
   ((ai.mul (d9 (GG_s ε c))).aestronglyMeasurable)
   (ac λx e he=>by
    have he':ε/2<e:=he
    have he0:0<e:=by linarith
    rw[oU he0,ad]
    have e1:-(1/(2*e))*(4*(e^2)⁻¹*(ph (‖x-c‖^2/e^2)+‖x-c‖^2/e^2*deriv ph (‖x-c‖^2/e^2))) =
     -(2/e^3)*(ph (‖x-c‖^2/e^2)+‖x-c‖^2/e^2*deriv ph (‖x-c‖^2/e^2)):=by field_simp;ring
    rw[e1,aB,gN,ax (by positivity)]
    refine aV ?_ (hC _ (by positivity)) (ar _) (by positivity)
    have:=aG (by positivity:(0:ℝ)<=ε/2) he'.le 3
    exact pR (by norm_num) (by positivity) this)
   (ce _) (ac λx e he=>ra (by have:ε/2<e:=he;linarith) c x)
  have h2:=key.2
  rw[aj,hA _ (GG_s ε c) (js λx hx=>GG_z hε0 hx)
   ((ni λx hx=>GG_z hε0 hx).trans ((iI hε.2).trans hb)),cx] at h2
  exact h2
 exact constant_of_has_deriv_right_zero (f:=λε=>ff m ε c) (λε hε=>(hd ε hε).continuousAt.continuousWithinAt)
  (λε hε=>(hd ε ⟨hε.1,hε.2.le⟩).hasDerivWithinAt) b ⟨hab,aJ⟩
def TT (m:Measure ℂ) (g:ℂ->ℝ) (c:ℂ):ℝ:=∫x,g (c-x)∂m
lemma cs_v {g:ℂ->ℝ} (hc:HasCompactSupport g) (v:ℂ):HasCompactSupport λx=>fderiv ℝ g x v:=
 (hc.fderiv ℝ).comp_left (g:=λL:ℂ →L[ℝ] ℝ=>L v) (by simp)
lemma fv {u:ℂ->ℝ} (h:ContDiff ℝ ∞ u) (v:ℂ):ContDiff ℝ ∞ λx=>fderiv ℝ u x v:=
 (az.1 h).2.clm_apply am
lemma kN {E:Type*} [NormedAddCommGroup E] {g:ℂ->E} (hg:Continuous g) (hc:HasCompactSupport g) (c:ℂ):Integrable (λx=>g (c-x)) m:=by
 have c1:Continuous (λx=>g (c-x)):=hg.comp (by fun_prop)
 obtain⟨K,hK⟩:=hc.exists_bound_of_continuous hg
 exact⟨c1.aestronglyMeasurable,fK (ac λx=>hK _)⟩
lemma kO {g:ℂ->ℝ} (hg:ContDiff ℝ ∞ g) (hc:HasCompactSupport g) (c:ℂ) :
  HasFDerivAt (TT m g) (∫x,fderiv ℝ g (c-x)∂m) c:=by
 have hcf:=hg.continuous_fderiv (by simp)
 obtain⟨K,hK⟩:=(hc.fderiv ℝ).exists_bound_of_continuous hcf
 refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=m) (F:=λc x=>g (c-x)) (F':=λc x=>fderiv ℝ g (c-x))
  (bound:=λ_=>K) (s:=univ) univ_mem (ac λc=>(kN hg.continuous hc c).1) (kN hg.continuous hc c)
  (kN hcf (hc.fderiv ℝ) c).1 (ac λx c _=>hK _) (ce _) (ac λx c _=>?_)
 have h0:HasFDerivAt (λc:ℂ=>c-x) (ContinuousLinearMap.id ℝ ℂ) c:=(fh c).sub_const x
 exact(cdd hg (c-x)).hasFDerivAt.comp c h0
lemma ln {g:ℂ->ℝ} (hg:ContDiff ℝ ∞ g) (hc:HasCompactSupport g) (v:ℂ) :
  (λc=>fderiv ℝ (TT m g) c v)=TT m λx=>fderiv ℝ g x v:=by
 funext c
 rw[(kO hg hc c).fderiv,ContinuousLinearMap.integral_apply (kN (hg.continuous_fderiv (by simp)) (hc.fderiv ℝ) c)];rfl
lemma rM (n:ℕ):∀{g:ℂ->ℝ},ContDiff ℝ ∞ g->HasCompactSupport g->ContDiff ℝ n (TT m g):=by
 induction n with
 | zero=>exact λhg hc=>contDiff_zero.2 (cS.2 λc=>(kO hg hc c).continuousAt)
 | succ n ih=>
  intro g hg hc
  rw[Nat.cast_succ,contDiff_succ_iff_fderiv]
  refine⟨λc=>(kO hg hc c).differentiableAt,by simp,?_⟩
  have e:fderiv ℝ (TT m g)=λc=>TT m (λx=>fderiv ℝ g x 1) c•reCLM+TT m (λx=>fderiv ℝ g x I) c•imCLM:=by
   funext c
   rw[<-ln hg hc,<-ln hg hc]
   refine bp λv=>?_
   rw[eT (fderiv ℝ (TT m g) c) v];simp;ring
  rw[e]
  exact((ih (fv hg 1) (cs_v hc 1)).smul am).add ((ih (fv hg I) (cs_v hc I)).smul am)
lemma TT_s {g:ℂ->ℝ} (hg:ContDiff ℝ ∞ g) (hc:HasCompactSupport g):ContDiff ℝ ∞ (TT m g):=
 fY.2 λn=>rM n hg hc
lemma iS {u:ℂ->ℝ} (h:ContDiff ℝ ∞ u) (x:ℂ):Δ u x =
  fderiv ℝ (λy=>fderiv ℝ u y 1) x 1+fderiv ℝ (λy=>fderiv ℝ u y I) x I:=by
 have hd:DifferentiableAt ℝ (fderiv ℝ u) x:=(az.1 h).2.differentiable (by simp) x
 rw[<-gB (cdf2 h x),dvg,gy (cdf2 h x),gy (cdf2 h x)]
 have e:∀v w,fderiv ℝ (λy=>fderiv ℝ u y v) x w=fderiv ℝ (fderiv ℝ u) x w v:=λv w=>by rw[(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv];simp
 rw[e,e]
lemma rr {g:ℂ->ℝ} (hg:ContDiff ℝ ∞ g) (hc:HasCompactSupport g) (c:ℂ):Δ (TT m g) c=TT m (Δ g) c:=by
 rw[iS (TT_s hg hc),ln hg hc,ln hg hc]
 have a:=congrFun (ln (m:=m) (fv hg 1) (cs_v hc 1) 1) c
 have b:=congrFun (ln (m:=m) (fv hg I) (cs_v hc I) I) c
 rw[a,b]
 unfold TT
 have ii:∀v,Integrable (λx=>fderiv ℝ (λy=>fderiv ℝ g y v) (c-x) v) m:=λv=>
  kN (fv (fv hg v) v).continuous (cs_v (cs_v hc v) v) c
 rw[<-aY (ii 1) (ii I)]
 exact cz (ac λx=>(iS hg _).symm)
lemma oQ {g:ℂ->ℝ} (hg:ContDiff ℝ ∞ g) (c x:ℂ):Δ (λx=>g (c-x)) x=Δ g (c-x):=by
 have hr:ContDiff ℝ ∞ λx=>g (c-x):=hg.comp (am.sub kI)
 have e:∀{g:ℂ->ℝ},ContDiff ℝ ∞ g->∀v y,fderiv ℝ (λx=>g (c-x)) y v = -fderiv ℝ g (c-y) v:=λ{g} hg v y=>by
  have:HasFDerivAt (λx=>c-x) (-(ContinuousLinearMap.id ℝ ℂ)) y:=(fh y).const_sub c
  have h3:fderiv ℝ (λx=>g (c-x)) y=_:=((cdd hg (c-y)).hasFDerivAt.comp y this).fderiv
  rw[h3];simp
 rw[iS hr,iS hg]
 simp only[e hg]
 have n:∀v w,fderiv ℝ (λy=>-fderiv ℝ g (c-y) v) x w=fderiv ℝ (λy=>fderiv ℝ g y v) (c-x) w:=λv w=>by rw[fderiv_fun_neg,qz,e (fv hg v),os]
 rw[n,n]
lemma qH (ε:ℝ):ff m ε=TT m (kk ε 0):=by
 funext c;unfold ff TT kk
 refine cz (ac λx=>?_)
 simp only[cH,de]
lemma qa (hA:Ann m U) {ε:ℝ} (hε:0<ε) {V:Set ℂ} (hV:IsOpen V) (hVU:∀c∈V,closedBall c ε⊆U):HarmonicOnNhd (ff m ε) V:=by
 have hs:=kk_s ε 0
 have hc:HasCompactSupport (kk ε 0):=js λx hx=>kk_z hε hx
 have hl:∀c∈V,Δ (ff m ε) c=0:=λc hcV=>by
  rw[qH,rr hs hc];unfold TT
  simp only[<-oQ hs]
  have hz:∀x∉closedBall c ε,kk ε 0 (c-x)=0:=λx hx=>kk_z hε (by
   rw[cy,aq] at hx ⊢;rwa [cH,de])
  exact hA _ (hs.comp (am.sub kI)) (js hz) ((ni hz).trans (hVU c hcV))
 intro c hc'
 refine⟨?_,?_⟩
 ·rw[qH];exact cdf2 (TT_s hs hc) c
 ·filter_upwards[hV.mem_nhds hc'] with y hy using hl y hy
section
variable{m:Measure ℂ} [IsFiniteMeasure m] {U:Set ℂ}
def M0:ℝ:=∫x,kk 1 0 x
lemma p8 {ε:ℝ} (hε:0<ε) (c:ℂ):∫x,kk ε c x=M0:=by
 have h1:∀x,kk ε c x=(ε^2)⁻¹*kk 1 0 (ε⁻¹•(x-c)):=λx=>by
  unfold kk
  rw[cH,fo,ad,ax (inv_pos.2 hε)]
  have:(ε⁻¹*‖x-c‖)^2/1^2=‖x-c‖^2/ε^2:=by field_simp
  rw[this];ring
 simp only[h1]
 rw[aj,integral_sub_right_eq_self (λx=>kk 1 0 (ε⁻¹•x)) c,Measure.integral_comp_smul,Complex.finrank_real_complex,
  ap,M0,inv_pow,inv_inv,ax (by positivity)]
 field_simp
lemma pJ:0<M0:=by
 obtain⟨t,ht,he⟩:=exists_deriv_eq_slope PP (show(0:ℝ)<1 by norm_num) PP_s.continuous.continuousOn
  (PP_s.differentiable (by simp)).differentiableOn
 have hp:0<ph t:=by
  change 0<deriv PP t
  rw[he,PP_z aJ]
  have:0<expNegInvGlue (1-0):=expNegInvGlue.pos_of_pos (by norm_num)
  unfold PP;simpa using this
 refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x:=((√t:ℝ):ℂ)) (kk_s 1 0).continuous
  (js λx hx=>kk_z eX hx) (λx=>bW (by positivity) (qx _)) ?_
 unfold kk
 rw[cH,dv,ad,ow,Real.sq_sqrt ht.1.le]
 simpa using hp.ne'
lemma lX {χ:ℂ->ℝ} (hχ:Continuous χ) (hχc:HasCompactSupport χ) {ε:ℝ} (hε:0<ε) :
  Integrable (λp:ℂ× ℂ=>χ p.2*kk ε p.1 p.2) (m.prod volume):=by
 have c1:Continuous λp:ℂ× ℂ=>χ p.2*kk ε p.1 p.2:=by
  have:=ph_s.continuous
  unfold kk;fun_prop
 refine c1.integrable_of_hasCompactSupport (ds (K:=cthickening ε (tsupport χ) ×ˢ tsupport χ) (hχc.isCompact.cthickening.prod hχc.isCompact) λp hp=>?_)
 by_cases h2:p.2∈tsupport χ
 ·have:p.2∉closedBall p.1 ε:=λh=>hp ⟨ip h2 ε (by rwa [cy,jk]),h2⟩
  rw[kk_z hε this,cx]
 ·rw[av h2,eC]
lemma weyl (hU:IsOpen U) (hA:Ann m U):∃h:ℂ->ℝ,HarmonicOnNhd h U /\
  ∀χ:ℂ->ℝ,Continuous χ->HasCompactSupport χ->tsupport χ⊆U->∫x,χ x∂m =∫x,χ x*h x:=by
 have hr:∀c:ℂ,∃ε > 0,c∈U->closedBall c ε⊆U:=λc=>by
  by_cases hc:c∈U
  ·obtain⟨ε,h1,h2⟩:=ef.mem_iff.1 (hU.mem_nhds hc)
   exact⟨ε,h1,λ_=>h2⟩
  ·exact⟨1,eX,λh=>absurd h hc⟩
 choose d hd0 hd using hr
 set h:ℂ->ℝ:=λc=>ff m (d c) c
 have hhe:∀{ε c},0<ε->closedBall c ε⊆U->h c=ff m ε c:=λ{ε c} hε hb=>by
  have hcU:c∈U:=hb (eM hε.le)
  rcases fe ε (d c) with h1 | h1
  ·exact ma hA hε h1 (hd c hcU)
  ·exact(ma hA (hd0 c) h1 hb).symm
 have hharm:HarmonicOnNhd h U:=by
  intro c hc
  have h1:=hd0 c
  have hV:∀y∈ball c (d c/2),closedBall y (d c/2)⊆U:=λy hy=>(closedBall_subset_closedBall' (by
   rw[bV] at hy;linarith)).trans (hd c hc)
  have:=qa hA (bF h1) bt hV c (bO (bF h1))
  refine(cE ?_).2 this
  filter_upwards[bm c (bF h1)] with y hy using hhe (bF h1) (hV y hy)
 refine⟨λx=>M0⁻¹*h x,λc hc=>(hharm c hc).const_smul (c:=M0⁻¹),λχ hχ hχc hχU=>?_⟩
 obtain⟨δ,hδ,hδU⟩:=hχc.exists_cthickening_subset_open hU hχU
 have hball:∀y∈tsupport χ,closedBall y δ⊆U:=λy hy=>(ip hy δ).trans hδU
 have hhc:ContinuousOn h U:=hharm.continuousOn
 set A:=∫x,χ x*h x
 have key:∀ε,0<ε->ε<=δ->∫x,(∫y,χ y*kk ε x y)∂m=A:=by
  intro ε hε hεδ
  have hint:=lX (m:=m) hχ hχc hε
  rw[iw hint]
  refine cz (ac λy=>?_)
  simp only
  rw[aj]
  by_cases hy:y∈tsupport χ
  ·rw[hhe hε ((iI hεδ).trans (hball y hy))]
   congr 1;unfold ff kk;simp only[de]
  ·rw[av hy,eC,eC]
 have hunif:=hχc.uniformContinuous_of_continuous hχ
 have hlim:∀η > 0,|A-M0 *∫x,χ x∂m|<=η*M0*m.real univ:=by
  intro η hη
  obtain⟨ε0,hε0,hu⟩:=Metric.uniformContinuous_iff.1 hunif η hη
  set ε:=min (ε0/2) δ
  have hε:0<ε:=iR (by linarith) hδ
  rw[<-key ε hε (aI _ _),<-aj]
  have b:∀x,|(∫y,χ y*kk ε x y)-M0*χ x|<=η*M0:=λx=>by
   have kc:=(kk_s ε x).continuous
   have ks:HasCompactSupport (kk ε x):=js λy hy=>kk_z hε hy
   have i1:Integrable (λy=>χ y*kk ε x y):=(hχ.mul kc).integrable_of_hasCompactSupport ks.mul_left
   have i2:=(kc.integrable_of_hasCompactSupport (μ:=volume) ks)
   rw[<-p8 hε x,bX _ (χ x),<-aj,<-eh i1 (i2.const_mul _),<-aj]
   refine(jX).trans (nd (ac λ_=>ar _) (i2.const_mul _) (ac λy=>?_))
   simp only
   have kn:0<=kk ε x y:=bW (by positivity) (qx _)
   rw[<-sub_mul,aB,al kn]
   by_cases hy:y∈closedBall x ε
   ·refine af ?_ kn
    have:dist y x<ε0:=by rw[cy] at hy;linarith[aO (ε0/2) δ]
    have:=hu this
    rw[aP] at this;exact this.le
   ·rw[kk_z hε hy,cx,cx]
  have j1:Integrable (λx=>∫y,χ y*kk ε x y) m:=(lX (m:=m) hχ hχc hε).integral_prod_left
  have j2:Integrable (λx=>M0*χ x) m:=(hχ.integrable_of_hasCompactSupport hχc).const_mul _
  rw[<-eh j1 j2]
  exact norm_integral_le_of_norm_le_const (f:=λx=>(∫y,χ y*kk ε x y)-M0*χ x) (ac b)
 have h0:A-M0 *∫x,χ x∂m=0:=by
  by_contra hne
  have hp:=abs_pos.2 hne
  set c:=M0*m.real univ+1
  have hc:0<c:=by have:=pJ;positivity
  have:=hlim (|A-M0 *∫x,χ x∂m| / (2*c)) (by positivity)
  have h2:|A-M0 *∫x,χ x∂m| / (2*c)*M0*m.real univ<=|A-M0 *∫x,χ x∂m| / 2:=by
   rw[eP,da,iD (by positivity) two_pos]
   have:M0*m.real univ<=c:=by simp only[c];linarith
   nlinarith
  linarith
 have h1:∫x,χ x*(M0⁻¹*h x)=M0⁻¹*A:=by rw[<-aj];congr 1;funext x;ring
 rw[h1]
 have:=pJ.ne'
 field_simp;linarith
lemma nW (hU:IsOpen U) {h:ℂ->ℝ} (hh:ContinuousOn h U)
  (hw:∀χ:ℂ->ℝ,Continuous χ->HasCompactSupport χ->tsupport χ⊆U->∫x,χ x∂m =∫x,χ x*h x)
  {S:Set ℂ} (hS:IsCompact S) (hSU:S⊆U) (h0:volume S=0):m S=0:=by
 obtain⟨δ,hδ,hδU⟩:=hS.exists_cthickening_subset_open hU hSU
 have hKc:IsCompact (cthickening δ S):=hS.cthickening
 obtain⟨C,hC⟩:=hKc.exists_bound_of_continuousOn (hh.mono hδU)
 have key:∀η > 0,m.real S<=(max C 0)*η:=by
  intro η hη
  obtain⟨V,hSV,hV,hVη⟩:=S.exists_isOpen_lt_of_lt (μ:=volume) (ENNReal.ofReal η) (by rw[h0];exact ENNReal.ofReal_pos.2 hη)
  set V':=V∩thickening δ S
  have hV':IsOpen V':=hV.inter isOpen_thickening
  have hSV':S⊆V':=subset_inter hSV (self_subset_thickening hδ S)
  have hV'K:V'⊆cthickening δ S:=i6.trans (thickening_subset_cthickening δ S)
  have hcl:IsCompact (closure V'):=hKc.of_isClosed_subset et (cL hV'K hKc.isClosed)
  obtain⟨f,f1,f2,f3⟩:=exists_tsupport_one_of_isOpen_isClosed hV' hcl hS.isClosed hSV'
  have hfc:HasCompactSupport f:=hcl.of_isClosed_subset (dp f) (f1.trans ag)
  have e:=hw f f.continuous hfc (f1.trans (hV'K.trans hδU))
  have a:m.real S<=∫x,f x∂m:=by
   have h1:∫x,S.indicator (λ_=>(1:ℝ)) x∂m=m.real S:=by rw[fB hS.measurableSet,bD,ap,bf]
   rw[<-h1]
   refine integral_mono ((ce (1:ℝ)).indicator hS.measurableSet) (f.continuous.integrable_of_hasCompactSupport hfc) λx=>?_
   by_cases hx:x∈S
   ·rw[bE hx,f2 hx];simp
   ·rw[io hx];exact(f3 x).1
  have hVf:volume V' < ⊤:=(iu au).trans_lt (hVη.trans ENNReal.ofReal_lt_top)
  have b:∫x,f x*h x<=(max C 0)*volume.real V':=by
   have h2:∫x,f x*h x =∫x in V',f x*h x:=by
    rw[aK]
    intro x hx
    rw[av λh=>hx (f1 h),eC]
   rw[h2]
   refine(aD _).trans (bM (f:=λx=>f x*h x) hVf λx hx=>?_)
   rw[aw,ad,al (f3 x).1]
   calc
    _<=1*max C 0:=aV (f3 x).2 ((hC x (hV'K hx)).trans (cP _ _)) (ah _) aW
    _=_:=bz _
  have c:volume.real V'<=η:=by refine ENNReal.toReal_le_of_le_ofReal hη.le ((iu au).trans hVη.le)
  calc
   _<=_:=a
   _=_:=e
   _<=_:=b
   _<=_:=ab c (cW _ _)
 have h3:m.real S<=0:=by
  refine es λε hε=>?_
  have hp:0< max C 0+1:=by have:=cW C 0;linarith
  refine(key (ε/(max C 0+1)) (by positivity)).trans ?_
  rw[eo,mul_div_assoc',fA hp]
  nlinarith[cW C 0]
 exact(measureReal_eq_zero_iff).1 (cZ h3 dK)
lemma jM {U:Set ℂ} (hU:IsOpen U) {f g:ℂ->ℝ} (hf:ContinuousOn f U) (hg:ContinuousOn g U)
  (h:∀χ:ℂ->ℝ,Continuous χ->HasCompactSupport χ->tsupport χ⊆U->∫x,χ x*f x =∫x,χ x*g x):EqOn f g U:=by
 have hc:ContinuousOn (λx=>f x-g x) U:=hf.sub hg
 have key:=hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ:=volume) (hc.locallyIntegrableOn hU.measurableSet) λχ h1 h2 h3=>by
  have ii:∀f:ℂ->ℝ,ContinuousOn f U->Integrable λx=>χ x*f x:=λf hf=>by
   have:IntegrableOn (λx=>χ x*f x) (tsupport χ):=
    (h1.continuous.continuousOn.mul (hf.mono h3)).integrableOn_compact h2.isCompact
   exact(integrableOn_iff_integrable_of_support_subset λx hx=>nY χ λh0=>hx (by
    change χ x*f x=0;rw[h0,eC])).1 this
  simp only[ap,lY]
  rw[eh (ii f hf) (ii g hg),h χ h1.continuous h2 h3,bR]
 refine Measure.eqOn_open_of_ae_eq (μ:=volume) ?_ hU hf hg
 refine(eA hU.measurableSet).2 ?_
 filter_upwards[key] with x hx hxU using dD.1 (hx hxU)
lemma oR {u:ℂ->ℝ} {κ:ℂ->ℂ} {y:ℂ} (hu:ContDiff ℝ ∞ u) (hκ:AnalyticAt ℂ κ y) :
  Δ (λy=>u (κ y)) y=normSq (deriv κ y)*Δ u (κ y):=by
 have dκ:∀ᶠ z in 𝓝 y,HasFDerivAt κ ((ContinuousLinearMap.toSpanSingleton ℂ (deriv κ z)).restrictScalars ℝ) z:=by filter_upwards[hκ.eventually_analyticAt] with z hz using hz.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
 have hg:gd (λy=>u (κ y)) =ᶠ[𝓝 y] λz=>conj (deriv κ z)*gd u (κ z):=by
  filter_upwards[dκ] with z hz
  have e:fderiv ℝ (λy=>u (κ y)) z=_:=((cdd hu (κ z)).hasFDerivAt.comp z hz).fderiv
  rw[gd,e]
  simp only[cn]
  rw[eT (fderiv ℝ u (κ z)),eT (fderiv ℝ u (κ z)) (((ContinuousLinearMap.toSpanSingleton ℂ (deriv κ z)).restrictScalars ℝ) I)]
  apply dF<;>simp[gd]<;>ring
 have hc2:ContDiffAt ℝ 2 (λy=>u (κ y)) y:=(cdf2 hu (κ y)).comp y (hκ.contDiffAt.restrict_scalars ℝ)
 have h1:HasFDerivAt (λz=>conj (deriv κ z)) (conjCLE.toContinuousLinearMap.comp ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv κ) y)).restrictScalars ℝ)) y:=
  conjCLE.toContinuousLinearMap.hasFDerivAt.comp y (hκ.deriv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
 have h2:HasFDerivAt (λz=>gd u (κ z)) _ y:=(((fj (cdf2 hu (κ y))).differentiableAt fN).hasFDerivAt).comp y dκ.self_of_nhds
 rw[<-gB hc2,<-gB (cdf2 hu (κ y))]
 have e:dvg (gd λy=>u (κ y)) y=dvg (λz=>conj (deriv κ z)*gd u (κ z)) y:=by unfold dvg;rw[hg.fderiv_eq]
 have e2:fderiv ℝ (λz=>conj (deriv κ z)*gd u (κ z)) y=_:=(h1.mul h2).fderiv
 rw[e,dvg,e2,dvg,aH]
 simp only[cG,aF,cn]
 rw[nG (fderiv ℝ (gd u) (κ y)),nG (fderiv ℝ (gd u) (κ y)) (((ContinuousLinearMap.toSpanSingleton ℂ (deriv κ y)).restrictScalars ℝ) I)]
 simp;ring
end
section
variable{R:Room}
def AnnN (R:Room) (m:Measure ℂ):Prop:=
 ∀ψ:ℂ->ℝ,ContDiff ℝ ∞ ψ->(∀x∈frontier R.D,fderiv ℝ ψ x (gd R.ρ x)=0)->∫x,Δ ψ x∂m=0
structure eB (R:Room) (P:ℂ) (W:Set ℂ) (κ φ:ℂ->ℂ) (r C:ℝ):Prop where
 oW:IsOpen W
 mP:P∈W
 r0:0<r
 zP:κ P=0
 an:∀y∈W,AnalyticAt ℂ κ y
 ib:∀y∈W,κ y∈ball 0 r
 li:∀y∈W,φ (κ y)=y
 d0:∀y∈W,deriv κ y≠0
 dC:∀y∈W,‖deriv κ y‖<=C
 inD:∀y∈W,(y∈R.D↔0<(κ y).im)
 inF:∀y∈W,(y∈frontier R.D↔(κ y).im=0)
 mW:∀z∈ball (0:ℂ) r,φ z∈W
 ri:∀z∈ball (0:ℂ) r,κ (φ z)=z
 cφ:ContinuousOn φ (ball 0 r)
lemma lI {P:ℂ} (hP:P∈frontier R.D):∃W κ φ r C,eB R P W κ φ r C:=by
 obtain⟨φ,hφ,hφ0,hφd,hφD⟩:=iL (R.wall P hP)
 let κ:=hφ.hasStrictDerivAt.localInverse _ _ _ hφd
 have hκA:AnalyticAt ℂ κ P:=by have:=hφ.analyticAt_localInverse hφd;rwa [hφ0] at this
 have hκ0:κ P=0:=by
  have:κ (φ 0)=0:=jH ..
  rwa [hφ0] at this
 have hκr:∀ᶠ y in 𝓝 P,φ (κ y)=y:=by
  have:=jN hφ.hasStrictDerivAt hφd
  rwa [hφ0] at this
 have hκl:∀ᶠ z in 𝓝 (0:ℂ),κ (φ z)=z:=HasStrictDerivAt.eventually_left_inverse hφ.hasStrictDerivAt hφd
 have hκt:Tendsto κ (𝓝 P) (𝓝 0):=by have:=hκA.continuousAt.tendsto;rwa [hκ0] at this
 have hφt:Tendsto φ (𝓝 0) (𝓝 P):=by have:=hφ.continuousAt.tendsto;rwa [hφ0] at this
 have hd:deriv κ P≠0:=by
  have h1:HasDerivAt φ (deriv φ 0) (κ P):=by rw[hκ0];exact hφ.differentiableAt.hasDerivAt
  have h2:=h1.comp P hκA.differentiableAt.hasDerivAt
  have h3:HasDerivAt (φ∘κ) 1 P:=(bu P).congr_of_eventuallyEq hκr
  intro h0
  have:=h2.unique h3
  rw[h0,cx] at this;exact zero_ne_one this
 obtain⟨V,hV,hVo,hPV⟩:=eI.1 (hκA.eventually_analyticAt.and (hκr.and ((hκA.deriv.continuousAt.eventually_ne hd).and
  ((hκA.deriv.continuousAt.norm.eventually_lt_const (lt_add_one ‖deriv κ P‖)).and (hκt.eventually hφD)))))
 obtain⟨r,hr,hb⟩:=ba.1 (hφ.eventually_analyticAt.and (hκl.and (hφt.eventually (hVo.mem_nhds hPV))))
 have cκ:ContinuousOn κ V:=λy hy=>(hV y hy).1.continuousAt.continuousWithinAt
 refine⟨V∩κ ⁻¹' ball 0 r,κ,φ,r,‖deriv κ P‖+1,?_⟩
 exact{
  oW:=cκ.isOpen_inter_preimage hVo bt
  mP:=⟨hPV,by rw[eg,hκ0];exact bO hr⟩
  r0:=hr
  zP:=hκ0
  an:=λy hy=>(hV y hy.1).1
  ib:=λy hy=>hy.2
  li:=λy hy=>(hV y hy.1).2.1
  d0:=λy hy=>(hV y hy.1).2.2.1
  dC:=λy hy=>(hV y hy.1).2.2.2.1.le
  inD:=λy hy=>by have:=(hV y hy.1).2.2.2.2.1;rwa [(hV y hy.1).2.1] at this
  inF:=λy hy=>by have:=(hV y hy.1).2.2.2.2.2;rwa [(hV y hy.1).2.1] at this
  mW:=λz hz=>⟨(hb z hz).2.2,by rw[eg,(hb z hz).2.1];exact hz⟩
  ri:=λz hz=>(hb z hz).2.1
  cφ:=λz hz=>(hb z hz).1.continuousAt.continuousWithinAt }
variable{P:ℂ} {W:Set ℂ} {κ φ:ℂ->ℂ} {r C:ℝ}
def pb (W:Set ℂ) (κ:ℂ->ℂ) (χ:ℂ->ℝ):ℂ->ℝ:=open Classical in λy=>if y∈W then χ (κ y) else 0
lemma nr {χ:ℂ->ℝ} {y:ℂ} (h:y∈W):pb W κ χ y=χ (κ y):=iX h
lemma eB.supp (h:eB R P W κ φ r C) {χ:ℂ->ℝ} (hc:HasCompactSupport χ) (hs:tsupport χ⊆ball 0 r) :
  IsCompact (φ '' tsupport χ)/\φ '' tsupport χ⊆W/\∀y∉φ '' tsupport χ,pb W κ χ y=0:=by
 refine⟨hc.isCompact.image_of_continuousOn (h.cφ.mono hs),?_,λy hy=>?_⟩
 ·rintro _ ⟨z,hz,rfl⟩;exact h.mW z (hs hz)
 ·unfold pb
  split_ifs with hyW
  ·refine av λh'=>hy ⟨κ y,h',h.li y hyW⟩
  ·rfl
lemma eB.cκ (h:eB R P W κ φ r C):ContinuousOn κ W:=λy hy=>(h.an y hy).continuousAt.continuousWithinAt
lemma eB.pb_cont (h:eB R P W κ φ r C) {χ:ℂ->ℝ} (hχ:Continuous χ) (hc:HasCompactSupport χ) (hs:tsupport χ⊆ball 0 r) :
  Continuous (pb W κ χ)/\HasCompactSupport (pb W κ χ):=by
 obtain⟨a,b,c⟩:=h.supp hc hs
 refine⟨cS.2 λy=>?_,ds a c⟩
 by_cases hy:y∈W
 ·have:pb W κ χ =ᶠ[𝓝 y] λy=>χ (κ y):=by filter_upwards[h.oW.mem_nhds hy] with z hz using nr hz
  refine ContinuousAt.congr ?_ this.symm
  exact hχ.continuousAt.comp (h.an y hy).continuousAt
 ·have hy':y∈(φ '' tsupport χ)ᶜ:=λh'=>hy (b h')
  have:pb W κ χ =ᶠ[𝓝 y] λ_=>0:=by filter_upwards[a.isClosed.isOpen_compl.mem_nhds hy'] with z hz using c z hz
  exact bL.congr this.symm
lemma eB.pb_smooth (h:eB R P W κ φ r C) {χ:ℂ->ℝ} (hχ:ContDiff ℝ ∞ χ) (hc:HasCompactSupport χ) (hs:tsupport χ⊆ball 0 r) :
  ContDiff ℝ ∞ (pb W κ χ)/\(∀y∈W,Δ (pb W κ χ) y=normSq (deriv κ y)*Δ χ (κ y))/\(∀y∉W,Δ (pb W κ χ) y=0) /\
  ((∀z,χ (conj z)=χ z)->∀x∈frontier R.D,fderiv ℝ (pb W κ χ) x (gd R.ρ x)=0):=by
 obtain⟨a,b,c⟩:=h.supp hc hs
 have e1:∀y∈W,pb W κ χ =ᶠ[𝓝 y] λy=>χ (κ y):=λy hy=>by filter_upwards[h.oW.mem_nhds hy] with z hz using nr hz
 have e2:∀y∉W,pb W κ χ =ᶠ[𝓝 y] λ_=>0:=λy hy=>by
  have hy':y∈(φ '' tsupport χ)ᶜ:=λh'=>hy (b h')
  filter_upwards[a.isClosed.isOpen_compl.mem_nhds hy'] with z hz using c z hz
 refine⟨qL.2 λy=>?_,λy hy=>?_,λy hy=>?_,λhev x hx=>?_⟩
 ·by_cases hy:y∈W
  ·exact(hχ.contDiffAt.comp y ((h.an y hy).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq (e1 y hy)
  ·exact bd.congr_of_eventuallyEq (e2 y hy)
 ·rw[(laplacian_congr_nhds (e1 y hy)).self_of_nhds,oR hχ (h.an y hy)]
 ·rw[(laplacian_congr_nhds (e2 y hy)).self_of_nhds];simp
 ·by_cases hy:x∈W
  ·have hk:HasFDerivAt κ ((ContinuousLinearMap.toSpanSingleton ℂ (deriv κ x)).restrictScalars ℝ) x:=
    (h.an x hy).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
   have e:fderiv ℝ (λy=>χ (κ y)) x=_:=((cdd hχ (κ x)).hasFDerivAt.comp x hk).fderiv
   rw[(e1 x hy).fderiv_eq,e]
   set N:=gd R.ρ x
   have hre:(N*deriv κ x).re=0:=by
    have hi:HasFDerivAt (λy=>(κ y).im) _ x:=imCLM.hasFDerivAt.comp x hk
    have:=R.tang' (u:=λy=>(κ y).im) (v:=I*N) hx hi.differentiableAt (by
     filter_upwards[h.oW.mem_nhds hy] with z hz hzf using(h.inF z hz).1 hzf) (by
     have:=fR R.ρ x;rw[c7,kt] at this;exact this)
    rw[hi.fderiv] at this
    simpa[eP] using this
   have hz:conj (κ x)=κ x:=by rw[ng];exact(h.inF x hy).1 hx
   have hdI:fderiv ℝ χ (κ x) I=0:=by
    have h1:HasFDerivAt (λz=>χ (conj z)) ((fderiv ℝ χ (κ x)).comp conjCLE.toContinuousLinearMap) (κ x):=by
     have h2:HasFDerivAt χ (fderiv ℝ χ (κ x)) (conj (κ x)):=by rw[hz];exact(cdd hχ _).hasFDerivAt
     exact h2.comp (κ x) conjCLE.toContinuousLinearMap.hasFDerivAt
    rw[show(λz=>χ (conj z))=χ from funext hev] at h1
    have h3:=eK (λL:ℂ →L[ℝ] ℝ=>L I) h1.fderiv
    simp at h3;linarith
   simp only[cn]
   rw[eT (fderiv ℝ χ (κ x)),hdI]
   simp only[ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,ap]
   rw[hre];ring
  ·rw[(e2 x hy).fderiv_eq];simp
def cm (W:Set ℂ) (κ:ℂ->ℂ) (m:Measure ℂ):Measure ℂ:=
 Measure.map κ ((m.restrict W).withDensity λy=>ENNReal.ofReal (normSq (deriv κ y)))
variable{m:Measure ℂ} [IsFiniteMeasure m]
omit [IsFiniteMeasure m] in
lemma eB.meas (h:eB R P W κ φ r C):AEMeasurable κ (m.restrict W)/\Measurable (λy=>ENNReal.ofReal (normSq (deriv κ y))):=
 ⟨h.cκ.aemeasurable h.oW.measurableSet,(qu.measurable.comp (mL κ)).ennreal_ofReal⟩
lemma eB.cm_fin (h:eB R P W κ φ r C):IsFiniteMeasure (cm W κ m):=by
 have:IsFiniteMeasure ((m.restrict W).withDensity λy=>ENNReal.ofReal (normSq (deriv κ y))):=by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b:=∫⁻ _ in W,ENNReal.ofReal (C^2)∂m) ?_ (setLIntegral_mono b9 λy hy=>?_))
  ·rw[lintegral_const];exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cY _ _)
  ·refine i8 ?_
   rw[ak];exact aG (ah _) (h.dC y hy) 2
 exact fP _ _
lemma eB.cm_int (h:eB R P W κ φ r C) {f:ℂ->ℝ} (hf:Continuous f) :
  ∫z,f z∂(cm W κ m) =∫y in W,normSq (deriv κ y)*f (κ y)∂m:=by
 unfold cm
 rw[integral_map ((h.meas (m:=m)).1.mono_ac (withDensity_absolutelyContinuous _ _)) hf.aestronglyMeasurable,
  integral_withDensity_eq_integral_toReal_smul (h.meas (m:=m)).2 (ac λ_=>ENNReal.ofReal_lt_top)]
 refine cz (ac λy=>?_)
 simp only[ENNReal.toReal_ofReal (f9 _),ap]
end
section
variable{R:Room} {P:ℂ} {W:Set ℂ} {κ φ:ℂ->ℂ} {r C:ℝ} {m:Measure ℂ} [IsFiniteMeasure m]
def sm (W:Set ℂ) (κ:ℂ->ℂ) (m:Measure ℂ):Measure ℂ:=cm W κ m+(cm W κ m).map conj
lemma oS {u:ℂ->ℝ} (hu:ContDiff ℝ ∞ u) (z:ℂ):Δ (λz=>u (conj z)) z=Δ u (conj z):=by
 have hc:ContDiff ℝ ∞ λz=>u (conj z):=hu.comp conjCLE.contDiff
 have e:∀{u:ℂ->ℝ},ContDiff ℝ ∞ u->∀v y,fderiv ℝ (λz=>u (conj z)) y v=fderiv ℝ u (conj y) (conj v):=λ{u} hu v y=>by
  have h3:fderiv ℝ (λz=>u (conj z)) y=_:=((cdd hu (conj y)).hasFDerivAt.comp y conjCLE.toContinuousLinearMap.hasFDerivAt).fderiv
  rw[h3];simp
 rw[iS hc,iS hu]
 simp only[e hu]
 rw[e (fv hu _),e (fv hu _)]
 simp only[map_one,conj_I]
 congr 1
 have:(λy=>fderiv ℝ u y (-I))=λy=>-fderiv ℝ u y I:=by funext y;rw[c7]
 rw[this,fderiv_fun_neg,qz,c7,os]
lemma eB.sm_fin (h:eB R P W κ φ r C):IsFiniteMeasure (sm W κ m):=by
 haveI:=h.cm_fin (m:=m)
 haveI:IsFiniteMeasure ((cm W κ m).map conj):=fP _ _
 unfold sm;infer_instance
lemma eB.sm_int (h:eB R P W κ φ r C) {f:ℂ->ℝ} (hf:Continuous f) (hc:HasCompactSupport f) :
  ∫z,f z∂(sm W κ m) =∫y in W,normSq (deriv κ y)*(f (κ y)+f (conj (κ y)))∂m:=by
 haveI:=h.cm_fin (m:=m)
 haveI:IsFiniteMeasure ((cm W κ m).map conj):=fP _ _
 have hf':Continuous λz=>f (conj z):=hf.comp dj
 have hc':HasCompactSupport λz=>f (conj z):=hc.comp_homeomorph conjCLE.toHomeomorph
 unfold sm
 rw[integral_add_measure (hf.integrable_of_hasCompactSupport hc) (hf.integrable_of_hasCompactSupport hc),
  integral_map dj.measurable.aemeasurable hf.aestronglyMeasurable,
  <-aY (hf.integrable_of_hasCompactSupport hc) (hf'.integrable_of_hasCompactSupport hc')]
 exact h.cm_int (f:=λz=>f z+f (conj z)) (hf.add hf')
lemma eB.sm_ann (h:eB R P W κ φ r C) (hN:AnnN R m):Ann (sm W κ m) (ball 0 r):=by
 intro χ hχ hc hs
 have hχ':ContDiff ℝ ∞ λz=>χ (conj z):=hχ.comp conjCLE.contDiff
 have hc':HasCompactSupport λz=>χ (conj z):=hc.comp_homeomorph conjCLE.toHomeomorph
 set χe:ℂ->ℝ:=λz=>χ z+χ (conj z)
 have he:ContDiff ℝ ∞ χe:=hχ.add hχ'
 have hce:HasCompactSupport χe:=hc.add hc'
 have hse:tsupport χe⊆ball 0 r:=by
  have h1:tsupport (λz=>χ (conj z))⊆conj ⁻¹' tsupport χ:=
   cL (λz hz=>nY χ hz) ((dp χ).preimage dj)
  refine cL (t:=tsupport χ∪conj ⁻¹' tsupport χ) (λz hz=>?_) ((dp χ).union ((dp χ).preimage dj)) |>.trans ?_
  ·by_contra hn
   rw[mem_union,not_or] at hn
   refine hz ?_
   change χ z+χ (conj z)=0
   rw[av hn.1,av hn.2,bG]
  ·refine union_subset hs λz hz=>?_
   have:=hs hz
   rw[d7,nV] at this;rwa [d7]
 obtain⟨p1,p2,p3,p4⟩:=h.pb_smooth he hce hse
 have hz:=hN _ p1 (p4 λz=>by simp only[χe,jr];ring)
 have cl:HasCompactSupport (Δ χ):=by
  refine ds hc λx hx=>?_
  have:χ =ᶠ[𝓝 x] λ_=>0:=by filter_upwards[(dp χ).isOpen_compl.mem_nhds hx] with z hz using av hz
  rw[(laplacian_congr_nhds this).self_of_nhds];simp
 rw[h.sm_int (d9 hχ) cl,<-hz,<-aK (s:=W) λy hy=>p3 y hy]
 refine bh h.oW.measurableSet λy hy=>?_
 rw[p2 y hy,<-oS hχ]
 congr 1
 exact((cdf2 hχ _).laplacian_add (cdf2 hχ' _)).symm
lemma pm (a:ℂ):((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ:ℂ →L[ℝ] ℂ).det=normSq a:=by
 rw[ContinuousLinearMap.det,<-LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
 simp[LinearMap.toMatrix_apply,aH]
lemma eB.wall (h:eB R P W κ φ r C) (hN:AnnN R m) (hsupp:m (closure R.D)ᶜ=0) {f:ℂ->ℝ} (hfc:ContinuousOn f R.D)
  (hf:∀χ:ℂ->ℝ,Continuous χ->HasCompactSupport χ->tsupport χ⊆R.D->∫x,χ x∂m =∫x,χ x*f x) :
  ∃H:ℂ->ℝ,HarmonicOnNhd H (ball 0 r)/\(∀z∈ball (0:ℂ) r,H (conj z)=H z)/\(∀z∈ball (0:ℂ) r,0<z.im->H z=f (φ z)) /\
   m (frontier R.D∩(W∩κ ⁻¹' closedBall 0 (r/2)))=0:=by
 haveI:=h.sm_fin (m:=m)
 obtain⟨H,hH,hHi⟩:=weyl bt (h.sm_ann hN)
 have hr:=h.r0
 have cb:∀{z:ℂ},z∈ball (0:ℂ) r->conj z∈ball (0:ℂ) r:=λhz=>by rw[d7] at *;rwa [nV]
 refine⟨H,hH,?_,?_,?_⟩
 ·
  refine jM bt (f:=λz=>H (conj z)) (g:=H) (hH.continuousOn.comp dj.continuousOn λz hz=>cb hz) hH.continuousOn λχ h1 h2 h3=>?_
  have h1':Continuous λz=>χ (conj z):=h1.comp dj
  have h2':HasCompactSupport λz=>χ (conj z):=h2.comp_homeomorph conjCLE.toHomeomorph
  have h3':tsupport (λz=>χ (conj z))⊆ball 0 r:=by
   have h4:tsupport (λz=>χ (conj z))⊆conj ⁻¹' tsupport χ:=
    cL (λz hz=>nY χ hz) ((dp χ).preimage dj)
   intro z hz
   have:=h3 (h4 hz);rw[d7,nV] at this;rwa [d7]
  have a:=hHi _ h1' h2' h3'
  have b:=hHi χ h1 h2 h3
  rw[h.sm_int h1' h2'] at a
  rw[h.sm_int h1 h2] at b
  have e:∫x,χ (conj x)*H x =∫x,χ x*H (conj x):=by
   have:=conjLIE.measurePreserving.integral_comp conjLIE.toHomeomorph.measurableEmbedding (λx=>χ x*H (conj x))
   simpa using this
  rw[<-e,<-a,<-b]
  simp only[jr]
  refine cz (ac λy=>?_)
  simp only;ring
 ·
  have hU:IsOpen (ball (0:ℂ) r∩{z | 0<z.im}):=bt.inter (qD ai dG)
  have hφD:∀z∈ball (0:ℂ) r∩{z | 0<z.im},φ z∈R.D:=λz hz=>(h.inD _ (h.mW z hz.1)).2 (by rw[h.ri z hz.1];exact hz.2)
  have:=jM hU (f:=H) (g:=λz=>f (φ z)) (hH.continuousOn.mono au)
   (hfc.comp (h.cφ.mono au) hφD) λχ h1 h2 h3=>?_
  ·exact λz hz hz'=>this ⟨hz,hz'⟩
  have h3b:=h3.trans au
  rw[<-hHi χ h1 h2 h3b,h.sm_int h1 h2]
  have hs':∀ᵐ y∂m,y∈closure R.D:=by rw[ae_iff];exact hsupp
  have e1:∫y in W,normSq (deriv κ y)*(χ (κ y)+χ (conj (κ y)))∂m =∫y in W,normSq (deriv κ y)*χ (κ y)∂m:=by
   refine setIntegral_congr_ae h.oW.measurableSet ?_
   filter_upwards[hs'] with y hy hyW
   have him:0<=(κ y).im:=by
    rcases R.cl_cases hy with h' | h'
    ·exact((h.inD y hyW).1 h').le
    ·exact((h.inF y hyW).1 h').ge
   rw[av (f:=χ) (x:=conj (κ y)) λh'=>?_,bG]
   have:=(h3 h').2
   simp only[gm,qv] at this;linarith
  rw[e1]
  obtain⟨q1,q2,q3⟩:=h.supp h2 h3b
  set g:ℂ->ℝ:=λy=>normSq (deriv κ y)*pb W κ χ y
  have hgz:∀y∉φ '' tsupport χ,g y=0:=λy hy=>by simp only[g];rw[q3 y hy,cx]
  have hgc:Continuous g:=by
   refine cS.2 λy=>?_
   by_cases hy:y∈W
   ·exact(qu.continuousAt.comp (h.an y hy).deriv.continuousAt).mul (h.pb_cont h1 h2 h3b).1.continuousAt
   ·have hy':y∈(φ '' tsupport χ)ᶜ:=λh'=>hy (q2 h')
    have:g =ᶠ[𝓝 y] λ_=>0:=by filter_upwards[q1.isClosed.isOpen_compl.mem_nhds hy'] with z hz using hgz z hz
    exact bL.congr this.symm
  have hgs:tsupport g⊆φ '' tsupport χ:=cL (λy hy=>by_contra λhn=>hy (hgz y hn)) q1.isClosed
  have hgD:tsupport g⊆R.D:=by
   refine hgs.trans ?_
   rintro _ ⟨z,hz,rfl⟩;exact hφD z (h3 hz)
  have key:=hf g hgc (ds q1 hgz) hgD
  have e2:∫y in W,normSq (deriv κ y)*χ (κ y)∂m =∫y,g y∂m:=by
   rw[<-aK (s:=W) λy hy=>hgz y λh'=>hy (q2 h')]
   exact bh h.oW.measurableSet λy hy=>by simp only[g];rw[nr hy]
  have him:κ '' W=ball 0 r:=by
   ext z;constructor
   ·rintro⟨y,hy,rfl⟩;exact h.ib y hy
   ·exact λhz=>⟨φ z,h.mW z hz,h.ri z hz⟩
  have cv:=integral_image_eq_integral_abs_det_fderiv_smul volume h.oW.measurableSet
   (f:=κ) (f':=λy=>(ContinuousLinearMap.toSpanSingleton ℂ (deriv κ y)).restrictScalars ℝ)
   (λy hy=>((h.an y hy).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
   (λy hy y' hy' he=>by rw[<-h.li y hy,<-h.li y' hy',he]) (λz=>χ z*f (φ z))
  rw[him] at cv
  rw[e2,key,<-aK (s:=ball (0:ℂ) r) (f:=λz=>χ z*f (φ z)) λz hz=>by
   rw[av λh'=>hz (h3b h'),eC],cv,
   <-aK (s:=W) (f:=λy=>g y*f y) λy hy=>by rw[hgz y λh'=>hy (q2 h'),eC]]
  refine bh h.oW.measurableSet λy hy=>?_
  simp only[g]
  rw[nr hy,pm,al (f9 _),h.li y hy,ap];ring
 ·
  set S:=closedBall (0:ℂ) (r/2)∩{z | z.im=0}
  have hS:IsCompact S:=(eL _ _).inter_right (nz dG ai)
  have hSU:S⊆ball 0 r:=au.trans (dZ (by linarith))
  have hv:volume S=0:=by
   refine eU (t:={z:ℂ | z.im=0}) i6 ?_
   exact Measure.addHaar_submodule volume (LinearMap.ker Complex.imLm) λh=>by
    have:(I:ℂ)∈LinearMap.ker Complex.imLm:=by rw[h];trivial
    simp at this
  have h0:=nW bt hH.continuousOn hHi hS hSU hv
  have h1:cm W κ m S=0:=by
   unfold sm at h0
   rw[Measure.add_apply,add_eq_zero] at h0;exact h0.1
  unfold cm at h1
  rw[Measure.map_apply_of_aemeasurable ((h.meas (m:=m)).1.mono_ac (withDensity_absolutelyContinuous _ _)) hS.measurableSet,
   withDensity_apply_eq_zero (h.meas (m:=m)).2] at h1
  have h2:{y | ENNReal.ofReal (normSq (deriv κ y))≠0}∩κ ⁻¹' S ⊇ frontier R.D∩(W∩κ ⁻¹' closedBall 0 (r/2)):=λy hy=>
   ⟨(ENNReal.ofReal_pos.2 (normSq_pos.2 (h.d0 y hy.2.1))).ne',hy.2.2,(h.inF y hy.2.1).1 hy.1⟩
  have h3:=eU h2 h1
  rw[Measure.restrict_apply' h.oW.measurableSet] at h3
  refine eU (λy hy=>?_) h3
  exact⟨hy,hy.2.1⟩
end
section
variable{R:Room} {m:Measure ℂ} [IsFiniteMeasure m]
lemma Room.harm_const {u:ℂ->ℝ} (hu:HarmonicOnNhd u R.D) (hnn:∀x∈R.D,0<=u x) {x0:ℂ} (hx0:x0∈R.D) (h0:u x0=0) :
  ∀x∈R.D,u x=0:=by
 have hpre:=R.conn.isPreconnected
 set A:={x |∀ᶠ y in 𝓝 x,u y=0}
 have hA:IsOpen A:=od
 have hloc:∀x∈R.D,u x=0->x∈A:=λx hx h0=>
  fV (hu x hx) h0 (by filter_upwards[R.op.mem_nhds hx] with y hy using hnn y hy)
 set B:=R.D∩{x | u x≠0}
 have hB:IsOpen B:=hu.continuousOn.isOpen_inter_preimage R.op isOpen_ne
 intro x hx
 by_contra hne
 obtain⟨z,hz,hz1,hz2⟩:=hpre A B hA hB (λy hy=>by
  by_cases h:u y=0
  ·exact Or.inl (hloc y hy h)
  ·exact Or.inr ⟨hy,h⟩) ⟨x0,hx0,hloc x0 hx0 h0⟩ ⟨x,hx,hx,hne⟩
 exact hz2.2 hz1.self_of_nhds
lemma pq (R:Room) (hsupp:m (closure R.D)ᶜ=0) (hw:m (frontier R.D)=0) {c:ℝ}
  (h:∀χ:ℂ->ℝ,Continuous χ->HasCompactSupport χ->tsupport χ⊆R.D->∫x,χ x∂m =∫x,χ x*c) {f:ℂ->ℝ} (hf:Continuous f) :
  ∫x,f x∂m=c *∫x in R.D,f x:=by
 set g:ℕ->ℂ->ℝ:=λn x=>max 0 (min 1 (n*infDist x R.Dᶜ-1))
 have cd:Continuous λx=>infDist x R.Dᶜ:=continuous_infDist_pt _
 have hg:∀n,Continuous (g n):=λn=>by simp only[g];fun_prop
 have hg0:∀n x,0<=g n x/\g n x<=1:=λn x=>⟨cP _ _,ku aW (aO _ _)⟩
 have hgs:∀n,tsupport (g n)⊆{x | 1<=n*infDist x R.Dᶜ}:=λn=>cL (λx hx=>by
  by_contra hn
  refine hx ?_
  simp only[gm,kr] at hn
  simp only[g]
  rw[iC];exact(aI _ _).trans (by linarith)) (ea ai (ai.mul cd))
 have hgD:∀n,tsupport (g n)⊆R.D:=λn x hx=>by
  by_contra hn
  have:=hgs n hx
  simp only[gm] at this
  rw[infDist_zero_of_mem (show x∈R.Dᶜ from hn)] at this;norm_num at this
 have hgc:∀n,HasCompactSupport (g n):=λn=>R.cpt.of_isClosed_subset (dp _) ((hgD n).trans ag)
 have hgl:∀x,Tendsto (λn=>g n x) atTop (𝓝 (R.D.indicator 1 x)):=λx=>by
  by_cases hx:x∈R.D
  ·rw[bE hx]
   have hp:=R.infDist_pos hx
   obtain⟨N,hN⟩:=eR (2/infDist x R.Dᶜ)
   refine c8.congr' ?_
   filter_upwards[nS N] with n hn
   have:2<n*infDist x R.Dᶜ:=by
    rw[dh hp] at hN
    have:(N:ℝ)<=n:=by exact_mod_cast hn
    nlinarith
   simp only[g,Pi.one_apply]
   rw[eE (by linarith),gM aW]
  ·rw[io hx]
   refine c8.congr λn=>?_
   exact(av λh'=>hx (hgD n h')).symm
 obtain⟨B,hB⟩:=R.cpt.exists_bound_of_continuousOn hf.continuousOn
 have t1:Tendsto (λn=>∫x,f x*g n x∂m) atTop (𝓝 (∫x,f x*R.D.indicator 1 x∂m)):=by
  refine fJ (λ_=>B) (λn=>(hf.mul (hg n)).aestronglyMeasurable) (ce _) (λn=>?_)
   (ac λx=>(hgl x).const_mul _)
  refine ac λx=>?_
  by_cases hx:x∈R.D
  ·rw[aw,ad (g n x),al (hg0 n x).1]
   exact(bK (ah _) (hg0 n x).2).trans (hB x (ag hx))
  ·rw[av λh'=>hx (hgD n h'),cx,eO]
   obtain⟨y,hy⟩:=R.conn.nonempty
   exact(ah _).trans (hB y (ag hy))
 have t2:Tendsto (λn=>∫x in R.D,f x*g n x) atTop (𝓝 (∫x in R.D,f x*R.D.indicator 1 x)):=by
  haveI:IsFiniteMeasure (volume.restrict R.D):=⟨by rw[bJ];exact ik R⟩
  refine fJ (λ_=>B) (λn=>(hf.mul (hg n)).aestronglyMeasurable) (ce _) (λn=>?_)
   (ac λx=>(hgl x).const_mul _)
  refine(eA R.op.measurableSet).2 (ac λx hx=>?_)
  rw[aw,ad (g n x),al (hg0 n x).1]
  exact(bK (ah _) (hg0 n x).2).trans (hB x (ag hx))
 have e:∀n,∫x,f x*g n x∂m=c *∫x in R.D,f x*g n x:=λn=>by
  have hs:tsupport (λx=>f x*g n x)⊆R.D:=(closure_mono λx hx=>by intro h0;exact hx (by change f x*g n x=0;rw[h0,cx])).trans (hgD n)
  refine(h (λx=>f x*g n x) (hf.mul (hg n)) ((hgc n).mul_left) hs).trans ?_
  rw[integral_mul_const,bX,
   aK λx hx=>av (f:=λx=>f x*g n x) λh'=>hx (hs h')]
 have:=bx (t1.congr e) (t2.const_mul c)
 have a1:∫x,f x∂m =∫x,f x*R.D.indicator 1 x∂m:=by
  refine cz ?_
  have h1:∀ᵐ x∂m,x∈closure R.D:=by rw[ae_iff];exact hsupp
  have h2:∀ᵐ x∂m,x∉frontier R.D:=by rw[ae_iff];simpa using hw
  filter_upwards[h1,h2] with x h1 h2
  rw[bE ((R.cl_cases h1).resolve_right h2)];simp
 rw[a1,this];congr 1
 exact bh R.op.measurableSet λx hx=>by rw[bE hx];simp
lemma jQ (hN:AnnN R m) (hsupp:m (closure R.D)ᶜ=0):∃c:ℝ,∀f:ℂ->ℝ,Continuous f->∫x,f x∂m=c *∫x in R.D,f x:=by
 have hA:Ann m R.D:=λχ h1 h2 h3=>hN χ h1 λx hx=>by
  have:χ =ᶠ[𝓝 x] λ_=>0:=by filter_upwards[(dp χ).isOpen_compl.mem_nhds λh=>R.fr_notin hx (h3 h)] with z hz using av hz
  rw[this.fderiv_eq];simp
 obtain⟨h,hh,hhi⟩:=weyl R.op hA
 have hloc:∀P∈frontier R.D,∃W∈𝓝 P,∃κ:ℂ->ℂ,∃φ:ℂ->ℂ,∃r > 0,∃H:ℂ->ℝ,ContinuousAt κ P/\κ P=0/\HarmonicOnNhd H (ball 0 r) /\
   (∀z∈ball (0:ℂ) r,H (conj z)=H z)/\(∀z∈ball (0:ℂ) r,0<z.im->φ z∈R.D/\H z=h (φ z))/\(∀y∈W,y∈R.D->κ y∈ball 0 r/\h y=H (κ y)) /\
   m (frontier R.D∩W)=0:=λP hP=>by
  obtain⟨W,κ,φ,r,C,hc⟩:=lI hP
  obtain⟨H,h1,h2,h3,h4⟩:=hc.wall hN hsupp hh.continuousOn hhi
  have hκ:=(hc.an P hc.mP).continuousAt
  have hW':W∩κ ⁻¹' closedBall 0 (r/2)∈𝓝 P:=gS (hc.oW.mem_nhds hc.mP) (hκ.preimage_mem_nhds (by
   rw[hc.zP];exact closedBall_mem_nhds _ (bF hc.r0)))
  refine⟨_,hW',κ,φ,r,hc.r0,H,hκ,hc.zP,h1,h2,λz hz hz'=>⟨(hc.inD _ (hc.mW z hz)).2 (by rw[hc.ri z hz];exact hz'),h3 z hz hz'⟩,
   λy hy hyD=>⟨hc.ib y hy.1,?_⟩,h4⟩
  rw[h3 _ (hc.ib y hy.1) ((hc.inD y hy.1).1 hyD),hc.li y hy.1]
 have hwall:m (frontier R.D)=0:=by
  refine measure_null_of_locally_null _ λP hP=>?_
  obtain⟨W,hW,-,-,-,-,-,-,-,-,-,-,-,h0⟩:=hloc P hP
  exact⟨_,gS aQ (dO hW),h0⟩
 have hbd:∃B,∀y∈R.D,h y<=B:=by
  have hl:∀P∈closure R.D,∃O∈𝓝 P,∃B,∀y∈O,y∈R.D->h y<=B:=λP hP=>by
   rcases R.cl_cases hP with hP | hP
   ·have hc:=(hh P hP).1.continuousAt
    exact⟨_,hc.eventually_lt_const (lt_add_one (h P)),h P+1,λy hy _=>fy hy⟩
   ·obtain⟨W,hW,κ,φ,r,hr,H,hκ,hκ0,hH,-,-,h5,-⟩:=hloc P hP
    have hc:ContinuousAt H (κ P):=by rw[hκ0];exact(hH 0 (bO hr)).1.continuousAt
    have:=(hc.comp hκ).eventually_lt_const (lt_add_one (H (κ P)))
    exact⟨_,gS hW this,H (κ P)+1,λy hy hyD=>by rw[(h5 y hy.1 hyD).2];exact fy hy.2⟩
  choose! O hO B hB using hl
  obtain⟨t,ht,hcov⟩:=R.cpt.elim_nhds_subcover O hO
  refine⟨∑p∈t,|B p|,λy hy=>?_⟩
  obtain⟨p,hp,hyp⟩:=dX.1 (hcov (ag hy))
  exact(hB p (ht p hp) y hyp hy).trans ((aD _).trans (kU (f:=λp=>|B p|) (λ_ _=>ar _) hp))
 obtain⟨B,hB⟩:=hbd
 set M:=sSup (h '' R.D)
 have hba:BddAbove (h '' R.D):=⟨B,by rintro _ ⟨y,hy,rfl⟩;exact hB y hy⟩
 have hM:∀y∈R.D,h y<=M:=λy hy=>le_csSup hba ⟨y,hy,rfl⟩
 obtain⟨x0,hx0,hx0M⟩:∃x0∈R.D,h x0=M:=by
  obtain⟨u,-,hu,hum⟩:=exists_seq_tendsto_sSup (R.conn.nonempty.image h) hba
  choose x hx hxu using hum
  obtain⟨P,hP,θ,hθ,hlim⟩:=R.cpt.tendsto_subseq (λn=>ag (hx n))
  have hu':Tendsto (λn=>h (x (θ n))) atTop (𝓝 M):=by
   have:=hu.comp hθ.tendsto_atTop
   exact this.congr λn=>(hxu _).symm
  rcases R.cl_cases hP with hP | hP
  ·exact⟨P,hP,bx ((hh P hP).1.continuousAt.tendsto.comp hlim) hu'⟩
  ·obtain⟨W,hW,κ,φ,r,hr,H,hκ,hκ0,hH,hev,h4,h5,-⟩:=hloc P hP
   have h0r:=bO (x:=(0:ℂ)) hr
   have hc:ContinuousAt H (κ P):=by rw[hκ0];exact(hH 0 h0r).1.continuousAt
   have t1:Tendsto (λn=>H (κ (x (θ n)))) atTop (𝓝 (H 0)):=by
    have:=(hc.comp hκ).tendsto.comp hlim
    simp only[Function.comp_apply,hκ0] at this;exact this
   have hH0:H 0=M:=by
    refine bx (t1.congr' ?_) hu'
    filter_upwards[hlim.eventually hW] with n hn using(h5 _ hn (hx _)).2.symm
   have hup:∀z∈ball (0:ℂ) r,0<z.im->H z<=M:=λz hz h'=>by obtain⟨a,b⟩:=h4 z hz h';rw[b];exact hM _ a
   have hall:∀z∈ball (0:ℂ) r,H z<=M:=λz hz=>by
    rcases iQ z.im 0 with h' | h' | h'
    ·rw[<-hev z hz]
     exact hup _ (by rw[d7,nV];exact d7.1 hz) (by rw[qv];linarith)
    ·have t:Tendsto (λs:ℝ=>z+s*I) (𝓝[>] 0) (𝓝 z):=by
      have:Continuous λs:ℝ=>z+s*I:=by fun_prop
      simpa using(this.tendsto 0).mono_left aZ
     refine gq ((hH z hz).1.continuousAt.tendsto.comp t) ?_
     filter_upwards[t.eventually (bt.mem_nhds hz),aQ] with s h1 h2
     exact hup _ h1 (by simp[h'];exact h2)
    ·exact hup z hz h'
   have hz:=fV (u:=λz=>M-H z) (c:=0) ((harmonicAt_const M).sub (hH 0 h0r)) (by simp only[hH0,bR]) (by
    filter_upwards[bm (0:ℂ) hr] with z hz using ot.2 (hall z hz))
   have t:Tendsto (λs:ℝ=>(s:ℂ)*I) (𝓝[>] 0) (𝓝 0):=by
    have:Continuous λs:ℝ=>(s:ℂ)*I:=by fun_prop
    simpa using(this.tendsto 0).mono_left aZ
   obtain⟨s,⟨h1,h2⟩,h3⟩:=(((t.eventually (hz.and (bm (0:ℂ) hr)))).and aQ).exists
   have h3':0<((s:ℂ)*I).im:=by simpa using h3
   obtain⟨a,b⟩:=h4 _ h2 h3'
   exact⟨_,a,by rw[<-b];linarith⟩
 have hconst:=R.harm_const (u:=λy=>M-h y) (λy hy=>(harmonicAt_const M).sub (hh y hy)) (λy hy=>ot.2 (hM y hy)) hx0 (by simp only[hx0M,bR])
 refine⟨M,λf hf=>pq R hsupp hwall (λχ h1 h2 h3=>?_) hf⟩
 rw[hhi χ h1 h2 h3]
 refine cz (ac λx=>?_)
 by_cases hx:x∈R.D
 ·simp only;have:=hconst x hx;rw[show h x=M by linarith]
 ·simp only;rw[av λh'=>hx (h3 h'),eC,eC]
end
section
variable{R:Room}
lemma k5 {K:Set ℂ} (hK:IsCompact K) (Λ:C(K,ℝ) →L[ℝ] ℝ) (hp:∀g:C(K,ℝ),(∀x,0<=g x)->0<=Λ g) :
  ∃m:Measure ℂ,IsFiniteMeasure m/\m Kᶜ=0/\∀f:ℂ->ℝ,(hf:Continuous f)->∫x,f x∂m=Λ ⟨λx=>f x,hf.comp jy⟩:=by
 haveI:CompactSpace K:=fg.1 hK
 let Λ':CompactlySupportedContinuousMap K ℝ →ₚ[ℝ] ℝ:=
  {
   toFun:=λg=>Λ g.toContinuousMap
   map_add':=λg g'=>d8 Λ g.toContinuousMap g'.toContinuousMap
   map_smul':=λc g=>bc Λ c g.toContinuousMap
   monotone':=λg g' h=>by
    have:=hp (g'.toContinuousMap-g.toContinuousMap) λx=>ot.2 (h x)
    rw[fp] at this;exact ot.1 this }
 refine⟨(RealRMK.rieszMeasure Λ').map Subtype.val,fP _ _,?_,λf hf=>?_⟩
 ·rw[ix measurable_subtype_coe hK.measurableSet.compl];simp
 ·rw[integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]
  exact RealRMK.integral_rieszMeasure Λ' ⟨⟨λx=>f x,hf.comp jy⟩,HasCompactSupport.of_compactSpace _⟩
lemma fu {u v:ℂ->ℝ} (hu:ContDiff ℝ ∞ u) (hv:ContDiff ℝ ∞ v) (x:ℂ):Δ (λx=>u x+v x) x=Δ u x+Δ v x:=
 (cdf2 hu x).laplacian_add (cdf2 hv x)
lemma eS {u:ℂ->ℝ} (hu:ContDiff ℝ ∞ u) (c:ℝ) (x:ℂ):Δ (λx=>c*u x) x=c*Δ u x:=
 laplacian_smul c (cdf2 hu x)
lemma Room.exists_psi (R:Room) {a:ℂ->ℝ} (ha:Continuous a) (hpos:0 <∫x in R.D,a x) :
  ∃ψ:ℂ->ℝ,ContDiff ℝ ∞ ψ/\(∀x∈frontier R.D,fderiv ℝ ψ x (gd R.ρ x)=0)/\∀x∈closure R.D,Δ ψ x<a x:=by
 by_contra hcon
 push Not at hcon
 haveI:CompactSpace (closure R.D):=fg.1 R.cpt
 let res:∀f:ℂ->ℝ,Continuous f->C(closure R.D,ℝ):=λf h=>⟨λx=>f x,h.comp jy⟩
 let V:Set C(closure R.D,ℝ):={g |∃ψ:ℂ->ℝ,∃h:ContDiff ℝ ∞ ψ,(∀x∈frontier R.D,fderiv ℝ ψ x (gd R.ρ x)=0)/\g=res (Δ ψ) (d9 h)}
 let O:Set C(closure R.D,ℝ):={g |∀x:closure R.D,g x<a x}
 have hO:IsOpen O:=by
  have h1:IsOpen {f:C(closure R.D,ℝ) | MapsTo f univ (Ioi 0)}:=ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi
  have h2:Continuous λg:C(closure R.D,ℝ)=>res a ha-g:=by fun_prop
  have:O=(λg:C(closure R.D,ℝ)=>res a ha-g) ⁻¹' {f | MapsTo f univ (Ioi 0)}:=by
   ext g
   simp only[O,res,gm,eg,MapsTo,mem_univ,forall_true_left,mem_Ioi]
   exact forall_congr' λx=>by simp
  rw[this];exact h1.preimage h2
 have hOc:Convex ℝ O:=by
  intro f hf g hg s t hs ht hst x
  have h1:=hf x;have h2:=hg x
  simp only[qS,fC,ap]
  rcases hs.eq_or_lt with rfl | hs'
  ·have:t=1:=by linarith
   subst this;simpa using h2
  ·have e:(a x:ℝ)=s*a x+t*a x:=by rw[<-kZ,hst,bz]
   rw[e];nlinarith
 have hVs:∀g∈V,∀g'∈V,∀s t:ℝ,s•g+t•g'∈V:=by
  rintro _ ⟨ψ,h,hn,rfl⟩ _ ⟨ψ',h',hn',rfl⟩ s t
  refine⟨λx=>s*ψ x+t*ψ' x,(am.mul h).add (am.mul h'),λx hx=>?_,?_⟩
  ·rw[kA ((cdd h x).const_mul s) ((cdd h' x).const_mul t),ew (cdd h x),ew (cdd h' x)]
   simp[hn x hx,hn' x hx]
  ·ext x
   simp only[res,qS,fC,ContinuousMap.coe_mk,ap]
   rw[fu (am.mul h) (am.mul h'),eS h,eS h']
 have hVc:Convex ℝ V:=λf hf g hg s t _ _ _=>hVs f hf g hg s t
 have hdis:Disjoint O V:=by
  rw[iG]
  rintro g hg ⟨ψ,h,hn,rfl⟩
  obtain⟨x,hx,hle⟩:=hcon ψ h hn
  exact absurd (hg ⟨x,hx⟩) (iO.2 hle)
 obtain⟨Λ,u,h1,h2⟩:=geometric_hahn_banach_open hOc hO hVc hdis
 have hV0:∀g∈V,Λ g=0:=λg hg=>by
  have hk:∀t:ℝ,u<=t*Λ g:=λt=>by
   have:=h2 _ (hVs g hg g hg t 0)
   rwa [dH,bG,bc,ap] at this
  by_contra hne
  have:=hk ((u-1)/Λ g)
  rw[bS _ hne] at this;linarith
 have hu0:u<=0:=by
  have hz:(0:C(closure R.D,ℝ))∈V:=⟨λ_=>0,am,λx _=>by simp,by ext x;simp[res]⟩
  have:=h2 0 hz;rwa [map_zero] at this
 set one:C(closure R.D,ℝ):=1
 have hsh:∀ε:ℝ,0<ε->res a ha-ε•one∈O:=λε hε x=>by simp only[res,one,fO,fC,ContinuousMap.coe_mk,ContinuousMap.one_apply,ap,bf];linarith
 have hpΛ:∀g:C(closure R.D,ℝ),(∀x,0<=g x)->0<=Λ g:=λg hg=>by
  by_contra hneg;push Not at hneg
  set b:=Λ (res a ha-(1:ℝ)•one)
  have hk:∀t:ℝ,0<=t->b-t*Λ g<0:=λt ht=>by
   have:res a ha-(1:ℝ)•one-t•g∈O:=λx=>by
    have h1:=hsh 1 eX x
    have h2:=bW ht (hg x)
    rw[fO,fC,ap];linarith
   have:=(h1 _ this).trans_le hu0
   rwa [fp,bc,ap] at this
  have h3:=hk (|b| / -Λ g) (by
   have:0 < -Λ g:=by linarith
   positivity)
  have hne:=hneg.ne
  have:|b| / -Λ g*Λ g = -|b|:=by rw[div_neg,neg_mul,bS _ hne]
  rw[this] at h3
  linarith[neg_abs_le b]
 obtain⟨m,hm,hms,hmi⟩:=k5 R.cpt Λ hpΛ
 have hN:AnnN R m:=λψ h hn=>by rw[hmi _ (d9 h)];exact hV0 _ ⟨ψ,h,hn,rfl⟩
 obtain⟨c,hc⟩:=jQ hN hms
 have hone:Λ one=c*volume.real R.D:=by
  have:=hc (λ_=>1) ai
  rw[hmi _ ai,bD,ap,bf] at this
  exact this
 have hvol:0<volume.real R.D:=fL (R.op.measure_pos volume R.conn.nonempty).ne' (ik R).ne
 have hc0:0<=c:=by
  have:=hpΛ one λx=>aW
  rw[hone] at this;exact ir this hvol
 have hΛa:Λ (res a ha)=c *∫x in R.D,a x:=(hmi a ha).symm.trans (hc a ha)
 have hsm:=λ(ε:ℝ) (hε:0<ε)=>(h1 _ (hsh ε hε)).trans_le hu0
 simp only[fp,bc,ap,hone,hΛa] at hsm
 rcases hc0.eq_or_lt with h0 | h0
 ·have:=hsm 1 eX
  rw[<-h0] at this;simp at this
 ·set A:=∫x in R.D,a x
  have:=hsm (A/(2*volume.real R.D)) (by positivity)
  have e:c*A-A/(2*volume.real R.D)*(c*volume.real R.D)=c*A/2:=by field_simp;ring
  rw[e] at this
  have:0<c*A/2:=by positivity
  linarith
lemma lx {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:ℂ->E} (hf:ContDiff ℝ ∞ f) {S:Set ℂ} (hS:IsCompact S) :
  ∃C≥(0:ℝ),∀x∈S,∀r:ℂ,‖r‖<=1->‖f (x+r)-f x-fderiv ℝ f x r‖<=C*‖r‖^2:=by
 have h2:=(az.1 (az.1 hf).2).2
 obtain⟨C,hC⟩:=(hS.cthickening (r:=1)).exists_bound_of_continuousOn h2.continuous.continuousOn
 refine⟨max C 0,cW _ _,λx hx r hr=>?_⟩
 have hsub:closedBall x ‖r‖⊆cthickening 1 S:=(iI hr).trans (ip hx 1)
 have hl:∀y∈closedBall x ‖r‖,‖fderiv ℝ f y-fderiv ℝ f x‖<=max C 0*‖r‖:=λy hy=>by
  have:=(fX x ‖r‖).norm_image_sub_le_of_norm_fderiv_le (f:=fderiv ℝ f) (𝕜:=ℝ) (C:=max C 0)
   (λz _=>(az.1 hf).2.differentiable (by simp) z) (λz hz=>(hC z (hsub hz)).trans (cP _ _))
   (eM (ah _)) hy
  refine this.trans (ab ?_ (cW _ _))
  rwa [cy,aq] at hy
 have:=(fX x ‖r‖).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f:=f) (f':=fderiv ℝ f) (φ:=fderiv ℝ f x)
  (C:=max C 0*‖r‖) (x:=x) (y:=x+r) (λz _=>((hf.differentiable (by simp) z).hasFDerivAt).hasFDerivWithinAt) hl
  (eM (ah _)) (by simp[aq])
 rw[cX] at this
 exact this.trans (cO (by ring))
lemma pU {f:ℂ->ℝ} (hf:ContDiff ℝ ∞ f) {S:Set ℂ} (hS:IsCompact S) :
  ∃C≥(0:ℝ),∀x∈S,∀r:ℂ,‖r‖<=1->|f (x+r)-f x-fderiv ℝ f x r-fderiv ℝ (fderiv ℝ f) x r r/2|<=C*‖r‖^3:=by
 obtain⟨C,hC0,hC⟩:=lx (az.1 hf).2 hS
 refine⟨C,hC0,λx hx r hr=>?_⟩
 set A:=fderiv ℝ (fderiv ℝ f) x
 have hsym:∀u v,A u v=A v u:=λu v=>
  ((fY.1 hf 2).contDiffAt (x:=x)).isSymmSndFDerivAt (by simp) u v
 set h:ℂ->ℝ:=λy=>f (x+y)-f x-fderiv ℝ f x y-A y y/2
 have hd:∀y,HasFDerivAt h (fderiv ℝ f (x+y)-fderiv ℝ f x-A y) y:=λy=>by
  have h0:HasFDerivAt (λy=>x+y) (ContinuousLinearMap.id ℝ ℂ) y:=(fh y).const_add x
  have h1:HasFDerivAt (λy=>f (x+y)) (fderiv ℝ f (x+y)) y:=(cdd hf (x+y)).hasFDerivAt.comp y h0
  have h2:HasFDerivAt (λy=>A y y) _ y:=A.hasFDerivAt.clm_apply (fh y)
  have h3:=((h1.sub_const (f x)).fun_sub (fderiv ℝ f x).hasFDerivAt).fun_sub (h2.mul_const (2:ℝ)⁻¹)
  have e:h=λy=>f (x+y)-f x-fderiv ℝ f x y-A y y*(2:ℝ)⁻¹:=by funext y;simp only[h];ring
  rw[e]
  refine h3.congr_fderiv (bp λv=>?_)
  simp[hsym v y];ring
 have:=(fX (0:ℂ) ‖r‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (f:=h) (C:=C*‖r‖^2)
  (λy _=>(hd y).hasFDerivWithinAt) (λy hy=>by
   have hy':‖y‖<=‖r‖:=by simpa using hy
   exact(hC x hx y (hy'.trans hr)).trans (ab (aG (ah _) hy' 2) hC0))
  (eM (ah _)) (show r∈closedBall (0:ℂ) ‖r‖ by simp)
 have h0:h 0=0:=by simp[h]
 rw[h0,cH,cH,ad] at this
 exact this.trans (cO (by ring))
def Fk (R:Room) (k:ℕ) (x:ℂ):ℂ:=R.A k x+R.B k x*I
lemma Fk_s (R:Room) (k:ℕ):ContDiff ℝ ∞ (Fk R k):=
 (ofRealCLM.contDiff.comp (R.A_s k)).add ((ofRealCLM.contDiff.comp (R.B_s k)).mul am)
lemma Fk_w (R:Room) (k:ℕ) {x:ℂ} (hx:x∈frontier R.D):Fk R k x=R.g x^k:=by unfold Fk;rw[R.A_w k hx,R.B_w k hx,ft]
lemma rs (R:Room) (k:ℕ) (x:ℂ):normSq (Fk R k x)=R.A k x^2+R.B k x^2:=eW _ _
def ck' (q:ℝ) (k:ℕ):ℝ:=(-q)^k/k
def Psi (R:Room) (q:ℝ) (K:ℕ) (o x:ℂ):ℝ:=∑k∈Finset.range K,ck' q k*(normSq (Fk R k x)/2-(o^k*Fk R k x).re)
def wb (r:ℂ):ℂ:=conj r/r
def GF (R:Room) (q:ℝ) (K:ℕ) (ψ:ℂ->ℝ) (z:ℂ× ℂ):ℝ:=
 Real.log ‖z.2-z.1‖+(Psi R q K (wb (z.2-z.1)) z.1+Psi R q K (wb (z.2-z.1)) z.2)/2+(ψ z.1+ψ z.2)
lemma qT (r:ℂ):wb (-r)=wb r:=by unfold wb;rw[c7,neg_div_neg_eq]
lemma qr (q:ℝ) (K:ℕ) (ψ:ℂ->ℝ) (x y:ℂ):GF R q K ψ (y,x)=GF R q K ψ (x,y):=by
 unfold GF;simp only
 rw[show x-y = -(y-x) by ring,dN,qT];ring
lemma ij {r:ℂ} (hr:r≠0):‖wb r‖=1:=by unfold wb;rw[gx,nV,div_self (dI.2 hr)]
def dA (R:Room) (q:ℝ) (K:ℕ) (o y:ℂ):ℝ:=∑k∈Finset.range K,k*ck' q k*(o^k*Fk R k y).im
lemma q9 (r N:ℂ) (hr:r≠0):HasDerivAt (λt:ℝ=>Real.log ‖r-t*N‖) (-(N/r).re) 0 /\
  HasDerivAt (λt:ℝ=>wb (r-t*N)) (wb r*(2*(N/r).im*I)) 0:=by
 have h1:HasDerivAt (λt:ℝ=>r-t*N) (-N) 0:=by
  have:=((bu (0:ℝ)).ofReal_comp.mul_const N).const_sub r
  simpa using this
 have h2:HasDerivAt (λt:ℝ=>conj (r-t*N)) (-conj N) 0:=by
  have h:HasDerivAt (λt:ℝ=>conj (r-t*N)) (conj (-N)) 0:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) h1
  rwa [c7] at h
 have h0:r-((0:ℝ):ℂ)*N=r:=by simp
 have hrc:conj r≠0:=by simpa using hr
 constructor
 ·have h3:=h1.norm_sq
  have h4:=(h3.log (by rw[h0];have:=aE.2 hr;positivity)).mul_const (2:ℝ)⁻¹
  have e:(λt:ℝ=>Real.log ‖r-t*N‖)=λt:ℝ=>Real.log (‖r-t*N‖^2)*(2:ℝ)⁻¹:=by funext t;rw[Real.log_pow];push_cast;ring
  rw[e]
  refine h4.congr_deriv ?_
  rw[h0,div_re,<-ak]
  have:normSq r≠0:=normSq_eq_zero.not.2 hr
  simp[inner];field_simp
 ·have h5:=h2.fun_div h1 (by rw[h0];exact hr)
  refine h5.congr_deriv ?_
  rw[h0]
  unfold wb
  have:(2*(N/r).im*I:ℂ)=N/r-conj N/conj r:=by
   have:=Complex.sub_conj (N/r)
   rw[oN] at this;rw[this];push_cast;ring
  rw[this];field_simp;ring
lemma qs {q:ℝ} {K:ℕ} {ψ:ℂ->ℝ} (hψ:ContDiff ℝ ∞ ψ) {x r:ℂ} (hr:r≠0) (N:ℂ) :
  HasDerivAt (λt:ℝ=>GF R q K ψ (x+t*N,x+r))
   (-(N/r).re+(N/r).im*(dA R q K (wb r) x+dA R q K (wb r) (x+r)) +
    (∑k∈Finset.range K,ck' q k*((conj (Fk R k x)-wb r^k)*fderiv ℝ (Fk R k) x N).re)/2+fderiv ℝ ψ x N) 0:=by
 obtain⟨a1,a2⟩:=q9 r N hr
 have hx:HasDerivAt (λt:ℝ=>x+t*N) N 0:=by
  have:=((bu (0:ℝ)).ofReal_comp.mul_const N).const_add x
  simpa using this
 have h00:x+((0:ℝ):ℂ)*N=x:=by simp
 have hr0:r-((0:ℝ):ℂ)*N=r:=by simp
 have e0:∀t:ℝ,x+r-(x+t*N)=r-t*N:=λt=>by ring
 have hψd:HasDerivAt (λt:ℝ=>ψ (x+t*N)) (fderiv ℝ ψ x N) 0:=by
  have h:=(cdd hψ (x+((0:ℝ):ℂ)*N)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hx
  rwa [h00] at h
 have hF:∀k,HasDerivAt (λt:ℝ=>Fk R k (x+t*N)) (fderiv ℝ (Fk R k) x N) 0:=λk=>by
  have h:=((Fk_s R k).differentiable (by simp) (x+((0:ℝ):ℂ)*N)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hx
  rwa [h00] at h
 have hw:∀k:ℕ,HasDerivAt (λt:ℝ=>wb (r-t*N)^k) (wb r^k*(k*(2*(N/r).im*I))) 0:=λk=>by
  have h:=a2.fun_pow k
  refine h.congr_deriv ?_
  rw[hr0]
  rcases k with _ | k
  ·simp
  ·rw[dR,kp];push_cast;ring
 have hre:∀{f:ℝ->ℂ} {f':ℂ},HasDerivAt f f' 0->HasDerivAt (λt=>(f t).re) f'.re 0:=λh=>by exact reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) h
 have hn:∀k,HasDerivAt (λt:ℝ=>normSq (Fk R k (x+t*N))) (2*(conj (Fk R k x)*fderiv ℝ (Fk R k) x N).re) 0:=λk=>by
  have h:=(hF k).norm_sq
  simp only[<-ak,h00] at h
  refine h.congr_deriv ?_
  simp[inner];ring
 have p1:HasDerivAt (λt:ℝ=>Psi R q K (wb (r-t*N)) (x+t*N))
   (∑k∈Finset.range K,ck' q k*((2*(conj (Fk R k x)*fderiv ℝ (Fk R k) x N).re)/2 -
    (wb r^k*(k*(2*(N/r).im*I))*Fk R k x+wb r^k*fderiv ℝ (Fk R k) x N).re)) 0:=by
  unfold Psi
  refine HasDerivAt.fun_sum λk _=>HasDerivAt.const_mul _ (((hn k).div_const 2).sub (hre ?_))
  have:=(hw k).fun_mul (hF k)
  simpa only[hr0,h00] using this
 have p2:HasDerivAt (λt:ℝ=>Psi R q K (wb (r-t*N)) (x+r))
   (∑k∈Finset.range K,ck' q k*(0-(wb r^k*(k*(2*(N/r).im*I))*Fk R k (x+r)).re)) 0:=by
  unfold Psi
  refine HasDerivAt.fun_sum λk _=>HasDerivAt.const_mul _ ((fq _ _).sub (hre ((hw k).mul_const _)))
 have:=(a1.fun_add ((p1.fun_add p2).div_const 2)).fun_add (hψd.add_const (ψ (x+r)))
 unfold GF
 simp only[e0]
 refine this.congr_deriv ?_
 have s1:∑k∈Finset.range K,ck' q k*((2*(conj (Fk R k x)*fderiv ℝ (Fk R k) x N).re)/2 -
    (wb r^k*(k*(2*(N/r).im*I))*Fk R k x+wb r^k*fderiv ℝ (Fk R k) x N).re) =
   2*(N/r).im*dA R q K (wb r) x +∑k∈Finset.range K,ck' q k*((conj (Fk R k x)-wb r^k)*fderiv ℝ (Fk R k) x N).re:=by
  unfold dA;rw[ic,<-Finset.sum_add_distrib]
  refine bP rfl λk _=>?_
  have:(wb r^k*(k*(2*(N/r).im*I))*Fk R k x).re = -(2*(N/r).im*k*(wb r^k*Fk R k x).im):=by
   have:wb r^k*(k*(2*(N/r).im*I))*Fk R k x=((2*(N/r).im*k:ℝ):ℂ)*(I*(wb r^k*Fk R k x)):=by push_cast;ring
   rw[this,iq,I_mul_re];ring
  rw[add_re,this,sub_mul,gF];ring
 have s2:∑k∈Finset.range K,ck' q k*(0-(wb r^k*(k*(2*(N/r).im*I))*Fk R k (x+r)).re)=2*(N/r).im*dA R q K (wb r) (x+r):=by
  unfold dA;rw[ic]
  refine bP rfl λk _=>?_
  have:(wb r^k*(k*(2*(N/r).im*I))*Fk R k (x+r)).re = -(2*(N/r).im*k*(wb r^k*Fk R k (x+r)).im):=by
   have:wb r^k*(k*(2*(N/r).im*I))*Fk R k (x+r)=((2*(N/r).im*k:ℝ):ℂ)*(I*(wb r^k*Fk R k (x+r))):=by push_cast;ring
   rw[this,iq,I_mul_re];ring
  rw[this];ring
 rw[s1,s2];ring
lemma oa {u:ℂ} (hu:‖u‖=1) (k:ℕ):|(u^k).im|<=k * |u.im|:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  have h1:‖u^k‖=1:=by rw[dM,hu,dW]
  have a:=aM (u^k);have b:=aM u
  rw[h1] at a;rw[hu] at b
  rw[kp,jI];push_cast
  calc
   _<=|(u^k).re| * |u.im| + |(u^k).im| * |u.re|:=by rw[<-aB,<-aB];exact gl _ _
   _<=1 * |u.im| + (k * |u.im|)*1:=by gcongr
   _=_:=by ring
lemma iN {u v:ℂ} (hu:‖u‖=1) (hv:‖v‖=1) (k:ℕ):‖u^k-v^k‖<=k*‖u-v‖:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  have h1:‖u^k‖=1:=by rw[dM,hu,dW]
  have e:u^(k+1)-v^(k+1)=u^k*(u-v)+(u^k-v^k)*v:=by ring
  rw[e];push_cast
  refine(aU _ _).trans ?_
  rw[aw,aw,h1,hv];linarith
lemma mI {u:ℂ} (hu:‖u‖=1) (k:ℕ):|(u^k).im-k*u.im|<=k^2*(|u.im| * ‖u-1‖):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  have b:=aM u;rw[hu] at b
  have c:|(u^k).re-1|<=k*‖u-1‖:=by
   have:=iN hu gA k
   rw[dW] at this
   have h2:=aM (u^k-1);rw[gF,one_re] at h2;exact h2.trans this
  have d:|u.re-1|<=‖u-1‖:=by have h2:=aM (u-1);rwa [gF,one_re] at h2
  have e:(u^(k+1)).im-((k+1:ℕ):ℝ)*u.im=((u^k).im-k*u.im)*u.re+k*u.im*(u.re-1)+((u^k).re-1)*u.im:=by rw[kp,jI];push_cast;ring
  rw[e]
  calc
   _<=|((u^k).im-k*u.im)*u.re| + |k*u.im*(u.re-1)| + |((u^k).re-1)*u.im|:=abs_add_three _ _ _
   _ = |(u^k).im-k*u.im| * |u.re| + k * |u.im| * |u.re-1| + |(u^k).re-1| * |u.im|:=by rw[aB,aB,aB,aB,al (bZ (α:=ℝ) k)]
   _<=(k^2*(|u.im| * ‖u-1‖))*1+k * |u.im| * ‖u-1‖+(k*‖u-1‖) * |u.im|:=by gcongr
   _<=_:=by
    push_cast
    have:0<=|u.im| * ‖u-1‖:=by positivity
    nlinarith
def dk (q:ℝ) (k:ℕ):ℝ:=k*ck' q k
lemma pf {q:ℝ} {k:ℕ} (hk:k≠0):dk q k=(-q)^k:=by
 unfold dk ck';have:(k:ℝ)≠0:=by exact_mod_cast hk
 field_simp
lemma nF (q:ℝ):dk q 0=0:=by simp[dk]
lemma pg {q:ℝ} (hq:0<q) (k:ℕ):|dk q k|<=q^k:=by
 rcases kE k 0 with rfl | hk
 ·simp[nF]
 ·rw[pf hk,abs_pow,gN,ax hq]
def sig (q:ℝ) (K:ℕ):ℝ:=∑k∈Finset.range K,dk q k*k
lemma o7 {q:ℝ} (h0:0<q) (h1:q<1) {τ:ℝ} (hτ:0<τ):∀ᶠ K in atTop,
  (∀u:ℂ,‖u‖=1->|(∑k∈Finset.range K,dk q k*(u^k).im)+q*u.im/normSq (1+q*u)|<=τ * |u.im|) /\
  |sig q K+q/(1+q)^2|<=τ:=by
 have hn:‖q‖<1:=by rwa [ad,ax h0]
 have hS:Summable λk:ℕ=>(k:ℝ)*q^k:=by simpa using aR 1 hn
 have ht:=tendsto_sum_nat_add λk:ℕ=>(k:ℝ)*q^k
 filter_upwards[ht.eventually_lt_const hτ] with K hK
 constructor
 ·intro u hu
  have hqu:‖-(q:ℂ)*u‖<1:=by rw[aw,hu,bf,dN,dv];exact hn
  have g1:=(mB hqu).mapL imCLM
  have g2:HasSum (λk:ℕ=>dk q k*(u^k).im) (-(q*u.im/normSq (1+q*u))):=by
   refine HasSum.cv g1 (λk=>?_) ?_
   ·rcases kE k 0 with rfl | hk
    ·simp[nF]
    ·rw[pf hk,fM,go]
     have:(-(q:ℂ))^k=(((-q)^k:ℝ):ℂ):=by push_cast;ring
     rw[this,cD]
   ·rw[fM,inv_im]
    have:1 - -(q:ℂ)*u=1+q*u:=by ring
    rw[this];simp;ring
  have g3:=g2.summable.sum_add_tsum_nat_add K
  rw[g2.tsum_eq] at g3
  have hb:∀k:ℕ,‖dk q (k+K)*(u^(k+K)).im‖<=((k+K:ℕ):ℝ)*q^(k+K) * |u.im|:=λk=>by
   rw[aw,ad,ad]
   calc
    _<=q^(k+K)*(((k+K:ℕ):ℝ) * |u.im|):=aV (pg h0 _) (oa hu _) (ar _) (by positivity)
    _=_:=by ring
  have s1:Summable λk:ℕ=>((k+K:ℕ):ℝ)*q^(k+K) * |u.im|:=((d6 K).2 hS).mul_right _
  have g4:=tsum_of_norm_bounded s1.hasSum hb
  rw[tsum_mul_right] at g4
  have e:(∑k∈Finset.range K,dk q k*(u^k).im)+q*u.im/normSq (1+q*u) = -∑' k,dk q (k+K)*(u^(k+K)).im:=by linarith
  rw[e,gN]
  exact g4.trans (af hK.le (ar _))
 ·have g1:=geo2 h0.le h1
  have g2:HasSum (λk:ℕ=>dk q k*k) (-(q/(1+q)^2)):=by
   refine HasSum.cv (g1.mul_left (-q)) (λk=>?_) (by ring)
   rcases kE k 0 with rfl | hk
   ·simp
   ·rw[pf hk]
    obtain⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk
    rw[Nat.succ_eq_add_one,dR,neg_pow];ring
  have g3:=g2.summable.sum_add_tsum_nat_add K
  rw[g2.tsum_eq] at g3
  have hb:∀k:ℕ,‖dk q (k+K)*((k+K:ℕ):ℝ)‖<=((k+K:ℕ):ℝ)*q^(k+K):=λk=>by
   rw[aw,ad,ad,al (bZ (α:=ℝ) _),bX]
   exact ab (pg h0 _) (bZ _)
  have g4:=tsum_of_norm_bounded ((d6 K).2 hS).hasSum hb
  have e:sig q K+q/(1+q)^2 = -∑' k,dk q (k+K)*((k+K:ℕ):ℝ):=by unfold sig;linarith
  rw[e,gN];exact g4.trans hK.le
lemma lead {q τ α β n D:ℝ} {u:ℂ} (h0:0<q) (h1:q<1) (hn:0<n) (hnn:n^2=α^2+β^2) (hα:0<=α)
  (hre:u.re=(β^2-α^2)/n^2) (him:u.im = -(2*α*β)/n^2)
  (hD:|D+q*u.im/normSq (1+q*u)|<=τ * |u.im|) (hτ:0<=τ) :
  -α+2*β*D<=-(((1-q)/(1+q))^2-4*τ)*α:=by
 have hn2:0<n^2:=by positivity
 have hns:normSq (1+q*u)=((1+q^2)*n^2+2*q*(β^2-α^2))/n^2:=by
  have e:normSq (1+q*u)=1+2*q*u.re+q^2*(u.re^2+u.im^2):=by rw[aH];simp;ring
  have e2:u.re^2+u.im^2=1:=by rw[hre,him];field_simp;rw[show n^4=(n^2)^2 by ring,hnn];ring
  rw[e,e2,hre];field_simp;ring
 set E:=(1+q^2)*n^2+2*q*(β^2-α^2) with hE
 have hEp:0<E:=by
  have:E=(1-q)^2*n^2+4*q*β^2:=by rw[hE,hnn];ring
  rw[this];have:0<1-q:=by linarith
  positivity
 have hE2:E<=(1+q)^2*n^2:=by
  have:(1+q)^2*n^2-E=4*q*α^2:=by rw[hE,hnn];ring
  have:0<=4*q*α^2:=by positivity
  linarith
 have m1:-α+2*β*(-(q*u.im/normSq (1+q*u))) = -((1-q)^2*n^2/E)*α:=by
  rw[hns,him]
  have:E≠0:=hEp.ne'
  field_simp
  rw[hE,hnn];ring
 have m2:((1-q)/(1+q))^2<=(1-q)^2*n^2/E:=by
  rw[div_pow,iD (by positivity) hEp]
  nlinarith[ab hE2 (ao (1-q))]
 have m3:2*β*(D+q*u.im/normSq (1+q*u))<=4*τ*α:=by
  refine(aD _).trans ?_
  rw[aB,aB,mg]
  have hi:|u.im| = 2*α * |β| / n^2:=by rw[him,abs_div,gN,aB,aB,mg,al hα,ax hn2]
  rw[hi] at hD
  have hβ:β^2<=n^2:=by nlinarith[ao α]
  calc
   _<=2 * |β| * (τ*(2*α * |β| / n^2)):=ab hD (by positivity)
   _=4*τ*α*(β^2/n^2):=by rw[<-ow β];ring
   _<=4*τ*α*1:=ab ((fl hn2).2 hβ) (by positivity)
   _=_:=by ring
 have m4:=af m2 hα
 linarith
lemma lead2 {σ L α β n D:ℝ} {u:ℂ} (hn:0<n) (hnn:n^2=α^2+β^2)
  (him:u.im = -(2*α*β)/n^2) (hu1:‖u-1‖=2 * |α| / n) (hL:0<=L) (hσ:|σ|<=L)
  (hD:|D-σ*u.im|<=L*(|u.im| * ‖u-1‖)) :
  -α+2*β*D<=-(1+4*σ)*α+12*L*(α^2/n):=by
 have hn2:0<n^2:=by positivity
 have hαn:|α|<=n:=lN (by nlinarith[ao β]) hn.le
 have hβn:|β|<=n:=lN (by nlinarith[ao α]) hn.le
 have e1:2*β*(σ*u.im) = -4*σ*α+4*σ*(α^3/n^2):=by rw[him];field_simp;rw[hnn];ring
 have e2:4*σ*(α^3/n^2)<=4*L*(α^2/n):=by
  refine(aD _).trans ?_
  rw[aB,aB,abs_div,ax hn2,abs_pow,ax (by norm_num:(0:ℝ)<4)]
  have:|α| ^ 3/n^2<=α^2/n:=by
   rw[iD hn2 hn,<-ow α]
   nlinarith[ab hαn (show 0<=|α| ^ 2*n by positivity)]
  exact aV (by linarith) this (by positivity) (by positivity)
 have e3:2*β*(D-σ*u.im)<=8*L*(α^2/n):=by
  refine(aD _).trans ?_
  have hi:|u.im| = 2 * |α| * |β| / n^2:=by rw[him,abs_div,gN,aB,aB,mg,ax hn2]
  rw[hi,hu1] at hD
  rw[aB,aB,mg]
  have hβ:|β| ^ 2/n^2<=1:=(fl hn2).2 (aG (ar _) hβn 2)
  calc
   _<=2 * |β| * (L*(2 * |α| * |β| / n^2*(2 * |α| / n))):=ab hD (by positivity)
   _=8*L*(α^2/n)*(|β| ^ 2/n^2):=by rw[<-ow α];field_simp;ring
   _<=8*L*(α^2/n)*1:=ab hβ (by positivity)
   _=_:=by ring
 linarith
def kap (R:Room) (x:ℂ):ℝ:=(conj (R.F x)*fderiv ℝ R.F x (I*gd R.ρ x)).im
lemma Fn1 {x:ℂ} (hx:x∈frontier R.D):conj (R.F x)*R.F x=1:=by rw[bX,eD,ak,R.F_w hx,R.g_norm hx];simp
lemma tdir0 (x:ℂ):fderiv ℝ R.ρ x (I*gd R.ρ x)=0:=by have:=fR R.ρ x;rwa [c7,kt] at this
lemma l7 {x:ℂ} (hx:x∈frontier R.D):fderiv ℝ R.F x (I*gd R.ρ x)=kap R x*I*R.F x /\
  fderiv ℝ (fderiv ℝ R.ρ) x (I*gd R.ρ x) (I*gd R.ρ x)=kap R x*‖gd R.ρ x‖^2/2:=by
 have hN:gd R.ρ x≠0:=R.gd_ne hx
 obtain⟨l,hl0,hl,hF⟩:=R.g_tang (T:=I*gd R.ρ x) hx (tdir0 x) (cN I_ne_zero hN)
 have hl1:l=1:=by
  have h0:(I*gd R.ρ x)≠0:=cN I_ne_zero hN
  have:((l:ℂ)-1)*(I*gd R.ρ x)=0:=by rw[sub_mul,bz,<-ie,<-hl,bR]
  have:=(mul_eq_zero.1 this).resolve_right h0
  exact_mod_cast dD.1 this
 set H:=fderiv ℝ (fderiv ℝ R.ρ) x (I*gd R.ρ x) (I*gd R.ρ x)
 rw[hl1,dW,bz] at hF
 have hk:kap R x=2*H/‖gd R.ρ x‖^2:=by
  unfold kap
  rw[hF,show conj (R.F x)*((2*H/‖gd R.ρ x‖^2:ℝ)*I*R.F x)=((2*H/‖gd R.ρ x‖^2:ℝ):ℂ)*(I*(conj (R.F x)*R.F x)) by ring,Fn1 hx]
  rw[cD];simp
 have:‖gd R.ρ x‖^2≠0:=by positivity
 exact⟨by rw[hk,hF],by rw[hk];field_simp⟩
lemma qt {x:ℂ} (hx:x∈frontier R.D) (k:ℕ):fderiv ℝ (Fk R k) x (I*gd R.ρ x)=k*kap R x*I*R.F x^k:=by
 have h1:HasFDerivAt (λy=>R.F y^k) ((k*R.F x^(k-1))•fderiv ℝ R.F x) x:=by
  refine((cdd R.F_s x).hasFDerivAt.pow k).congr_fderiv ?_
  ext<;>simp
 rw[R.tang_eq hx ((Fk_s R k).differentiable (by simp) x) h1.differentiableAt (λy hy=>by rw[Fk_w R k hy,R.F_w hy]) (tdir0 x),h1.fderiv,
  aF,(l7 hx).1,ap]
 rcases k with _ | k
 ·simp
 ·rw[dR,kp];ring
lemma qC (R:Room):ContDiff ℝ ∞ (kap R):=by
 have h1:ContDiff ℝ ∞ (gd R.ρ):=by
  have:gd R.ρ=λx=>fderiv ℝ R.ρ x 1•(1:ℂ)+fderiv ℝ R.ρ x I•I:=funext (kz R.ρ)
  rw[this];exact((fv R.smooth 1).smul am).add ((fv R.smooth I).smul am)
 have h2:ContDiff ℝ ∞ λx=>fderiv ℝ R.F x (I*gd R.ρ x):=(az.1 R.F_s).2.clm_apply (am.mul h1)
 exact imCLM.contDiff.comp ((conjCLE.contDiff.comp R.F_s).mul h2)
structure Cs (R:Room) (K:ℕ) (B:ℝ):Prop where
 one:1<=B
 N1:∀x∈frontier R.D,‖gd R.ρ x‖<=B
 N2:∀x∈frontier R.D,1<=B*‖gd R.ρ x‖
 k1:∀x∈frontier R.D,|kap R x|<=B
 h1:∀x∈frontier R.D,‖fderiv ℝ (fderiv ℝ R.ρ) x‖<=B
 f1:∀x∈frontier R.D,∀k<K,‖fderiv ℝ (Fk R k) x‖<=B
 f2:∀x∈frontier R.D,∀k<K,∀r:ℂ,‖r‖<=1->‖Fk R k (x+r)-Fk R k x-fderiv ℝ (Fk R k) x r‖<=B*‖r‖^2
 t3:∀x∈frontier R.D,∀r:ℂ,‖r‖<=1->|R.ρ (x+r)-R.ρ x-fderiv ℝ R.ρ x r-fderiv ℝ (fderiv ℝ R.ρ) x r r/2|<=B*‖r‖^3
lemma mY (R:Room):IsCompact (frontier R.D):=R.cpt.of_isClosed_subset eY aL
lemma oi (R:Room) (K:ℕ):∃B,Cs R K B:=by
 have hS:=mY R
 have cg:ContinuousOn (gd R.ρ) (frontier R.D):=λx _=>(fj (cdf2 R.smooth x)).continuousAt.continuousWithinAt
 obtain⟨b1,p1⟩:=hS.exists_bound_of_continuousOn cg
 obtain⟨b2,p2⟩:=hS.exists_bound_of_continuousOn (f:=λx=>‖gd R.ρ x‖⁻¹) (cg.norm.inv₀ λx hx=>dI.2 (R.gd_ne hx))
 obtain⟨b3,p3⟩:=hS.exists_bound_of_continuousOn (qC R).continuous.continuousOn
 obtain⟨b4,p4⟩:=hS.exists_bound_of_continuousOn (az.1 (az.1 R.smooth).2).2.continuous.continuousOn
 have q5:∀k,∃b,∀x∈frontier R.D,‖fderiv ℝ (Fk R k) x‖<=b:=λk=>hS.exists_bound_of_continuousOn (az.1 (Fk_s R k)).2.continuous.continuousOn
 choose b5 p5 using q5
 choose b6 h6 p6 using λk=>lx (Fk_s R k) hS
 obtain⟨b7,h7,p7⟩:=pU R.smooth hS
 set S5:=∑k∈Finset.range K,|b5 k|
 set S6:=∑k∈Finset.range K,|b6 k|
 have n5:0<=S5:=mw λ_ _=>ar _
 have n6:0<=S6:=mw λ_ _=>ar _
 set B:=1 + |b1| + |b2| + |b3| + |b4| + S5+S6 + |b7|
 have a1:=ar b1;have a2:=ar b2;have a3:=ar b3;have a4:=ar b4;have a7:=ar b7
 have l5:∀k<K,b5 k<=S5:=λk hk=>(aD _).trans (kU (f:=λk=>|b5 k|) (λ_ _=>ar _) (cR.2 hk))
 have l6:∀k<K,b6 k<=S6:=λk hk=>(aD _).trans (kU (f:=λk=>|b6 k|) (λ_ _=>ar _) (cR.2 hk))
 refine⟨B,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·simp only[B];linarith
 ·intro x hx;have:=p1 x hx;have:=aD b1;simp only[B];linarith
 ·intro x hx
  have h:=p2 x hx
  have hp:0<‖gd R.ρ x‖:=aE.2 (R.gd_ne hx)
  rw[norm_inv,gg] at h
  have:‖gd R.ρ x‖⁻¹<=B:=by have:=aD b2;simp only[B];linarith
  calc
   (1:ℝ)=‖gd R.ρ x‖⁻¹*‖gd R.ρ x‖:=(eZ hp.ne').symm
   _<=_:=af this hp.le
 ·intro x hx;have:=p3 x hx;rw[ad] at this;have:=aD b3;simp only[B];linarith
 ·intro x hx;have:=p4 x hx;have:=aD b4;simp only[B];linarith
 ·intro x hx k hk;have:=p5 k x hx;have:=l5 k hk;simp only[B];linarith
 ·intro x hx k hk r hr
  refine(p6 k x hx r hr).trans (af ?_ (by positivity))
  have:=l6 k hk;simp only[B];linarith
 ·intro x hx r hr
  refine(p7 x hx r hr).trans (af ?_ (by positivity))
  have:=aD b7;simp only[B];linarith
lemma geom {N r:ℂ} (hN:N≠0) (hr:r≠0):let ζ:=N/r;let u:=wb r*(-N/conj N)
  0<‖ζ‖/\‖ζ‖^2=ζ.re^2+ζ.im^2/\‖ζ‖*‖r‖=‖N‖/\‖u‖=1/\u.re=(ζ.im^2-ζ.re^2)/‖ζ‖^2 /\
  u.im = -(2*ζ.re*ζ.im)/‖ζ‖^2/\‖u-1‖=2 * |ζ.re| / ‖ζ‖/\‖(ζ.im:ℂ)*r+I*N‖=‖N‖*(|ζ.re| / ‖ζ‖):=by
 intro ζ u
 have hζ:ζ≠0:=div_ne_zero hN hr
 have hζc:conj ζ≠0:=by simpa using hζ
 have hNc:conj N≠0:=by simpa using hN
 have hrc:conj r≠0:=by simpa using hr
 have hn:0<‖ζ‖:=aE.2 hζ
 have hnn:‖ζ‖^2=ζ.re^2+ζ.im^2:=by rw[<-ak,aH];ring
 have hNr:N=ζ*r:=by simp only[ζ];field_simp
 have hu:u = -ζ^2/(‖ζ‖^2:ℝ):=by
  have e1:((‖ζ‖^2:ℝ):ℂ)=ζ*conj ζ:=by rw[eD,ak]
  have e2:u = -ζ/conj ζ:=by simp only[u,wb,ζ];rw[oN];field_simp
  rw[e1,e2];field_simp
 have hu1:‖u‖=1:=by rw[hu,gx,dN,dM,dv,ad,ax (by positivity)];field_simp
 refine⟨hn,hnn,by rw[hNr,aw],hu1,?_,?_,?_,?_⟩
 ·rw[hu,div_ofReal_re,neg_re,pow_two ζ,mul_re];ring
 ·rw[hu,div_ofReal_im,neg_im,pow_two ζ,jI];ring
 ·have e2:u-1 = -(2*ζ.re:ℝ)/conj ζ:=by
   have e3:u = -ζ/conj ζ:=by simp only[u,wb,ζ];rw[oN];field_simp
   rw[e3,div_sub_one hζc];congr 1
   have:=Complex.add_conj ζ;push_cast at this ⊢;linear_combination -this
  rw[e2,gx,dN,dv,nV,ad,aB,mg]
 ·have e:(ζ.im:ℂ)*r+I*N=I*ζ.re*r:=by
   conv_lhs=>rw[hNr]
   have:=ft ζ
   have h2:I*(ζ*r)=I*ζ.re*r-ζ.im*r:=by linear_combination (-(I*r))*this+(ζ.im*r:ℂ)*I_sq
   rw[h2];ring
  rw[e,aw,aw,norm_I,bz,dv,ad]
  have:‖N‖=‖ζ‖*‖r‖:=by rw[hNr,aw]
  rw[this];field_simp
def LL (q:ℝ) (K:ℕ):ℝ:=∑k∈Finset.range K,|dk q k| * ((k:ℝ)+1)^2
lemma rQ (q:ℝ) (K:ℕ):0<=LL q K:=mw λ_ _=>by positivity
lemma ly {q:ℝ} {K:ℕ} {f:ℕ->ℝ} {c:ℝ} (h:∀k<K,|f k|<=|dk q k| * (((k:ℝ)+1)^2*c)) :
  |∑k∈Finset.range K,f k|<=LL q K*c:=by
 refine(Finset.abs_sum_le_sum_abs _ _).trans ?_
 unfold LL;rw[Finset.sum_mul]
 exact Finset.sum_le_sum λk hk=>(h k (cR.1 hk)).trans (cO (by ring))
def lU (R:Room) (q:ℝ) (K:ℕ) (x r:ℂ):ℝ:=
 -(gd R.ρ x/r).re+(gd R.ρ x/r).im*(dA R q K (wb r) x+dA R q K (wb r) (x+r)) +
  (∑k∈Finset.range K,ck' q k*((conj (Fk R k x)-wb r^k)*fderiv ℝ (Fk R k) x (gd R.ρ x)).re)/2
lemma t2k {W U P Q N r:ℂ} {T:ℂ →L[ℝ] ℂ} {β κ B s:ℝ} (k:ℕ) (hU:W*P=U) (hT:T (I*N)=k*κ*I*P) (hW:‖W‖=1)
  (hTn:‖T‖<=B) (hQ:‖Q-P-T r‖<=B*‖r‖^2) (hU1:‖U-1‖<=k*(2*s)) (hκ:|κ|<=B) (hβr:|β| * ‖r‖<=B)
  (heb:‖(β:ℂ)*r+I*N‖=‖N‖*s) (hNB:‖N‖<=B) (hs0:0<=s) (hB1:1<=B) :
  |β*((W*Q).im-U.im)+κ*k|<=((k:ℝ)+1)^2*(3*B^2*s+B^2*‖r‖):=by
 have hB0:0<B:=by linarith
 have e2:β*((W*Q).im-U.im)+κ*k =
   -(κ*k)*(U.re-1)+(W*(β*(Q-P-T r))).im+(W*T ((β:ℂ)*r+I*N)).im:=by
  have e3:T ((β:ℂ)*r+I*N)=β*T r+k*κ*I*P:=by rw[d8,hT,<-ie,bc,ie]
  have e4:(β:ℂ)*(W*Q-U)=W*(β*(Q-P-T r))+W*T ((β:ℂ)*r+I*N)-((k*κ:ℝ):ℂ)*(I*U):=by rw[e3,<-hU];push_cast;ring
  have:=eK Complex.im e4
  rw[cD,fm,fm,add_im,cD,I_mul_im] at this
  linarith
 rw[e2]
 have hk0:(0:ℝ)<=k:=bZ k
 have p1:|-(κ*k)*(U.re-1)|<=(B*k)*(k*(2*s)):=by
  rw[aB,gN,aB,al hk0]
  have h2:=aM (U-1);rw[gF,one_re] at h2
  exact aV (af hκ hk0) (h2.trans hU1) (ar _) (by positivity)
 have p2:|(W*(β*(Q-P-T r))).im|<=B^2*‖r‖:=by
  refine(aN _).trans ?_
  rw[aw,hW,bz,aw,dv,ad]
  calc
   _<=|β| * (B*‖r‖^2):=ab hQ (ar _)
   _=(|β| * ‖r‖)*(B*‖r‖):=by ring
   _<=B*(B*‖r‖):=af hβr (by positivity)
   _=_:=by ring
 have p3:|(W*T ((β:ℂ)*r+I*N)).im|<=B^2*s:=by
  refine(aN _).trans ?_
  rw[aw,hW,bz]
  calc
   _<=B*‖(β:ℂ)*r+I*N‖:=fD _ hTn _
   _=B*(‖N‖*s):=by rw[heb]
   _<=B*(B*s):=by gcongr
   _=_:=by ring
 refine(abs_add_three _ _ _).trans ((g0 (g0 p1 p2) p3).trans ?_)
 have q1:B*k*(k*(2*s))<=((k:ℝ)+1)^2*(2*B^2*s):=by
  have:(k:ℝ)^2<=((k:ℝ)+1)^2:=by nlinarith
  have hBB:B<=B^2:=by nlinarith
  calc
   _=(k:ℝ)^2*(2*B*s):=by ring
   _<=((k:ℝ)+1)^2*(2*B^2*s):=by gcongr
 have q2:B^2*‖r‖+B^2*s<=((k:ℝ)+1)^2*(B^2*‖r‖+B^2*s):=by
  have:(1:ℝ)<=((k:ℝ)+1)^2:=by nlinarith
  exact le_mul_of_one_le_left (by positivity) this
 linarith
lemma est2 {q:ℝ} {K:ℕ} {B:ℝ} (hB:Cs R K B) {x:ℂ} (hx:x∈frontier R.D) {r:ℂ} (hr:r≠0) (hr1:‖r‖<=1) :
  |(gd R.ρ x/r).im*(dA R q K (wb r) (x+r) -∑k∈Finset.range K,dk q k*((wb r*(-gd R.ρ x/conj (gd R.ρ x)))^k).im)+kap R x*sig q K| <=
   LL q K*(3*B^2*(|(gd R.ρ x/r).re| / ‖gd R.ρ x/r‖)+B^2*‖r‖):=by
 have hB1:=hB.one
 have hB0:0<B:=by linarith
 set N:=gd R.ρ x
 have hN:N≠0:=R.gd_ne hx
 have hgx:R.F x = -N/conj N:=R.F_w hx
 obtain⟨g1,g2,g3,g4,g5,g6,g7,g8⟩:=geom hN hr
 set ζ:=N/r
 set u:=wb r*(-N/conj N) with hu
 set n:=‖ζ‖
 set α:=ζ.re
 set β:=ζ.im
 set s:=|α| / n
 have hr0:0<‖r‖:=aE.2 hr
 have hs0:0<=s:=by positivity
 have hαn:|α|<=n:=aM ζ
 have hβn:|β|<=n:=aN ζ
 have hs1:s<=1:=(fl g1).2 hαn
 have hNB:=hB.N1 x hx
 have hN0:0<‖N‖:=aE.2 hN
 have hβr:|β| * ‖r‖<=B:=(af hβn hr0.le).trans (by rw[g3];exact hNB)
 have hu1:‖u-1‖=2*s:=by rw[g7];ring
 have hκ:=hB.k1 x hx
 set κ:=kap R x
 have hFk:∀k,wb r^k*Fk R k x=u^k:=λk=>by rw[Fk_w R k hx,hu,go];rfl
 have hw1:∀k:ℕ,‖wb r^k‖=1:=λk=>by rw[dM,ij hr,dW]
 set D:=∑k∈Finset.range K,dk q k*(u^k).im
 set σ:=sig q K
 have e:β*(dA R q K (wb r) (x+r)-D)+κ*σ =∑k∈Finset.range K,dk q k*(β*((wb r^k*Fk R k (x+r)).im-(u^k).im)+κ*k):=by
  simp only[D,σ,sig,dA];rw[<-Finset.sum_sub_distrib,ic,ic,<-Finset.sum_add_distrib]
  refine bP rfl λk _=>?_
  rw[show(k:ℝ)*ck' q k=dk q k from rfl];ring
 rw[e]
 refine ly λk hk=>?_
 rw[aB]
 refine ab ?_ (ar _)
 have h:=iN g4 gA k
 rw[dW,hu1] at h
 exact t2k k (hFk k) (by rw[qt hx k,Fk_w R k hx,R.F_w hx]) (hw1 k) (hB.f1 x hx k hk) (hB.f2 x hx k hk r hr1) h hκ hβr g8 hNB hs0 hB1
lemma est3 {q:ℝ} {K:ℕ} {B:ℝ} (hB:Cs R K B) {x:ℂ} (hx:x∈frontier R.D) {r:ℂ} (hr:r≠0) :
  |∑k∈Finset.range K,ck' q k*((conj (Fk R k x)-wb r^k)*fderiv ℝ (Fk R k) x (gd R.ρ x)).re|<=LL q K*(2*B^2*(|(gd R.ρ x/r).re| / ‖gd R.ρ x/r‖)):=by
 have hB1:=hB.one
 have hB0:0<B:=by linarith
 set N:=gd R.ρ x
 have hN:N≠0:=R.gd_ne hx
 have hgx:R.F x = -N/conj N:=R.F_w hx
 obtain⟨g1,g2,g3,g4,g5,g6,g7,g8⟩:=geom hN hr
 set ζ:=N/r
 set u:=wb r*(-N/conj N) with hu
 set n:=‖ζ‖
 set α:=ζ.re
 set β:=ζ.im
 set s:=|α| / n
 have hr0:0<‖r‖:=aE.2 hr
 have hs0:0<=s:=by positivity
 have hαn:|α|<=n:=aM ζ
 have hβn:|β|<=n:=aN ζ
 have hs1:s<=1:=(fl g1).2 hαn
 have hNB:=hB.N1 x hx
 have hN0:0<‖N‖:=aE.2 hN
 have hβr:|β| * ‖r‖<=B:=(af hβn hr0.le).trans (by rw[g3];exact hNB)
 have hu1:‖u-1‖=2*s:=by rw[g7];ring
 have hκ:=hB.k1 x hx
 set κ:=kap R x
 have hFk:∀k,wb r^k*Fk R k x=u^k:=λk=>by rw[Fk_w R k hx,hu,go];rfl
 have hw1:∀k:ℕ,‖wb r^k‖=1:=λk=>by rw[dM,ij hr,dW]
 refine ly λk hk=>?_
 have f1:=hB.f1 x hx k hk
 have hF1:‖Fk R k x‖=1:=by rw[Fk_w R k hx,dM,R.g_norm hx,dW]
 have e:‖conj (Fk R k x)-wb r^k‖<=k*(2*s):=by
  have h3:(conj (Fk R k x)-wb r^k)*Fk R k x=1-u^k:=by rw[sub_mul,hFk,bX,eD,ak,hF1];simp
  have h4:=eK norm h3
  rw[aw,hF1,bf] at h4
  rw[h4,de]
  have:=iN g4 gA k
  rwa [dW,hu1] at this
 have hk0:(0:ℝ)<=k:=bZ k
 rw[aB]
 have p1:|((conj (Fk R k x)-wb r^k)*fderiv ℝ (Fk R k) x N).re|<=(k*(2*s))*(B*B):=by
  refine(aM _).trans ?_
  rw[aw]
  exact aV e ((fD _ f1 _).trans (ab hNB hB0.le)) (ah _) (by positivity)
 calc
  _<=|ck' q k| * ((k*(2*s))*(B*B)):=ab p1 (ar _)
  _ = |dk q k| * (2*B^2*s):=by unfold dk;rw[aB,al hk0];ring
  _<=|dk q k| * (((k:ℝ)+1)^2*(2*B^2*s)):=by
   refine ab ?_ (ar _)
   have:(1:ℝ)<=((k:ℝ)+1)^2:=by nlinarith
   exact le_mul_of_one_le_left (by positivity) this
lemma est4 {K:ℕ} {B:ℝ} (hB:Cs R K B) {x:ℂ} (hx:x∈frontier R.D) {r:ℂ} (hr:r≠0) (hr1:‖r‖<=1) (hxr:x+r∈closure R.D) :
  -(kap R x/4)-2*B*(|(gd R.ρ x/r).re| / ‖gd R.ρ x/r‖)-B*‖r‖<=(gd R.ρ x/r).re:=by
 have hB1:=hB.one
 have hB0:0<B:=by linarith
 set N:=gd R.ρ x
 have hN:N≠0:=R.gd_ne hx
 have hgx:R.F x = -N/conj N:=R.F_w hx
 obtain⟨g1,g2,g3,g4,g5,g6,g7,g8⟩:=geom hN hr
 set ζ:=N/r
 set u:=wb r*(-N/conj N) with hu
 set n:=‖ζ‖
 set α:=ζ.re
 set β:=ζ.im
 set s:=|α| / n
 have hr0:0<‖r‖:=aE.2 hr
 have hs0:0<=s:=by positivity
 have hαn:|α|<=n:=aM ζ
 have hβn:|β|<=n:=aN ζ
 have hs1:s<=1:=(fl g1).2 hαn
 have hNB:=hB.N1 x hx
 have hN0:0<‖N‖:=aE.2 hN
 have hβr:|β| * ‖r‖<=B:=(af hβn hr0.le).trans (by rw[g3];exact hNB)
 have hu1:‖u-1‖=2*s:=by rw[g7];ring
 have hκ:=hB.k1 x hx
 set κ:=kap R x
 have hFk:∀k,wb r^k*Fk R k x=u^k:=λk=>by rw[Fk_w R k hx,hu,go];rfl
 have hw1:∀k:ℕ,‖wb r^k‖=1:=λk=>by rw[dM,ij hr,dW]
 have hnn:=R.nonneg hxr
 have t:=(a9.1 (hB.t3 x hx r hr1)).2
 rw[R.zero x hx] at t
 have e1:fderiv ℝ R.ρ x r=α*‖r‖^2:=by
  rw[eT (fderiv ℝ R.ρ x) r]
  have hNr:N=ζ*r:=by simp only[ζ];field_simp
  have h1:fderiv ℝ R.ρ x 1=N.re:=rfl
  have h2:fderiv ℝ R.ρ x I=N.im:=rfl
  rw[h1,h2,hNr,<-ak,aH,mul_re,jI];ring
 set H:=fderiv ℝ (fderiv ℝ R.ρ) x
 have hH:=hB.h1 x hx
 have bH:∀a b:ℂ,|H a b|<=B*‖a‖*‖b‖:=λa b=>by
  have:=(H a).le_opNorm b
  rw[ad] at this
  exact this.trans (af (fD _ hH _) (ah _))
 have hk2:=(l7 hx).2
 set eb:=(β:ℂ)*r+I*N
 have heb:‖eb‖=‖N‖*s:=g8
 have hIN:I*N=eb-β•r:=by simp only[eb,ie];ring
 have e2:H (I*N) (I*N)=β^2*H r r-β*H r eb-β*H eb r+H eb eb:=by rw[hIN];simp only[fp,bc,cF,aF,ap];ring
 change H (I*N) (I*N)=κ*‖N‖^2/2 at hk2
 have hβr2:|β| * ‖r‖<=‖N‖:=(af hβn hr0.le).trans g3.le
 have b1:β*H r eb<=B*‖N‖^2*s:=by
  refine(aD _).trans ?_
  rw[aB]
  calc
   _<=|β| * (B*‖r‖*‖eb‖):=ab (bH _ _) (ar _)
   _=(|β| * ‖r‖)*(B*(‖N‖*s)):=by rw[heb];ring
   _<=‖N‖*(B*(‖N‖*s)):=af hβr2 (by positivity)
   _=_:=by ring
 have b2:β*H eb r<=B*‖N‖^2*s:=by
  refine(aD _).trans ?_
  rw[aB]
  calc
   _<=|β| * (B*‖eb‖*‖r‖):=ab (bH _ _) (ar _)
   _=(|β| * ‖r‖)*(B*(‖N‖*s)):=by rw[heb];ring
   _<=‖N‖*(B*(‖N‖*s)):=af hβr2 (by positivity)
   _=_:=by ring
 have b3:-(B*‖N‖^2*s)<=H eb eb:=by
  refine neg_le_of_abs_le ((bH _ _).trans ?_)
  rw[heb]
  have:s*s<=s:=aT hs0 hs1
  calc
   _=B*‖N‖^2*(s*s):=by ring
   _<=_:=ab this (by positivity)
 have b4:α^2*H r r<=B*‖N‖^2*s:=by
  have h3:α^2<=s*n^2:=by
   have:s*n^2 = |α| * n:=by simp only[s];field_simp
   rw[this,<-ow α];nlinarith[ar α]
  calc
   _<=α^2*(B*‖r‖*‖r‖):=ab ((aD _).trans (bH _ _)) (ao _)
   _<=(s*n^2)*(B*‖r‖*‖r‖):=af h3 (by positivity)
   _=_:=by rw[<-g3];ring
 have b5:n^2*H r r<=κ*‖N‖^2/2+4*(B*‖N‖^2*s):=by rw[g2];linarith
 have b6:H r r<=(κ/2+4*(B*s))*‖r‖^2:=by
  have:n^2*H r r<=n^2*((κ/2+4*(B*s))*‖r‖^2):=b5.trans (cO (by rw[<-g3];ring))
  exact le_of_mul_le_mul_left this (by positivity)
 rw[e1] at t
 have b7:0<=(α+(κ/4+2*(B*s))+B*‖r‖)*‖r‖^2:=by nlinarith
 have:=ir b7 (by positivity)
 linarith
lemma fin1 {L B s ρ m A0 α κ σ C P2 P3 X:ℝ} (hL:0<=L) (hB1:1<=B) (hs1:s<=1) (hr1:ρ<=1) (hr0:0<=ρ) (hm:0< m)
  (hC:0<=C) (h7:m*A0=6*L*B^2+B) (hc:A0<=α) (h5:X<=-m*α) (hκ:|κ|<=B) (hσL:|σ|<=L)
  (hT2:|P2+κ*σ|<=L*(3*B^2*s+B^2*ρ)) (hT3:|P3|<=L*(2*B^2*s)) :
  X+P2+P3/2<=κ/4+C*ρ:=by
 have hB0:0<B:=by linarith
 have t2:=(a9.1 hT2).2
 have t3:=(a9.1 hT3).2
 have hκ1:=(a9.1 hκ).1
 have hκσ:-(κ*σ)<=B*L:=by
  refine(neg_le_abs _).trans ?_
  rw[aB];exact aV hκ hσL (ar _) hB0.le
 have hLB:0<=L*B^2:=by positivity
 have h6:m*A0<=m*α:=ab hc hm.le
 have a1:L*B^2*s<=L*B^2:=bK hLB hs1
 have a2:L*B^2*ρ<=L*B^2:=bK hLB hr1
 have h10:0<=C*ρ:=by positivity
 have h11:B*L<=L*B^2:=by nlinarith[bW hL hB0.le]
 linarith
lemma fin2 {L B s ρ A α κ σ P2 P3 X Y:ℝ} (hL:0<=L) (hB1:1<=B) (hr0:0<=ρ) (hA:0<=A) (hσL:|σ|<=L) (hσ1:0<=1+4*σ)
  (h5:X<=-(1+4*σ)*α+12*L*Y) (hsr:s<=B*A*ρ) (h6:Y<=A*(B*A)*ρ) (hα:-(κ/4)-2*B*s-B*ρ<=α)
  (hT2:|P2+κ*σ|<=L*(3*B^2*s+B^2*ρ)) (hT3:|P3|<=L*(2*B^2*s)) :
  X+P2+P3/2<=κ/4+((1+4*L)*(2*B*(B*A)+B)+12*L*(A*(B*A))+4*L*B^2*(B*A)+L*B^2)*ρ:=by
 have hB0:0<B:=by linarith
 have t2:=(a9.1 hT2).2
 have t3:=(a9.1 hT3).2
 have hLB:0<=L*B^2:=by positivity
 have h7:-(1+4*σ)*α<=(1+4*σ)*(κ/4)+(1+4*L)*((2*B*(B*A)+B)*ρ):=by
  have h8:-α<=κ/4+(2*B*(B*A)+B)*ρ:=by
   have:2*B*s<=2*B*(B*A*ρ):=ab hsr (by positivity)
   linarith
  have h9:=ab h8 hσ1
  have h10:(1+4*σ)*((2*B*(B*A)+B)*ρ)<=(1+4*L)*((2*B*(B*A)+B)*ρ):=
   af (by linarith[(a9.1 hσL).2]) (by positivity)
  linarith
 have h8:12*L*Y<=12*L*(A*(B*A)*ρ):=ab h6 (by positivity)
 have h9:L*B^2*s<=L*B^2*(B*A*ρ):=ab hsr hLB
 linarith
lemma oA {q:ℝ} (h0:0<q) (h1:q<1) {K:ℕ} {τ:ℝ} (hτ:0<τ) (hτ1:4*τ<=((1-q)/(1+q))^2/2)
  (hK1:∀u:ℂ,‖u‖=1->|(∑k∈Finset.range K,dk q k*(u^k).im)+q*u.im/normSq (1+q*u)|<=τ * |u.im|)
  (hK2:|sig q K+q/(1+q)^2|<=τ) :
  ∃C≥(0:ℝ),∀x∈frontier R.D,∀r:ℂ,r≠0->‖r‖<=1->x+r∈closure R.D->lU R q K x r<=kap R x/4+C*‖r‖:=by
 obtain⟨B,hB⟩:=oi R K
 have hB1:=hB.one
 have hB0:0<B:=by linarith
 set L:=LL q K
 have hL:0<=L:=rQ q K
 set σ:=sig q K
 set m:=((1-q)/(1+q))^2-4*τ
 have hm:0< m:=by
  have:0<((1-q)/(1+q))^2:=by
   have:0<1-q:=by linarith
   positivity
  simp only[m];linarith
 have hσ1:0<=1+4*σ:=by
  have e:1-4*(q/(1+q)^2)=((1-q)/(1+q))^2:=by field_simp;ring
  have:=(a9.1 hK2).1
  simp only[m] at hm;linarith
 have hσL:|σ|<=L:=by
  have:=ly (q:=q) (K:=K) (f:=λk=>dk q k*k) (c:=1) λk _=>by
   rw[aB,al (bZ (α:=ℝ) k)]
   refine ab ?_ (ar _)
   have:(0:ℝ)<=k:=bZ k
   nlinarith
  rwa [bf] at this
 set A0:=(6*L*B^2+B)/m
 have hA0:0<=A0:=by positivity
 set A:=A0+4*B
 have hA:0<=A:=by positivity
 set C:=(1+4*L)*(2*B*(B*A)+B)+12*L*(A*(B*A))+4*L*B^2*(B*A)+L*B^2
 have hC0:0<=C:=by positivity
 refine⟨C,hC0,λx hx r hr hr1 hxr=>?_⟩
 set N:=gd R.ρ x
 have hN:N≠0:=R.gd_ne hx
 have hgx:R.F x = -N/conj N:=R.F_w hx
 obtain⟨g1,g2,g3,g4,g5,g6,g7,g8⟩:=geom hN hr
 set ζ:=N/r
 set u:=wb r*(-N/conj N) with hu
 set n:=‖ζ‖
 set α:=ζ.re
 set β:=ζ.im
 set s:=|α| / n
 have hr0:0<‖r‖:=aE.2 hr
 have hs0:0<=s:=by positivity
 have hαn:|α|<=n:=aM ζ
 have hβn:|β|<=n:=aN ζ
 have hs1:s<=1:=(fl g1).2 hαn
 have hNB:=hB.N1 x hx
 have hN0:0<‖N‖:=aE.2 hN
 have hβr:|β| * ‖r‖<=B:=(af hβn hr0.le).trans (by rw[g3];exact hNB)
 have hs2:s<=B * |α| * ‖r‖:=by
  have:=hB.N2 x hx
  simp only[s]
  rw[fA g1]
  calc
   |α| = |α| * 1:=(bf _).symm
   _<=|α| * (B*‖N‖):=ab this (ar _)
   _=_:=by rw[<-g3];ring
 have hu1:‖u-1‖=2*s:=by rw[g7];ring
 have hκ:=hB.k1 x hx
 set κ:=kap R x
 have hFk:∀k,wb r^k*Fk R k x=u^k:=λk=>by rw[Fk_w R k hx,hu,go];rfl
 have hw1:∀k:ℕ,‖wb r^k‖=1:=λk=>by rw[dM,ij hr,dW]
 have dAx:dA R q K (wb r) x =∑k∈Finset.range K,dk q k*(u^k).im:=by unfold dA;simp only[hFk];rfl
 set D:=∑k∈Finset.range K,dk q k*(u^k).im
 have hD2:|D-σ*u.im|<=L*(|u.im| * ‖u-1‖):=by
  have e:D-σ*u.im =∑k∈Finset.range K,dk q k*((u^k).im-k*u.im):=by
   simp only[D,σ,sig];rw[Finset.sum_mul,<-Finset.sum_sub_distrib]
   exact bP rfl λk _=>by ring
  rw[e]
  refine ly λk _=>?_
  rw[aB]
  refine ab ((mI g4 k).trans (af ?_ (by positivity))) (ar _)
  have:(0:ℝ)<=k:=bZ k
  nlinarith
 have hT2:|β*(dA R q K (wb r) (x+r)-D)+κ*σ|<=L*(3*B^2*s+B^2*‖r‖):=est2 hB hx hr hr1
 set T3:=∑k∈Finset.range K,ck' q k*((conj (Fk R k x)-wb r^k)*fderiv ℝ (Fk R k) x N).re
 have hT3:|T3|<=L*(2*B^2*s):=est3 hB hx hr
 have hα:-(κ/4)-2*B*s-B*‖r‖<=α:=est4 hB hx hr hr1 hxr
 have hκ1:=(a9.1 hκ).1
 have hκ2:=(a9.1 hκ).2
 have hBs:B*s<=B:=bK hB0.le hs1
 have hBr:B*‖r‖<=B:=bK hB0.le hr1
 have hα4:-(4*B)<=α:=by linarith
 have htot:lU R q K x r=(-α+2*β*D)+β*(dA R q K (wb r) (x+r)-D)+T3/2:=by unfold lU;rw[dAx];ring
 rw[htot]
 rcases fe A0 α with hc | hc
 ·have h5:=lead (D:=D) h0 h1 g1 g2 (hA0.trans hc) g5 g6 (hK1 u g4) hτ.le
  exact fin1 hL hB1 hs1 hr1 hr0.le hm hC0 (by simp only[A0];field_simp) hc h5 hκ hσL hT2 hT3
 ·have hαA:|α|<=A:=a9.2 ⟨by simp only[A];linarith,by simp only[A];linarith⟩
  have h5:=lead2 (D:=D) g1 g2 g6 g7 hL hσL hD2
  have hsr:s<=B*A*‖r‖:=hs2.trans (by gcongr)
  have h6:α^2/n<=A*(B*A)*‖r‖:=by
   have:α^2/n = |α| * s:=by simp only[s];rw[<-ow α];ring
   rw[this]
   calc
    _<=A*(B*A*‖r‖):=aV hαA hsr hs0 hA
    _=_:=by ring
  exact fin2 hL hB1 hr0.le hA hσL hσ1 h5 hsr h6 hα hT2 hT3
def ee (R:Room) (k:ℕ) (x:ℂ):ℝ:=‖gd (R.A k) x‖^2+‖gd (R.B k) x‖^2
def sS (R:Room) (q:ℝ) (K:ℕ) (x:ℂ):ℝ:=∑k∈Finset.range K,ck' q k*ee R k x
lemma ee_c (R:Room) (k:ℕ):Continuous (ee R k):=by
 unfold ee;simp only[c9]
 have:=fd_c _ (R.A_s k);have:=fd_c _ (R.B_s k);fun_prop
lemma sS_c (R:Room) (q:ℝ) (K:ℕ):Continuous (sS R q K):=
 continuous_finsetSum _ λk _=>ai.mul (ee_c R k)
lemma md (R:Room):∃φ:ℂ->ℝ,ContDiff ℝ ∞ φ/\∀x∈frontier R.D,φ x*‖gd R.ρ x‖^2=1:=by
 refine glue (E:=ℝ) (t:=λx=>{v:ℝ | x∈frontier R.D->v*‖gd R.ρ x‖^2=1}) (λx a ha b hb s t _ _ hst hx=>?_) λx=>?_
 ·have h1:=ha hx;have h2:=hb hx
  simp only[ap]
  calc
   (s*a+t*b)*‖gd R.ρ x‖^2=s*(a*‖gd R.ρ x‖^2)+t*(b*‖gd R.ρ x‖^2):=by ring
   _=1:=by rw[h1,h2,bf,bf,hst]
 ·by_cases hx:x∈frontier R.D
  ·have hs:ContDiff ℝ ∞ λy=>‖gd R.ρ y‖^2:=by
    simp only[c9];exact((fv R.smooth 1).pow 2).add ((fv R.smooth I).pow 2)
   have h0:‖gd R.ρ x‖^2≠0:=pow_ne_zero 2 (dI.2 (R.gd_ne hx))
   refine⟨{y | ‖gd R.ρ y‖^2≠0},(isOpen_ne_fun hs.continuous ai).mem_nhds h0,λy=>(‖gd R.ρ y‖^2)⁻¹,
    λy hy=>(hs.contDiffAt.inv hy).contDiffWithinAt,λy hy _=>eZ hy⟩
  ·exact⟨(frontier R.D)ᶜ,eY.isOpen_compl.mem_nhds hx,λ_=>0,gk,λy hy h=>absurd h hy⟩
lemma mc (R:Room):∃ψ:ℂ->ℝ,ContDiff ℝ ∞ ψ/\(∀x∈frontier R.D,fderiv ℝ ψ x (gd R.ρ x) = -(kap R x/4)) /\
  ∫x in R.D,Δ ψ x = -(1/2) *∫x in R.D,JJ R x:=by
 obtain⟨φ,hφ,hφ1⟩:=md R
 set c:ℂ->ℝ:=λx=>-(1/4)*(kap R x*φ x)
 have hc:ContDiff ℝ ∞ c:=am.mul ((qC R).mul hφ)
 have hs:ContDiff ℝ ∞ λx=>R.ρ x*c x:=R.smooth.mul hc
 have hd:∀x∈frontier R.D,fderiv ℝ (λx=>R.ρ x*c x) x (gd R.ρ x) = -(kap R x/4):=λx hx=>by
  have e:fderiv ℝ (λx=>R.ρ x*c x) x=_:=((cdd R.smooth x).hasFDerivAt.mul (cdd hc x).hasFDerivAt).fderiv
  rw[e]
  simp only[cG,aF,ap,R.zero x hx,eC,eo]
  have h2:fderiv ℝ R.ρ x (gd R.ρ x)=‖gd R.ρ x‖^2:=by rw[jf,c9];ring
  rw[h2];have:=hφ1 x hx
  simp only[c];linear_combination (-(1/4)*kap R x)*this
 refine⟨_,hs,hd,?_⟩
 have dA:=λx=>cdf2 (R.A_s 1) x
 have dB:=λx=>cdf2 (R.B_s 1) x
 have g1:∀x,ContDiffAt ℝ 1 (λy=>I*gd (R.A 1) y) x:=λx=>bd.mul (fj (dA x))
 have g2:∀x,ContDiffAt ℝ 1 (λy=>I*gd (R.B 1) y) x:=λx=>bd.mul (fj (dB x))
 have p1:∀x,ContDiffAt ℝ 1 (λy=>R.B 1 y•(I*gd (R.A 1) y)) x:=λx=>(cdf1 (R.B_s 1) x).smul (g1 x)
 have p2:∀x,ContDiffAt ℝ 1 (λy=>R.A 1 y•(I*gd (R.B 1) y)) x:=λx=>(cdf1 (R.A_s 1) x).smul (g2 x)
 have p0:∀x,ContDiffAt ℝ 1 (gd λx=>R.ρ x*c x) x:=λx=>fj (cdf2 hs x)
 have hg:=R.green0 (V:=λx=>gd (λx=>R.ρ x*c x) x+(1/4:ℝ)•(R.B 1 x•(I*gd (R.A 1) x)-R.A 1 x•(I*gd (R.B 1) x)))
  (λx _=>(p0 x).add (((p1 x).sub (p2 x)).const_smul _)) λx hx=>by
   rw[d8,bc,fp,bc,bc,tdir,tdir]
   have:fderiv ℝ R.ρ x (gd (λx=>R.ρ x*c x) x)=fderiv ℝ (λx=>R.ρ x*c x) x (gd R.ρ x):=by rw[jf,jf];ring
   rw[this,hd x hx,c7,c7]
   have hk:kap R x=R.A 1 x*fderiv ℝ (R.B 1) x (I*gd R.ρ x)-R.B 1 x*fderiv ℝ (R.A 1) x (I*gd R.ρ x):=by unfold kap;rw[F_fd,Room.F];simp;ring
   rw[hk];simp only[ap];ring
 have hdv:∀x,dvg (λx=>gd (λx=>R.ρ x*c x) x+(1/4:ℝ)•(R.B 1 x•(I*gd (R.A 1) x)-R.A 1 x•(I*gd (R.B 1) x))) x =
   Δ (λx=>R.ρ x*c x) x+1/2*JJ R x:=λx=>by
  have a1:=fk (cdd (R.B_s 1) x) ((g1 x).differentiableAt (by simp))
  have a2:=fk (cdd (R.A_s 1) x) ((g2 x).differentiableAt (by simp))
  rw[jh (dA x),cx,eo,fW] at a1
  rw[jh (dB x),cx,eo,fW] at a2
  have a0:=gB (cdf2 hs x)
  have e:fderiv ℝ (λx=>gd (λx=>R.ρ x*c x) x+(1/4:ℝ)•(R.B 1 x•(I*gd (R.A 1) x)-R.A 1 x•(I*gd (R.B 1) x))) x=_:=
   (((p0 x).differentiableAt (by simp)).hasFDerivAt.fun_add
    ((((p1 x).differentiableAt (by simp)).hasFDerivAt.fun_sub ((p2 x).differentiableAt (by simp)).hasFDerivAt).fun_const_smul (1/4:ℝ))).fderiv
  have:jac (R.B 1) (R.A 1) x = -JJ R x:=by unfold JJ jac;ring
  rw[this] at a1
  change _ = -JJ R x at a2
  unfold dvg at a0 a1 a2 ⊢
  rw[e]
  simp only[cG,aF,cF,add_re,add_im,smul_re,smul_im,gF,fm,ap]
  linarith
 simp only[hdv] at hg
 rw[aY (R.int_on (d9 hs).continuousOn) ((R.int_on (gf R).continuousOn).const_mul _),aj] at hg
 linarith
structure Dat (R:Room) (q:ℝ) (K:ℕ) (ψ:ℂ->ℝ) (δ:ℝ):Prop where
 hδ:0<δ
 s:ContDiff ℝ ∞ ψ
 i:∀x∈closure R.D,sS R q K x/2+Δ ψ x<0
 n:∀x∈frontier R.D,fderiv ℝ ψ x (gd R.ρ x) = -(kap R x/4)-δ*‖gd R.ρ x‖^2
 p:∃C≥(0:ℝ),∀x∈frontier R.D,∀r:ℂ,r≠0->‖r‖<=1->x+r∈closure R.D->lU R q K x r<=kap R x/4+C*‖r‖
lemma m7 (R:Room):∃q K ψ δ,Dat R q K ψ δ:=by
 obtain⟨r,h0,h1,hE⟩:=R.pull_pos
 obtain⟨ψ0,s0,n0,i0⟩:=mc R
 set q:=r^2
 have q0:0<q:=by positivity
 have q1:q<1:=by simp only[q];nlinarith
 have hm:0<((1-q)/(1+q))^2:=by
  have:0<1-q:=by linarith
  positivity
 have hlim:=(nC (R:=R) h0 h1).hasSum.tendsto_sum_nat
 have hev:∀ᶠ K in atTop,0 <∑k∈Finset.range K,ell R r k +∫y in R.D,JJ R y:=
  (hlim.add_const _).eventually_const_lt hE
 obtain⟨K,⟨k1,k2⟩,hK⟩:=((o7 q0 q1 (τ:=((1-q)/(1+q))^2/8) (by positivity)).and hev).exists
 have hiS:∫x in R.D,sS R q K x = -∑k∈Finset.range K,ell R r k:=by
  unfold sS
  rw[integral_finsetSum _ λk _=>(R.int_on (ee_c R k).continuousOn).const_mul _,<-Finset.sum_neg_distrib]
  refine bP rfl λk _=>?_
  rw[aj]
  unfold ell ck' Lam ee;rw[neg_pow];ring
 set a:ℂ->ℝ:=λx=>-(1/2)*sS R q K x-Δ ψ0 x
 have ca:Continuous a:=(ai.mul (sS_c R q K)).sub (d9 s0)
 have ia:∫x in R.D,a x=1/2*(∑k∈Finset.range K,ell R r k +∫y in R.D,JJ R y):=by
  simp only[a]
  rw[eh ((R.int_on (sS_c R q K).continuousOn).const_mul _) (R.int_on (d9 s0).continuousOn),aj,hiS,i0];ring
 set J:=∫x in R.D,Δ R.ρ x
 set δ:=(∫x in R.D,a x)/(2*(|J| + 1))
 have pa:0 <∫x in R.D,a x:=by rw[ia];linarith
 have hδ:0<δ:=by positivity
 have hJ:|δ*J| <∫x in R.D,a x:=by
  rw[aB,ax hδ]
  have:δ*(2*(|J| + 1)) =∫x in R.D,a x:=by simp only[δ];field_simp
  rw[<-this];nlinarith[ar J]
 obtain⟨ψ1,s1,n1,i1⟩:=R.exists_psi (a:=λx=>a x+δ*Δ R.ρ x) (ca.add (ai.mul (d9 R.smooth))) (by
  rw[aY (R.int_on ca.continuousOn) ((R.int_on (d9 R.smooth).continuousOn).const_mul _),aj]
  have:=(fF.1 hJ).1;linarith)
 have sρ:ContDiff ℝ ∞ λx=>-δ*R.ρ x:=am.mul R.smooth
 refine⟨q,K,λx=>(ψ0 x + -δ*R.ρ x)+ψ1 x,δ,hδ,(s0.add sρ).add s1,λx hx=>?_,λx hx=>?_,?_⟩
 ·rw[fu (s0.add sρ) s1,fu s0 sρ,eS R.smooth]
  have:=i1 x hx
  simp only[a] at this;linarith
 ·have e:fderiv ℝ (λx=>(ψ0 x + -δ*R.ρ x)+ψ1 x) x=_:=(((cdd s0 x).hasFDerivAt.fun_add ((cdd R.smooth x).hasFDerivAt.fun_const_smul (-δ))).fun_add (cdd s1 x).hasFDerivAt).fderiv
  rw[e]
  simp only[cG,aF,ap,n0 x hx,n1 x hx]
  have h2:fderiv ℝ R.ρ x (gd R.ρ x)=‖gd R.ρ x‖^2:=by rw[jf,c9];ring
  rw[h2];ring
 ·exact oA q0 q1 (by positivity) (by linarith) k1 k2
lemma ko {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->ℝ} {z:E} (h:ContDiffAt ℝ 2 f z) (w:E) :
  (∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt (λt:ℝ=>f (z+t•w)) (fderiv ℝ f (z+t•w) w) t) /\
  HasDerivAt (λt:ℝ=>fderiv ℝ f (z+t•w) w) (fderiv ℝ (fderiv ℝ f) z w w) 0:=by
 have hl:∀t:ℝ,HasDerivAt (λt:ℝ=>z+t•w) w t:=λt=>by simpa using((bu t).smul_const w).const_add z
 have hc:Tendsto (λt:ℝ=>z+t•w) (𝓝 0) (𝓝 z):=by have:=(hl 0).continuousAt.tendsto;simpa using this
 constructor
 ·filter_upwards[hc.eventually (h.eventually (by simp))] with t ht
  exact(ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)
 ·have h1:ContDiffAt ℝ 1 (fderiv ℝ f) z:=h.fderiv_right (by norm_num)
  have h2:HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (z+(0:ℝ)•w):=by rw[dH,bG];exact(h1.differentiableAt (by simp)).hasFDerivAt
  have h3:=h2.comp_hasDerivAt (0:ℝ) (hl 0)
  have:=h3.clm_apply (fq (0:ℝ) w)
  simpa using this
lemma o6 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G:E->ℝ} {z w:E} {p:ℝ}
  (hU:ContDiffAt ℝ 2 (λz=>Real.exp (p*G z)) z) {g':ℝ->ℝ} {g'':ℝ}
  (h1:∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt (λt:ℝ=>G (z+t•w)) (g' t) t) (h2:HasDerivAt g' g'' 0) :
  fderiv ℝ (fderiv ℝ (λz=>Real.exp (p*G z))) z w w=p*Real.exp (p*G z)*(g''+p*g' 0^2):=by
 obtain⟨a1,a2⟩:=ko hU w
 have e:(λt:ℝ=>fderiv ℝ (λz=>Real.exp (p*G z)) (z+t•w) w) =ᶠ[𝓝 0] λt=>Real.exp (p*G (z+t•w))*(p*g' t):=by
  filter_upwards[a1,h1] with t b1 b2
  exact b1.unique ((b2.const_mul p).exp)
 have h3:=(((h1.self_of_nhds).const_mul p).exp).fun_mul (h2.const_mul p)
 have:=a2.unique (h3.congr_of_eventuallyEq e)
 rw[this];simp only[dH,bG];ring
def Ho (R:Room) (q:ℝ) (K:ℕ) (ψ:ℂ->ℝ) (o x:ℂ):ℝ:=2⁻¹*Psi R q K o x+ψ x
lemma nK (R:Room) (q:ℝ) (K:ℕ):ContDiff ℝ ∞ λz:ℂ× ℂ=>Psi R q K z.1 z.2:=by
 unfold Psi
 refine ContDiff.sum λk _=>am.mul ?_
 have h1:ContDiff ℝ ∞ λz:ℂ× ℂ=>Fk R k z.2:=(Fk_s R k).comp contDiff_snd
 have h2:ContDiff ℝ ∞ λz:ℂ× ℂ=>normSq (Fk R k z.2):=by simp only[ak];exact h1.norm_sq ℝ
 exact(h2.div_const 2).sub (reCLM.contDiff.comp ((contDiff_fst.pow k).mul h1))
lemma pH (R:Room) (q:ℝ) (K:ℕ) (o:ℂ):ContDiff ℝ ∞ (Psi R q K o):=
 ContDiff.comp (g:=λz:ℂ× ℂ=>Psi R q K z.1 z.2) (f:=λx:ℂ=>(o,x)) (nK R q K) (am.prodMk kI)
lemma pY {ι:Type*} (s:Finset ι) {f:ι->ℂ->ℝ} (h:∀i,ContDiff ℝ ∞ (f i)) (x:ℂ):Δ (λx=>∑i∈s,f i x) x =∑i∈s,Δ (f i) x:=by
 classical
 induction s using Finset.induction_on with
 | empty=>
  simp only[Finset.sum_empty]
  have:=eS (u:=λ_=>(0:ℝ)) am 0 x
  simpa using this
 | insert a s ha ih=>
  simp only[Finset.sum_insert ha]
  rw[fu (h a) (ContDiff.sum λi _=>h i),ih]
lemma oT {u:ℂ->ℝ} (hs:ContDiff ℝ ∞ u) (h:HarmonicContOnCl u R.D) {x:ℂ} (hx:x∈closure R.D):Δ u x=0:=by
 have hc:IsClosed {x | Δ u x=0}:=nz (d9 hs) ai
 exact cL (λy hy=>kw (h.harmonicOnNhd y hy)) hc hx
lemma nv {u:ℂ->ℝ} (hs:ContDiff ℝ ∞ u) {x:ℂ} (hx:Δ u x=0) (c:ℝ) :
  Laplacian.laplacian (λy:ℂ=>((u y+(1/2:ℝ)*u y^2)+c*u y:ℝ)) x=‖gd u x‖^2:=by
 rw[fu (hs.add (am.mul (hs.pow 2))) (am.mul hs),jK hs,eS hs,hx];ring
lemma pZ (q:ℝ) (K:ℕ) (o:ℂ) {x:ℂ} (hx:x∈closure R.D):Δ (Psi R q K o) x=sS R q K x:=by
 have hsq:∀{u:ℂ->ℝ} (c:ℝ),ContDiff ℝ ∞ u->ContDiff ℝ ∞ λy=>(u y+1/2*u y^2)+c*u y:=λc hs=>
  (hs.add (am.mul (hs.pow 2))).add (am.mul hs)
 have e:Psi R q K o=λx=>∑k∈Finset.range K,ck' q k*(((R.A k x+1/2*R.A k x^2)+(-1-(o^k).re)*R.A k x) +
   ((R.B k x+1/2*R.B k x^2)+(-1+(o^k).im)*R.B k x)):=by
  funext y;unfold Psi
  refine bP rfl λk _=>?_
  rw[rs,mul_re]
  have h1:(Fk R k y).re=R.A k y:=by simp[Fk]
  have h2:(Fk R k y).im=R.B k y:=by simp[Fk]
  rw[h1,h2];ring
 have s1:=λk=>hsq (-1-(o^k).re) (R.A_s k)
 have s2:=λk=>hsq (-1+(o^k).im) (R.B_s k)
 rw[e,pY _ λk=>am.mul ((s1 k).add (s2 k))]
 unfold sS
 refine bP rfl λk _=>?_
 rw[eS ((s1 k).add (s2 k)),fu (s1 k) (s2 k),nv (R.A_s k) (oT (R.A_s k) (R.A_h k) hx),
  nv (R.B_s k) (oT (R.B_s k) (R.B_h k) hx)];rfl
lemma nu {u:ℂ->ℝ} (h:ContDiff ℝ ∞ u) (x:ℂ):fderiv ℝ (fderiv ℝ u) x 1 1+fderiv ℝ (fderiv ℝ u) x I I=Δ u x:=by
 have hd:DifferentiableAt ℝ (fderiv ℝ u) x:=(az.1 h).2.differentiable (by simp) x
 rw[iS h]
 have e:∀v w,fderiv ℝ (λy=>fderiv ℝ u y v) x w=fderiv ℝ (fderiv ℝ u) x w v:=λv w=>by rw[(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv];simp
 rw[e,e]
lemma nP (q:ℝ) (K:ℕ) (ψ:ℂ->ℝ) (x y v:ℂ) (t:ℝ):GF R q K ψ ((x,y)+t•(v,v)) =
  Real.log ‖y-x‖+(Ho R q K ψ (wb (y-x)) (x+t•v)+Ho R q K ψ (wb (y-x)) (y+t•v)):=by
 unfold GF Ho
 simp only[Prod.smul_mk,Prod.mk_add_mk]
 rw[show y+t•v-(x+t•v)=y-x by ring];ring
lemma nQ {q:ℝ} {K:ℕ} {ψ:ℂ->ℝ} (hψ:ContDiff ℝ ∞ ψ) {z:ℂ× ℂ} (hz:z.1≠z.2):ContDiffAt ℝ ∞ (GF R q K ψ) z:=by
 have h0:z.2-z.1≠0:=iy.2 hz.symm
 have hr:ContDiffAt ℝ ∞ (λz:ℂ× ℂ=>z.2-z.1) z:=pr.sub pt
 have hw:ContDiffAt ℝ ∞ (λz:ℂ× ℂ=>wb (z.2-z.1)) z:=by
  unfold wb
  simp only[pj]
  exact(conjCLE.contDiff.contDiffAt.comp z hr).mul (hr.inv h0)
 have h1:ContDiffAt ℝ ∞ (λz:ℂ× ℂ=>Psi R q K (wb (z.2-z.1)) z.1) z:=
  (nK R q K).contDiffAt.comp (f:=λz:ℂ× ℂ=>(wb (z.2-z.1),z.1)) z (hw.prodMk pt)
 have h2:ContDiffAt ℝ ∞ (λz:ℂ× ℂ=>Psi R q K (wb (z.2-z.1)) z.2) z:=
  (nK R q K).contDiffAt.comp (f:=λz:ℂ× ℂ=>(wb (z.2-z.1),z.2)) z (hw.prodMk pr)
 exact(((hr.norm ℝ h0).log (dI.2 h0)).add ((h1.add h2).div_const 2)).add
  ((hψ.contDiffAt.comp z pt).add (hψ.contDiffAt.comp z pr))
structure Ly (R:Room) (U:ℂ× ℂ->ℝ) (p R0 c1 c2:ℝ):Prop where
 hp:0<p
 hR0:0<R0
 hc1:0<c1
 s:∀z:ℂ× ℂ,z.1≠z.2->ContDiffAt ℝ ∞ U z
 lo:∀x∈closure R.D,∀y∈closure R.D,x≠y->c1*‖y-x‖^p<=U (x,y)
 hi:∀x∈closure R.D,∀y∈closure R.D,x≠y->U (x,y)<=c2*‖y-x‖^p
 dr:∀x∈closure R.D,∀y∈closure R.D,x≠y ->
  fderiv ℝ (fderiv ℝ U) (x,y) (1,1) (1,1)+fderiv ℝ (fderiv ℝ U) (x,y) (I,I) (I,I)<0
 p1:∀x∈frontier R.D,∀y∈closure R.D,x≠y->‖y-x‖<=R0->fderiv ℝ U (x,y) (gd R.ρ x,0)<0
 p2:∀x∈closure R.D,∀y∈frontier R.D,x≠y->‖y-x‖<=R0->fderiv ℝ U (x,y) (0,gd R.ρ y)<0
lemma oh (R:Room):∃U p R0 c1 c2,Ly R U p R0 c1 c2:=by
 obtain⟨q,K,ψ,δ,hδ,hs,hi,hn,C,hC0,hC⟩:=m7 R
 have hne:(closure R.D).Nonempty:=R.conn.nonempty.closure
 have Hs:∀o,ContDiff ℝ ∞ (Ho R q K ψ o):=λo=>(am.mul (pH R q K o)).add hs
 obtain⟨x0,hx0,hmax⟩:=R.cpt.exists_isMaxOn hne (((sS_c R q K).div_const 2).add (d9 hs)).continuousOn
 set s0:=-(sS R q K x0/2+Δ ψ x0)
 have hs0:0<s0:=by have:=hi x0 hx0;simp only[s0];linarith
 have hsl:∀o,∀x∈closure R.D,Δ (Ho R q K ψ o) x<=-s0:=λo x hx=>by
  unfold Ho
  rw[fu (am.mul (pH R q K o)) hs,eS (pH R q K o),pZ q K o hx]
  have:sS R q K x/2+Δ ψ x<=sS R q K x0/2+Δ ψ x0:=hmax hx
  simp only[s0];linarith
 have Hj:ContDiff ℝ ∞ λz:ℂ× ℂ=>Ho R q K ψ z.1 z.2:=(am.mul (nK R q K)).add (hs.comp contDiff_snd)
 have hcp:IsCompact (sphere (0:ℂ) 1 ×ˢ closure R.D):=(jc 0 1).prod R.cpt
 obtain⟨M0,hM0⟩:=hcp.exists_bound_of_continuousOn (Hj.continuous_fderiv (by simp)).continuousOn
 set M:=|M0| + 1
 have hM:0<M:=by positivity
 have hgr:∀o:ℂ,‖o‖=1->∀x∈closure R.D,∀v:ℂ,‖v‖=1->|fderiv ℝ (Ho R q K ψ o) x v|<=M:=λo ho x hx v hv=>by
  have h1:HasFDerivAt (Ho R q K ψ o) ((fderiv ℝ (λz:ℂ× ℂ=>Ho R q K ψ z.1 z.2) (o,x)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) x:=
   ((Hj.differentiable (by simp) (o,x)).hasFDerivAt).comp (f:=λx:ℂ=>(o,x)) x (hasFDerivAt_prodMk_right o x)
  rw[h1.fderiv]
  have h2:=hM0 (o,x) ⟨by simpa using ho,hx⟩
  have h3:=(fderiv ℝ (λz:ℂ× ℂ=>Ho R q K ψ z.1 z.2) (o,x)).le_opNorm (0,v)
  have h4:‖((0:ℂ),v)‖=1:=by simp[hv]
  rw[h4,bf,ad] at h3
  have:=aD M0
  change |fderiv ℝ (λz:ℂ× ℂ=>Ho R q K ψ z.1 z.2) (o,x) (0,v)|<=M
  simp only[M];linarith
 obtain⟨B0,hB0⟩:=hcp.exists_bound_of_continuousOn Hj.continuous.continuousOn
 have hbd:∀o:ℂ,‖o‖=1->∀x∈closure R.D,|Ho R q K ψ o x|<=B0:=λo ho x hx=>hB0 (o,x) ⟨by simpa using ho,hx⟩
 set p:=s0/(8*M^2)
 have hp:0<p:=by positivity
 have hpM:p*(4*M^2)=s0/2:=by simp only[p];field_simp;ring
 obtain⟨x1,hx1,hmin⟩:∃m > (0:ℝ),∀x∈frontier R.D,m<=‖gd R.ρ x‖^2:=by
  obtain⟨ε,hε,m,hm,h⟩:=R.nrm_low
  exact⟨m,hm,λx hx=>h x (R.fr_sub hx) (by rw[R.zero x hx];exact hε.le)⟩
 set R0:=min 1 (δ*x1/(2*(C+1)))
 have hR0:0<R0:=by positivity
 have hG:∀x∈closure R.D,∀y∈closure R.D,x≠y->|GF R q K ψ (x,y)-Real.log ‖y-x‖|<=2*B0:=λx hx y hy hxy=>by
  have h:=nP (R:=R) q K ψ x y 0 0
  simp only[dH,bG] at h
  have ho:=ij (iy.2 hxy.symm)
  rw[h,cX]
  refine(gl _ _).trans ?_
  linarith[hbd _ ho x hx,hbd _ ho y hy]
 have Us:∀z:ℂ× ℂ,z.1≠z.2->ContDiffAt ℝ ∞ (λz=>Real.exp (p*GF R q K ψ z)) z:=λz hz=>(bd.mul (nQ hs hz)).exp
 have hpow:∀x y:ℂ,x≠y->‖y-x‖^p=Real.exp (p*Real.log ‖y-x‖):=λx y hxy=>by rw[Real.rpow_def_of_pos (aE.2 (iy.2 hxy.symm)),bX]
 have push:∀x∈frontier R.D,∀y∈closure R.D,x≠y->‖y-x‖<=R0->fderiv ℝ (GF R q K ψ) (x,y) (gd R.ρ x,0)<0:=λx hx y hy hxy hr=>by
  have h0:y-x≠0:=iy.2 hxy.symm
  have h1:=qs (R:=R) (q:=q) (K:=K) hs (x:=x) h0 (gd R.ρ x)
  rw[kK] at h1
  have hl:HasDerivAt (λt:ℝ=>(x+t*gd R.ρ x,y)) (gd R.ρ x,(0:ℂ)) 0:=by
   have a:HasDerivAt (λt:ℝ=>x+t*gd R.ρ x) (gd R.ρ x) 0:=by
    have:=((bu (0:ℝ)).ofReal_comp.mul_const (gd R.ρ x)).const_add x
    simpa using this
   exact a.prodMk (fq _ _)
  have h2:HasFDerivAt (GF R q K ψ) (fderiv ℝ (GF R q K ψ) (x,y)) ((λt:ℝ=>(x+t*gd R.ρ x,y)) 0):=by
   simp only[ofReal_zero,eC,bG]
   exact((nQ (R:=R) (q:=q) (K:=K) hs (z:=(x,y)) hxy).differentiableAt (by simp)).hasFDerivAt
  have h3:HasDerivAt (λt:ℝ=>GF R q K ψ (x+t*gd R.ρ x,y)) (fderiv ℝ (GF R q K ψ) (x,y) (gd R.ρ x,0)) 0:=
   HasFDerivAt.comp_hasDerivAt (l:=GF R q K ψ) (f:=λt:ℝ=>(x+t*gd R.ρ x,y)) (0:ℝ) h2 hl
  rw[h3.unique h1,hn x hx]
  have h4:=hC x hx (y-x) h0 (hr.trans (aO _ _)) (by rwa [kK])
  unfold lU at h4
  rw[kK] at h4
  have h5:=hmin x hx
  have h6:C*‖y-x‖<δ*x1:=by
   have:‖y-x‖<=δ*x1/(2*(C+1)):=hr.trans (aI _ _)
   rw[df (by positivity)] at this
   nlinarith[ah (y-x),iA hδ hx1,aE.2 h0]
  have h7:δ*x1<=δ*‖gd R.ρ x‖^2:=ab h5 hδ.le
  linarith
 have Ud:∀z:ℂ× ℂ,z.1≠z.2->∀w,fderiv ℝ (λz=>Real.exp (p*GF R q K ψ z)) z w=p*Real.exp (p*GF R q K ψ z)*fderiv ℝ (GF R q K ψ) z w:=λz hz w=>by
  have h:=(((nQ (R:=R) (q:=q) (K:=K) hs hz).differentiableAt (by simp)).hasFDerivAt.const_mul p).exp
  rw[h.fderiv];simp only[aF,ap];ring
 refine⟨λz=>Real.exp (p*GF R q K ψ z),p,R0,Real.exp (-(p*(2*B0))),Real.exp (p*(2*B0)),hp,hR0,Real.exp_pos _,Us,?_,?_,?_,?_,?_⟩
 ·intro x hx y hy hxy
  rw[hpow x y hxy,<-Real.exp_add]
  refine gD.2 ?_
  have:=ab (a9.1 (hG x hx y hy hxy)).1 hp.le
  linarith
 ·intro x hx y hy hxy
  rw[hpow x y hxy,<-Real.exp_add]
  refine gD.2 ?_
  have:=ab (a9.1 (hG x hx y hy hxy)).2 hp.le
  linarith
 ·intro x hx y hy hxy
  set o:=wb (y-x)
  have ho:‖o‖=1:=ij (iy.2 hxy.symm)
  have hU2:ContDiffAt ℝ 2 (λz=>Real.exp (p*GF R q K ψ z)) (x,y):=m9.1 (Us (x,y) hxy) 2
  have key:∀v:ℂ,fderiv ℝ (fderiv ℝ (λz=>Real.exp (p*GF R q K ψ z))) (x,y) (v,v) (v,v) =
    p*Real.exp (p*GF R q K ψ (x,y))*((fderiv ℝ (fderiv ℝ (Ho R q K ψ o)) x v v+fderiv ℝ (fderiv ℝ (Ho R q K ψ o)) y v v) +
     p*(fderiv ℝ (Ho R q K ψ o) x v+fderiv ℝ (Ho R q K ψ o) y v)^2):=λv=>by
   obtain⟨a1,a2⟩:=ko (cdf2 (Hs o) x) v
   obtain⟨b1,b2⟩:=ko (cdf2 (Hs o) y) v
   have:=o6 (G:=GF R q K ψ) (w:=(v,v)) hU2 (g':=λt=>fderiv ℝ (Ho R q K ψ o) (x+t•v) v+fderiv ℝ (Ho R q K ψ o) (y+t•v) v) (by
    filter_upwards[a1,b1] with t h1 h2
    simp only[nP]
    exact(h1.fun_add h2).const_add _) (a2.fun_add b2)
   rw[this];simp only[dH,bG]
  rw[key,key]
  have e1:=nu (Hs o) x;have e2:=nu (Hs o) y
  have l1:=hsl o x hx;have l2:=hsl o y hy
  have sq:∀v:ℂ,‖v‖=1->(fderiv ℝ (Ho R q K ψ o) x v+fderiv ℝ (Ho R q K ψ o) y v)^2<=4*M^2:=λv hv=>by
   have h1:=a9.1 (hgr o ho x hx v hv);have h2:=a9.1 (hgr o ho y hy v hv)
   nlinarith
  have q1:=ab (sq 1 (by simp)) hp.le
  have q2:=ab (sq I (by simp)) hp.le
  rw[hpM] at q1 q2
  rw[<-mul_add]
  exact jR (by positivity) (by linarith)
 ·intro x hx y hy hxy hr
  rw[Ud (x,y) hxy]
  exact jR (by positivity) (push x hx y hy hxy hr)
 ·intro x hx y hy hxy hr
  rw[Ud (x,y) hxy]
  refine jR (by positivity) ?_
  have h:=push y hy x hx hxy.symm (by rwa [de])
  have e:GF R q K ψ=(GF R q K ψ)∘Prod.swap:=funext λz=>qr (R:=R) q K ψ z.2 z.1
  have hd:HasFDerivAt (GF R q K ψ) (fderiv ℝ (GF R q K ψ) (y,x)) ((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ) (x,y)):=
   ((nQ (R:=R) (q:=q) (K:=K) hs (z:=(y,x)) hxy.symm).differentiableAt (by simp)).hasFDerivAt
  have h2:=hd.comp (x,y) (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toContinuousLinearMap.hasFDerivAt
  have h3:fderiv ℝ (GF R q K ψ) (x,y)=_:=(h2.congr_of_eventuallyEq (ac λz=>congrFun e z)).fderiv
  rw[h3];exact h
def nn (R:Room) (x:ℂ):ℂ:=(‖gd R.ρ x‖⁻¹:ℝ)•gd R.ρ x
lemma gd_c (R:Room):Continuous (gd R.ρ):=cS.2 λx=>(fj (cdf2 R.smooth x)).continuousAt
lemma nn_m (R:Room):Measurable (nn R):=(gd_c R).norm.measurable.inv.smul (gd_c R).measurable
lemma fx (R:Room) (x:ℂ):‖nn R x‖<=1:=by
 unfold nn;rw[fo,norm_inv,gg]
 rcases kE ‖gd R.ρ x‖ 0 with h | h
 ·rw[h];simp
 ·rw[eZ h]
lemma gh {x:ℂ} (hx:x∈frontier R.D):‖nn R x‖=1:=by unfold nn;rw[fo,norm_inv,gg,eZ (dI.2 (R.gd_ne hx))]
lemma nn_c (R:Room):ContinuousOn (nn R) (frontier R.D):=λx hx=>
 (((gd_c R).norm.continuousAt.inv₀ (dI.2 (R.gd_ne hx))).smul (gd_c R).continuousAt).continuousWithinAt
lemma qE {x:ℂ} (hx:x∈frontier R.D):gd R.ρ x=(‖gd R.ρ x‖:ℝ)•nn R x:=by unfold nn;rw[smul_smul,mul_inv_cancel₀ (dI.2 (R.gd_ne hx)),one_smul]
lemma lL (c:ℝ) (a b:ℂ):dt a (c•b)=c*dt a b:=by unfold dt;simp;ring
lemma qI (x r:ℂ):fderiv ℝ R.ρ x r=dt r (gd R.ρ x):=by rw[eT];rfl
lemma jZ (R:Room):∃C≥(1:ℝ),∀x∈frontier R.D,∀z∈closure R.D,-(C*‖z-x‖^2)<=dt (z-x) (nn R x):=by
 obtain⟨C,hC0,hC⟩:=lx R.smooth (mY R)
 obtain⟨ε,hε,m,hm,hlow⟩:=R.nrm_low
 refine⟨1+C/√m,le_add_of_nonneg_right (by positivity),λx hx z hz=>?_⟩
 have hs:0<√m:=gu.2 hm
 have hC1:0<=C/√m:=by positivity
 rcases kv ‖z-x‖ 1 with h | h
 ·have h1:=hC x hx (z-x) h
  rw[kK,R.zero x hx,cH,ad,qI,qE hx,lL] at h1
  have h2:=(a9.1 h1).2
  have h3:=R.nonneg hz
  have h4:√m<=‖gd R.ρ x‖:=Real.sqrt_le_iff.2 ⟨ah _,hlow x (R.fr_sub hx) (by rw[R.zero x hx];exact hε.le)⟩
  by_contra h5;push Not at h5
  have h6':0<=(1+C/√m)*‖z-x‖^2:=by positivity
  have h6:dt (z-x) (nn R x)<0:=h5.trans_le (by linarith)
  have h7:‖gd R.ρ x‖*dt (z-x) (nn R x)<=√m*dt (z-x) (nn R x):=mul_le_mul_of_nonpos_right h4 h6.le
  have h8:√m*dt (z-x) (nn R x)<√m * -((1+C/√m)*‖z-x‖^2):=mul_lt_mul_of_pos_left h5 hs
  have h9:√m * -((1+C/√m)*‖z-x‖^2) = -(√m*‖z-x‖^2)-C*‖z-x‖^2:=by field_simp;ring
  have h10:0<=√m*‖z-x‖^2:=by positivity
  linarith
 ·have h1:=pe (z-x) (nn R x)
  rw[gh hx,bf] at h1
  have h2:‖z-x‖<=‖z-x‖^2:=by nlinarith
  have:0<=C/√m*‖z-x‖^2:=by positivity
  linarith
lemma qy (R:Room) {ε:ℝ} (hε:0<ε):∃δ > 0,∀x∈frontier R.D,∀y∈frontier R.D,‖x-y‖<=δ->‖nn R x-nn R y‖<=ε:=by
 obtain⟨δ,hδ,h⟩:=db.1 ((mY R).uniformContinuousOn_of_continuous (nn_c R)) ε hε
 refine⟨δ/2,bF hδ,λx hx y hy hxy=>?_⟩
 have:=h x hx y hy (by rw[aq];linarith)
 rw[aq] at this;exact this.le
lemma qg {a b:ℂ} (ha:‖a‖=1) (hb:‖b‖=1) (h:‖a-b‖<=1):1/2<=dt a b:=by
 have h1:dt (a-b) (a-b)=‖a-b‖^2:=dz _
 have h2:‖a-b‖^2<=1:=lh (ah _) h
 have h3:=dz a;have h4:=dz b
 rw[ha] at h3;rw[hb] at h4
 rw[<-h1] at h2
 unfold dt at *;simp only[gF,fm] at h2;nlinarith
structure Sol (R:Room) (b X:ℝ->ℂ) (ν:Measure ℝ):Prop where
 f:IsFiniteMeasureOnCompacts ν
 a:NullSingletonClass ν
 c:Continuous X
 m:∀t,X t∈closure R.D
 z:ν {s | 0<=s/\X s∈R.D}=0
 e:∀s t,0<=s->s<=t->X t-X s=b t-b s +∫u in Ioc s t,nn R (X u)∂ν
variable{b X:ℝ->ℂ} {ν:Measure ℝ}
lemma Sol.nm (h:Sol R b X ν):Measurable λu=>nn R (X u):=(nn_m R).comp h.c.measurable
lemma Sol.wall (h:Sol R b X ν) {s:ℝ} (hs:0<=s) (t:ℝ):∀ᵐ u∂ν.restrict (Ioc s t),u∈Ioc s t/\X u∈frontier R.D:=by
 have h1:∀ᵐ u∂ν.restrict (Ioc s t),u∉{s | 0<=s/\X s∈R.D}:=ae_restrict_of_ae (dY.1 h.z)
 filter_upwards[h1,jW bg] with u h2 h3
 refine⟨h3,(R.cl_cases (h.m u)).resolve_left λh4=>h2 ⟨hs.trans h3.1.le,h4⟩⟩
lemma Sol.nu_le (h:Sol R b X ν) {r0:ℝ} (hr:∀x∈frontier R.D,∀y∈frontier R.D,‖x-y‖<=r0->‖nn R x-nn R y‖<=1)
  {s t m δ:ℝ} (hs:0<=s) (hst:s<=t) (hb:‖b t-b s‖<=m) (hδ:∀u∈Icc s t,∀v∈Icc s t,‖X u-X v‖<=δ) (hδr:δ<=r0) :
  ν.real (Ioc s t)<=2*(m+δ):=by
 haveI:=h.f;haveI:=h.a
 have hm:0<=m:=(ah _).trans hb
 have hd:0<=δ:=(ah _).trans (hδ s ⟨aJ,hst⟩ s ⟨aJ,hst⟩)
 rcases kE (ν (Ioc s t)) 0 with h0 | h0
 ·rw[gJ,h0];simp;positivity
 ·haveI:(ae (ν.restrict (Ioc s t))).NeBot:=by rw[ae_neBot];intro h1;exact h0 (mp.1 h1)
  obtain⟨w,hw,hwf⟩:=(h.wall hs t).exists
  have hni:IntegrableOn (λu=>nn R (X u)) (Ioc s t) ν:=gC h.nm.aestronglyMeasurable (λu=>fx R _) s t
  have h1:1/2*ν.real (Ioc s t)<=dt (∫u in Ioc s t,nn R (X u)∂ν) (nn R (X w)):=by
   let ℓ:ℂ →L[ℝ] ℝ:=(nn R (X w)).re•reCLM+(nn R (X w)).im•imCLM
   have hl:∀a,dt a (nn R (X w))=ℓ a:=λa=>by simp[dt,ℓ];ring
   rw[hl,<-ℓ.integral_comp_comm hni]
   calc
    1/2*ν.real (Ioc s t) =∫_ in Ioc s t,(1/2:ℝ)∂ν:=by rw[bD,ap];ring
    _<=_:=by
     refine jm (dL (bU ν _ _).ne) (ℓ.integrable_comp hni) ?_
     filter_upwards[h.wall hs t] with u hu
     beta_reduce
     rw[<-hl]
     exact qg (gh hu.2) (gh hwf) (hr _ hu.2 _ hwf ((hδ u (cK hu.1) w (cK hw)).trans hδr))
  have h2:∫u in Ioc s t,nn R (X u)∂ν=(X t-X s)-(b t-b s):=by rw[h.e s t hs hst];ring
  have h3:dt (∫u in Ioc s t,nn R (X u)∂ν) (nn R (X w))<=m+δ:=by
   refine(qK _ _).trans ?_
   rw[gh hwf,bf,h2]
   refine(a8 _ _).trans ?_
   have:=hδ t ⟨hst,aJ⟩ s ⟨aJ,hst⟩
   linarith
  linarith
lemma Sol.sq_le (h:Sol R b X ν) {C0:ℝ} (hC0:0<=C0) (hC:∀x∈frontier R.D,∀z∈closure R.D,-(C0*‖z-x‖^2)<=dt (z-x) (nn R x))
  {s t m δ:ℝ} (hs:0<=s) (hst:s<=t) (hb:∀u∈Icc s t,‖b u-b s‖<=m) (hδ:∀u∈Icc s t,‖X u-X s‖<=δ) :
  ‖∫u in Ioc s t,nn R (X u)∂ν‖^2<=2*(C0*δ^2+m)*ν.real (Ioc s t):=by
 haveI:=h.f;haveI:=h.a
 rw[<-dz,ibpc h.nm h.nm (λu=>fx R _) (λu=>fx R _),<-two_mul,eP]
 refine ab ?_ zero_le_two
 have hm:0<=m:=(ah _).trans (hb s ⟨aJ,hst⟩)
 calc
  _<=∫_ in Ioc s t,(C0*δ^2+m)∂ν:=by
   refine jm (jx (iM h.nm.aestronglyMeasurable (λu=>fx R _) s) h.nm (λu=>fx R _) s t)
    (dL (bU ν _ _).ne) ?_
   filter_upwards[h.wall hs t] with u hu
   have hu1:=cK hu.1
   have e:∫w in Ioc s u,nn R (X w)∂ν = -(X s-X u)-(b u-b s):=by rw[show -(X s-X u)=X u-X s by ring,h.e s u hs hu1.1];ring
   have h1:=hC _ hu.2 (X s) (h.m s)
   have h2:=pe (b u-b s) (nn R (X u))
   rw[gh hu.2,bf] at h2
   have h3:=hb u hu1
   have h4:‖X s-X u‖^2<=δ^2:=by rw[de];exact aG (ah _) (hδ u hu1) 2
   have h5:=ab h4 hC0
   rw[e,jw,pd];linarith
  _=_:=by rw[bD,ap,bX]
end
section
variable{R:Room} {b X b₁ X₁ b₂ X₂:ℝ->ℂ} {ν ν₁ ν₂:Measure ℝ}
lemma Room.small (R:Room):∃m0 > (0:ℝ),∃K≥(1:ℝ),∀{b X:ℝ->ℂ} {ν:Measure ℝ},Sol R b X ν->∀{s t m:ℝ},0<=s->s<=t->m<=m0 ->
  (∀u∈Icc s t,∀v∈Icc s t,‖b u-b v‖<=m)->(∀u∈Icc s t,∀v∈Icc s t,‖X u-X v‖<=K*m)/\ν.real (Ioc s t)<=K*m:=by
 obtain⟨C0,hC01,hC⟩:=jZ R
 obtain⟨r0,hr0,hr⟩:=qy R eX
 have hC0:0<C0:=by linarith
 set δ1:=min r0 (1/(64*C0))
 have hδ1:0<δ1:=by positivity
 refine⟨δ1/24,by positivity,26,by norm_num,?_⟩
 intro b X ν h s t m hs hst hm hb
 have hm0:0<=m:=(ah _).trans (hb s ⟨aJ,hst⟩ s ⟨aJ,hst⟩)
 have step:∀t'∈Icc s t,(∀u∈Icc s t',∀v∈Icc s t',‖X u-X v‖<=δ1)->∀u∈Icc s t',∀v∈Icc s t',‖X u-X v‖<=12*m:=by
  intro t' ht' hall
  have hcp:IsCompact (Icc s t' ×ˢ Icc s t'):=du.prod du
  have hc:Continuous λz:ℝ×ℝ=>‖X z.1-X z.2‖:=((h.c.comp kH).sub (h.c.comp ey)).norm
  obtain⟨⟨u0,v0⟩,⟨hu0,hv0⟩,hmax⟩:=hcp.exists_isMaxOn ⟨(s,s),⟨aJ,ht'.1⟩,⟨aJ,ht'.1⟩⟩ hc.continuousOn
  set δ:=‖X u0-X v0‖
  have hle:∀u∈Icc s t',∀v∈Icc s t',‖X u-X v‖<=δ:=λu hu v hv=>hmax (⟨hu,hv⟩:(u,v)∈Icc s t' ×ˢ Icc s t')
  suffices δ<=12*m from λu hu v hv=>(hle u hu v hv).trans this
  have key:∀p∈Icc s t',∀q∈Icc s t',p<=q->‖X q-X p‖=δ->δ<=12*m:=by
   intro p hp q hq hpq he
   have hδle:δ<=δ1:=hall u0 hu0 v0 hv0
   have hδ0:0<=δ:=ah _
   have sub:∀w∈Icc p q,w∈Icc s t':=λw hw=>⟨hp.1.trans hw.1,hw.2.trans hq.2⟩
   have sub':∀w∈Icc p q,w∈Icc s t:=λw hw=>⟨hp.1.trans hw.1,(hw.2.trans hq.2).trans ht'.2⟩
   have hp0:0<=p:=hs.trans hp.1
   have n1:=h.nu_le hr hp0 hpq (hb q (sub' q ⟨hpq,aJ⟩) p (sub' p ⟨aJ,hpq⟩)) (λu hu v hv=>hle u (sub u hu) v (sub v hv)) (hδle.trans (aO _ _))
   have n2:=h.sq_le hC0.le hC hp0 hpq (λu hu=>hb u (sub' u hu) p (sub' p ⟨aJ,hpq⟩)) (λu hu=>hle u (sub u hu) p hp)
   by_contra hcon;push Not at hcon
   have hmδ:m<=δ:=by linarith
   have e:=h.e p q hp0 hpq
   set P:=∫u in Ioc p q,nn R (X u)∂ν
   have hP:δ-m<=‖P‖:=by
    have h1:‖X q-X p‖<=‖b q-b p‖+‖P‖:=by rw[e];exact aU _ _
    have h2:=hb q (sub' q ⟨hpq,aJ⟩) p (sub' p ⟨aJ,hpq⟩)
    rw[he] at h1;linarith
   have h3:(δ-m)^2<=‖P‖^2:=aG (by linarith) hP 2
   have h4:C0*δ<=1/64:=by
    have:δ<=1/(64*C0):=hδle.trans (aI _ _)
    rw[df (by positivity)] at this;linarith
   have h5:2*(C0*δ^2+m)*ν.real (Ioc p q)<=2*(C0*δ^2+m)*(2*(m+δ)):=ab n1 (by positivity)
   have h6:C0*δ^2<=δ/64:=by nlinarith
   have h7:2*(C0*δ^2+m)*(2*(m+δ))<=2*(δ/64+m)*(2*(δ+δ)):=by gcongr
   nlinarith
  rcases fe u0 v0 with h1 | h1
  ·exact key u0 hu0 v0 hv0 h1 (de _ _)
  ·exact key v0 hv0 u0 hu0 h1 rfl
 have hall:∀t'∈Icc s t,∀u∈Icc s t',∀v∈Icc s t',‖X u-X v‖<=12*m:=by
  set Q:Set ℝ:={t' |∀u∈Icc s t',∀v∈Icc s t',‖X u-X v‖<=12*m}
  have hQ:Q∩Icc s t={t' |∀x∈Icc (0:ℝ) 1,∀y∈Icc (0:ℝ) 1,‖X (s+x*(t'-s))-X (s+y*(t'-s))‖<=12*m}∩Icc s t:=by
   ext t'
   constructor
   ·rintro⟨h1,h2⟩
    refine⟨λx hx y hy=>h1 _ ?_ _ ?_,h2⟩
    ·have:=h2.1;exact⟨by nlinarith[hx.1],by nlinarith[hx.2]⟩
    ·have:=h2.1;exact⟨by nlinarith[hy.1],by nlinarith[hy.2]⟩
   ·rintro⟨h1,h2⟩
    refine⟨λu hu v hv=>?_,h2⟩
    rcases o9 h2.1 with h3 | h3
    ·have:u=v:=by
      have:=hu.1;have:=hu.2;have:=hv.1;have:=hv.2;linarith
     rw[this,bR,eO];positivity
    ·have hp:0<t'-s:=by linarith
     have:=h1 ((u-s)/(t'-s)) ⟨by have:=hu.1;exact gX (by linarith) hp.le,(fl hp).2 (by linarith[hu.2])⟩
      ((v-s)/(t'-s)) ⟨by have:=hv.1;exact gX (by linarith) hp.le,(fl hp).2 (by linarith[hv.2])⟩
     rw[bS _ hp.ne',bS _ hp.ne'] at this
     simpa using this
  have hcl:IsClosed (Q∩Icc s t):=by
   rw[hQ]
   refine IsClosed.inter ?_ isClosed_Icc
   simp only[ofPred_forall]
   refine jL λx=>jL λ_=>jL λy=>jL λ_=>?_
   exact ea (((h.c.comp (by fun_prop)).sub (h.c.comp (by fun_prop))).norm) ai
  refine hcl.Icc_subset_of_forall_exists_gt (λu hu v hv=>?_) λx hx y hy=>?_
  ·have:u=v:=by
    have:=hu.1;have:=hu.2;have:=hv.1;have:=hv.2;linarith
   rw[this,bR,eO];positivity
  ·
   obtain⟨δ,hδ,hX⟩:=gb.1 h.c x (δ1/8) (by positivity)
   set y':=min (min y t) (x+δ/2)
   have hxy':x<y':=iR (iR hy hx.2.2) (by linarith)
   refine⟨y',step y' ⟨hx.2.1.trans hxy'.le,(aO _ _).trans (aI _ _)⟩ ?_,hxy',(aO _ _).trans (aO _ _)⟩
   have near:∀u∈Icc s y',‖X u-X (min u x)‖<=δ1/8:=λu hu=>by
    rcases fe u x with h1 | h1
    ·rw[eE h1,bR,eO];positivity
    ·rw[gL h1]
     have:=hX u (by rw[aP,al (by linarith)];have:=hu.2.trans (aI _ _);linarith)
     rw[aq] at this;exact this.le
   intro u hu v hv
   have m1:min u x∈Icc s x:=⟨le_min hu.1 hx.2.1,aI _ _⟩
   have m2:min v x∈Icc s x:=⟨le_min hv.1 hx.2.1,aI _ _⟩
   have a1:=hx.1 _ m1 _ m2
   have a2:=near u hu;have a3:=near v hv
   have a4:X u-X v=(X u-X (min u x))+(X (min u x)-X (min v x))-(X v-X (min v x)):=by ring
   rw[a4]
   refine(a8 _ _).trans ?_
   have:=aU (X u-X (min u x)) (X (min u x)-X (min v x))
   linarith
 have h1:=hall t ⟨hst,aJ⟩
 refine⟨λu hu v hv=>(h1 u hu v hv).trans (by linarith),?_⟩
 have h2:=h.nu_le hr hs hst (hb t ⟨hst,aJ⟩ s ⟨aJ,hst⟩) h1 (by
  have:δ1<=r0:=aO _ _
  linarith)
 linarith
lemma Sol.cmp (h₁:Sol R b₁ X₁ ν₁) (h₂:Sol R b₂ X₂ ν₂) {C0:ℝ} (hC0:0<=C0)
  (hC:∀x∈frontier R.D,∀z∈closure R.D,-(C0*‖z-x‖^2)<=dt (z-x) (nn R x)) {s T β:ℝ} (hs:0<=s) (hβ:0<=β)
  (hb:∀t∈Icc s T,‖(b₁ t-b₁ s)-(b₂ t-b₂ s)‖<=β) {M:ℝ} (hM:ν₁.real (Ioc s T)+ν₂.real (Ioc s T)<=M) {n:ℕ} (hn:8*C0*M<=n) :
  ∀t∈Icc s T,‖X₁ t-X₂ t‖^2<=2*(2^n*(‖X₁ s-X₂ s‖^2+2*(2*C0*β^2+β)*M))+2*β^2:=by
 haveI:=h₁.f;haveI:=h₁.a;haveI:=h₂.f;haveI:=h₂.a
 haveI:IsFiniteMeasureOnCompacts (ν₁+ν₂):=⟨λK hK=>by rw[Measure.add_apply];exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top,hK.measure_lt_top⟩⟩
 haveI:NullSingletonClass (ν₁+ν₂):=⟨λx=>by rw[Measure.add_apply,measure_singleton,measure_singleton,bG]⟩
 set Z:ℝ->ℂ:=λt=>(X₁ s-X₂ s)+(∫u in Ioc s t,nn R (X₁ u)∂ν₁) -∫u in Ioc s t,nn R (X₂ u)∂ν₂
 have hZc:Continuous Z:=(ai.add (iM h₁.nm.aestronglyMeasurable (λu=>fx R _) s)).sub (iM h₂.nm.aestronglyMeasurable (λu=>fx R _) s)
 have hZ:∀t,s<=t->Z t=(X₁ t-X₂ t)-((b₁ t-b₁ s)-(b₂ t-b₂ s)):=λt ht=>by
  have e1:=h₁.e s t hs ht;have e2:=h₂.e s t hs ht
  simp only[Z];linear_combination e2-e1
 set κ:=2*C0*β^2+β
 have hκ:0<=κ:=by positivity
 have hX:∀t∈Icc s T,‖X₁ t-X₂ t‖^2<=2*‖Z t‖^2+2*β^2:=λt ht=>by
  have h1:‖X₁ t-X₂ t‖<=‖Z t‖+β:=by
   have:X₁ t-X₂ t=Z t+((b₁ t-b₁ s)-(b₂ t-b₂ s)):=by rw[hZ t ht.1];ring
   rw[this];exact(aU _ _).trans (add_le_add_right (hb t ht) _)
  have h2:=aG (ah _) h1 2
  nlinarith[ao (‖Z t‖-β)]
 have hZ2:Continuous λt=>‖Z t‖^2:=hZc.norm.pow 2
 have hint:∀{ν:Measure ℝ} [IsFiniteMeasureOnCompacts ν] t,IntegrableOn (λt=>‖Z t‖^2) (Ioc s t) ν:=λt=>
  (hZ2.continuousOn.integrableOn_compact du).mono_set cK
 have hbd:∀{ν:Measure ℝ} [IsFiniteMeasureOnCompacts ν] t,∫u in Ioc s t,(2*C0*‖Z u‖^2+κ)∂ν=2*C0*(∫u in Ioc s t,‖Z u‖^2∂ν)+κ*ν.real (Ioc s t):=λ{ν} _ t=>by rw[aY ((hint t).const_mul _) (dL (bU ν _ _).ne),aj,bD,ap,bX κ]
 have hmain:∀t∈Icc s T,‖Z t‖^2<=(‖X₁ s-X₂ s‖^2+2*κ*M)+4*C0 *∫u in Ioc s t,‖Z u‖^2∂(ν₁+ν₂):=λt ht=>by
  have e:=qU (ν₁:=ν₁) (ν₂:=ν₂) h₁.nm h₂.nm (λu=>fx R _) (λu=>fx R _) (X₁ s-X₂ s) s t
  have i1:∫u in Ioc s t,dt (Z u) (nn R (X₁ u))∂ν₁<=∫u in Ioc s t,(2*C0*‖Z u‖^2+κ)∂ν₁:=by
   refine jm (jx hZc h₁.nm (λu=>fx R _) s t) (((hint t).const_mul _).add (dL (bU ν₁ _ _).ne)) ?_
   filter_upwards[h₁.wall hs t] with u hu
   have hu1:u∈Icc s T:=⟨hu.1.1.le,hu.1.2.trans ht.2⟩
   have h1:=hC _ hu.2 (X₂ u) (h₂.m u)
   have h2:=pe ((b₁ u-b₁ s)-(b₂ u-b₂ s)) (nn R (X₁ u))
   rw[gh hu.2,bf] at h2
   have h3:=hb u hu1
   have h4:=ab (hX u hu1) hC0
   have h5:dt (X₁ u-X₂ u) (nn R (X₁ u)) = -dt (X₂ u-X₁ u) (nn R (X₁ u)):=by rw[<-pd,neg_sub]
   rw[de] at h1
   simp only[κ]
   rw[hZ u hu1.1,jw,h5];rw[hZ u hu1.1] at h4;linarith
  have i2:-∫u in Ioc s t,dt (Z u) (nn R (X₂ u))∂ν₂<=∫u in Ioc s t,(2*C0*‖Z u‖^2+κ)∂ν₂:=by
   rw[<-integral_neg]
   refine jm (jx hZc h₂.nm (λu=>fx R _) s t).neg (((hint t).const_mul _).add (dL (bU ν₂ _ _).ne)) ?_
   filter_upwards[h₂.wall hs t] with u hu
   have hu1:u∈Icc s T:=⟨hu.1.1.le,hu.1.2.trans ht.2⟩
   have h1:=hC _ hu.2 (X₁ u) (h₁.m u)
   have h2:=qK ((b₁ u-b₁ s)-(b₂ u-b₂ s)) (nn R (X₂ u))
   rw[gh hu.2,bf] at h2
   have h3:=hb u hu1
   have h4:=ab (hX u hu1) hC0
   simp only[κ]
   rw[hZ u hu1.1,jw];rw[hZ u hu1.1] at h4;linarith
  rw[hbd] at i1 i2
  have e3:∫u in Ioc s t,‖Z u‖^2∂(ν₁+ν₂)=(∫u in Ioc s t,‖Z u‖^2∂ν₁) +∫u in Ioc s t,‖Z u‖^2∂ν₂:=by rw[Measure.restrict_add];exact integral_add_measure (hint t) (hint t)
  have m1:ν₁.real (Ioc s t)<=ν₁.real (Ioc s T):=dd (gP ht.2) (bU ν₁ _ _).ne
  have m2:ν₂.real (Ioc s t)<=ν₂.real (Ioc s T):=dd (gP ht.2) (bU ν₂ _ _).ne
  have m3:κ*(ν₁.real (Ioc s t)+ν₂.real (Ioc s t))<=κ*M:=ab (by linarith) hκ
  change ‖Z t‖^2=_ at e
  rw[e3]
  change ‖Z t‖^2=‖X₁ s-X₂ s‖^2+2*(∫u in Ioc s t,dt (Z u) (nn R (X₁ u))∂ν₁)-2 *∫u in Ioc s t,dt (Z u) (nn R (X₂ u))∂ν₂ at e
  linarith
 have hM0:0<=M:=(add_nonneg dK dK).trans hM
 intro t ht
 have hg:=grow (ν:=ν₁+ν₂) hZ2 (λ_=>by positivity) (by positivity) (by positivity) hmain n t ht (by
  have:(ν₁+ν₂).real (Ioc s t)<=M:=by
   rw[measureReal_add_apply (bU ν₁ _ _).ne (bU ν₂ _ _).ne]
   have m1:ν₁.real (Ioc s t)<=ν₁.real (Ioc s T):=dd (gP ht.2) (bU ν₁ _ _).ne
   have m2:ν₂.real (Ioc s t)<=ν₂.real (Ioc s T):=dd (gP ht.2) (bU ν₂ _ _).ne
   linarith
  have:=ab this (by positivity:0<=2*(4*C0))
  linarith)
 have:=hX t ht
 have:=hmain t ht
 linarith
lemma Sol.shift (h:Sol R b X ν) {a:ℝ} (ha:0<=a):Sol R (λt=>b (t+a)) (λt=>X (t+a)) (ν.map λt=>t-a):=by
 haveI:=h.f;haveI:=h.a
 have hemb:MeasurableEmbedding λt:ℝ=>t-a:=(Homeomorph.subRight a).measurableEmbedding
 have hme:Measurable λt:ℝ=>t-a:=hemb.measurable
 have hpre:∀s t:ℝ,(λt:ℝ=>t-a) ⁻¹' Ioc s t=Ioc (s+a) (t+a):=λs t=>by ext x;simp only[eg,mem_Ioc];constructor<;>rintro⟨h1,h2⟩<;>constructor<;>linarith
 refine⟨⟨λK hK=>?_⟩,⟨λx=>?_⟩,h.c.comp (by fun_prop),λt=>h.m _,?_,λs t hs hst=>?_⟩
 ·rw[hemb.map_apply];exact((Homeomorph.subRight a).isCompact_preimage.2 hK).measure_lt_top
 ·rw[hemb.map_apply]
  have:(λt:ℝ=>t-a) ⁻¹' {x}={x+a}:=by ext y;simp only[eg,mem_singleton_iff];constructor<;>intro h<;>linarith
  rw[this,measure_singleton]
 ·rw[hemb.map_apply]
  refine eU (λx hx=>?_) h.z
  have h1:0<=x-a/\X (x-a+a)∈R.D:=hx
  rw[km] at h1
  exact⟨by linarith[h1.1],h1.2⟩
 ·rw[h.e (s+a) (t+a) (by linarith) (by linarith),hemb.setIntegral_map,hpre]
  simp only[km]
lemma tot {m0 K:ℝ} (hK:∀{b X:ℝ->ℂ} {ν:Measure ℝ},Sol R b X ν->∀{s t m:ℝ},0<=s->s<=t->m<=m0 ->
  (∀u∈Icc s t,∀v∈Icc s t,‖b u-b v‖<=m)->(∀u∈Icc s t,∀v∈Icc s t,‖X u-X v‖<=K*m)/\ν.real (Ioc s t)<=K*m)
  (h:Sol R b X ν) {τ:ℝ} (hτ:0<=τ) (N:ℕ) (hb:∀u∈Icc 0 (N*τ),∀v∈Icc 0 (N*τ),|u-v|<=τ->‖b u-b v‖<=m0) :
  ν.real (Ioc 0 (N*τ))<=N*(K*m0):=by
 haveI:=h.f
 induction N with
 | zero=>simp
 | succ N ih=>
  have h0:0<=(N:ℝ)*τ:=by positivity
  have h1:((N+1:ℕ):ℝ)*τ=N*τ+τ:=by push_cast;ring
  rw[h1] at hb ⊢
  have i1:=ih λu hu v hv=>hb u ⟨hu.1,hu.2.trans (by linarith)⟩ v ⟨hv.1,hv.2.trans (by linarith)⟩
  have i2:=(hK h h0 (show(N:ℝ)*τ<=N*τ+τ by linarith) aJ λu hu v hv=>hb u ⟨h0.trans hu.1,hu.2⟩ v ⟨h0.trans hv.1,hv.2⟩
   (a9.2 ⟨by linarith[hu.1,hv.2],by linarith[hu.2,hv.1]⟩)).2
  rw[<-gO h0 (show(N:ℝ)*τ<=N*τ+τ by linarith)]
  refine(measureReal_union_le _ _).trans ?_
  push_cast;linarith
lemma stab (R:Room) {b:ℝ->ℂ} {T:ℝ} (hT:0<=T) (hb:ContinuousOn b (Icc 0 T)) {ε:ℝ} (hε:0<ε) :
  ∃δ > 0,∀{b₁ X₁ b₂ X₂:ℝ->ℂ} {ν₁ ν₂:Measure ℝ},Sol R b₁ X₁ ν₁→Sol R b₂ X₂ ν₂ ->
   (∀t∈Icc 0 T,‖b₁ t-b t‖<=δ)->(∀t∈Icc 0 T,‖b₂ t-b t‖<=δ)->‖X₁ 0-X₂ 0‖<=δ->∀t∈Icc 0 T,‖X₁ t-X₂ t‖<=ε:=by
 obtain⟨m0,hm0,K,hK1,hK⟩:=R.small
 obtain⟨C0,hC01,hC⟩:=jZ R
 obtain⟨h,hh,hu⟩:=db.1 (du.uniformContinuousOn_of_continuous hb) (m0/2) (bF hm0)
 obtain⟨N,hN⟩:=eR (T/h)
 have hN0:0<(N:ℝ):=dl (gX hT hh.le) hN
 set τ:=T/N
 have hτ0:0<=τ:=by positivity
 have hτh:τ<h:=by simp only[τ];rw[dh hN0];rw[dh hh] at hN;linarith
 have hNτ:(N:ℝ)*τ=T:=by simp only[τ];field_simp
 set M:=2*(N*(K*m0))
 have hM:0<=M:=by positivity
 obtain⟨n,hn⟩:=qd (8*C0*M)
 set F:ℝ->ℝ:=λδ=>2*(2^n*(δ^2+2*(2*C0*(4*δ)^2+4*δ)*M))+2*(4*δ)^2
 have hF:Tendsto F (𝓝 0) (𝓝 0):=by
  have:Continuous F:=by fun_prop
  have h1:=this.tendsto 0
  have h2:F 0=0:=by simp[F]
  rwa [h2] at h1
 have hev:=(hF.eventually_lt_const (show 0<ε^2 by positivity)).filter_mono (aZ (s:=Ioi 0))
 obtain⟨δ,⟨h1,h2⟩,h3⟩:=((hev.and ((eventually_lt_nhds (show 0< m0/4 by positivity)).filter_mono aZ)).and aQ).exists
 have h3:0<δ:=h3
 refine⟨δ,h3,?_⟩
 intro b₁ X₁ b₂ X₂ ν₁ ν₂ s1 s2 hb1 hb2 h0 t ht
 have tt:∀{b' X':ℝ->ℂ} {ν':Measure ℝ},Sol R b' X' ν'->(∀t∈Icc 0 T,‖b' t-b t‖<=δ)->ν'.real (Ioc 0 T)<=N*(K*m0):=by
  intro b' X' ν' s' hb'
  have:=tot hK s' hτ0 N λu hu' v hv' huv=>by
   rw[hNτ] at hu' hv'
   have a1:=hb' u hu';have a2:=hb' v hv'
   have a3:=hu u hu' v hv' (by rw[aP];linarith)
   rw[aq] at a3
   have e:b' u-b' v=(b' u-b u)+(b u-b v)-(b' v-b v):=by ring
   rw[e]
   refine(a8 _ _).trans ?_
   have:=aU (b' u-b u) (b u-b v)
   linarith
  rwa [hNτ] at this
 have c:=s1.cmp s2 (by linarith) hC aJ (β:=4*δ) (by positivity) (T:=T) (λt ht=>by
  have a1:=hb1 t ht;have a2:=hb2 t ht
  have a3:=hb1 0 ⟨aJ,hT⟩;have a4:=hb2 0 ⟨aJ,hT⟩
  have e:(b₁ t-b₁ 0)-(b₂ t-b₂ 0)=((b₁ t-b t)-(b₂ t-b t))-((b₁ 0-b 0)-(b₂ 0-b 0)):=by ring
  rw[e]
  refine(a8 _ _).trans ?_
  have:=a8 (b₁ t-b t) (b₂ t-b t)
  have:=a8 (b₁ 0-b 0) (b₂ 0-b 0)
  linarith) (M:=M) (by have:=tt s1 hb1;have:=tt s2 hb2;simp only[M];linarith) hn t ht
 have h4:‖X₁ 0-X₂ 0‖^2<=δ^2:=aG (ah _) h0 2
 have h5:‖X₁ t-X₂ t‖^2<=F δ:=c.trans (by
  simp only[F]
  have:(0:ℝ)<2^n:=by positivity
  have:=ab h4 this.le
  linarith)
 exact oP (h5.trans h1.le) hε.le
lemma Sol.close (h₁:Sol R b X₁ ν₁) (h₂:Sol R b X₂ ν₂) {T:ℝ} {ε:ℝ} (hε:0<ε) :
  ∃δ > 0,∀s∈Icc 0 T,‖X₁ s-X₂ s‖<=δ->∀t∈Icc s T,‖X₁ t-X₂ t‖<=ε:=by
 haveI:=h₁.f;haveI:=h₂.f
 obtain⟨C0,hC01,hC⟩:=jZ R
 set M:=ν₁.real (Ioc 0 T)+ν₂.real (Ioc 0 T)
 obtain⟨n,hn⟩:=qd (8*C0*M)
 refine⟨ε/2^(n+1),by positivity,λs hs h0 t ht=>?_⟩
 have m1:ν₁.real (Ioc s T)<=ν₁.real (Ioc 0 T):=dd (Ioc_subset_Ioc_left hs.1) (bU ν₁ _ _).ne
 have m2:ν₂.real (Ioc s T)<=ν₂.real (Ioc 0 T):=dd (Ioc_subset_Ioc_left hs.1) (bU ν₂ _ _).ne
 have c:=h₁.cmp h₂ (by linarith) hC hs.1 aJ (T:=T) (λt _=>by simp) (M:=M) (by linarith) hn t ht
 have h4:‖X₁ s-X₂ s‖^2<=(ε/2^(n+1))^2:=aG (ah _) h0 2
 refine oP ?_ hε.le
 have h5:‖X₁ t-X₂ t‖^2<=2^(n+1)*‖X₁ s-X₂ s‖^2:=c.trans (cO (by rw[kp];ring))
 refine h5.trans ((ab h4 (by positivity)).trans ?_)
 have h6:(1:ℝ)<=2^(n+1):=one_le_pow₀ (by norm_num)
 have:(2:ℝ)^(n+1)*(ε/2^(n+1))^2=ε^2/2^(n+1):=by field_simp
 rw[this];exact kG (by positivity) h6
end
section
variable{R:Room}
structure Pa (R:Room) (c:ℝ->ℂ):Prop where
 lip:∃K,LipschitzWith K c
 m:∀t,c t∈closure R.D
 l:∀t≤0,c t=c 0
 r:∀t,1<=t->c t=c 1
def en (c:ℝ->ℂ):ℝ:=∫t in(0:ℝ)..1,‖deriv c t‖^2
lemma rJ (c:ℝ->ℂ):0<=en c:=l9 aW λ_ _=>by positivity
lemma nE {c:ℝ->ℂ} {K:ℝ≥0} (h:LipschitzWith K c):IntervalIntegrable (λt=>‖deriv c t‖^2) volume 0 1:=by
 refine(cI (c:=(K:ℝ)^2)).mono_fun' ((mL c).norm.pow_const 2).aestronglyMeasurable (ac λt=>?_)
 simp only[dM,gg]
 exact aG (ah _) (oH h) 2
lemma nZ {f:ℝ->ℝ} (h1:IntervalIntegrable f volume 0 1) (h2:IntervalIntegrable (λt=>f t^2) volume 0 1):(∫t in(0:ℝ)..1,f t)^2<=∫t in(0:ℝ)..1,f t^2:=by
 set a:=∫t in(0:ℝ)..1,f t
 have h:0<=∫t in(0:ℝ)..1,(f t^2-2*a*f t+a^2):=l9 aW λt _=>by nlinarith[ao (f t-a)]
 rw[aX (h2.sub (h1.const_mul _)) cI,cC h2 (h1.const_mul _),
  ay,intervalIntegral.integral_const] at h
 simp only[cH,one_smul] at h
 change 0<=(∫t in(0:ℝ)..1,f t^2)-2*a*a+a^2 at h
 nlinarith
lemma qh {c:ℝ->ℂ} {K:ℝ≥0} (h:LipschitzWith K c):‖c 1-c 0‖^2<=en c:=by
 have hd:=h.ae_differentiableAt_real
 have key:∀(ℓ:ℂ →L[ℝ] ℝ) (_:∀z,|ℓ z|<=‖z‖),IntervalIntegrable (λt=>ℓ (deriv c t)^2) volume 0 1/\(ℓ (c 1)-ℓ (c 0))^2<=∫t in(0:ℝ)..1,ℓ (deriv c t)^2:=by
  intro ℓ hℓ
  have hm:Measurable λt=>ℓ (deriv c t):=ℓ.measurable.comp (mL c)
  have hb:∀t,‖ℓ (deriv c t)‖<=K:=λt=>(hℓ _).trans (oH h)
  have i1:IntervalIntegrable (λt=>ℓ (deriv c t)) volume 0 1:=
   (cI (c:=(K:ℝ))).mono_fun' hm.aestronglyMeasurable (ac hb)
  have i2:IntervalIntegrable (λt=>ℓ (deriv c t)^2) volume 0 1:=
   (cI (c:=(K:ℝ)^2)).mono_fun' (hm.pow_const 2).aestronglyMeasurable (ac λt=>by simp only[dM];exact aG (ah _) (hb t) 2)
  refine⟨i2,?_⟩
  have hL:LipschitzWith K λt=>ℓ (c t):=bN λx y=>by rw[aP,<-fp];refine(hℓ _).trans ?_;rw[<-aq];exact h.dist_le_mul x y
  have h1:=(hL.lipschitzOnWith (s:=uIcc 0 1)).absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have h2:∫t in(0:ℝ)..1,ℓ (deriv c t)=ℓ (c 1)-ℓ (c 0):=by
   rw[<-h1]
   refine lD ?_
   filter_upwards[hd] with t ht _
   exact((ℓ.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv).symm
  rw[<-h2];exact nZ i1 i2
 obtain⟨a1,a2⟩:=key reCLM aM
 obtain⟨b1,b2⟩:=key imCLM aN
 have e:en c=(∫t in(0:ℝ)..1,reCLM (deriv c t)^2) +∫t in(0:ℝ)..1,imCLM (deriv c t)^2:=by
  rw[<-aX a1 b1]
  unfold en;refine f7 λt _=>?_
  simp only[ki,fM]
  rw[<-ak,aH];ring
 rw[e,<-ak,aH,gF,fm]
 simp only[ki,fM] at a2 b2 ⊢
 linarith
def Jn (R:Room) (x y:ℂ):Prop:=∃c,Pa R c/\c 0=x/\c 1=y
lemma Jn.trans {x y z:ℂ} (h1:Jn R x y) (h2:Jn R y z):Jn R x z:=by
 obtain⟨c,hc,c0,c1⟩:=h1
 obtain⟨d,hd,d0,d1⟩:=h2
 obtain⟨K,hK⟩:=hc.lip;obtain⟨L,hL⟩:=hd.lip
 have case1:∀t≤(1/2:ℝ),c (2*t)+d (2*t-1)-y=c (2*t):=λt ht=>by rw[hd.l (2*t-1) (by linarith),d0];ring
 have case2:∀t,(1/2:ℝ)<=t->c (2*t)+d (2*t-1)-y=d (2*t-1):=λt ht=>by rw[hc.r (2*t) (by linarith),c1];ring
 have a1:LipschitzWith 2 λt:ℝ=>2*t:=bN λx y=>by rw[aP,aP,<-lY,aB];simp
 have a2:LipschitzWith 2 λt:ℝ=>2*t-1:=bN λx y=>by rw[aP,aP,show 2*x-1-(2*y-1)=2*(x-y) by ring,aB];simp
 have l0:∀t≤(0:ℝ),c (2*t)+d (2*t-1)-y=x:=λt ht=>by rw[case1 t (by linarith),hc.l _ (by linarith),c0]
 have l1:∀t,(1:ℝ)<=t->c (2*t)+d (2*t-1)-y=z:=λt ht=>by rw[case2 t (by linarith),hd.r _ (by linarith),d1]
 refine⟨λt=>c (2*t)+d (2*t-1)-y,⟨⟨_,((hK.comp a1).add (hL.comp a2)).sub (LipschitzWith.const y)⟩,λt=>?_,λt ht=>?_,λt ht=>?_⟩,l0 0 aJ,l1 1 aJ⟩
 ·rcases fe t (1/2) with h | h
  ·rw[case1 t h];exact hc.m _
  ·rw[case2 t h];exact hd.m _
 ·rw[l0 t ht];exact(l0 0 aJ).symm
 ·rw[l1 t ht];exact(l1 1 aJ).symm
lemma jt {x y:ℂ} (h:∀t∈Icc (0:ℝ) 1,x+t•(y-x)∈closure R.D):Jn R x y:=by
 have hp:LipschitzWith 1 λt:ℝ=>max 0 (min 1 t):=(LipschitzWith.id.const_min 1).const_max 0
 have hl:LipschitzWith ‖y-x‖₊ λt:ℝ=>x+t•(y-x):=bN λs t=>by rw[dist_add_left,aq,<-sub_smul,fo,bX];rfl
 refine⟨λt=>x+(max 0 (min 1 t))•(y-x),⟨⟨_,hl.comp hp⟩,λt=>h _ ⟨cP _ _,ku aW (aO _ _)⟩,λt ht=>?_,λt ht=>?_⟩,?_,?_⟩
 ·rw[gL (by linarith),iC ht];simp
 ·rw[eE ht];simp
 ·simp
 ·simp
lemma lT {x y:ℂ} (h:∀t∈Icc (0:ℝ) 1,x+t•(y-x)∈closure R.D):∀t∈Icc (0:ℝ) 1,y+t•(x-y)∈closure R.D:=λt ht=>by
 have:=h (1-t) ⟨by linarith[ht.2],by linarith[ht.1]⟩
 have e:x+(1-t)•(y-x)=y+t•(x-y):=by simp only[ie];push_cast;ring
 rwa [e] at this
lemma jn_D {x y:ℂ} (hx:x∈R.D) (hy:y∈R.D):Jn R x y:=by
 have hloc:∀x∈R.D,∃r > 0,∀y∈ball x r,y∈R.D/\Jn R x y/\Jn R y x:=λx hx=>by
  obtain⟨r,hr,hb⟩:=ed.1 R.op x hx
  refine⟨r,hr,λy hy=>?_⟩
  have h:∀t∈Icc (0:ℝ) 1,x+t•(y-x)∈closure R.D:=λt ht=>ag (hb (by
   rw[bV,aq] at hy ⊢
   rw[cX,fo,ad,al ht.1]
   exact dl (aT (ah _) ht.2) hy))
  exact⟨hb hy,jt h,jt (lT h)⟩
 have hr:Jn R x x:=jt λt _=>by rw[bR,qw,bG];exact ag hx
 have ho:IsOpen {z | z∈R.D/\Jn R x z}:=ed.2 λz hz=>by
  obtain⟨r,hr,h⟩:=hloc z hz.1
  exact⟨r,hr,λw hw=>⟨(h w hw).1,hz.2.trans (h w hw).2.1⟩⟩
 have ho':IsOpen {z | z∈R.D/\¬ Jn R x z}:=ed.2 λz hz=>by
  obtain⟨r,hr,h⟩:=hloc z hz.1
  exact⟨r,hr,λw hw=>⟨(h w hw).1,λh2=>hz.2 (h2.trans (h w hw).2.2)⟩⟩
 by_contra hn
 obtain⟨z,_,h1,h2⟩:=R.conn.isPreconnected _ _ ho ho' (λz hz=>by by_cases h:Jn R x z<;>[left;right]<;>exact⟨hz,h⟩) ⟨x,hx,hx,hr⟩ ⟨y,hy,hy,hn⟩
 exact h2.2 h1.2
lemma rb {x y:ℂ} (hx:x∈closure R.D) (hy:y∈closure R.D):Jn R x y:=by
 have key:∀x∈closure R.D,∃x'∈R.D,Jn R x x'/\Jn R x' x:=λx hx=>by
  rcases R.cl_cases hx with h | h
  ·have:Jn R x x:=jt λt _=>by rw[bR,qw,bG];exact hx
   exact⟨x,h,this,this⟩
  ·obtain⟨L,hL0,_,h2⟩:=R.dir_in h
   obtain⟨v,hv⟩:∃v,0<L v:=by
    by_contra hcon;push Not at hcon
    exact hL0 (bp λv=>cZ (hcon v) (by have:=hcon (-v);rw[c7] at this;simpa using this))
   have h3:=h2 v hv
   rw[pQ,Metric.eventually_nhds_iff] at h3
   obtain⟨ε,hε,h3⟩:=h3
   have hin:∀s,0<s->s<ε->x+s•v∈R.D:=λs h1 h4=>h3 (by rw[aP,cH,ax h1];exact h4) h1
   have hs:∀t∈Icc (0:ℝ) 1,x+t•((x+(ε/2)•v)-x)∈closure R.D:=λt ht=>by
    rw[cX,smul_smul]
    rcases o9 ht.1 with h4 | h4
    ·rw[<-h4];simpa using hx
    ·exact ag (hin _ (by positivity) (by nlinarith[ht.2]))
   exact⟨x+(ε/2)•v,hin _ (by positivity) (by linarith),jt hs,jt (lT hs)⟩
 obtain⟨x',hx',a1,_⟩:=key x hx
 obtain⟨y',hy',_,b2⟩:=key y hy
 exact(a1.trans (jn_D hx' hy')).trans b2
lemma pn {g:ℝ->ℂ} {g' w:ℂ} {t h C:ℝ} (hg:HasDerivAt g g' t) (hh:0<h) (hb:∀s∈Ioc t (t+h),|dt (g s-g t) w|<=C*(s-t)):|dt g' w|<=C:=by
 let ℓ:ℂ →L[ℝ] ℝ:=w.re•reCLM+w.im•imCLM
 have hl:∀a,dt a w=ℓ a:=λa=>by simp[dt,ℓ];ring
 have h1:HasDerivAt (λs=>ℓ (g s)) (ℓ g') t:=ℓ.hasFDerivAt.comp_hasDerivAt t hg
 have h2:=h1.hasDerivWithinAt (s:=Ioi t)
 rw[fz (by simp)] at h2
 rw[hl]
 refine gq h2.abs ?_
 filter_upwards[Ioc_mem_nhdsGT (show t<t+h by linarith)] with s hs
 have h3:=hb s hs
 have h4:0<s-t:=by linarith[hs.1]
 rw[n7,abs_div,ax h4,fA h4,<-fp,<-hl];exact h3
lemma qf {a p n:ℂ} (hn:‖n‖=1) (h1:dt a n=0) (h2:dt p (I*n)=0):dt a p=0:=by
 have h3:=dz n
 rw[hn] at h3
 unfold dt at *
 simp only[mul_re,jI,I_re,I_im] at h2
 ring_nf at h2 h3
 have e:(a.re*p.re+a.im*p.im)*(n.re^2+n.im^2)=(a.re*n.re+a.im*n.im)*(p.re*n.re+p.im*n.im)+(-(a.re*n.im)+a.im*n.re)*(-(p.re*n.im)+p.im*n.re):=by ring
 have h2':-(p.re*n.im)+p.im*n.re=0:=by linarith
 rw[h1,h2',h3] at e;linarith
lemma mM {φ:ℝ->ℂ} {K:ℝ≥0} (hφ:LipschitzWith K φ) {y:ℂ} {b Y:ℕ->ℝ->ℂ} {ν:ℕ->Measure ℝ} (hs:∀n,Sol R (b n) (Y n) (ν n)) {e:ℕ->ℝ}
  (he:Tendsto e atTop (𝓝 0)) (hb:∀n,∀t∈Icc (0:ℝ) 1,‖b n t-φ t‖<=e n) (h0:∀n,‖Y n 0-y‖<=e n) :
  ∃c,Pa R c/\c 0=y/\(∀ε > 0,∀ᶠ n in atTop,∀t∈Icc (0:ℝ) 1,‖Y n t-c t‖<=ε)/\en c+en (λt=>c t-φ t)=en φ:=by
 obtain⟨m0,hm0,K1,hK1,hK⟩:=R.small
 have hC:∀ε > 0,∃N,∀n≥N,∀m≥N,∀t∈Icc (0:ℝ) 1,‖Y n t-Y m t‖<=ε:=λε hε=>by
  obtain⟨δ,hδ,h⟩:=stab R aW hφ.continuous.continuousOn hε
  obtain⟨N,hN⟩:=k0.1 (he.eventually_le_const (show 0<δ/2 by positivity))
  refine⟨N,λn hn m hm=>h (hs n) (hs m) (λt ht=>(hb n t ht).trans ((hN n hn).trans (by linarith))) (λt ht=>(hb m t ht).trans ((hN m hm).trans (by linarith))) ?_⟩
  have a1:=(h0 n).trans (hN n hn);have a2:=(h0 m).trans (hN m hm)
  have:Y n 0-Y m 0=(Y n 0-y)-(Y m 0-y):=by ring
  rw[this];exact(a8 _ _).trans (by linarith)
 set q:ℝ->ℝ:=λt=>max 0 (min 1 t)
 have hq:∀t,q t∈Icc (0:ℝ) 1:=λt=>⟨cP _ _,ku aW (aO _ _)⟩
 have hqe:∀t∈Icc (0:ℝ) 1,q t=t:=λt ht=>by simp only[q];rw[gL ht.2,gM ht.1]
 have hql:LipschitzWith 1 q:=(LipschitzWith.id.const_min 1).const_max 0
 have hlim:∀t,∃z,Tendsto (λn=>Y n (q t)) atTop (𝓝 z):=λt=>by
  refine nH (Metric.cauchySeq_iff.2 λε hε=>?_)
  obtain⟨N,hN⟩:=hC (ε/2) (by positivity)
  exact⟨N,λm hm n hn=>by rw[aq];exact(hN m hm n hn _ (hq t)).trans_lt (by linarith)⟩
 choose c hc using hlim
 have hc1:∀t∈Icc (0:ℝ) 1,Tendsto (λn=>Y n t) atTop (𝓝 (c t)):=λt ht=>by have:=hc t;rwa [hqe t ht] at this
 have hu:∀ε > 0,∀ᶠ n in atTop,∀t∈Icc (0:ℝ) 1,‖Y n t-c t‖<=ε:=λε hε=>by
  obtain⟨N,hN⟩:=hC ε hε
  refine k0.2 ⟨N,λn hn t ht=>?_⟩
  exact gq ((c8.sub (hc1 t ht)).norm) (k0.2 ⟨N,λm hm=>hN n hn m hm t ht⟩)
 have cq:∀t,c t=c (q t):=λt=>bx (hc t) (hc1 _ (hq t))
 have hcm:∀t,c t∈closure R.D:=λt=>et.mem_of_tendsto (hc t) (ac λn=>(hs n).m _)
 have short:∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,s<=t->K*(t-s)<=m0/2->∀ᶠ n in atTop,
   ‖Y n t-Y n s‖<=K1*(K*(t-s)+2*e n)/\(ν n).real (Ioc s t)<=K1*(K*(t-s)+2*e n):=by
  intro s hs' t ht hst hle
  filter_upwards[he.eventually_le_const (show 0< m0/4 by positivity)] with n hn
  have:=hK (hs n) hs'.1 hst (m:=K*(t-s)+2*e n) (by linarith) λu hu' v hv'=>by
   have m1:u∈Icc (0:ℝ) 1:=⟨hs'.1.trans hu'.1,hu'.2.trans ht.2⟩
   have m2:v∈Icc (0:ℝ) 1:=⟨hs'.1.trans hv'.1,hv'.2.trans ht.2⟩
   have a1:=hb n u m1;have a2:=hb n v m2
   have a3:=hφ.dist_le_mul u v
   rw[aq,aP] at a3
   have a4:|u-v|<=t-s:=a9.2 ⟨by linarith[hu'.1,hv'.2],by linarith[hu'.2,hv'.1]⟩
   have a5:=ab a4 K.2
   have e1:b n u-b n v=(b n u-φ u)+(φ u-φ v)-(b n v-φ v):=by ring
   rw[e1]
   refine(a8 _ _).trans ?_
   have:=aU (b n u-φ u) (φ u-φ v)
   change(K:ℝ) * |u-v|<=K*(t-s) at a5
   linarith
  exact⟨this.1 t ⟨hst,aJ⟩ s ⟨aJ,hst⟩,this.2⟩
 have limB:∀x:ℝ,Tendsto (λn=>K1*(K*x+2*e n)) atTop (𝓝 (K1*(K*x))):=λx=>by
  have:=((he.const_mul 2).const_add (K*x)).const_mul K1
  simpa using this
 obtain⟨M0,hM0⟩:=R.cpt.exists_bound_of_continuousOn (f:=λz:ℂ=>z) gs.continuousOn
 have hM00:0<=M0:=(ah _).trans (hM0 _ (hcm 0))
 have hlip:∃K',LipschitzWith K' c:=by
  set C:=K1*K+4*M0*K/m0
  have hC0:0<=C:=by positivity
  have key:∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,s<=t->‖c t-c s‖<=C*(t-s):=λs hs' t ht hst=>by
   have hp:0<=t-s:=by linarith
   rcases kv (K*(t-s)) (m0/2) with h1 | h1
   ·have h2:‖c t-c s‖<=K1*(K*(t-s)):=pX (((hc1 t ht).sub (hc1 s hs')).norm) (limB _) ((short s hs' t ht hst h1).mono λn hn=>hn.1)
    have:0<=4*M0*K/m0*(t-s):=by positivity
    simp only[C];linarith
   ·have h2:‖c t-c s‖<=2*M0:=(a8 _ _).trans (by have:=hM0 _ (hcm t);have:=hM0 _ (hcm s);linarith)
    have h3:2*M0<=4*M0*K/m0*(t-s):=by rw[da,df hm0];nlinarith
    have:0<=K1*K*(t-s):=by positivity
    simp only[C];linarith
  refine⟨⟨C,hC0⟩,bN λs t=>?_⟩
  rw[cq s,cq t,aq]
  have h1:‖c (q s)-c (q t)‖<=C * |q s-q t|:=by
   rcases fe (q s) (q t) with h | h
   ·rw[de,abs_sub_comm,al (by linarith)];exact key _ (hq s) _ (hq t) h
   ·rw[al (by linarith)];exact key _ (hq t) _ (hq s) h
  have h2:=hql.dist_le_mul s t
  rw[aP,NNReal.coe_one,bz] at h2
  exact h1.trans (ab h2 hC0)
 obtain⟨K',hK'⟩:=hlip
 have hpa:Pa R c:=⟨⟨K',hK'⟩,hcm,λt ht=>by rw[cq t];congr 1;simp only[q];rw[gL (by linarith),iC ht],
  λt ht=>by rw[cq t];congr 1;simp only[q];rw[eE ht];simp⟩
 have hc0:c 0=y:=by
  refine bx (hc1 0 ⟨aJ,aW⟩) (lQ.2 ?_)
  exact squeeze_zero (λ_=>ah _) h0 he
 refine⟨c,hpa,hc0,hu,?_⟩
 have orth:∀t∈Ioo (0:ℝ) 1,∀{c' φ':ℂ},HasDerivAt c c' t->HasDerivAt φ φ' t->dt c' (c'-φ')=0:=by
  intro t ht c' φ' h1 h2
  have hP:HasDerivAt (λs=>c s-φ s) (c'-φ') t:=h1.sub h2
  have htI:t∈Icc (0:ℝ) 1:=Ioo_subset_Icc_self ht
  have push:∀s∈Icc (0:ℝ) 1,t<=s->Tendsto (λn=>∫u in Ioc t s,nn R (Y n u)∂(ν n)) atTop (𝓝 ((c s-φ s)-(c t-φ t))):=λs hs' hts=>by
   have hbl:∀u∈Icc (0:ℝ) 1,Tendsto (λn=>b n u) atTop (𝓝 (φ u)):=λu hu'=>
    lQ.2 (squeeze_zero (λ_=>ah _) (λn=>hb n u hu') he)
   have h3:=(((hc1 s hs').sub (hc1 t htI)).sub ((hbl s hs').sub (hbl t htI)))
   have h4:(λn=>∫u in Ioc t s,nn R (Y n u)∂(ν n))=λn=>(Y n s-Y n t)-(b n s-b n t):=funext λn=>by rw[(hs n).e t s htI.1 hts];ring
   rw[h4,show(c s-φ s)-(c t-φ t)=(c s-c t)-(φ s-φ t) by ring];exact h3
  rcases R.cl_cases (hcm t) with hD | hF
  ·
   obtain⟨r,hr,hball⟩:=ed.1 R.op _ hD
   obtain⟨η,hη,hcη⟩:=gb.1 hK'.continuous t (r/2) (bF hr)
   set h:=min (η/2) (1-t)
   have hh:0<h:=iR (bF hη) (by linarith[ht.2])
   have hz:∀s∈Ioc t (t+h),(c s-φ s)-(c t-φ t)=0:=λs hs'=>by
    have hs1:s∈Icc (0:ℝ) 1:=⟨by linarith[ht.1,hs'.1],by have:=aI (η/2) (1-t);linarith[hs'.2]⟩
    refine bx (push s hs1 hs'.1.le) (c8.congr' ?_)
    filter_upwards[hu (r/4) (by positivity)] with n hn
    have:ν n (Ioc t s)=0:=eU (λu hu'=>by
     have hu1:u∈Icc (0:ℝ) 1:=⟨by linarith[ht.1,hu'.1],hu'.2.trans hs1.2⟩
     refine⟨hu1.1,hball ?_⟩
     have a1:=hn u hu1
     have a2:=hcη u (by rw[aP,al (by linarith[hu'.1])];have:=aO (η/2) (1-t);linarith[hu'.2,hs'.2])
     rw[aq] at a2
     rw[bV,aq,show Y n u-c t=(Y n u-c u)+(c u-c t) by ring]
     exact(aU _ _).trans_lt (by linarith)) (hs n).z
    rw[mp.2 this];simp
   have hz1:∀w,|dt (c'-φ') w|<=0:=λw=>pn hP hh λs hs'=>by
    beta_reduce
    rw[hz s hs'];simp[dt]
   rw[il];exact abs_nonpos_iff.1 (hz1 c')
  ·
   have hmin:IsLocalMin (λs=>R.ρ (c s)) t:=ac λs=>by change R.ρ (c t)<=R.ρ (c s);rw[R.zero _ hF];exact R.nonneg (hcm s)
   have h3:=hmin.hasDerivAt_eq_zero ((R.diff (c t)).hasFDerivAt.comp_hasDerivAt t h1)
   rw[qI,qE hF,lL] at h3
   have h4:dt c' (nn R (c t))=0:=(mul_eq_zero.1 h3).resolve_left (dI.2 (R.gd_ne hF))
   refine qf (gh hF) h4 ?_
   by_contra hne
   have hpos:0 < |dt (c'-φ') (I*nn R (c t))|:=abs_pos.2 hne
   set A:=|dt (c'-φ') (I*nn R (c t))|
   set ε:=A/(2*(K1*K+1))
   have hε:0<ε:=by positivity
   obtain⟨δ,hδ,hnn⟩:=qy R hε
   obtain⟨η,hη,hcη⟩:=gb.1 hK'.continuous t (δ/2) (bF hδ)
   set h:=min (min (η/2) (1-t)) (m0/(2*(K+1)))
   have hh:0<h:=iR (iR (bF hη) (by linarith[ht.2])) (by positivity)
   have hh1:h<=η/2:=(aO _ _).trans (aO _ _)
   have hh2:h<=1-t:=(aO _ _).trans (aI _ _)
   have hh3:K*h<=m0/2:=by
    have:h<=m0/(2*(K+1)):=aI _ _
    rw[df (by positivity)] at this
    nlinarith[K.2]
   have hfin:A<=ε*(K1*K):=pn hP hh λs hs'=>by
    have hs1:s∈Icc (0:ℝ) 1:=⟨by linarith[ht.1,hs'.1],by linarith[hs'.2]⟩
    have hst:K*(s-t)<=m0/2:=(ab (by linarith[hs'.2]) K.2).trans hh3
    have hT:Tendsto (λn=>|dt (∫u in Ioc t s,nn R (Y n u)∂(ν n)) (I*nn R (c t))|) atTop (𝓝 |dt ((c s-φ s)-(c t-φ t)) (I*nn R (c t))|):=
     ((nD.tendsto _).comp ((push s hs1 hs'.1.le).prodMk_nhds c8)).abs
    have hL:Tendsto (λn=>ε*(K1*(K*(s-t)+2*e n))) atTop (𝓝 (ε*(K1*K)*(s-t))):=by
     have:=(limB (s-t)).const_mul ε
     rwa [show ε*(K1*(K*(s-t)))=ε*(K1*K)*(s-t) by ring] at this
    refine pX hT hL ?_
    filter_upwards[hu (δ/2) (bF hδ),short t htI s hs1 hs'.1.le hst] with n hn1 hn2
    haveI:=(hs n).f
    let ℓ:ℂ →L[ℝ] ℝ:=(I*nn R (c t)).re•reCLM+(I*nn R (c t)).im•imCLM
    have hl:∀a,dt a (I*nn R (c t))=ℓ a:=λa=>by simp only[dt,ℓ,cG,aF,ap,ki,fM];ring
    rw[hl,<-ℓ.integral_comp_comm (gC (hs n).nm.aestronglyMeasurable (λu=>fx R _) t s)]
    have h5:=norm_setIntegral_le_of_norm_le_const_ae' (μ:=ν n) (s:=Ioc t s) (f:=λu=>ℓ (nn R (Y n u))) (C:=ε) (bU _ _ _) (by
     have:=(hs n).wall htI.1 s
     rw[eA bg] at this
     filter_upwards[this] with u hu1 hu2
     obtain⟨hu3,hu4⟩:=hu1 hu2
     have huI:u∈Icc (0:ℝ) 1:=⟨by linarith[ht.1,hu3.1],hu3.2.trans hs1.2⟩
     have a1:=hn1 u huI
     have a2:=hcη u (by rw[aP,al (by linarith[hu3.1])];linarith[hu3.2,hs'.2])
     rw[aq] at a2
     have a3:=hnn _ hu4 _ hF (by
      rw[show Y n u-c t=(Y n u-c u)+(c u-c t) by ring]
      exact(aU _ _).trans (by linarith))
     have a4:dt (nn R (Y n u)) (I*nn R (c t))=dt (nn R (Y n u)-nn R (c t)) (I*nn R (c t)):=by
      rw[jw];have:dt (nn R (c t)) (I*nn R (c t))=0:=by unfold dt;simp;ring
      rw[this,cH]
     rw[<-hl,a4,ad]
     refine(lM _ _).trans ?_
     rw[aw,norm_I,gh hF,bf,bf];exact a3)
    rw[ad] at h5
    exact h5.trans (ab hn2.2 hε.le)
   have h6:ε*(2*(K1*K+1))=A:=by simp only[ε];field_simp
   have h7:0<=ε*(K1*K):=by positivity
   nlinarith
 have hP:LipschitzWith (K'+K) λt=>c t-φ t:=hK'.sub hφ
 unfold en
 rw[<-aX (nE hK') (nE hP)]
 refine lD ?_
 have h1:∀ᵐ t:ℝ,t≠1:=by simp[ae_iff,measure_singleton]
 filter_upwards[hK'.ae_differentiableAt_real,hφ.ae_differentiableAt_real,h1] with t a1 a2 a3 a4
 rw[uIoc_of_le aW] at a4
 have h2:=orth t ⟨a4.1,fd a4.2 a3⟩ a1.hasDerivAt a2.hasDerivAt
 have h3:deriv (λt=>c t-φ t) t=deriv c t-deriv φ t:=(a1.hasDerivAt.sub a2.hasDerivAt).deriv
 rw[h3,<-dz,<-dz,<-dz]
 unfold dt at h2 ⊢
 simp only[gF,fm] at h2 ⊢
 linear_combination 2*h2
def pD (R:Room) (S:Set (ℂ× ℂ)):Prop:=
 ∀z∈S,∀φ:ℝ->ℂ,∀K:ℝ≥0,LipschitzWith K φ->φ 0=0->∀ε > (0:ℝ),∃(b X Y:ℝ->ℂ) (ν₁ ν₂:Measure ℝ),
  Sol R b X ν₁/\Sol R b Y ν₂/\(∀t∈Icc (0:ℝ) 1,‖b t-φ t‖<=ε)/\‖X 0-z.1‖<=ε/\‖Y 0-z.2‖<=ε /\
   ∃z'∈S,‖X 1-z'.1‖<=ε/\‖Y 1-z'.2‖<=ε
lemma mF {S:Set (ℂ× ℂ)} (hcl:IsClosed S) (hst:pD R S) {c:ℝ->ℂ} (hc:Pa R c) (hS:(c 0,c 1)∈S) :
  ∃c',Pa R c'/\(c' 0,c' 1)∈S/\c' 0=c 1/\‖(c' 1-c' 0)-(c 1-c 0)‖^2<=en c-en c':=by
 obtain⟨K,hK⟩:=hc.lip
 set φ:ℝ->ℂ:=λt=>c t-c 0
 have hφ:LipschitzWith K φ:=by have:=hK.sub (LipschitzWith.const (c 0));simpa using this
 have hφ0:φ 0=0:=bR _
 set e:ℕ->ℝ:=λn=>1/((n:ℝ)+1)
 have he0:∀n,0<e n:=λn=>by positivity
 have he:Tendsto e atTop (𝓝 0):=fc
 choose b X Y ν₁ ν₂ s1 s2 hb hX hY z' hz' hX1 hY1 using λn=>hst _ hS φ K hφ hφ0 (e n) (he0 n)
 obtain⟨c',hc',c0,hu,hen⟩:=mM hφ s2 he hb hY
 have triv:Sol R φ c 0:=⟨inferInstance,⟨λx=>by simp⟩,hK.continuous,hc.m,rfl,λs t _ _=>by simp[φ]⟩
 have hXl:∀ε > 0,∀ᶠ n in atTop,‖X n 1-c 1‖<=ε:=λε hε=>by
  obtain⟨δ,hδ,h⟩:=stab R aW hφ.continuous.continuousOn hε
  filter_upwards[he.eventually_le_const hδ] with n hn
  exact h (s1 n) triv (λt ht=>(hb n t ht).trans hn) (λt _=>by rw[bR,eO];exact hδ.le) ((hX n).trans hn) 1 ⟨aW,aJ⟩
 have hin:(c' 0,c' 1)∈S:=by
  refine hcl.mem_of_tendsto (f:=z') (b:=atTop) ?_ (ac hz')
  refine jU.2 λε hε=>?_
  obtain⟨N,hN⟩:=k0.1 ((hXl (ε/4) (by positivity)).and ((hu (ε/4) (by positivity)).and (he.eventually_le_const (show 0<ε/4 by positivity))))
  refine⟨N,λn hn=>?_⟩
  obtain⟨a1,a2,a3⟩:=hN n hn.le
  have a4:=a2 1 ⟨aW,aJ⟩
  have b1:=hX1 n;have b2:=hY1 n
  rw[Prod.dist_eq,max_lt_iff,aq,aq]
  constructor
  ·change ‖(z' n).1-c' 0‖<ε
   rw[c0,show(z' n).1-c 1=(X n 1-c 1)-(X n 1-(z' n).1) by ring]
   exact(a8 _ _).trans_lt (by linarith)
  ·change ‖(z' n).2-c' 1‖<ε
   rw[show(z' n).2-c' 1=(Y n 1-c' 1)-(Y n 1-(z' n).2) by ring]
   exact(a8 _ _).trans_lt (by linarith)
 refine⟨c',hc',hin,c0,?_⟩
 obtain⟨K',hK'⟩:=hc'.lip
 have h1:=qh (hK'.sub hφ)
 have h2:en φ=en c:=by
  unfold en;refine f7 λt _=>?_
  simp only[φ];rw[deriv_sub_const]
 have h3:(c' 1-φ 1)-(c' 0-φ 0)=(c' 1-c' 0)-(c 1-c 0):=by simp only[φ];ring
 beta_reduce at h1
 rw[h3] at h1
 have h4:en (λt=>c' t-φ t)=en c-en c':=by linarith
 rwa [h4] at h1
lemma ctrl {S:Set (ℂ× ℂ)} (hcl:IsClosed S) (hne:S.Nonempty) (hm:∀z∈S,z.1∈closure R.D/\z.2∈closure R.D)
  {r0:ℝ} (hr0:0<r0) (hr:∀z∈S,r0<=‖z.2-z.1‖) (hst:pD R S):False:=by
 let G:Type:={c:ℝ->ℂ // Pa R c/\(c 0,c 1)∈S}
 have hG:Nonempty G:=by
  obtain⟨z,hz⟩:=hne
  obtain⟨c,hc,c0,c1⟩:=rb (hm z hz).1 (hm z hz).2
  exact⟨⟨c,hc,by rw[c0,c1];exact hz⟩⟩
 obtain⟨M0,hM0⟩:=R.cpt.exists_bound_of_continuousOn (f:=λz:ℂ=>z) gs.continuousOn
 obtain⟨N,hN⟩:=eR (4*M0/r0)
 have hM00:0<=M0:=by obtain⟨c⟩:=hG;exact(ah _).trans (hM0 _ (c.2.1.m 0))
 have hNpos:0<(N:ℝ):=dl (by positivity) hN
 rw[dh hr0] at hN
 set η:=r0/(2*N)
 have hη:0<η:=by positivity
 have hbdd:BddBelow (range λc:G=>en c.1):=⟨0,by rintro _ ⟨c,rfl⟩;exact rJ _⟩
 obtain⟨c0,hc0⟩:=exists_lt_of_ciInf_lt (show(⨅ c:G,en c.1)<(⨅ c:G,en c.1)+η^2 by linarith[show 0<η^2 by positivity])
 choose nxt h1 h2 h3 h4 using λc:G=>mF hcl hst c.2.1 c.2.2
 let F:G->G:=λc=>⟨nxt c,h1 c,h2 c⟩
 let s:ℕ->G:=λn=>Nat.rec c0 (λ_ c=>F c) n
 have hs:∀n,(s (n+1)).1=nxt (s n):=λn=>rfl
 have en1:∀n,en (s n).1<=en c0.1:=λn=>by
  induction n with
  | zero=>exact aJ
  | succ n ih=>
   rw[hs];have:=h4 (s n);have:0<=‖(nxt (s n) 1-nxt (s n) 0)-((s n).1 1-(s n).1 0)‖^2:=by positivity
   linarith
 set r:ℕ->ℂ:=λn=>(s n).1 1-(s n).1 0
 have hstep:∀n,‖r (n+1)-r n‖<=η:=λn=>by
  have a:=h4 (s n)
  have b:(⨅ c:G,en c.1)<=en (nxt (s n)):=ciInf_le hbdd (F (s n))
  have c:=en1 n
  exact oP (a.trans (by linarith)) hη.le
 have hdr:∀n,‖r n-r 0‖<=n*η:=λn=>by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[show r (n+1)-r 0=(r (n+1)-r n)+(r n-r 0) by ring]
   refine(aU _ _).trans ?_
   push_cast;linarith[hstep n]
 have hpos:∀n≤N,‖(s n).1 0-(s 0).1 0-n*r 0‖<=n*(r0/2):=λn=>by
  induction n with
  | zero=>intro _;simp
  | succ n ih=>
   intro hn
   have a:(s (n+1)).1 0=(s n).1 1:=h3 (s n)
   have e:(s (n+1)).1 0-(s 0).1 0-((n+1:ℕ):ℂ)*r 0=((s n).1 0-(s 0).1 0-n*r 0)+(r n-r 0):=by rw[a];simp only[r];push_cast;ring
   rw[e]
   refine(aU _ _).trans ?_
   have h5:=ih (by omega)
   have h6:=hdr n
   have h7:(n:ℝ)*η<=r0/2:=by
    have:(n:ℝ)<=N:=by exact_mod_cast (by omega:n<=N)
    calc
     (n:ℝ)*η<=N*η:=af this hη.le
     _=r0/2:=by simp only[η];field_simp
   push_cast;linarith
 have h5:=hpos N aJ
 have h6:r0<=‖r 0‖:=hr _ (s 0).2.2
 have h7:‖(N:ℂ)*r 0‖<=‖(s N).1 0-(s 0).1 0-N*r 0‖+‖(s N).1 0-(s 0).1 0‖:=by
  have:(N:ℂ)*r 0 = -((s N).1 0-(s 0).1 0-N*r 0)+((s N).1 0-(s 0).1 0):=by ring
  conv_lhs=>rw[this]
  refine(aU _ _).trans ?_
  rw[dN]
 have h8:‖(s N).1 0-(s 0).1 0‖<=2*M0:=(a8 _ _).trans (by have:=hM0 _ ((s N).2.1.m 0);have:=hM0 _ ((s 0).2.1.m 0);linarith)
 rw[aw,kW] at h7
 have h9:(N:ℝ)*r0<=N*‖r 0‖:=ab h6 hNpos.le
 linarith
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
section
variable{Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {W X:ℝ≥0->Ω->ℂ} {R:Room}
def Drv (R:Room) (W X:ℝ≥0->Ω->ℂ) (x0:ℂ) (ω:Ω):Prop:=
 X 0 ω=x0/\∃ν,Sol R (λt=>W t.toNNReal ω) (λt=>X t.toNNReal ω) ν
lemma ja {g:ℝ≥0->ℂ} (hg:Continuous g) {a:ℝ} (h:∀q:ℚ≥0,(q:ℝ≥0)<=1->‖g q‖<=a):∀u≤1,‖g u‖<=a:=by
 have h1:=np (g:=λu=>‖g u‖) hg.norm (a:=a) (λq hq=>by rw[abs_norm];exact h q hq)
 exact λu hu=>by have:=h1 u hu;rwa [abs_norm] at this
omit mΩ in
lemma qB {m:MeasurableSpace Ω} {f:Ω->ℝ} (hf:Measurable[m] f) (a:ℝ):MeasurableSet[m] {ω | f ω<=a}:=hf iB
omit mΩ in
lemma nsub {m:MeasurableSpace Ω} {f:Ω->ℂ} (hf:Measurable[m] f) (c:ℂ):Measurable[m] λω=>‖f ω-c‖:=(hf.sub_const c).norm
omit mΩ in
lemma lu_m {m:MeasurableSpace Ω} {f:ℕ->Ω->ℂ} (hf:∀n,Measurable[m] (f n)):Measurable[m] λω=>limUnder atTop λn=>f n ω:=
 (StronglyMeasurable.limUnder λn=>(hf n).stronglyMeasurable).measurable
lemma ga (hW:∀ω,Continuous (W · ω)) {x0:ℂ} (hX:∀ᵐ ω∂μ,Drv R W X x0 ω) (t:ℝ≥0) :
  ∃X':Ω->ℂ,Measurable[Fs W t] X'/\X t=ᵐ[μ]X':=by
 set G:Set Ω:={ω | Drv R W X x0 ω}
 by_cases hne:G.Nonempty
 swap
 ·refine⟨λ_=>0,@b9 _ _ _ (Fs W t) _,?_⟩
  filter_upwards[hX] with ω hω;exact absurd ⟨ω,hω⟩ hne
 let p:Ω->C(Icc (0:ℝ≥0) 1,ℂ):=λω=>⟨λu=>W (u*t) ω,(hW ω).comp (by fun_prop)⟩
 obtain⟨D,hD1,hD2,hD3⟩:=(TopologicalSpace.IsSeparable.of_separableSpace (p '' G)).exists_countable_dense_subset
 have hDne:D.Nonempty:=by
  by_contra hcon
  rw[not_nonempty_iff_eq_empty] at hcon
  rw[hcon,closure_empty] at hD3
  obtain⟨ω,hω⟩:=hne
  exact hD3 ⟨ω,hω,rfl⟩
 obtain⟨e,he⟩:=hD2.exists_eq_range hDne
 have:∀j,∃ω∈G,p ω=e j:=λj=>hD1 (he ▸ mem_range_self j)
 choose ψ hψG hψ using this
 have dens:∀ω∈G,∀ε > (0:ℝ),∃j,∀u≤(1:ℝ≥0),‖W (u*t) ω-W (u*t) (ψ j)‖<=ε:=λω hω ε hε=>by
  obtain⟨y,hy,hd⟩:=Metric.mem_closure_iff.1 (hD3 ⟨ω,hω,rfl⟩) ε hε
  rw[he] at hy;obtain⟨j,rfl⟩:=hy
  refine⟨j,λu hu=>?_⟩
  have:=ContinuousMap.dist_apply_le_dist (f:=p ω) (g:=e j) ⟨u,by simp,hu⟩
  rw[<-hψ j,aq] at this
  exact this.trans (by rw[hψ j];exact hd.le)
 let E:ℕ->ℕ→Set Ω:=λm j=>⋂q:ℚ≥0,{ω | (q:ℝ≥0)<=1->‖W (q*t) ω-W (q*t) (ψ j)‖<=1/((m:ℝ)+1)}
 have hE:∀m j,MeasurableSet[Fs W t] (E m j):=λm j=>by
  refine @gz Ω _ (Fs W t) _ _ λq=>?_
  by_cases hq:(q:ℝ≥0)<=1
  ·simp only[hq,gK]
   have h1:Measurable[Fs W t] (W (q*t)):=lu (aT (by positivity) hq)
   exact qB (nsub h1 _) _
  ·simp only[hq,qb];exact @hI _ (Fs W t)
 have hex:∀m ω,∃j,ω∈E m j∨∀i,ω∉E m i:=λm ω=>by
  by_cases h:∃j,ω∈E m j
  ·obtain⟨j,hj⟩:=h;exact⟨j,Or.inl hj⟩
  ·push Not at h;exact⟨0,Or.inr h⟩
 classical
 let f:ℕ->Ω->ℂ:=λm ω=>X t (ψ (Nat.find (hex m ω)))
 have hf:∀m,Measurable[Fs W t] (f m):=λm=>by
  have h1:Measurable[Fs W t] λω=>Nat.find (hex m ω):=@measurable_find _ (Fs W t) _ _ (hex m) λj=>
   (hE m j).union (by
    have:{ω |∀i,ω∉E m i}=⋂i,(E m i)ᶜ:=by ext;simp
    change MeasurableSet[Fs W t] {ω |∀i,ω∉E m i}
    rw[this];exact @gz Ω _ (Fs W t) _ _ λi=>(hE m i).compl)
  exact(measurable_from_nat (f:=λj=>X t (ψ j))).comp h1
 have hlim:∀ω∈G,Tendsto (λm=>f m ω) atTop (𝓝 (X t ω)):=λω hω=>by
  obtain⟨h0,ν,hs⟩:=hω
  refine jU.2 λε hε=>?_
  have hbc:Continuous λs:ℝ=>W s.toNNReal ω:=(hW ω).comp qi
  obtain⟨δ,hδ,hst⟩:=stab R (T:=t) t.2 hbc.continuousOn (bF hε)
  obtain⟨N,hN⟩:=eR (1/δ)
  refine⟨N,λm hm=>?_⟩
  have hmδ:1/((m:ℝ)+1)<=δ:=by
   rw[fA (by positivity)];rw[dh hδ] at hN
   have:(N:ℝ)<=m:=by exact_mod_cast hm.le
   nlinarith
  obtain⟨j0,hj0⟩:=dens ω ⟨h0,ν,hs⟩ (1/((m:ℝ)+1)) (by positivity)
  have hj:=Nat.find_spec (hex m ω)
  set j:=Nat.find (hex m ω) with hjdef
  have hj1:ω∈E m j:=hj.resolve_right λh=>h j0 (cc.2 λq hq=>hj0 q hq)
  have hj2:∀u≤(1:ℝ≥0),‖W (u*t) ω-W (u*t) (ψ j)‖<=1/((m:ℝ)+1):=
   ja (g:=λu=>W (u*t) ω-W (u*t) (ψ j)) (((hW ω).comp (by fun_prop)).sub ((hW _).comp (by fun_prop))) λq hq=>cc.1 hj1 q hq
  obtain⟨h0',ν',hs'⟩:=hψG j
  have hj3:∀s∈Icc (0:ℝ) t,‖W s.toNNReal (ψ j)-W s.toNNReal ω‖<=δ:=λs hs1=>by
   rw[de]
   rcases kE t 0 with rfl | ht
   ·have h1:s.toNNReal=0:=by rw[Real.toNNReal_eq_zero];exact hs1.2
    have:=hj2 0 (by simp);rw[eC] at this
    rw[h1];exact this.trans hmδ
   ·have:=hj2 (s.toNNReal/t) (div_le_one_of_le₀ (gQ.2 hs1.2) (by positivity))
    rw[bS _ ht] at this
    exact this.trans hmδ
  have h5:=hst hs' hs hj3 (λs _=>by rw[bR,eO];exact hδ.le) (by simp only[Real.toNNReal_zero,h0,h0',bR,eO];exact hδ.le) t ⟨t.2,aJ⟩
  simp only[fa] at h5
  rw[aq];exact h5.trans_lt (by linarith)
 refine⟨λω=>limUnder atTop λm=>f m ω,?_,?_⟩
 ·exact lu_m hf
 ·filter_upwards[hX] with ω hω
  exact(hlim ω hω).limUnder_eq.symm
end
section
variable{Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {W X Y:ℝ≥0->Ω->ℂ} {R:Room}
lemma Sol.addc {b X:ℝ->ℂ} {ν:Measure ℝ} (h:Sol R b X ν) (c:ℂ):Sol R (λt=>b t-c) X ν:=
 ⟨h.f,h.a,h.c,h.m,h.z,λs t hs hst=>by rw[h.e s t hs hst];ring⟩
lemma Drv.at {x0:ℂ} {ω:Ω} (h:Drv R W X x0 ω) (n:ℕ) :
  ∃ν,Sol R (λt=>W (t+n).toNNReal ω-W n ω) (λt=>X (t+n).toNNReal ω) ν:=by
 obtain⟨_,ν,hs⟩:=h
 exact⟨_,(hs.shift (a:=n) (by positivity)).addc _⟩
def FN (h:∀t,Measurable (W t)):Filtration ℕ mΩ:=⟨λn=>Fs W n,λm n hmn=>kh (by exact_mod_cast hmn),λn=>iJ h n⟩
lemma levy (hm:∀t,Measurable (W t)) {G:Set Ω} (hG:MeasurableSet[⨆ n,FN (W:=W) hm n] G) (hG0:μ G≠0) {κ:ℝ} (hκ:0<κ) :
  ∃n:ℕ,∃A,MeasurableSet[Fs W n] A/\μ A≠0/\μ.real (A \ G)<=κ*μ.real A:=by
 have hG':MeasurableSet G:=(iSup_le λn=>(FN hm).le n) _ hG
 have hi:Integrable (G.indicator λ_=>(1:ℝ)) μ:=(ce _).indicator hG'
 have hsm:StronglyMeasurable[⨆ n,FN (W:=W) hm n] (G.indicator λ_=>(1:ℝ)):=stronglyMeasurable_const.indicator hG
 have hl:=hi.tendsto_ae_condExp hsm
 let A:ℕ→Set Ω:=λ(n:ℕ)=>{ω | 1-κ<(μ[G.indicator (λ_=>(1:ℝ))|FN (W:=W) hm n]) ω}
 have hA:∀n:ℕ,MeasurableSet[Fs W n] (A n):=λn=>
  (stronglyMeasurable_condExp (μ:=μ) (m:=FN hm n) (f:=G.indicator λ_=>(1:ℝ))).measurable measurableSet_Ioi
 obtain⟨n,hn⟩:∃n,μ (A n)≠0:=by
  by_contra! hcon
  refine hG0 (qq (t:=⋃n,A n) ?_ (measure_iUnion_null hcon))
  filter_upwards[hl] with ω hω hωG
  have h1:G.indicator (λ_=>(1:ℝ)) ω=1:=bE hωG _
  rw[h1] at hω
  obtain⟨n,hn⟩:=(hω.eventually_const_lt (show 1-κ<1 by linarith)).exists
  exact na.2 ⟨n,hn⟩
 refine⟨n,A n,hA n,hn,?_⟩
 have hAm:=(FN hm).le n _ (hA n)
 have h1:∫ω in A n,(μ[G.indicator (λ_=>(1:ℝ))|FN hm n]) ω∂μ =∫ω in A n,G.indicator (λ_=>(1:ℝ)) ω∂μ:=
  setIntegral_condExp ((FN hm).le n) hi (hA n)
 have h2:∫ω in A n,G.indicator (λ_=>(1:ℝ)) ω∂μ=μ.real (A n∩G):=by rw[setIntegral_indicator hG',bD,ap,bf]
 have h3:(1-κ)*μ.real (A n)<=∫ω in A n,(μ[G.indicator (λ_=>(1:ℝ))|FN hm n]) ω∂μ:=by
  calc
   _ =∫_ in A n,(1-κ)∂μ:=by rw[bD,ap,bX]
   _<=_:=dq (ce _).integrableOn integrable_condExp.integrableOn hAm λω hω=>fy hω
 have h4:=measureReal_inter_add_diff (μ:=μ) (s:=A n) (t:=G) hG'
 rw[h1,h2] at h3
 linarith
def Tu (W:ℝ≥0->Ω->ℂ) (n:ℕ) (φ:ℝ≥0->ℂ) (ε:ℝ):Set Ω:=⋂q:ℚ≥0,{ω | (q:ℝ≥0)<=1->‖(W (n+q) ω-W n ω)-(φ q-φ 0)‖<=ε}
omit mΩ in
lemma Tu_m {m:MeasurableSpace Ω} {n:ℕ} (h:∀t≤(1:ℝ≥0),Measurable[m] λω=>W (n+t) ω-W n ω) (φ:ℝ≥0->ℂ) (ε:ℝ):MeasurableSet[m] (Tu W n φ ε):=by
 refine .iInter λq=>?_
 by_cases hq:(q:ℝ≥0)<=1
 ·simp only[hq,gK];exact qB (nsub (h _ hq) _) _
 ·simp[hq]
variable{x0 y0:ℂ}
def SS (μ:Measure Ω) (R:Room) (W X Y:ℝ≥0->Ω->ℂ) (G:Set Ω):Set (ℂ× ℂ):=
 {z | (z.1∈closure R.D/\z.2∈closure R.D)/\∀η > (0:ℝ),∀κ > (0:ℝ),∃n:ℕ,∃A,MeasurableSet[Fs W n] A/\μ A≠0 /\
  (∀ᵐ ω∂μ,ω∈A->‖X n ω-z.1‖<=η/\‖Y n ω-z.2‖<=η)/\μ.real (A \ G)<=κ*μ.real A}
lemma mj {G:Set Ω} {z:ℕ->ℂ× ℂ} (hz:∀k,(z k).1∈closure R.D/\(z k).2∈closure R.D) {z0:ℂ× ℂ} {s:ℕ->ℕ} (hs:Tendsto (λk=>z (s k)) atTop (𝓝 z0))
  (h:∀η > (0:ℝ),∀κ > (0:ℝ),∀ᶠ k in atTop,∃n:ℕ,∃A,MeasurableSet[Fs W n] A/\μ A≠0 /\
   (∀ᵐ ω∂μ,ω∈A->‖X n ω-(z (s k)).1‖<=η/\‖Y n ω-(z (s k)).2‖<=η)/\μ.real (A \ G)<=κ*μ.real A):z0∈SS μ R W X Y G:=by
 have h1:Tendsto (λk=>(z (s k)).1) atTop (𝓝 z0.1):=(kH.tendsto _).comp hs
 have h2:Tendsto (λk=>(z (s k)).2) atTop (𝓝 z0.2):=(ey.tendsto _).comp hs
 refine⟨⟨et.mem_of_tendsto h1 (ac λk=>(hz _).1),et.mem_of_tendsto h2 (ac λk=>(hz _).2)⟩,λη hη κ hκ=>?_⟩
 obtain⟨k,⟨n,A,a1,a2,a3,a4⟩,h3,h4⟩:=((h (η/2) (bF hη) κ hκ).and ((el.1 h1 (η/2) (bF hη)).and (el.1 h2 (η/2) (bF hη)))).exists
 rw[aq] at h3 h4
 refine⟨n,A,a1,a2,?_,a4⟩
 filter_upwards[a3] with ω hω hA
 obtain⟨b1,b2⟩:=hω hA
 constructor
 ·rw[show X n ω-z0.1=(X n ω-(z (s k)).1)+((z (s k)).1-z0.1) by ring];exact(aU _ _).trans (by linarith)
 ·rw[show Y n ω-z0.2=(Y n ω-(z (s k)).2)+((z (s k)).2-z0.2) by ring];exact(aU _ _).trans (by linarith)
lemma ok (G:Set Ω):IsClosed (SS μ R W X Y G):=by
 refine isClosed_of_closure_subset λz hz=>?_
 obtain⟨u,hu,hl⟩:=pP.1 hz
 exact mj (s:=id) (λk=>(hu k).1) hl λη hη κ hκ=>ac λk=>(hu k).2 η hη κ hκ
lemma gv:Tendsto (λk:ℕ=>1/((k:ℝ)+1)) atTop (𝓝 0):=fc
lemma kb (R:Room):IsCompact (closure R.D ×ˢ closure R.D):=R.cpt.prod R.cpt
lemma oK {X:ℝ≥0->Ω->ℂ} {x0:ℂ} (h:∀ᵐ ω∂μ,Drv R W X x0 ω) (t:ℝ≥0):∀ᵐ ω∂μ,X t ω∈closure R.D:=by
 filter_upwards[h] with ω hω;obtain⟨_,ν,hs⟩:=hω
 have:=hs.m t;simpa using this
lemma cut (hm:∀t,Measurable (W t)) (hc:∀ω,Continuous (W · ω)) (hX:∀ᵐ ω∂μ,Drv R W X x0 ω) (hY:∀ᵐ ω∂μ,Drv R W Y y0 ω)
  (G:Set Ω) {η:ℝ} (hη:0<η):∃θ > (0:ℝ),∀κ > (0:ℝ),∀n:ℕ,∀A,MeasurableSet[Fs W n] A->μ A≠0->μ.real (A \ G)<=θ*κ*μ.real A ->
   ∃z:ℂ× ℂ,(z.1∈closure R.D/\z.2∈closure R.D)/\∃A'⊆A,MeasurableSet[Fs W n] A'/\μ A'≠0 /\
   (∀ᵐ ω∂μ,ω∈A'->‖X n ω-z.1‖<=η/\‖Y n ω-z.2‖<=η)/\μ.real (A' \ G)<=κ*μ.real A':=by
 obtain⟨t,ht1,ht2,hcov⟩:=(kb R).elim_finite_subcover_image (b:=closure R.D ×ˢ closure R.D) (c:=λz=>Metric.ball z η) (λ_ _=>bt)
  (λz hz=>dX.2 ⟨z,hz,bO hη⟩)
 refine⟨1/((ht2.toFinset.card:ℝ)+1),by positivity,λκ hκ n A a1 a2 a3=>?_⟩
 obtain⟨X',x1,x2⟩:=ga hc hX (n:ℝ≥0)
 obtain⟨Y',y1,y2⟩:=ga hc hY (n:ℝ≥0)
 let A':ℂ× ℂ→Set Ω:=λz=>A∩(λω=>(X' ω,Y' ω)) ⁻¹' Metric.ball z η
 have hA':∀z,MeasurableSet[Fs W n] (A' z):=λz=>a1.inter ((x1.prodMk y1) measurableSet_ball)
 have hsub:A≤ᵐ[μ](⋃z∈ht2.toFinset,A' z:Set Ω):=by
  filter_upwards[oK hX n,oK hY n,x2,y2] with ω h1 h2 h3 h4 hA
  obtain⟨z,hz,hz2⟩:=dX.1 (hcov (show(X' ω,Y' ω)∈_ from⟨by rw[<-h3];exact h1,by rw[<-h4];exact h2⟩))
  exact dX.2 ⟨z,ht2.mem_toFinset.2 hz,hA,hz2⟩
 obtain⟨z,hz,hlt⟩:∃z∈ht2.toFinset,μ.real (A' z \ G)<κ*μ.real (A' z):=by
  by_contra! hcon
  have h1:=Finset.sum_le_sum hcon
  have h2:∑z∈ht2.toFinset,μ.real (A' z \ G)<=ht2.toFinset.card*μ.real (A \ G):=by rw[<-nsmul_eq_mul];exact Finset.sum_le_card_nsmul _ _ _ λz _=>dd (diff_subset_diff_left au)
  have h3:μ.real A<=∑z∈ht2.toFinset,μ.real (A' z):=by
   have h4:μ.real A<=μ.real (⋃z∈ht2.toFinset,A' z):=ld (cY _ _) (jV hsub)
   exact h4.trans (measureReal_biUnion_finset_le _ _)
  rw[<-ic] at h1
  have h5:0<μ.real A:=fL a2 (cY _ _)
  set c:ℝ:=(ht2.toFinset.card:ℝ)
  have hc0:0<=c:=by positivity
  have h6:κ*μ.real A<=c*(1/(c+1)*κ*μ.real A):=(ab h3 hκ.le).trans (h1.trans (h2.trans (ab a3 hc0)))
  have h7:c*(1/(c+1)*κ*μ.real A)=κ*μ.real A*(c/(c+1)):=by field_simp
  rw[h7] at h6
  have h8:c/(c+1)<1:=(div_lt_one (by positivity)).2 (by linarith)
  nlinarith[iA hκ h5]
 have hzc:=ht1 (ht2.mem_toFinset.1 hz)
 refine⟨z,⟨hzc.1,hzc.2⟩,A' z,au,hA' z,λh0=>?_,?_,hlt.le⟩
 ·have h9:μ.real (A' z)=0:=by rw[gJ,h0];rfl
  rw[h9,cx] at hlt
  exact absurd hlt (iO.2 dK)
 ·filter_upwards[x2,y2] with ω h3 h4 hA
  have h5:=hA.2
  rw[eg,bV,Prod.dist_eq,max_lt_iff,aq,aq] at h5
  rw[h3,h4];exact⟨h5.1.le,h5.2.le⟩
lemma oB {G:Set Ω} (P:ℕ->ℕ→Set Ω->Prop) (h:∀k:ℕ,∃z:ℂ× ℂ,(z.1∈closure R.D/\z.2∈closure R.D)/\∃n:ℕ,∃A,MeasurableSet[Fs W n] A/\μ A≠0 /\
   (∀ᵐ ω∂μ,ω∈A->‖X n ω-z.1‖<=1/((k:ℝ)+1)/\‖Y n ω-z.2‖<=1/((k:ℝ)+1))/\μ.real (A \ G)<=1/((k:ℝ)+1)*μ.real A/\P k n A) :
  ∃z0∈SS μ R W X Y G,∀ε > (0:ℝ),∃(k n:ℕ) (A:Set Ω),μ A≠0/\(∀ᵐ ω∂μ,ω∈A->‖X n ω-z0.1‖<=ε/\‖Y n ω-z0.2‖<=ε)/\P k n A:=by
 choose z hz n A a1 a2 a3 a4 a5 using h
 obtain⟨z0,_,s,hs,hl⟩:=(kb R).tendsto_subseq (x:=z) λk=>hz k
 refine⟨z0,mj hz hl λη hη κ hκ=>?_,λε hε=>?_⟩
 ·filter_upwards[(gv.comp hs.tendsto_atTop).eventually_le_const hη,(gv.comp hs.tendsto_atTop).eventually_le_const hκ] with k h1 h2
  refine⟨n (s k),A (s k),a1 _,a2 _,?_,(a4 _).trans (af h2 dK)⟩
  filter_upwards[a3 (s k)] with ω hω hA
  exact⟨(hω hA).1.trans h1,(hω hA).2.trans h1⟩
 ·obtain⟨k,h1,h2⟩:=(((gv.comp hs.tendsto_atTop).eventually_le_const (bF hε)).and (el.1 hl (ε/2) (bF hε))).exists
  rw[Prod.dist_eq,max_lt_iff,aq,aq] at h2
  refine⟨s k,n (s k),A (s k),a2 _,?_,a5 _⟩
  filter_upwards[a3 (s k)] with ω hω hA
  obtain⟨b1,b2⟩:=hω hA
  have h3:1/(((s k:ℕ):ℝ)+1)<=ε/2:=h1
  constructor
  ·rw[show X (n (s k)) ω-z0.1=(X (n (s k)) ω-(z (s k)).1)+((z (s k)).1-z0.1) by ring];exact(aU _ _).trans (by have:=h2.1;simp only[Function.comp] at this;linarith)
  ·rw[show Y (n (s k)) ω-z0.2=(Y (n (s k)) ω-(z (s k)).2)+((z (s k)).2-z0.2) by ring];exact(aU _ _).trans (by have:=h2.2;simp only[Function.comp] at this;linarith)
lemma mh (hm:∀t,Measurable (W t)) (hc:∀ω,Continuous (W · ω)) (hX:∀ᵐ ω∂μ,Drv R W X x0 ω) (hY:∀ᵐ ω∂μ,Drv R W Y y0 ω)
  {G:Set Ω} (hG:MeasurableSet[⨆ n,FN (W:=W) hm n] G) (hG0:μ G≠0):(SS μ R W X Y G).Nonempty:=by
 obtain⟨z0,h,_⟩:=oB (μ:=μ) (R:=R) (W:=W) (X:=X) (Y:=Y) (G:=G) (λ_ _ _=>True) λk=>by
  obtain⟨θ,hθ,hcut⟩:=cut hm hc hX hY G (η:=1/((k:ℝ)+1)) (by positivity)
  obtain⟨n,A,a1,a2,a3⟩:=levy (μ:=μ) hm hG hG0 (κ:=θ*(1/((k:ℝ)+1))) (by positivity)
  obtain⟨z,hz,A',_,b1,b2,b3,b4⟩:=hcut (1/((k:ℝ)+1)) (by positivity) n A a1 a2 a3
  exact⟨z,hz,n,A',b1,b2,b3,b4,trivial⟩
 exact⟨z0,h⟩
lemma qX {W W':ℝ≥0->Ω->ℂ} (h:PB μ W) (h':PB μ W'):μ.map (λω t=>W t ω)=μ.map (λω t=>W' t ω):=by
 have g2:Measurable λp:(ℝ≥0->ℝ)×(ℝ≥0->ℝ)=>λt=>(⟨p.1 t,p.2 t⟩:ℂ):=by
  refine aC _ λt=>?_
  exact Complex.measurableEquivRealProd.symm.measurable.comp (by fun_prop:Measurable λp:(ℝ≥0->ℝ)×(ℝ≥0->ℝ)=>(p.1 t,p.2 t))
 have key:∀{V:ℝ≥0->Ω->ℂ},PB μ V->μ.map (λω t=>V t ω)=((μ.map λω t=>(V t ω).re).prod (μ.map λω t=>(V t ω).im)).map λp=>λt=>(⟨p.1 t,p.2 t⟩:ℂ):=λ{V} h=>by
  have mr:Measurable λω t=>(V t ω).re:=aC _ λt=>bn.comp (h.m t)
  have mi:Measurable λω t=>(V t ω).im:=aC _ λt=>bo.comp (h.m t)
  rw[<-(bl mr.aemeasurable mi.aemeasurable).1 h.ind,Measure.map_map g2 (mr.prodMk mi)];rfl
 rw[key h,key h',mN h.r h'.r (λt=>bn.comp (h.m t)) (λt=>bn.comp (h'.m t)),
  mN h.i h'.i (λt=>bo.comp (h.m t)) (λt=>bo.comp (h'.m t))]
def Tset (φ:ℝ≥0->ℂ) (ε:ℝ):Set (ℝ≥0->ℂ):=⋂q:ℚ≥0,{f | (q:ℝ≥0)<=1->‖f q-(φ q-φ 0)‖<=ε}
lemma rq (φ:ℝ≥0->ℂ) (ε:ℝ):MeasurableSet (Tset φ ε):=by
 refine .iInter λq=>?_
 by_cases hq:(q:ℝ≥0)<=1
 ·simp only[hq,gK];exact dJ (by fun_prop) b9
 ·simp[hq]
lemma rp (h:PB μ W) (n:ℕ) (φ:ℝ≥0->ℂ) (ε:ℝ):μ (Tu W n φ ε)=μ (Tu W 0 φ ε):=by
 have e:∀n:ℕ,μ (Tu W n φ ε)=μ.map (λω t=>W (n+t) ω-W n ω) (Tset φ ε):=λn=>by rw[ix (aC _ (h.shift n).m) (rq φ ε)];congr 1;unfold Tu Tset;rw[preimage_iInter];rfl
 rw[e,e,qX (h.shift n) (h.shift (0:ℕ))]
lemma ro (h:PB μ W) {φ:ℝ≥0->ℂ} {K:ℝ≥0} (hφ:LipschitzWith K φ) {ε:ℝ} (hε:0<ε):μ (Tu W 0 φ ε)≠0:=by
 obtain⟨A,_,h2,h3⟩:=h.support (0:ℕ) hφ hε
 exact λh0=>h2 (eU (show A⊆Tu W 0 φ ε from λω hω=>cc.2 λq hq=>h3 ω hω q hq) h0)
lemma ov (h:PB μ W) (hX:∀ᵐ ω∂μ,Drv R W X x0 ω) (hY:∀ᵐ ω∂μ,Drv R W Y y0 ω) (G:Set Ω):pD R (SS μ R W X Y G):=by
 intro z hz φ K hφ hφ0 ε hε
 set φ':ℝ≥0->ℂ:=λt=>φ t
 have hφ':LipschitzWith K φ':=by have:=hφ.comp (NNReal.isometry_coe.lipschitz);rw[bf] at this;exact this
 set c:=μ.real (Tu W 0 φ' ε)
 have hc:0<c:=fL (ro h hφ' hε) (cY _ _)
 obtain⟨z0,h0,h1⟩:=oB (μ:=μ) (R:=R) (W:=W) (X:=X) (Y:=Y) (G:=G)
  (λ_ n A=>∃m:ℕ,n=m+1/\∀ᵐ ω∂μ,ω∈A->ω∈Tu W m φ' ε/\‖X m ω-z.1‖<=ε/\‖Y m ω-z.2‖<=ε) λk=>by
  obtain⟨θ,hθ,hcut⟩:=cut h.m h.c hX hY G (η:=1/((k:ℝ)+1)) (by positivity)
  obtain⟨m,A,a1,a2,a3,a4⟩:=hz.2 ε hε (c*(θ*(1/((k:ℝ)+1)))) (by positivity)
  have t1:MeasurableSet[Fu W m] (Tu W m φ' ε):=Tu_m (λt _=>nR _ _) _ _
  have t2:MeasurableSet[Fs W (m+1:ℕ)] (Tu W m φ' ε):=Tu_m (λt ht=>by
   have e1:Measurable[Fs W (m+1:ℕ)] (W (m+t)):=lu (by push_cast;gcongr)
   have e2:Measurable[Fs W (m+1:ℕ)] (W m):=lu (by push_cast;simp)
   exact e1.sub e2) _ _
  have t3:μ.real (A∩Tu W m φ' ε)=c*μ.real A:=by
   have:=(Indep_iff _ _ _).1 (h.indep m) _ _ a1 t1
   rw[gJ,this,rp h m,ENNReal.toReal_mul,bX];rfl
  have a5:0<μ.real A:=fL a2 (cY _ _)
  obtain⟨z1,hz1,A',b0,b1,b2,b3,b4⟩:=hcut (1/((k:ℝ)+1)) (by positivity) (m+1) (A∩Tu W m φ' ε)
   ((kh (by push_cast;simp) _ a1).inter t2)
   (λh0=>by
    have:μ.real (A∩Tu W m φ' ε)=0:=by rw[gJ,h0];rfl
    rw[t3] at this;exact(iA hc a5).ne' this)
   (by rw[t3];exact(dd (diff_subset_diff_left au)).trans (a4.trans (cO (by ring))))
  refine⟨z1,hz1,m+1,A',b1,b2,b3,b4,m,rfl,?_⟩
  filter_upwards[a3] with ω hω hA
  exact⟨(b0 hA).2,hω (b0 hA).1⟩
 obtain⟨k,n,A,a1,a2,m,rfl,a3⟩:=h1 ε hε
 obtain⟨ω,hωA,d1,d2,d3,d4⟩:∃ω,ω∈A/\Drv R W X x0 ω/\Drv R W Y y0 ω/\(‖X (m+1:ℕ) ω-z0.1‖<=ε/\‖Y (m+1:ℕ) ω-z0.2‖<=ε) /\
   (ω∈Tu W m φ' ε/\‖X m ω-z.1‖<=ε/\‖Y m ω-z.2‖<=ε):=by
  by_contra! hcon
  refine a1 (qq (t:=∅) ?_ measure_empty)
  filter_upwards[hX,hY,a2,a3] with ω h1 h2 h3 h4 h5
  exact absurd (h4 h5).2.2 (kr.2 (hcon ω h5 h1 h2 (h3 h5) (h4 h5).1 (h4 h5).2.1))
 obtain⟨ν₁,s1⟩:=d1.at m
 obtain⟨ν₂,s2⟩:=d2.at m
 have hu:∀u≤(1:ℝ≥0),‖(W (m+u) ω-W m ω)-(φ' u-φ' 0)‖<=ε:=
  ja (g:=λu=>(W (m+u) ω-W m ω)-(φ' u-φ' 0)) ((((h.c ω).comp (by fun_prop)).sub ai).sub (hφ'.continuous.sub ai)) λq hq=>cc.1 d4.1 q hq
 have e0:((0:ℝ)+(m:ℝ)).toNNReal=m:=by rw[eo];exact jT m
 have e1:((1:ℝ)+(m:ℝ)).toNNReal=(m+1:ℕ):=by rw[show(1:ℝ)+m=((m+1:ℕ):ℝ) by push_cast;ring];exact jT _
 refine⟨_,_,_,ν₁,ν₂,s1,s2,λt ht=>?_,?_,?_,z0,h0,?_,?_⟩
 ·have:=hu t.toNNReal (gQ.2 ht.2)
  have e3:(t+(m:ℝ)).toNNReal=m+t.toNNReal:=by rw[Real.toNNReal_add ht.1 (by positivity),add_comm];congr 1;exact jT m
  have e4:φ' t.toNNReal=φ t:=by simp only[φ',ml t ht.1]
  have e5:φ' 0=0:=by simpa[φ'] using hφ0
  rw[e4,e5,cH] at this
  simp only[e3];exact this
 ·simp only[e0];exact d4.2.1
 ·simp only[e0];exact d4.2.2
 ·simp only[e1];exact d3.1
 ·simp only[e1];exact d3.2
omit mΩ in
lemma nsub2 {m:MeasurableSpace Ω} {f g:Ω->ℂ} (hf:Measurable[m] f) (hg:Measurable[m] g):Measurable[m] λω=>‖f ω-g ω‖:=(hf.sub hg).norm
lemma meet (h:PB μ W) (hX:∀ᵐ ω∂μ,Drv R W X x0 ω) (hY:∀ᵐ ω∂μ,Drv R W Y y0 ω) {r0:ℝ} (hr0:0<r0) :
  ∀ᵐ ω∂μ,∃n:ℕ,‖Y n ω-X n ω‖<r0:=by
 choose X' x1 x2 using λn:ℕ=>ga h.c hX (n:ℝ≥0)
 choose Y' y1 y2 using λn:ℕ=>ga h.c hY (n:ℝ≥0)
 set G:Set Ω:=⋂n,{ω | r0<=‖Y' n ω-X' n ω‖}
 have hG:MeasurableSet[⨆ n,FN (W:=W) h.m n] G:=.iInter λn=>by
  have:MeasurableSet[Fs W n] {ω | r0<=‖Y' n ω-X' n ω‖}:=nsub2 (y1 n) (x1 n) measurableSet_Ici
  exact le_iSup (λn=>FN (W:=W) h.m n) n _ this
 by_cases hG0:μ G=0
 ·filter_upwards[dY.1 hG0,jn.2 x2,jn.2 y2] with ω h1 h2 h3
  by_contra! hcon
  exact h1 (cc.2 λn=>by rw[gm,<-h2,<-h3];exact hcon n)
 exfalso
 refine ctrl (ok G) (mh h.m h.c hX hY hG hG0) (λz hz=>hz.1) hr0 (λz hz=>?_) (ov h hX hY G)
 refine es λη hη=>?_
 obtain⟨n,A,a1,a2,a3,a4⟩:=hz.2 (η/2) (bF hη) (1/2) (by norm_num)
 have a5:0<μ.real A:=fL a2 (cY _ _)
 by_contra! hcon
 have h1:A≤ᵐ[μ](A \ G:Set Ω):=by
  filter_upwards[a3,x2 n,y2 n] with ω h1 h2 h3 hA
  refine⟨hA,λhωG=>?_⟩
  have h4:r0<=‖Y' n ω-X' n ω‖:=cc.1 hωG n
  rw[<-h2,<-h3] at h4
  obtain⟨b1,b2⟩:=h1 hA
  have h5:‖Y n ω-X n ω‖<=‖Y n ω-z.2‖+‖z.2-z.1‖+‖X n ω-z.1‖:=by
   rw[show Y n ω-X n ω=(Y n ω-z.2)+(z.2-z.1)-(X n ω-z.1) by ring]
   exact(a8 _ _).trans (by gcongr;exact aU _ _)
  linarith
 have h2:μ.real A<=μ.real (A \ G):=ld (cY _ _) (jV h1)
 linarith
end
end
section
open Complex Metric Set MeasureTheory Real InnerProductSpace Filter Topology ComplexConjugate Laplacian
open scoped ContDiff NNReal
section
variable{R:Room}
abbrev Da (U:ℂ× ℂ->ℝ) (z:ℂ× ℂ):ℂ× ℂ →L[ℝ] ℝ:=fderiv ℝ U z
abbrev Db (U:ℂ× ℂ->ℝ) (z:ℂ× ℂ):ℂ× ℂ →L[ℝ] ℂ× ℂ →L[ℝ] ℝ:=fderiv ℝ (fderiv ℝ U) z
lemma pT {U:ℂ× ℂ->ℝ} {z v:ℂ× ℂ} {η:ℝ} (hU:∀u∈Icc (0:ℝ) 1,ContDiffAt ℝ 2 U (z+u•v)) (hη:∀u∈Icc (0:ℝ) 1,‖Db U (z+u•v)-Db U z‖<=η) :
  U (z+v)<=U z+Da U z v+(Db U z v v+η*‖v‖^2)/2:=by
 set M:=Db U z v v+η*‖v‖^2
 have hl:∀t:ℝ,HasDerivAt (λt:ℝ=>z+t•v) v t:=λt=>by simpa using((bu t).smul_const v).const_add z
 have d1:∀u∈Icc (0:ℝ) 1,HasDerivAt (λt:ℝ=>U (z+t•v)) (Da U (z+u•v) v) u:=λu hu=>
  ((hU u hu).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u (hl u)
 have d2:∀u∈Icc (0:ℝ) 1,HasDerivAt (λt:ℝ=>Da U (z+t•v) v) (Db U (z+u•v) v v) u:=λu hu=>by
  have h1:ContDiffAt ℝ 1 (fderiv ℝ U) (z+u•v):=(hU u hu).fderiv_right (by norm_num)
  have h3:=(h1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u (hl u)
  simpa using h3.clm_apply (fq u v)
 have hM:∀u∈Icc (0:ℝ) 1,Db U (z+u•v) v v<=M:=λu hu=>by
  have h1:(Db U (z+u•v)-Db U z) v v<=η*‖v‖^2:=by
   refine(aD _).trans ?_
   rw[<-ad]
   refine(mA _ v v).trans ?_
   rw[eP,<-sq];exact af (hη u hu) (ao _)
  have h2:(Db U (z+u•v)-Db U z) v v=Db U (z+u•v) v v-Db U z v v:=rfl
  simp only[M];linarith
 have e1:∀u∈Icc (0:ℝ) 1,HasDerivAt (λt:ℝ=>Da U (z+t•v) v-t*M) (Db U (z+u•v) v v-M) u:=λu hu=>by exact((d2 u hu).fun_sub ((hasDerivAt_id' u).mul_const M)).congr_deriv (by ring)
 have a1:AntitoneOn (λt:ℝ=>Da U (z+t•v) v-t*M) (Icc 0 1):=gZ (po _ _)
  (λu hu=>(e1 u hu).continuousAt.continuousWithinAt) (λu hu=>(e1 u (bY hu)).differentiableAt.differentiableWithinAt)
  (λu hu=>by rw[(e1 u (bY hu)).deriv];linarith[hM u (bY hu)])
 have e2:∀u∈Icc (0:ℝ) 1,HasDerivAt (λt:ℝ=>U (z+t•v)-t*Da U z v-t^2/2*M) (Da U (z+u•v) v-Da U z v-u*M) u:=λu hu=>by
  have h5:=((d1 u hu).sub ((bu u).mul_const (Da U z v))).sub ((((bu u).pow 2).div_const 2).mul_const M)
  refine h5.congr_deriv ?_
  simp
 have a2:AntitoneOn (λt:ℝ=>U (z+t•v)-t*Da U z v-t^2/2*M) (Icc 0 1):=gZ (po _ _)
  (λu hu=>(e2 u hu).continuousAt.continuousWithinAt) (λu hu=>(e2 u (bY hu)).differentiableAt.differentiableWithinAt)
  (λu hu=>by
   rw[(e2 u (bY hu)).deriv]
   have h6:=a1 (left_mem_Icc.2 aW) (bY hu) (bY hu).1
   simp only[dH,bG,eC,cH] at h6;linarith)
 have h7:=a2 (left_mem_Icc.2 aW) (right_mem_Icc.2 aW) aW
 simp only[dH,bG,eC,cH,one_smul,bz,dW,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div] at h7
 linarith
lemma mJ {α:Type*} [TopologicalSpace α] {K:Set α} (hK:IsCompact K) {f:α->ℝ} (hf:ContinuousOn f K) (h:∀x∈K,f x<0):∃c > (0:ℝ),∀x∈K,f x<=-c:=by
 rcases K.eq_empty_or_nonempty with rfl | hne
 ·exact⟨1,eX,λ_ h=>absurd h (notMem_empty _)⟩
 ·obtain⟨x0,h0,hm⟩:=hK.exists_isMaxOn hne hf
  exact⟨-f x0,by linarith[h x0 h0],λx hx=>by rw[os];exact hm hx⟩
def KK (R:Room) (a b:ℝ):Set (ℂ× ℂ):={z | (z.1∈closure R.D/\z.2∈closure R.D)/\a<=‖z.2-z.1‖/\‖z.2-z.1‖<=b}
lemma kT (R:Room) (a b:ℝ):IsCompact (KK R a b):=by
 have h1:IsClosed {z:ℂ× ℂ | a<=‖z.2-z.1‖/\‖z.2-z.1‖<=b}:=
  (ea (f:=λ_:ℂ× ℂ=>a) (g:=λz=>‖z.2-z.1‖) ai (by fun_prop)).inter (ea (f:=λz:ℂ× ℂ=>‖z.2-z.1‖) (g:=λ_=>b) (by fun_prop) ai)
 exact(kb R).inter_right h1
def Qu (U:ℂ× ℂ->ℝ) (η:ℝ) (z:ℂ× ℂ) (d:ℂ):ℝ:=Da U z (d,d)+Db U z (d,d) (d,d)/2+η*‖d‖^2
lemma lV {U:ℂ× ℂ->ℝ} {b X:ℝ->ℂ} {ν:Measure ℝ} (h:Sol R b X ν) (T:ℂ →L[ℝ] ℝ) {s t c:ℝ} (hs:0<=s) (hT:∀u∈Ioc s t,X u∈frontier R.D->T (nn R (X u))<=-c) :
  T (∫u in Ioc s t,nn R (X u)∂ν)<=-(c*ν.real (Ioc s t)):=by
 haveI:=h.f;haveI:=h.a
 have hfin:IsFiniteMeasure (ν.restrict (Ioc s t)):=⟨by rw[bJ];exact bU ν s t⟩
 have hi:Integrable (λu=>nn R (X u)) (ν.restrict (Ioc s t)):=kg h.nm.aestronglyMeasurable 1 (ac λu=>fx R _)
 rw[<-T.integral_comp_comm hi]
 have h1:∫u in Ioc s t,T (nn R (X u))∂ν<=∫_ in Ioc s t,-c∂ν:=jm (T.integrable_comp hi) (ce _) (by
  filter_upwards[h.wall hs t] with u hu;exact hT u hu.1 hu.2)
 refine h1.trans (cO ?_)
 rw[bD,ap];ring
lemma pl {A' A:ℂ× ℂ →L[ℝ] ℝ} {c:ℝ} (hc:0<c) (h:‖A'-A‖<=c/2) {e:ℂ× ℂ} (he:‖e‖<=1) (h1:A' e<=-c):A e<=-(c/2):=by
 have e6:|(A'-A) e|<=c/2:=by
  rw[<-ad]
  exact(eF _ _).trans ((aV h he (ah _) (by positivity)).trans (by rw[bf]))
 have e7:=(a9.1 e6).1
 rw[ContinuousLinearMap.sub_apply] at e7
 linarith
lemma p9 (A:ℂ× ℂ →L[ℝ] ℝ) (B:ℂ× ℂ →L[ℝ] ℂ× ℂ →L[ℝ] ℝ) {C c η K m n1 n2:ℝ} {d p1 p2:ℂ} (hC0:0<=C) (hη:0<=η) (hm:0<=m) (hK:0<=K) (n1p:0<=n1) (n2p:0<=n2)
  (hB:‖B‖<=C) (hdn:‖d‖<=m) (hpn:‖((p1,p2):ℂ× ℂ)‖<=n1+n2) (hN:n1+n2<=2*K*m) (m3:m*(C*(1+K)+2*η*K)<=c/2)
  (P1:A (p1,0)<=-(c/2*n1)) (P2:A (0,p2)<=-(c/2*n2)) :
  A ((d,d)+(p1,p2))+(B ((d,d)+(p1,p2)) ((d,d)+(p1,p2))+η*‖((d,d):ℂ× ℂ)+(p1,p2)‖^2)/2<=A (d,d)+B (d,d) (d,d)/2+η*‖d‖^2:=by
 have F1:A ((d,d)+(p1,p2))=A (d,d)+A (p1,0)+A (0,p2):=by rw[d8,add_assoc,<-d8 A (p1,0)];simp
 have hdd:‖((d,d):ℂ× ℂ)‖=‖d‖:=by rw[di];exact max_self _
 generalize ((p1,p2):ℂ× ℂ)=P at *
 have hN':n1+n2=n1+n2:=rfl
 generalize hNe:n1+n2=N at *
 have hN0:0<=N:=by rw[<-hNe];positivity
 have bb:∀x y:ℂ× ℂ,B x y<=C*‖x‖*‖y‖:=λx y=>by
  refine(aD _).trans ?_
  rw[<-ad]
  exact(mA _ x y).trans (by gcongr)
 have F2:B ((d,d)+P) ((d,d)+P)=B (d,d) (d,d)+B (d,d) P+B P (d,d)+B P P:=by simp only[d8,nT];ring
 have G1:B (d,d) P<=C*m*N:=(bb _ _).trans (by rw[hdd];gcongr)
 have G2:B P (d,d)<=C*N*m:=(bb _ _).trans (by rw[hdd];gcongr)
 have G3:B P P<=C*N*(2*K*m):=(bb _ _).trans (by gcongr;exact hpn.trans hN)
 have G4:‖((d,d):ℂ× ℂ)+P‖^2<=2*‖d‖^2+2*(N*(2*K*m)):=by
  have h5:‖((d,d):ℂ× ℂ)+P‖<=‖d‖+N:=(aU _ _).trans (by rw[hdd];gcongr)
  have h6:N^2<=N*(2*K*m):=by rw[sq];exact ab hN hN0
  have h7:‖((d,d):ℂ× ℂ)+P‖^2<=(‖d‖+N)^2:=aG (ah _) h5 2
  nlinarith[ao (‖d‖-N)]
 have G5:=af m3 hN0
 have G6:=ab G4 hη
 rw[F1,F2]
 have e8:c/2*N=c/2*n1+c/2*n2:=by rw[<-hNe];ring
 have e9:η*(2*‖d‖^2+2*(N*(2*K*m)))=2*(η*‖d‖^2)+2*(m*(2*η*K)*N):=by ring
 have e10:m*(C*(1+K)+2*η*K)*N=C*m*N+C*N*(K*m)+m*(2*η*K)*N:=by ring
 have e11:C*N*(2*K*m)=2*(C*N*(K*m)):=by ring
 have e12:C*N*m=C*m*N:=by ring
 linarith
lemma Ly.step {U:ℂ× ℂ->ℝ} {p R0 c1 c2:ℝ} (L:Ly R U p R0 c1 c2) {a R1:ℝ} (ha:0<a) (hR1:R1<R0) :
  ∃η > (0:ℝ),∃m > (0:ℝ),∃C≥(0:ℝ),(∀z∈KK R a R1,‖Da U z‖<=C/\‖Db U z‖<=C/\(Db U z (1,1) (1,1)+Db U z (I,I) (I,I))/2+2*η<=0) /\
   ∀{b X Y:ℝ->ℂ} {ν₁ ν₂:Measure ℝ},Sol R b X ν₁→Sol R b Y ν₂->∀{s t:ℝ},0<=s->s<=t->(∀u∈Icc s t,∀v∈Icc s t,‖b u-b v‖<=m) ->
    (X s,Y s)∈KK R a R1->U (X t,Y t)<=U (X s,Y s)+Qu U η (X s,Y s) (b t-b s)/\∀u∈Icc s t,a/2<=‖Y u-X u‖/\‖Y u-X u‖<=R0:=by
 obtain⟨M0,hM0⟩:=R.cpt.exists_bound_of_continuousOn (f:=λz:ℂ=>z) gs.continuousOn
 set Kf:Set (ℂ× ℂ):=closedBall 0 (M0+a)∩{z | a/4<=‖z.2-z.1‖}
 have hKf:IsCompact Kf:=(eL _ _).inter_right (ea ai (by fun_prop))
 have off:∀{z:ℂ× ℂ},a/4<=‖z.2-z.1‖->z.1≠z.2:=λ{z} hz h=>by rw[h,bR,eO] at hz;linarith
 have cU:∀z∈Kf,ContDiffAt ℝ 2 U z:=λz hz=>m9.1 (L.s z (off hz.2)) 2
 have cA:ContinuousOn (Da U) Kf:=λz hz=>((cU z hz).fderiv_right (m:=1) (by norm_num)).continuousAt.continuousWithinAt
 have cB:ContinuousOn (Db U) Kf:=λz hz=>(((cU z hz).fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt
 have hz1:∀{z:ℂ× ℂ},z.1∈closure R.D/\z.2∈closure R.D->‖z‖<=M0:=λ{z} hz=>by rw[di];exact ku (hM0 _ hz.1) (hM0 _ hz.2)
 have sub1:∀b,KK R (a/2) b⊆Kf:=λb z hz=>⟨by rw[ep];linarith[hz1 hz.1],dm (by linarith) hz.2.1⟩
 have sub2:KK R a R1⊆Kf:=λz hz=>sub1 R1 ⟨hz.1,by linarith[hz.2.1],hz.2.2⟩
 obtain⟨CA,hCA⟩:=hKf.exists_bound_of_continuousOn cA
 obtain⟨CB,hCB⟩:=hKf.exists_bound_of_continuousOn (E:=ℂ× ℂ →L[ℝ] ℂ× ℂ →L[ℝ] ℝ) (f:=λz=>Db U z) cB
 set C:=max 0 (max CA CB)
 have hC0:0<=C:=cP _ _
 have hCA':∀z∈Kf,‖Da U z‖<=C:=λz hz=>(hCA z hz).trans ((cP _ _).trans (cW _ _))
 have hCB':∀z∈Kf,‖Db U z‖<=C:=λz hz=>(hCB z hz).trans ((cW _ _).trans (cW _ _))
 have cBv:∀w:ℂ× ℂ,ContinuousOn (λz=>Db U z w w) Kf:=λw z hz=>by
  have h1:ContinuousWithinAt (λz=>Db U z) Kf z:=cB z hz
  exact((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp (ContinuousLinearMap.apply ℝ (ℂ× ℂ →L[ℝ] ℝ) w).continuous).continuousAt.comp_continuousWithinAt h1
 obtain⟨κ,hκ,hκ1⟩:=mJ (kT R a R1) (f:=λz=>Db U z (1,1) (1,1)+Db U z (I,I) (I,I))
  (((cBv _).mono sub2).add ((cBv _).mono sub2))
  (λz hz=>L.dr z.1 hz.1.1 z.2 hz.1.2 (off (by linarith[hz.2.1])))
 obtain⟨M,hM⟩:=R.cpt.exists_bound_of_continuousOn (f:=gd R.ρ) (gd_c R).continuousOn
 have cl1:IsClosed {z:ℂ× ℂ | z.1∈frontier R.D}:=eY.preimage kH
 have cl2:IsClosed {z:ℂ× ℂ | z.2∈frontier R.D}:=eY.preimage ey
 obtain⟨q1,hq1,hq1'⟩:=mJ ((kT R (a/2) R0).inter_right cl1) (f:=λz=>Da U z (gd R.ρ z.1,0))
  ((cA.mono (au.trans (sub1 _))).clm_apply (((gd_c R).comp kH).prodMk ai).continuousOn)
  (λz hz=>L.p1 z.1 hz.2 z.2 hz.1.1.2 (off (by linarith[hz.1.2.1])) hz.1.2.2)
 obtain⟨q2,hq2,hq2'⟩:=mJ ((kT R (a/2) R0).inter_right cl2) (f:=λz=>Da U z (0,gd R.ρ z.2))
  ((cA.mono (au.trans (sub1 _))).clm_apply (ai.prodMk ((gd_c R).comp ey)).continuousOn)
  (λz hz=>L.p2 z.1 hz.1.1.1 z.2 hz.2 (off (by linarith[hz.1.2.1])) hz.1.2.2)
 set c:=min q1 q2/(|M| + 1)
 have hc:0<c:=by positivity
 have scale:∀{x:ℂ} (T:ℂ →L[ℝ] ℝ),x∈frontier R.D->T (gd R.ρ x)<=-(min q1 q2)->T (nn R x)<=-c:=λ{x} T hx hT=>by
  have h1:0<‖gd R.ρ x‖:=aE.2 (R.gd_ne hx)
  have h2:‖gd R.ρ x‖<=|M| + 1:=(hM x (aL hx)).trans (by linarith[aD M])
  unfold nn;rw[bc,ap]
  have h3:c<=‖gd R.ρ x‖⁻¹*min q1 q2:=by rw[inv_mul_eq_div];exact pR (by positivity) h1 h2
  have h4:=ab hT (inv_nonneg.2 h1.le)
  linarith
 obtain⟨τ1,hτ1,hu1⟩:=db.1 (hKf.uniformContinuousOn_of_continuous cA) (c/2) (bF hc)
 have ucB:UniformContinuousOn (λz=>Db U z) Kf:=hKf.uniformContinuousOn_of_continuous (β:=ℂ× ℂ →L[ℝ] ℂ× ℂ →L[ℝ] ℝ) (f:=λz=>Db U z) cB
 obtain⟨τ2,hτ2,hu2⟩:=(db (α:=ℂ× ℂ) (β:=ℂ× ℂ →L[ℝ] ℂ× ℂ →L[ℝ] ℝ) (f:=λz=>Db U z) (s:=Kf)).1 ucB (κ/4) (by positivity)
 set τ:=min (min (τ1/2) (τ2/2)) (min (a/8) ((R0-R1)/2))
 have hτ:0<τ:=by
  have:0<R0-R1:=by linarith
  positivity
 have t1:τ<τ1:=dl ((aO _ _).trans (aO _ _)) (by linarith)
 have t2:τ<τ2:=dl ((aO _ _).trans (aI _ _)) (by linarith)
 have t3:τ<=a/8:=(aI _ _).trans (aO _ _)
 have t4:τ<=(R0-R1)/2:=(aI _ _).trans (aI _ _)
 obtain⟨m0,hm0,K,hK1,hK⟩:=R.small
 have hK0:0<K:=by linarith
 set η:=κ/4
 have hη:0<η:=by positivity
 set m:=min m0 (min (τ/K) (c/2/(C*(1+K)+2*η*K+1)))
 have hden:0<C*(1+K)+2*η*K+1:=by positivity
 have hm:0< m:=by positivity
 have m1:m<=m0:=aO _ _
 have m2:K*m<=τ:=by
  have:m<=τ/K:=(aI _ _).trans (aO _ _)
  rw[df hK0] at this;linarith
 have m3:m*(C*(1+K)+2*η*K)<=c/2:=by
  have:m<=c/2/(C*(1+K)+2*η*K+1):=(aI _ _).trans (aI _ _)
  rw[df hden] at this;nlinarith
 refine⟨η,hη,m,hm,C,hC0,λz hz=>⟨hCA' z (sub2 hz),hCB' z (sub2 hz),?_⟩,?_⟩
 ·have:=hκ1 z hz;simp only[η];linarith
 intro b X Y ν₁ ν₂ h1 h2 s t hs hst hb hz
 obtain⟨ox,nx⟩:=hK h1 hs hst m1 hb
 obtain⟨oy,ny⟩:=hK h2 hs hst m1 hb
 have hsI:s∈Icc s t:=⟨aJ,hst⟩
 have htI:t∈Icc s t:=⟨hst,aJ⟩
 refine⟨?_,λu hu=>?_⟩
 swap
 ·have h3:=(ox u hu s hsI).trans m2
  have h4:=(oy u hu s hsI).trans m2
  have h5:a<=‖Y s-X s‖:=hz.2.1
  have h6:‖Y s-X s‖<=R1:=hz.2.2
  have h7:‖Y s-X s‖<=‖Y u-X u‖+‖Y u-Y s‖+‖X u-X s‖:=by
   rw[show Y s-X s=(Y u-X u)-(Y u-Y s)+(X u-X s) by ring]
   exact(aU _ _).trans (by gcongr;exact a8 _ _)
  have h8:‖Y u-X u‖<=‖Y s-X s‖+‖Y u-Y s‖+‖X u-X s‖:=by
   rw[show Y u-X u=(Y s-X s)+(Y u-Y s)-(X u-X s) by ring]
   exact(a8 _ _).trans (by gcongr;exact aU _ _)
  constructor<;>linarith
 set z:ℂ× ℂ:=(X s,Y s)
 set d:=b t-b s
 set p1:=∫u in Ioc s t,nn R (X u)∂ν₁
 set p2:=∫u in Ioc s t,nn R (Y u)∂ν₂
 set n1:=ν₁.real (Ioc s t)
 set n2:=ν₂.real (Ioc s t)
 have n1p:0<=n1:=dK
 have n2p:0<=n2:=dK
 have hx:=h1.e s t hs hst
 have hy:=h2.e s t hs hst
 set v:ℂ× ℂ:=(X t-X s,Y t-Y s)
 have hv:v=(d,d)+(p1,p2):=by simp only[v,hx,hy];rfl
 have hzv:(X t,Y t)=z+v:=Prod.ext (show X t=X s+(X t-X s) by ring) (show Y t=Y s+(Y t-Y s) by ring)
 have hvn:‖v‖<=τ:=by rw[di];exact ku ((ox t htI s hsI).trans m2) ((oy t htI s hsI).trans m2)
 have hdn:‖d‖<=m:=hb t htI s hsI
 have hbd:∀{ν:Measure ℝ} [IsFiniteMeasureOnCompacts ν] (Z:ℝ->ℂ),‖∫u in Ioc s t,nn R (Z u)∂ν‖<=ν.real (Ioc s t):=λ{ν} _ Z=>by
  have:=bM (μ:=ν) (s:=Ioc s t) (f:=λu=>nn R (Z u)) (C:=1) (bU ν s t) (λu _=>fx R _)
  rwa [bz] at this
 haveI:=h1.f;haveI:=h2.f
 have hpn:‖((p1,p2):ℂ× ℂ)‖<=n1+n2:=by rw[di];exact ku ((hbd X).trans (by linarith)) ((hbd Y).trans (by linarith))
 have hzK:=sub2 hz
 have near:∀w:ℂ× ℂ,‖w-z‖<=τ->w∈Kf:=λw hw=>by
  have hw1:=(norm_fst_le (w-z)).trans hw
  have hw2:=(norm_snd_le (w-z)).trans hw
  refine⟨?_,?_⟩
  ·rw[ep,show w=(w-z)+z by abel];exact(aU _ _).trans (by linarith[hz1 hz.1])
  ·have h3:z.2-z.1=(w.2-w.1)-(w-z).2+(w-z).1:=by simp only[Prod.fst_sub,Prod.snd_sub];ring
   have h4:‖z.2-z.1‖<=‖w.2-w.1‖+‖(w-z).2‖+‖(w-z).1‖:=by rw[h3];exact(aU _ _).trans (by gcongr;exact a8 _ _)
   have:=hz.2.1
   change a/4<=‖w.2-w.1‖;linarith
 have seg:∀u∈Icc (0:ℝ) 1,‖(z+u•v)-z‖<=τ:=λu hu=>by
  rw[cX,fo,k9 hu.1]
  exact(aT (ah _) hu.2).trans hvn
 have T:=pT (U:=U) (z:=z) (v:=v) (η:=η) (λu hu=>cU _ (near _ (seg u hu))) (λu hu=>by
  have:=hu2 _ (near _ (seg u hu)) z hzK (by rw[aq];exact(seg u hu).trans_lt t2)
  exact(cO (aq (Db U _) (Db U z)).symm).trans this.le)
 have P1:Da U z (p1,0)<=-(c/2*n1):=by
  refine lV (U:=U) h1 ((Da U z).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) hs λu hu hf=>?_
  have hd1:‖X u-X s‖<=τ:=(ox u ⟨hu.1.le,hu.2⟩ s hsI).trans m2
  have e1:‖((X u,Y s):ℂ× ℂ)-z‖<=τ:=by
   rw[di];refine ku hd1 ?_
   simp only[z,Prod.snd_sub,bR,eO];exact hτ.le
  have e2:((X u,Y s):ℂ× ℂ)∈KK R (a/2) R0:=by
   refine⟨⟨h1.m u,h2.m s⟩,?_,?_⟩
   ·have:‖Y s-X s‖<=‖Y s-X u‖+‖X u-X s‖:=by rw[show Y s-X s=(Y s-X u)+(X u-X s) by ring];exact aU _ _
    have h5:a<=‖Y s-X s‖:=hz.2.1
    change a/2<=‖Y s-X u‖;linarith
   ·have:‖Y s-X u‖<=‖Y s-X s‖+‖X u-X s‖:=by rw[show Y s-X u=(Y s-X s)-(X u-X s) by ring];exact a8 _ _
    have h5:‖Y s-X s‖<=R1:=hz.2.2
    change ‖Y s-X u‖<=R0;linarith
  have e3:=hq1' _ ⟨e2,hf⟩
  have e4:=scale ((Da U (X u,Y s)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) hf (by simpa using e3.trans (neg_le_neg (aO _ _)))
  have e5:=hu1 _ (near _ e1) z hzK (by rw[aq];exact e1.trans_lt t1)
  rw[aq] at e5
  exact pl hc e5.le (e:=(nn R (X u),0)) (by rw[di];exact ku (fx R _) (by simp)) e4
 have P2:Da U z (0,p2)<=-(c/2*n2):=by
  refine lV (U:=U) h2 ((Da U z).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) hs λu hu hf=>?_
  have hd1:‖Y u-Y s‖<=τ:=(oy u ⟨hu.1.le,hu.2⟩ s hsI).trans m2
  have e1:‖((X s,Y u):ℂ× ℂ)-z‖<=τ:=by
   rw[di];refine ku ?_ hd1
   simp only[z,Prod.fst_sub,bR,eO];exact hτ.le
  have e2:((X s,Y u):ℂ× ℂ)∈KK R (a/2) R0:=by
   refine⟨⟨h1.m s,h2.m u⟩,?_,?_⟩
   ·have:‖Y s-X s‖<=‖Y u-X s‖+‖Y u-Y s‖:=by rw[show Y s-X s=(Y u-X s)-(Y u-Y s) by ring];exact a8 _ _
    have h5:a<=‖Y s-X s‖:=hz.2.1
    change a/2<=‖Y u-X s‖;linarith
   ·have:‖Y u-X s‖<=‖Y s-X s‖+‖Y u-Y s‖:=by rw[show Y u-X s=(Y s-X s)+(Y u-Y s) by ring];exact aU _ _
    have h5:‖Y s-X s‖<=R1:=hz.2.2
    change ‖Y u-X s‖<=R0;linarith
  have e3:=hq2' _ ⟨e2,hf⟩
  have e4:=scale ((Da U (X s,Y u)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) hf (by simpa using e3.trans (neg_le_neg (aI _ _)))
  have e5:=hu1 _ (near _ e1) z hzK (by rw[aq];exact e1.trans_lt t1)
  rw[aq] at e5
  exact pl hc e5.le (e:=(0,nn R (Y u))) (by rw[di];exact ku (by simp) (fx R _)) e4
 rw[hzv];refine T.trans ?_
 have:=p9 (Da U z) (Db U z) hC0 hη.le hm.le hK0.le n1p n2p (hCB' z hzK) hdn hpn (by linarith) m3 P1 P2
 unfold Qu;rw[hv];linarith
end
end
section
open Complex Metric Set MeasureTheory ProbabilityTheory InnerProductSpace Filter Topology
open scoped NNReal ENNReal
section
variable{R:Room} {Ω:Type*} {m:MeasurableSpace Ω} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
lemma rO (U:ℂ× ℂ->ℝ) (η:ℝ) (z:ℂ× ℂ) (d:ℂ):Qu U η z d=Da U z (1,1)*d.re+Da U z (I,I)*d.im+(Db U z (1,1) (1,1)/2+η)*d.re^2 +
  ((Db U z (1,1) (I,I)+Db U z (I,I) (1,1))/2)*(d.re*d.im)+(Db U z (I,I) (I,I)/2+η)*d.im^2:=by
 have h1:((d,d):ℂ× ℂ)=d.re•(1,1)+d.im•(I,I):=by
  have:d=d.re•(1:ℂ)+d.im•I:=by simp[ft]
  exact Prod.ext this this
 have h2:‖d‖^2=d.re^2+d.im^2:=by rw[<-ak,aH];ring
 unfold Qu
 rw[h1,h2]
 simp only[d8,bc,nT,ContinuousLinearMap.smul_apply,ap]
 ring
lemma jd (hm:m<=mΩ) {D:Ω->ℂ} (hDm:Measurable D) (hi:Indep m (MeasurableSpace.comap D inferInstance) μ) {g:Ω->ℝ} (hg:Measurable[m] g) {C:ℝ} (hC:∀ω,|g ω|<=C)
  {f:ℂ->ℝ} (hf:Measurable f) (hfi:Integrable (λω=>f (D ω)) μ) :
  Integrable (λω=>g ω*f (D ω)) μ/\∫ω,g ω*f (D ω)∂μ=(∫ω,g ω∂μ) *∫ω,f (D ω)∂μ:=by
 have hgm:Measurable g:=hg.mono hm aJ
 refine⟨hfi.bdd_mul hgm.aestronglyMeasurable (ac hC),?_⟩
 have h1:IndepFun g (λω=>f (D ω)) μ:=by
  rw[IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hi ?_) hg.comap_le
  rw[show(λω=>f (D ω))=f∘D from rfl,<-MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le
 exact h1.integral_fun_mul_eq_mul_integral hgm.aestronglyMeasurable (hf.comp hDm).aestronglyMeasurable
lemma Mo.int1 {h:ℝ} {D:Ω->ℂ} (H:Mo μ h D):Integrable (λω=>1+‖D ω‖^4) μ:=(ce _).add H.l
lemma o5 {x:ℝ} (hx:0<=x):x<=1+x^4/\x^2<=1+x^4:=by constructor<;>nlinarith[ao (x^2-1),ao (x-1),ao (x^2),ao x]
lemma Mo.ints {h:ℝ} {D:Ω->ℂ} (H:Mo μ h D):Integrable (λω=>(D ω).re) μ/\Integrable (λω=>(D ω).im) μ/\Integrable (λω=>(D ω).re^2) μ/\Integrable (λω=>(D ω).re*(D ω).im) μ /\
  Integrable (λω=>(D ω).im^2) μ:=by
 have mr:Measurable λω=>(D ω).re:=bn.comp H.m
 have mi:Measurable λω=>(D ω).im:=bo.comp H.m
 have a1:∀ω,|(D ω).re|<=‖D ω‖:=λω=>aM _
 have a2:∀ω,|(D ω).im|<=‖D ω‖:=λω=>aN _
 have a3:=λω=>o5 (ah (D ω))
 refine⟨H.int1.mono' mr.aestronglyMeasurable (.of_forall λω=>?_),H.int1.mono' mi.aestronglyMeasurable (.of_forall λω=>?_),
  H.int1.mono' (mr.pow_const 2).aestronglyMeasurable (.of_forall λω=>?_),H.int1.mono' (mr.mul mi).aestronglyMeasurable (.of_forall λω=>?_),
  H.int1.mono' (mi.pow_const 2).aestronglyMeasurable (.of_forall λω=>?_)⟩
 ·exact(a1 ω).trans (a3 ω).1
 ·exact(a2 ω).trans (a3 ω).1
 ·rw[ad,abs_pow];exact(aG (ar _) (a1 ω) 2).trans (a3 ω).2
 ·rw[ad,aB];exact((aV (a1 ω) (a2 ω) (ar _) (ah _)).trans (cO (sq _).symm)).trans (a3 ω).2
 ·rw[ad,abs_pow];exact(aG (ar _) (a2 ω) 2).trans (a3 ω).2
lemma int5 {f1 f2 f3 f4 f5:Ω->ℝ} (h1:Integrable f1 μ) (h2:Integrable f2 μ) (h3:Integrable f3 μ) (h4:Integrable f4 μ) (h5:Integrable f5 μ) :
  ∫a,(f1 a+f2 a+f3 a+f4 a+f5 a)∂μ =∫a,f1 a∂μ +∫a,f2 a∂μ +∫a,f3 a∂μ +∫a,f4 a∂μ +∫a,f5 a∂μ:=by
 rw[aY (f:=λa=>f1 a+f2 a+f3 a+f4 a) (((h1.add h2).add h3).add h4) h5,aY (f:=λa=>f1 a+f2 a+f3 a) ((h1.add h2).add h3) h4,
  aY (f:=λa=>f1 a+f2 a) (h1.add h2) h3,aY h1 h2]
lemma qexp {U:ℂ× ℂ->ℝ} {η C h:ℝ} (hh:0<=h) {K:Set (ℂ× ℂ)} (hK:MeasurableSet K) (cA:ContinuousOn (λz=>Da U z) K) (cB:ContinuousOn (λz=>Db U z) K)
  (hC:∀z∈K,‖Da U z‖<=C/\‖Db U z‖<=C/\(Db U z (1,1) (1,1)+Db U z (I,I) (I,I))/2+2*η<=0) (hη:0<=η)
  (hm:m<=mΩ) {D:Ω->ℂ} (H:Mo μ h D) (hi:Indep m (MeasurableSpace.comap D inferInstance) μ)
  {E:Set Ω} (hE:MeasurableSet[m] E) {ζ:Ω->ℂ× ℂ} (hζ:Measurable[m] ζ) (hEK:∀ω∈E,ζ ω∈K) :
  IntegrableOn (λω=>Qu U η (ζ ω) (D ω)) E μ/\∫ω in E,Qu U η (ζ ω) (D ω)∂μ<=0:=by
 have hEm:=hm _ hE
 let co:(ℂ× ℂ->ℝ)->Ω->ℝ:=λf=>E.indicator λω=>K.indicator f (ζ ω)
 have hco:∀f:ℂ× ℂ->ℝ,ContinuousOn f K->Measurable[m] (co f):=λf hf=>by
  have h1:Measurable (K.indicator f):=by
   classical
   rw[<-piecewise_eq_indicator];exact hf.measurable_piecewise aA hK
  exact(h1.comp hζ).indicator hE
 have hcb:∀(f:ℂ× ℂ->ℝ) (C':ℝ),0<=C'->(∀z∈K,|f z|<=C')->∀ω,|co f ω|<=C':=λf C' h0 h1 ω=>by
  simp only[co,indicator];split_ifs with h2 h3
  ·exact h1 _ h3
  all_goals simpa using h0
 have ev1:∀w:ℂ× ℂ,ContinuousOn (λz=>Da U z w) K:=λw z hz=>(cA z hz).clm_apply continuousWithinAt_const
 have ev2:∀w w':ℂ× ℂ,ContinuousOn (λz=>Db U z w w') K:=λw w' z hz=>by exact((ContinuousLinearMap.apply ℝ ℝ w').continuous.comp (ContinuousLinearMap.apply ℝ (ℂ× ℂ →L[ℝ] ℝ) w).continuous).continuousAt.comp_continuousWithinAt (cB z hz)
 have n1:‖((1,1):ℂ× ℂ)‖<=1:=by rw[di];simp
 have nI:‖((I,I):ℂ× ℂ)‖<=1:=by rw[di];simp
 have bA:∀w:ℂ× ℂ,‖w‖<=1->∀z∈K,|Da U z w|<=|C|:=λw hw z hz=>by
  rw[<-ad]
  exact((eF _ _).trans (bK (ah _) hw)).trans ((hC z hz).1.trans (aD _))
 have bB:∀w w':ℂ× ℂ,‖w‖<=1->‖w'‖<=1->∀z∈K,|Db U z w w'|<=|C|:=λw w' hw hw' z hz=>by
  rw[<-ad]
  have h1:=(Db U z).le_opNorm₂ w w'
  have h2:=(hC z hz).2.1.trans (aD _)
  have h3:‖Db U z‖*‖w‖*‖w'‖<=|C| * 1*1:=by gcongr
  linarith
 obtain⟨i1,i2,i3,i4,i5⟩:=H.ints
 have C0:=ar C
 obtain⟨p1,q1⟩:=jd hm H.m hi (hco _ (ev1 (1,1))) (hcb _ |C| C0 (bA _ n1)) (f:=re) bn i1
 obtain⟨p2,q2⟩:=jd hm H.m hi (hco _ (ev1 (I,I))) (hcb _ |C| C0 (bA _ nI)) (f:=im) bo i2
 obtain⟨p3,q3⟩:=jd hm H.m hi (hco (λz=>Db U z (1,1) (1,1)/2+η) (((ev2 _ _).div_const 2).add aA)) (hcb _ (|C| + η) (by positivity) (λz hz=>by have:=bB _ _ n1 n1 z hz;rw[a9] at this ⊢;constructor<;>linarith)) (f:=λd=>d.re^2) (bn.pow_const 2) i3
 obtain⟨p4,q4⟩:=jd hm H.m hi (hco (λz=>(Db U z (1,1) (I,I)+Db U z (I,I) (1,1))/2) (((ev2 _ _).add (ev2 _ _)).div_const 2)) (hcb _ |C| C0 (λz hz=>by have:=bB _ _ n1 nI z hz;have h2:=bB _ _ nI n1 z hz;rw[a9] at this h2 ⊢;constructor<;>linarith)) (f:=λd=>d.re*d.im) (bn.mul bo) i4
 obtain⟨p5,q5⟩:=jd hm H.m hi (hco (λz=>Db U z (I,I) (I,I)/2+η) (((ev2 _ _).div_const 2).add aA)) (hcb _ (|C| + η) (by positivity) (λz hz=>by have:=bB _ _ nI nI z hz;rw[a9] at this ⊢;constructor<;>linarith)) (f:=λd=>d.im^2) (bo.pow_const 2) i5
 have e:E.indicator (λω=>Qu U η (ζ ω) (D ω))=λω=>co (λz=>Da U z (1,1)) ω*(D ω).re+co (λz=>Da U z (I,I)) ω*(D ω).im +
   co (λz=>Db U z (1,1) (1,1)/2+η) ω*(D ω).re^2+co (λz=>(Db U z (1,1) (I,I)+Db U z (I,I) (1,1))/2) ω*((D ω).re*(D ω).im) +
   co (λz=>Db U z (I,I) (I,I)/2+η) ω*(D ω).im^2:=by
  funext ω
  by_cases h1:ω∈E
  ·simp only[co,bE h1,bE (hEK ω h1)];exact rO _ _ _ _
  ·simp only[co,io h1];ring
 constructor
 ·rw[<-integrable_indicator_iff hEm,e]
  exact(((p1.add p2).add p3).add p4).add p5
 ·rw[<-fB hEm,e]
  refine(int5 p1 p2 p3 p4 p5).trans_le ?_
  rw[q1,q2,q3,q4,q5,
   H.r1,H.i1,H.r2,H.i2,H.ri]
  have g3:Integrable (co λz=>Db U z (1,1) (1,1)/2+η) μ:=kg ((hco (λz=>Db U z (1,1) (1,1)/2+η) (((ev2 _ _).div_const 2).add aA)).mono hm aJ).aestronglyMeasurable (|C| + η)
   (.of_forall (hcb _ (|C| + η) (by positivity) (λz hz=>by have:=bB _ _ n1 n1 z hz;rw[a9] at this ⊢;constructor<;>linarith)))
  have g5:Integrable (co λz=>Db U z (I,I) (I,I)/2+η) μ:=kg ((hco (λz=>Db U z (I,I) (I,I)/2+η) (((ev2 _ _).div_const 2).add aA)).mono hm aJ).aestronglyMeasurable (|C| + η)
   (.of_forall (hcb _ (|C| + η) (by positivity) (λz hz=>by have:=bB _ _ nI nI z hz;rw[a9] at this ⊢;constructor<;>linarith)))
  have h9:(∫ω,co (λz=>Db U z (1,1) (1,1)/2+η) ω∂μ) +∫ω,co (λz=>Db U z (I,I) (I,I)/2+η) ω∂μ<=0:=by
   rw[<-aY g3 g5]
   refine integral_nonpos λω=>?_
   by_cases h1:ω∈E
   ·simp only[co,bE h1,bE (hEK ω h1),lq];linarith[(hC _ (hEK ω h1)).2.2]
   ·simp only[co,io h1,lq];simp
  nlinarith[mK hh h9]
lemma oC {U:ℂ× ℂ->ℝ} {η C h ℓ:ℝ} (hh:0<=h) {K:Set (ℂ× ℂ)} (hK:MeasurableSet K) (cU:ContinuousOn U K) (hUb:∃B,∀z∈K,|U z|<=B) (hU0:∀z∈K,0<=U z)
  (cA:ContinuousOn (λz=>Da U z) K) (cB:ContinuousOn (λz=>Db U z) K)
  (hC:∀z∈K,‖Da U z‖<=C/\‖Db U z‖<=C/\(Db U z (1,1) (1,1)+Db U z (I,I) (I,I))/2+2*η<=0) (hη:0<=η) (hC0:0<=C)
  (hm:m<=mΩ) {D:Ω->ℂ} (H:Mo μ h D) (hi:Indep m (MeasurableSpace.comap D inferInstance) μ)
  {E:Set Ω} (hE:MeasurableSet[m] E) {ζ:Ω->ℂ× ℂ} (hζ:Measurable[m] ζ) (hEK:∀ω∈E,ζ ω∈K)
  {ζ':Ω->ℂ× ℂ} (hζ':Measurable ζ') {G E' L:Set Ω} (hG:MeasurableSet G) (hE':MeasurableSet E') (hL:MeasurableSet L) (hE'K:∀ω∈E',ζ' ω∈K)
  (hd:Disjoint E' L) (hEs:E'⊆E∩G) (hLs:L⊆E∩G)
  (key:∀ᵐ ω∂μ,ω∈E∩G->0<=U (ζ ω)+Qu U η (ζ ω) (D ω)/\(ω∈E'->U (ζ' ω)<=U (ζ ω)+Qu U η (ζ ω) (D ω))/\(ω∈L->ℓ<=U (ζ ω)+Qu U η (ζ ω) (D ω))) :
  ℓ*μ.real L +∫ω in E',U (ζ' ω)∂μ<=∫ω in E,U (ζ ω)∂μ+2*C*(μ.real (E \ G)+4*M4*h^2):=by
 obtain⟨B,hB⟩:=hUb
 obtain⟨i1,i2⟩:=qexp hh hK cA cB hC hη hm H hi hE hζ hEK
 have hEm:=hm _ hE
 have hUm:Measurable (K.indicator U):=by
  classical
  rw[<-piecewise_eq_indicator];exact cU.measurable_piecewise aA hK
 have iU:∀{E:Set Ω} {ζ:Ω->ℂ× ℂ},MeasurableSet E->Measurable ζ->(∀ω∈E,ζ ω∈K)->IntegrableOn (λω=>U (ζ ω)) E μ:=λ{E ζ} h1 h2 h3=>by
  have h4:IntegrableOn (λω=>K.indicator U (ζ ω)) E μ:=Measure.integrableOn_of_bounded (cY _ _) (hUm.comp h2).aestronglyMeasurable (M:=|B|)
   (.of_forall λω=>by
    simp only[indicator];split_ifs with h5
    ·exact(hB _ h5).trans (aD _)
    ·simp)
  exact h4.congr_fun (λω hω=>bE (h3 ω hω) _) h1
 have j1:=iU hEm (hζ.mono hm aJ) hEK
 have j2:=iU hE' hζ' hE'K
 set F:=λω=>U (ζ ω)+Qu U η (ζ ω) (D ω)
 have jF:IntegrableOn F E μ:=j1.add i1
 have hEG:MeasurableSet (E∩G):=hEm.inter hG
 have s1:ℓ*μ.real L +∫ω in E',U (ζ' ω)∂μ<=∫ω in E∩G,F ω∂μ:=by
  have a1:∫ω in E',U (ζ' ω)∂μ<=∫ω in E',F ω∂μ:=setIntegral_mono_on_ae j2 (jF.mono_set (hEs.trans au)) hE' (by
   filter_upwards[key] with ω h1 h2;exact(h1 (hEs h2)).2.1 h2)
  have a2:ℓ*μ.real L<=∫ω in L,F ω∂μ:=by
   have:∫_ in L,ℓ∂μ<=∫ω in L,F ω∂μ:=setIntegral_mono_on_ae (ce _).integrableOn (jF.mono_set (hLs.trans au)) hL (by
    filter_upwards[key] with ω h1 h2;exact(h1 (hLs h2)).2.2 h2)
   rwa [bD,ap,bX] at this
  have a3:∫ω in E'∪L,F ω∂μ =∫ω in E',F ω∂μ +∫ω in L,F ω∂μ:=setIntegral_union hd hL (jF.mono_set (hEs.trans au)) (jF.mono_set (hLs.trans au))
  have a4:∫ω in E'∪L,F ω∂μ<=∫ω in E∩G,F ω∂μ:=jD (jF.mono_set au) (by
   filter_upwards[ae_restrict_of_ae key,jW hEG] with ω h1 h2;exact(h1 h2).1) (union_subset hEs hLs).eventuallyLE
  linarith
 have s2:∫ω in E∩G,F ω∂μ +∫ω in E \ G,F ω∂μ =∫ω in E,F ω∂μ:=integral_inter_add_diff hG jF
 have s3:∫ω in E,F ω∂μ =∫ω in E,U (ζ ω)∂μ +∫ω in E,Qu U η (ζ ω) (D ω)∂μ:=aY j1 i1
 have s4:-(2*C*(μ.real (E \ G)+4*M4*h^2))<=∫ω in E \ G,F ω∂μ:=by
  have hEd:MeasurableSet (E \ G):=hEm.diff hG
  have b1:∫ω in E \ G,-(2*C*(1+‖D ω‖^4))∂μ<=∫ω in E \ G,F ω∂μ:=dq ((H.int1.const_mul _).neg.integrableOn) (jF.mono_set diff_subset) hEd λω hω=>by
   have h1:=hC _ (hEK ω hω.1)
   have h2:=hU0 _ (hEK ω hω.1)
   have hdd:‖((D ω,D ω):ℂ× ℂ)‖=‖D ω‖:=by rw[di];exact max_self _
   have h3:-(C*‖D ω‖)<=Da U (ζ ω) (D ω,D ω):=by
    have:=(Da U (ζ ω)).le_opNorm (D ω,D ω);rw[hdd,ad] at this
    have h4:=af h1.1 (ah (D ω));linarith[(a9.1 this).1]
   have h5:-(C*‖D ω‖^2)<=Db U (ζ ω) (D ω,D ω) (D ω,D ω):=by
    have:=(Db U (ζ ω)).le_opNorm₂ (D ω,D ω) (D ω,D ω);rw[hdd,ad,eP,<-sq] at this
    have h4:=af h1.2.1 (ao ‖D ω‖);linarith[(a9.1 this).1]
   have h6:=o5 (ah (D ω))
   have h7:=ab h6.1 hC0
   have h8:=ab h6.2 hC0
   have h9:0<=η*‖D ω‖^2:=by positivity
   have h10:0<=C*‖D ω‖^2:=by positivity
   simp only[F,Qu];linarith
  have b2:∫ω in E \ G,(1+‖D ω‖^4)∂μ<=μ.real (E \ G)+4*M4*h^2:=by
   rw[aY (ce _).integrableOn H.l.integrableOn,bD,ap,bf]
   have:∫ω in E \ G,‖D ω‖^4∂μ<=∫ω,‖D ω‖^4∂μ:=setIntegral_le_integral H.l (.of_forall λω=>by positivity)
   linarith[H.l4]
  rw[integral_neg,aj] at b1
  have:=ab b2 (show 0<=2*C by positivity)
  linarith
 linarith
end
section
variable{R:Room} {Ω:Type*} {m:MeasurableSpace Ω} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {W X Y:ℝ≥0->Ω->ℂ} {x0 y0:ℂ}
def Gd (W:ℝ≥0->Ω->ℂ) (c:ℝ) (s h:ℝ≥0):Set Ω:=⋂q:ℚ≥0,⋂q':ℚ≥0,{ω | (q:ℝ≥0)<=1->(q':ℝ≥0)<=1->‖W (s+q*h) ω-W (s+q'*h) ω‖<=c}
lemma qY {f g:Ω->ℂ} (hf:Measurable[m] f) (hg:Measurable[m] g) (c:ℝ):MeasurableSet[m] {ω | ‖f ω-g ω‖<=c}:=nsub2 hf hg iB
lemma Gd_m (c:ℝ) (s h:ℝ≥0):MeasurableSet[Fs W (s+h)] (Gd W c s h):=by
 refine @gz Ω _ (Fs W (s+h)) _ _ λq=>@gz Ω _ (Fs W (s+h)) _ _ λq'=>?_
 by_cases hq:(q:ℝ≥0)<=1
 ·by_cases hq':(q':ℝ≥0)<=1
  ·simp only[hq,hq',gK]
   exact qY (lu (by gcongr;exact aT (by positivity) hq)) (lu (by gcongr;exact aT (by positivity) hq')) _
  ·simp only[hq',qb,implies_true];exact @hI _ (Fs W (s+h))
 ·simp only[hq,qb];exact @hI _ (Fs W (s+h))
lemma pM {ω:Ω} (hc:Continuous (W · ω)) {c:ℝ} {s h:ℝ≥0} (hω:ω∈Gd W c s h) :
  ∀u∈Icc (s:ℝ) (s+h:ℝ≥0),∀v∈Icc (s:ℝ) (s+h:ℝ≥0),‖W u.toNNReal ω-W v.toNNReal ω‖<=c:=by
 have h1:∀q:ℚ≥0,(q:ℝ≥0)<=1->∀v≤(1:ℝ≥0),‖W (s+q*h) ω-W (s+v*h) ω‖<=c:=λq hq=>
  ja (g:=λv=>W (s+q*h) ω-W (s+v*h) ω) (ai.sub (hc.comp (by fun_prop))) λq' hq'=>cc.1 (cc.1 hω q) q' hq hq'
 have h2:∀v≤(1:ℝ≥0),∀u≤(1:ℝ≥0),‖W (s+u*h) ω-W (s+v*h) ω‖<=c:=λv hv=>
  ja (g:=λu=>W (s+u*h) ω-W (s+v*h) ω) ((hc.comp (by fun_prop)).sub ai) λq hq=>h1 q hq v hv
 have h3:∀u∈Icc (s:ℝ) (s+h:ℝ≥0),∃v≤(1:ℝ≥0),u.toNNReal=s+v*h:=λu hu=>by
  have a1:s<=u.toNNReal:=(Real.le_toNNReal_iff_coe_le (s.2.trans hu.1)).2 hu.1
  have a2:u.toNNReal<=s+h:=gQ.2 hu.2
  rcases kE h 0 with rfl | hh
  ·exact⟨0,by simp,by rw[bG] at a2;rw[eC,bG];exact cZ a2 a1⟩
  ·refine⟨(u.toNNReal-s)/h,?_,?_⟩
   ·exact div_le_one_of_le₀ (tsub_le_iff_left.2 a2) (by positivity)
   ·rw[bS _ hh,add_tsub_cancel_of_le a1]
 intro u hu v hv
 obtain⟨u',b1,b2⟩:=h3 u hu
 obtain⟨v',b3,b4⟩:=h3 v hv
 rw[b2,b4];exact h2 v' b3 u' b1
def Ko (R:Room) (a b:ℝ):Set (ℂ× ℂ):={z | (z.1∈closure R.D/\z.2∈closure R.D)/\a<‖z.2-z.1‖/\‖z.2-z.1‖<b}
lemma jG (a b:ℝ):Ko R a b⊆KK R a b:=λ_ h=>⟨h.1,h.2.1.le,h.2.2.le⟩
lemma Ko_m (a b:ℝ):MeasurableSet (Ko R a b):=by
 have h1:MeasurableSet {z:ℂ× ℂ | a<‖z.2-z.1‖}:=measurableSet_lt b9 (by fun_prop)
 have h2:MeasurableSet {z:ℂ× ℂ | ‖z.2-z.1‖<b}:=measurableSet_lt (by fun_prop) b9
 exact(kb R).measurableSet.inter (h1.inter h2)
def Kx (b:ℝ):Set (ℂ× ℂ):={z | b<=‖z.2-z.1‖}
lemma Kx_m (b:ℝ):MeasurableSet (Kx b):=dJ b9 (by fun_prop)
def Ein (R:Room) (a b:ℝ) (A:Set Ω) (ζ:ℕ->Ω->ℂ× ℂ) (G:ℕ→Set Ω):ℕ→Set Ω
 | 0=>A∩ζ 0 ⁻¹' Ko R a b
 | k+1=>(Ein R a b A ζ G k∩G k)∩ζ (k+1) ⁻¹' Ko R a b
def Lou (R:Room) (a b:ℝ) (A:Set Ω) (ζ:ℕ->Ω->ℂ× ℂ) (G:ℕ→Set Ω) (k:ℕ):Set Ω:=(Ein R a b A ζ G k∩G k)∩ζ (k+1) ⁻¹' Kx b
section abstract_chain
variable{a b:ℝ} {A:Set Ω} {ζ:ℕ->Ω->ℂ× ℂ} {G:ℕ→Set Ω}
omit mΩ in
lemma mz:∀k,∀ω∈Ein R a b A ζ G k,ζ k ω∈Ko R a b
 | 0,_,h=>h.2
 | _+1,_,h=>h.2
omit mΩ in
lemma qR {j k:ℕ} (hjk:j<k):Ein R a b A ζ G k⊆G j:=by
 induction k with
 | zero=>omega
 | succ k ih=>
  intro ω hω
  rcases i7.1 hjk with h | rfl
  ·exact ih h hω.1.1
  ·exact hω.1.2
lemma rK {U:ℂ× ℂ->ℝ} {ℓ c e:ℝ} (hc:0<=c) (he:0<=e) (hU:∀z∈Ko R a b,0<=U z) (hEm:∀k,MeasurableSet (Ein R a b A ζ G k)) (hGm:∀k,MeasurableSet (G k))
  (h:∀k,ℓ*μ.real (Lou R a b A ζ G k) +∫ω in Ein R a b A ζ G (k+1),U (ζ (k+1) ω)∂μ<=∫ω in Ein R a b A ζ G k,U (ζ k ω)∂μ+c*(μ.real (Ein R a b A ζ G k \ G k)+e)) (N:ℕ) :
  ℓ *∑k∈Finset.range N,μ.real (Lou R a b A ζ G k)<=∫ω in Ein R a b A ζ G 0,U (ζ 0 ω)∂μ+c*(μ.real (⋃k∈Finset.range N,(G k)ᶜ)+N*e):=by
 have h1:∀N:ℕ,ℓ *∑k∈Finset.range N,μ.real (Lou R a b A ζ G k) +∫ω in Ein R a b A ζ G N,U (ζ N ω)∂μ<=∫ω in Ein R a b A ζ G 0,U (ζ 0 ω)∂μ +
   c*(∑k∈Finset.range N,μ.real (Ein R a b A ζ G k \ G k)+N*e):=λN=>by
  induction N with
  | zero=>simp
  | succ N ih=>rw[jY,jY];push_cast;linarith[h N]
 have h2:0<=∫ω in Ein R a b A ζ G N,U (ζ N ω)∂μ:=lc (hEm N) λω hω=>hU _ (mz N ω hω)
 have h3:∑k∈Finset.range N,μ.real (Ein R a b A ζ G k \ G k)<=μ.real (⋃k∈Finset.range N,(G k)ᶜ):=by
  have hdj:(↑(Finset.range N):Set ℕ).PairwiseDisjoint λk=>Ein R a b A ζ G k \ G k:=λi _ j _ hij=>by
   refine iG.2 λω h1 h2=>?_
   rcases lt_or_gt_of_ne hij with h | h
   ·exact h1.2 (qR h h2.1)
   ·exact h2.2 (qR h h1.1)
  rw[<-measureReal_biUnion_finset hdj (λk _=>(hEm k).diff (hGm k))]
  exact dd (iUnion₂_mono λk _=>λω hω=>hω.2) (cY _ _)
 have:=h1 N
 have h4:=ab h3 hc
 linarith
omit mΩ in
lemma path {ω:Ω} {N:ℕ} (hA:ω∈A) (hcl:∀k,(ζ k ω).1∈closure R.D/\(ζ k ω).2∈closure R.D) (h0:‖(ζ 0 ω).2-(ζ 0 ω).1‖<b) (hG:∀k<N,ω∈G k) (hL:∀k<N,ω∉Lou R a b A ζ G k) :
  (∃k≤N,‖(ζ k ω).2-(ζ k ω).1‖<=a/\∀j<k,ζ j ω∈Ko R a b)∨∀j≤N,ζ j ω∈Ko R a b:=by
 have key:∀k≤N,(∃k'≤k,‖(ζ k' ω).2-(ζ k' ω).1‖<=a/\∀j<k',ζ j ω∈Ko R a b)∨((∀j≤k,ζ j ω∈Ko R a b)/\ω∈Ein R a b A ζ G k):=λk=>by
  induction k with
  | zero=>
   intro _
   rcases kv ‖(ζ 0 ω).2-(ζ 0 ω).1‖ a with h | h
   ·exact Or.inl ⟨0,aJ,h,λj hj=>absurd hj (Nat.not_lt_zero _)⟩
   ·have h2:ζ 0 ω∈Ko R a b:=⟨hcl 0,h,h0⟩
    exact Or.inr ⟨λj hj=>by rw[Nat.le_zero.1 hj];exact h2,hA,h2⟩
  | succ k ih=>
   intro hk
   rcases ih (by omega) with⟨k',h1,h2,h3⟩ | ⟨h1,h2⟩
   ·exact Or.inl ⟨k',by omega,h2,h3⟩
   ·rcases kv ‖(ζ (k+1) ω).2-(ζ (k+1) ω).1‖ a with h | h
    ·exact Or.inl ⟨k+1,aJ,h,λj hj=>h1 j (by omega)⟩
    ·have h4:‖(ζ (k+1) ω).2-(ζ (k+1) ω).1‖<b:=by
      by_contra! hcon
      exact hL k (by omega) ⟨⟨h2,hG k (by omega)⟩,hcon⟩
     have h5:ζ (k+1) ω∈Ko R a b:=⟨hcl _,h,h4⟩
     refine Or.inr ⟨λj hj=>?_,⟨h2,hG k (by omega)⟩,h5⟩
     rcases i7.1 (Nat.lt_succ_of_le hj) with h6 | rfl
     ·exact h1 j (by omega)
     ·exact h5
 rcases key N aJ with h | h
 ·exact Or.inl h
 ·exact Or.inr h.1
end abstract_chain
def tg (n:ℕ) (h:ℝ≥0) (k:ℕ):ℝ≥0:=n+k*h
lemma tg_s (n:ℕ) (h:ℝ≥0) (k:ℕ):tg n h (k+1)=tg n h k+h:=by unfold tg;push_cast;ring
lemma tg_0 (n:ℕ) (h:ℝ≥0):tg n h 0=n:=by simp[tg]
lemma oO (n:ℕ) (h:ℝ≥0) {u:ℝ} (hu:(n:ℝ)<u):∀k,u<=tg n h k->∃j<k,u∈Icc (tg n h j:ℝ) (tg n h j+h:ℝ≥0):=λk=>by
 induction k with
 | zero=>intro h1;rw[tg_0] at h1;simp at h1;linarith
 | succ k ih=>
  intro h1
  rcases kv u (tg n h k) with h2 | h2
  ·obtain⟨j,h3,h4⟩:=ih h2;exact⟨j,by omega,h4⟩
  ·exact⟨k,by omega,h2.le,by rw[<-tg_s];exact h1⟩
lemma pv (hm:∀t,Measurable (W t)) (hc:∀ω,Continuous (W · ω)) {c:ℝ} (hc0:0<c) (n:ℕ) (T:ℝ≥0) :
  Tendsto (λN:ℕ=>μ.real (⋃k∈Finset.range (N+1),(Gd W c (tg n (T/(N+1:ℕ)) k) (T/(N+1:ℕ)))ᶜ)) atTop (𝓝 0):=by
 have h0:Tendsto (λN:ℕ=>μ (⋃k∈Finset.range (N+1),(Gd W c (tg n (T/(N+1:ℕ)) k) (T/(N+1:ℕ)))ᶜ)) atTop (𝓝 (μ (∅:Set Ω))):=by
  refine tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop μ (λN=>Finset.measurableSet_biUnion _ λk _=>(iJ hm _ _ (Gd_m _ _ _)).compl) λω=>?_
  have huc:UniformContinuousOn (W · ω) (Icc 0 (n+T)):=du.uniformContinuousOn_of_continuous (hc ω).continuousOn
  obtain⟨δ,hδ,h1⟩:=db.1 huc c hc0
  obtain⟨N0,hN0⟩:=eR ((T:ℝ)/δ)
  filter_upwards[nS N0] with N hN
  refine iff_of_false (λh2=>?_) (notMem_empty _)
  obtain⟨k,hk,h3⟩:=dX.1 h2
  refine h3 (cc.2 λq=>cc.2 λq' hq hq'=>?_)
  set h:ℝ≥0:=T/(N+1:ℕ)
  have hh:(h:ℝ)<δ:=by
   have:(h:ℝ)=T/(N+1:ℕ):=by simp[h]
   rw[this,dh (by positivity)];rw[dh hδ] at hN0
   have:(N0:ℝ)<=N:=by exact_mod_cast hN
   push_cast;nlinarith
  have hle:tg n h k+h<=n+T:=by
   rw[<-tg_s];unfold tg
   have:((k+1:ℕ):ℝ≥0)<=(N+1:ℕ):=by exact_mod_cast cR.1 hk
   have h5:((N+1:ℕ):ℝ≥0)*h=T:=mul_div_cancel₀ _ (by positivity)
   calc
    _<=(n:ℝ≥0)+(N+1:ℕ)*h:=by gcongr
    _=_:=by rw[h5]
  have hin:∀q:ℚ≥0,(q:ℝ≥0)<=1->tg n h k+q*h∈Icc 0 ((n:ℝ≥0)+T):=λq hq=>⟨by positivity,dm (by gcongr;exact aT (by positivity) hq) hle⟩
  have:=h1 _ (hin q hq) _ (hin q' hq') (by
   rw[g9];push_cast
   have b1:(((q:ℝ≥0):ℝ))<=1:=by exact_mod_cast hq
   have b2:(((q':ℝ≥0):ℝ))<=1:=by exact_mod_cast hq'
   have b3:0<=(((q:ℝ≥0):ℝ)):=iH _
   have b4:0<=(((q':ℝ≥0):ℝ)):=iH _
   refine dl ?_ hh
   have b5:=h.2
   change _<=(h:ℝ)
   have b6:(0:ℝ)<=h:=h.2
   rw[a9];constructor<;>nlinarith)
  rw[aq] at this;exact this.le
 rw[measure_empty] at h0
 have:=(ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
 simpa[gJ,ms] using this
lemma Ly.mono {U:ℂ× ℂ->ℝ} {p R0 R0' c1 c2:ℝ} (L:Ly R U p R0 c1 c2) (h0:0<R0') (h:R0'<=R0):Ly R U p R0' c1 c2:=
 ⟨L.hp,h0,L.hc1,L.s,L.lo,L.hi,L.dr,λx hx y hy hne hd=>L.p1 x hx y hy hne (hd.trans h),λx hx y hy hne hd=>L.p2 x hx y hy hne (hd.trans h)⟩
def Esc (X Y:ℝ≥0->Ω->ℂ) (r:ℝ) (n:ℕ) (T:ℝ≥0):Set Ω:={ω |∃u∈Icc (n:ℝ) (n+T:ℝ≥0),r<‖Y u.toNNReal ω-X u.toNNReal ω‖}
def Clo (X Y:ℝ≥0->Ω->ℂ) (r:ℝ) (n:ℕ) (T:ℝ≥0) (a:ℝ):Set Ω:=
 {ω |∃s∈Icc (n:ℝ) (n+T:ℝ≥0),‖Y s.toNNReal ω-X s.toNNReal ω‖<=a/\∃t∈Icc s (n+T:ℝ≥0),r<‖Y t.toNNReal ω-X t.toNNReal ω‖}
section reg
variable{U:ℂ× ℂ->ℝ} {p R0 c1 c2 a:ℝ} (L:Ly R U p R0 c1 c2) (ha:0<a) (b:ℝ)
include L ha
lemma offd {z:ℂ× ℂ} (hz:z∈KK R a b):z.1≠z.2:=λh=>by have:=hz.2.1;rw[h,bR,eO] at this;linarith
lemma Ly.c2at {z:ℂ× ℂ} (hz:z∈KK R a b):ContDiffAt ℝ 2 U z:=m9.1 (L.s z (offd L ha b hz)) 2
lemma Ly.cU:ContinuousOn U (KK R a b):=λz hz=>(L.c2at ha b hz).continuousAt.continuousWithinAt
lemma Ly.cA:ContinuousOn (λz=>Da U z) (KK R a b):=λz hz=>((L.c2at ha b hz).fderiv_right (m:=1) (by norm_num)).continuousAt.continuousWithinAt
lemma Ly.cB:ContinuousOn (λz=>Db U z) (KK R a b):=λz hz=>(((L.c2at ha b hz).fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt
lemma Ly.nn' {z:ℂ× ℂ} (hz:z∈KK R a b):0<=U z:=by
 have h1:=L.hc1.le
 exact dm (by positivity) (L.lo z.1 hz.1.1 z.2 hz.1.2 (offd L ha b hz))
end reg
lemma mv {s t:ℝ≥0} (h:s=t) {A:Set Ω} (hA:MeasurableSet[Fs W s] A):MeasurableSet[Fs W t] A:=h ▸ hA
lemma pN {a b:ℝ} {n:ℕ} {h:ℝ≥0} {c:ℝ} {A:Set Ω} (hA:MeasurableSet[Fs W n] A) {ζ:ℕ->Ω->ℂ× ℂ} (hζ:∀k,Measurable[Fs W (tg n h k)] (ζ k)) :
  ∀k,MeasurableSet[Fs W (tg n h k)] (Ein R a b A ζ (λk=>Gd W c (tg n h k) h) k)
 | 0=>(mv (tg_0 n h).symm hA).inter (hζ 0 (Ko_m a b))
 | k+1=>((kh (by rw[tg_s];exact le_self_add) _ (pN hA hζ k)).inter (mv (tg_s n h k).symm (Gd_m _ _ _))).inter (hζ (k+1) (Ko_m a b))
lemma rv (h:PB μ W) (hX:∀ᵐ ω∂μ,Drv R W X x0 ω) (hY:∀ᵐ ω∂μ,Drv R W Y y0 ω) {U:ℂ× ℂ->ℝ} {p R0 c1 c2:ℝ} (L:Ly R U p R0 c1 c2)
  {a R1 η c C:ℝ} (ha:0<a) (hR10:0<R1) (hη:0<η) (hC0:0<=C)
  (hC:∀z∈KK R a R1,‖Da U z‖<=C/\‖Db U z‖<=C/\(Db U z (1,1) (1,1)+Db U z (I,I) (I,I))/2+2*η<=0)
  (hst:∀{b X Y:ℝ->ℂ} {ν₁ ν₂:Measure ℝ},Sol R b X ν₁→Sol R b Y ν₂->∀{s t:ℝ},0<=s->s<=t->(∀u∈Icc s t,∀v∈Icc s t,‖b u-b v‖<=c) ->
   (X s,Y s)∈KK R a R1->U (X t,Y t)<=U (X s,Y s)+Qu U η (X s,Y s) (b t-b s)/\∀u∈Icc s t,a/2<=‖Y u-X u‖/\‖Y u-X u‖<=R0)
  {n:ℕ} {τ:ℝ≥0} {A:Set Ω} (hA:MeasurableSet[Fs W n] A) {X' Y':ℕ->Ω->ℂ} (x1:∀k,Measurable[Fs W (tg n τ k)] (X' k)) (x2:∀k,X (tg n τ k)=ᵐ[μ]X' k)
  (y1:∀k,Measurable[Fs W (tg n τ k)] (Y' k)) (y2:∀k,Y (tg n τ k)=ᵐ[μ]Y' k) (k:ℕ) :
  c1*R1^p*μ.real (Lou R a R1 A (λk ω=>(X' k ω,Y' k ω)) (λk=>Gd W c (tg n τ k) τ) k) +
   ∫ω in Ein R a R1 A (λk ω=>(X' k ω,Y' k ω)) (λk=>Gd W c (tg n τ k) τ) (k+1),U (X' (k+1) ω,Y' (k+1) ω)∂μ <=
  ∫ω in Ein R a R1 A (λk ω=>(X' k ω,Y' k ω)) (λk=>Gd W c (tg n τ k) τ) k,U (X' k ω,Y' k ω)∂μ +
   2*C*(μ.real (Ein R a R1 A (λk ω=>(X' k ω,Y' k ω)) (λk=>Gd W c (tg n τ k) τ) k \ Gd W c (tg n τ k) τ)+4*M4*(τ:ℝ)^2):=by
 set ζ:ℕ->Ω->ℂ× ℂ:=λk ω=>(X' k ω,Y' k ω)
 set G:ℕ→Set Ω:=λk=>Gd W c (tg n τ k) τ
 have hζ:∀k,Measurable[Fs W (tg n τ k)] (ζ k):=λk=>(x1 k).prodMk (y1 k)
 have hE:=pN (R:=R) (a:=a) (b:=R1) (c:=c) hA hζ
 have hEm:∀k,MeasurableSet (Ein R a R1 A ζ G k):=λk=>iJ h.m _ _ (hE k)
 have hGm:MeasurableSet (G k):=iJ h.m _ _ (Gd_m _ _ _)
 have hζm:∀k,Measurable (ζ k):=λk=>(hζ k).mono (iJ h.m _) aJ
 have hi:Indep (Fs W (tg n τ k)) (MeasurableSpace.comap (λω=>W (tg n τ k+τ) ω-W (tg n τ k) ω) inferInstance) μ:=
  indep_of_indep_of_le_right (h.indep (tg n τ k)) (nR (tg n τ k) τ).comap_le
 refine oC (m:=Fs W (tg n τ k)) (K:=KK R a R1) (η:=η) τ.2 (kT R a R1).measurableSet (L.cU ha R1) ((kT R a R1).exists_bound_of_continuousOn (L.cU ha R1)) (λz hz=>L.nn' ha R1 hz)
  (L.cA ha R1) (L.cB ha R1) hC hη.le hC0 (iJ h.m _) (h.mo (tg n τ k) τ) hi (hE k) (hζ k) (λω hω=>jG _ _ (mz k ω hω)) (hζm (k+1)) hGm (hEm (k+1))
  (((hEm k).inter hGm).inter (hζm (k+1) (Kx_m R1))) (λω hω=>jG _ _ (mz (k+1) ω hω)) ?_ au au ?_
 ·refine iG.2 λω h1 h2=>?_
  have h3:‖Y' (k+1) ω-X' (k+1) ω‖<R1:=h1.2.2.2
  have h4:R1<=‖Y' (k+1) ω-X' (k+1) ω‖:=h2.2
  linarith
 ·filter_upwards[hX,hY,x2 k,y2 k,x2 (k+1),y2 (k+1)] with ω dx dy e1 e2 e3 e4 hω
  obtain⟨_,ν₁,s1⟩:=dx
  obtain⟨_,ν₂,s2⟩:=dy
  have hz:ζ k ω∈KK R a R1:=jG _ _ (mz k ω hω.1)
  have q:=hst s1 s2 (s:=(tg n τ k:ℝ)) (t:=((tg n τ k+τ:ℝ≥0):ℝ)) (iH _) (by push_cast;linarith[τ.2]) (pM (h.c ω) hω.2) (by
   simp only[fa,e1,e2];exact hz)
  obtain⟨q1,q2⟩:=q
  have q3:=(q2 ((tg n τ k+τ:ℝ≥0):ℝ) ⟨by push_cast;linarith[τ.2],aJ⟩).1
  simp only[fa] at q1 q3
  rw[<-tg_s] at q1 q3
  rw[e1,e2,e3,e4] at q1
  rw[e3,e4] at q3
  rw[tg_s] at q1
  have mx:X' (k+1) ω∈closure R.D:=by rw[<-e3];simpa using s1.m (tg n τ (k+1):ℝ)
  have my:Y' (k+1) ω∈closure R.D:=by rw[<-e4];simpa using s2.m (tg n τ (k+1):ℝ)
  have hne:X' (k+1) ω≠Y' (k+1) ω:=λh=>by rw[h,bR,eO] at q3;linarith
  have lo:=L.lo _ mx _ my hne
  have h1:=L.hc1.le
  refine⟨dm (dm (by positivity) lo) q1,λ_=>q1,λhL=>dm (dm ?_ lo) q1⟩
  have h4:R1<=‖Y' (k+1) ω-X' (k+1) ω‖:=hL.2
  exact ab (Real.rpow_le_rpow hR10.le h4 L.hp.le) h1
lemma mS (h:PB μ W) (hX:∀ᵐ ω∂μ,Drv R W X x0 ω) (hY:∀ᵐ ω∂μ,Drv R W Y y0 ω) {U:ℂ× ℂ->ℝ} {p R0 c1 c2:ℝ} (L:Ly R U p R0 c1 c2)
  {a R1 ρ:ℝ} (ha:0<a) (hR10:0<R1) (hR1:R1<R0) (hρ0:0<=ρ) (hρ:ρ<R1) {n:ℕ} {A:Set Ω} (hA:MeasurableSet[Fs W n] A)
  (hAρ:∀ᵐ ω∂μ,ω∈A->‖Y n ω-X n ω‖<=ρ) (T:ℝ≥0) {ε:ℝ} (hε:0<ε) :
  μ.real ((A∩Esc X Y R0 n T)∩(Clo X Y R0 n T a)ᶜ)<=|c2| * ρ^p/(c1*R1^p)*μ.real A+ε:=by
 obtain⟨η,hη,c,hc,C,hC0,hC,hst⟩:=L.step ha hR1
 have hℓ:0<c1*R1^p:=iA L.hc1 (Real.rpow_pos_of_pos hR10 _)
 set ℓ:=c1*R1^p
 obtain⟨N,hN⟩:∃N:ℕ,(1+2*C/ℓ)*μ.real (⋃k∈Finset.range (N+1),(Gd W c (tg n (T/(N+1:ℕ)) k) (T/(N+1:ℕ)))ᶜ)+2*C/ℓ*(4*M4*(T:ℝ)^2*(1/((N:ℝ)+1)))<ε:=by
  have h1:=((pv h.m h.c hc n T (μ:=μ)).const_mul (1+2*C/ℓ)).add ((gv.const_mul (4*M4*(T:ℝ)^2)).const_mul (2*C/ℓ))
  simp only[cx,bG] at h1
  exact(h1.eventually_lt_const hε).exists
 set τ:ℝ≥0:=T/(N+1:ℕ)
 have hτ:(τ:ℝ)=T/((N:ℝ)+1):=by simp[τ]
 choose X' x1 x2 using λk:ℕ=>ga h.c hX (tg n τ k)
 choose Y' y1 y2 using λk:ℕ=>ga h.c hY (tg n τ k)
 have hs:=rv h hX hY L ha hR10 hη hC0 hC hst hA x1 x2 y1 y2
 set ζ:ℕ->Ω->ℂ× ℂ:=λk ω=>(X' k ω,Y' k ω)
 set G:ℕ→Set Ω:=λk=>Gd W c (tg n τ k) τ
 have hζ:∀k,Measurable[Fs W (tg n τ k)] (ζ k):=λk=>(x1 k).prodMk (y1 k)
 have hEm:∀k,MeasurableSet (Ein R a R1 A ζ G k):=λk=>iJ h.m _ _ (pN hA hζ k)
 have hGm:∀k,MeasurableSet (G k):=λk=>iJ h.m _ _ (Gd_m _ _ _)
 have hAm:MeasurableSet A:=iJ h.m _ _ hA
 have ch:=rK (μ:=μ) (U:=U) (c:=2*C) (e:=4*M4*(τ:ℝ)^2) (by positivity) (by have:=rP;positivity) (λz hz=>L.nn' ha R1 (jG _ _ hz)) hEm hGm hs (N+1)
 have st:∫ω in Ein R a R1 A ζ G 0,U (ζ 0 ω)∂μ<=|c2| * ρ^p*μ.real A:=by
  have b1:∀ᵐ ω∂μ,ω∈Ein R a R1 A ζ G 0->‖U (ζ 0 ω)‖<=|c2| * ρ^p:=by
   filter_upwards[hAρ,x2 0,y2 0] with ω h1 h2 h3 h4
   have h5:ζ 0 ω∈KK R a R1:=jG _ _ (mz 0 ω h4)
   have h6:=h1 h4.1
   rw[tg_0] at h2 h3;rw[h2,h3] at h6
   rw[k9 (L.nn' ha R1 h5)]
   refine(L.hi _ h5.1.1 _ h5.1.2 (offd L ha R1 h5)).trans ?_
   exact(af (aD _) (by positivity)).trans (ab (Real.rpow_le_rpow (ah _) h6 L.hp.le) (ar _))
  have b2:=norm_setIntegral_le_of_norm_le_const_ae (μ:=μ) (measure_lt_top _ (Ein R a R1 A ζ G 0)) (by rw[eA (hEm 0)];exact b1)
  refine(aD _).trans (b2.trans (ab (dd au) (by positivity)))
 have cov:((A∩Esc X Y R0 n T)∩(Clo X Y R0 n T a)ᶜ:Set Ω)≤ᵐ[μ]((⋃k∈Finset.range (N+1),(G k)ᶜ)∪⋃k∈Finset.range (N+1),Lou R a R1 A ζ G k:Set Ω):=by
  filter_upwards[hX,hY,hAρ,jn.2 x2,jn.2 y2] with ω dx dy h1 e1 e2 hω
  by_contra hcon
  have hcon':ω∉((⋃k∈Finset.range (N+1),(G k)ᶜ)∪⋃k∈Finset.range (N+1),Lou R a R1 A ζ G k:Set Ω):=hcon
  rw[mem_union,not_or] at hcon'
  have g1:∀k<N+1,ω∈G k:=λk hk=>by by_contra h2;exact hcon'.1 (dX.2 ⟨k,cR.2 hk,h2⟩)
  have g2:∀k<N+1,ω∉Lou R a R1 A ζ G k:=λk hk h2=>hcon'.2 (dX.2 ⟨k,cR.2 hk,h2⟩)
  obtain⟨⟨hωA,u,hu,hur⟩,hωC⟩:=hω
  obtain⟨_,ν₁,s1⟩:=dx
  obtain⟨_,ν₂,s2⟩:=dy
  have ez:∀k,ζ k ω=(X (tg n τ k) ω,Y (tg n τ k) ω):=λk=>by rw[e1,e2]
  have hcl:∀k,(ζ k ω).1∈closure R.D/\(ζ k ω).2∈closure R.D:=λk=>by rw[ez];exact⟨by simpa using s1.m (tg n τ k:ℝ),by simpa using s2.m (tg n τ k:ℝ)⟩
  have h0:‖(ζ 0 ω).2-(ζ 0 ω).1‖<=ρ:=by rw[ez,tg_0];exact h1 hωA
  have inn:∀j<N+1,ζ j ω∈Ko R a R1->∀u∈Icc (tg n τ j:ℝ) (tg n τ j+τ:ℝ≥0),‖Y u.toNNReal ω-X u.toNNReal ω‖<=R0:=λj hj hz u hu=>by
   exact((hst s1 s2 (s:=(tg n τ j:ℝ)) (t:=((tg n τ j+τ:ℝ≥0):ℝ)) (iH _) (by push_cast;linarith[τ.2]) (pM (h.c ω) (g1 j hj)) (by
    simp only[fa];rw[<-ez];exact jG _ _ hz)).2 u hu).2
  have hend:tg n τ (N+1)=n+T:=by unfold tg;congr 1;exact mul_div_cancel₀ _ (by positivity)
  have hun:(n:ℝ)<u:=by
   refine fd hu.1 λh=>?_
   rw[<-h] at hur;rw[Real.toNNReal_natCast] at hur;linarith[h1 hωA]
  have hu2:u<=tg n τ (N+1):=by rw[hend];exact hu.2
  rcases path hωA hcl (h0.trans_lt hρ) g1 g2 with⟨k,hk,h2,h3⟩ | h2
  ·rcases kv u (tg n τ k) with h4 | h4
   ·obtain⟨j,hj,h5⟩:=oO n τ hun k h4
    exact absurd (inn j (by omega) (h3 j hj) u h5) (kr.2 hur)
   ·refine hωC ⟨(tg n τ k:ℝ),⟨?_,h4.le.trans hu.2⟩,?_,u,⟨h4.le,hu.2⟩,hur⟩
    ·unfold tg;push_cast;have:0<=(k:ℝ)*τ:=by positivity
     linarith
    ·rw[ez] at h2;simp only[fa];exact h2
  ·obtain⟨j,hj,h5⟩:=oO n τ hun (N+1) hu2
   exact absurd (inn j hj (h2 j hj.le) u h5) (kr.2 hur)
 have fin1:μ.real ((A∩Esc X Y R0 n T)∩(Clo X Y R0 n T a)ᶜ)<=μ.real (⋃k∈Finset.range (N+1),(G k)ᶜ) +∑k∈Finset.range (N+1),μ.real (Lou R a R1 A ζ G k):=by
  refine(ld (cY _ _) (jV cov)).trans ?_
  exact(measureReal_union_le _ _).trans (by gcongr;exact measureReal_biUnion_finset_le _ _)
 set B:=μ.real (⋃k∈Finset.range (N+1),(G k)ᶜ)
 set S:=∑k∈Finset.range (N+1),μ.real (Lou R a R1 A ζ G k)
 have e5:((N+1:ℕ):ℝ)*(4*M4*(τ:ℝ)^2)=4*M4*(T:ℝ)^2*(1/((N:ℝ)+1)):=by rw[hτ];push_cast;field_simp
 rw[e5] at ch
 set Q:=4*M4*(T:ℝ)^2*(1/((N:ℝ)+1))
 have ch2:S<=|c2| * ρ^p/ℓ*μ.real A+2*C/ℓ*(B+Q):=by
  have e6:|c2| * ρ^p/ℓ*μ.real A+2*C/ℓ*(B+Q)=(|c2| * ρ^p*μ.real A+2*C*(B+Q))/ℓ:=by ring
  rw[e6,df hℓ];linarith
 have e7:(1+2*C/ℓ)*B+2*C/ℓ*Q=B+2*C/ℓ*(B+Q):=by ring
 rw[e7] at hN
 linarith
lemma rf (h:PB μ W) (hX:∀ᵐ ω∂μ,Drv R W X x0 ω) (hY:∀ᵐ ω∂μ,Drv R W Y y0 ω) {U:ℂ× ℂ->ℝ} {p R0 c1 c2:ℝ} (L:Ly R U p R0 c1 c2)
  {R1 ρ:ℝ} (hR10:0<R1) (hR1:R1<R0) (hρ0:0<=ρ) (hρ:ρ<R1) {n:ℕ} {A:Set Ω} (hA:MeasurableSet[Fs W n] A)
  (hAρ:∀ᵐ ω∂μ,ω∈A->‖Y n ω-X n ω‖<=ρ) :
  μ (A∩{ω |∃u:ℝ,(n:ℝ)<=u/\R0<‖Y u.toNNReal ω-X u.toNNReal ω‖})<=ENNReal.ofReal (|c2| * ρ^p/(c1*R1^p))*μ A:=by
 have hκ:0<=|c2| * ρ^p/(c1*R1^p):=by have:=L.hc1;positivity
 set κ:=|c2| * ρ^p/(c1*R1^p)
 have e1:ENNReal.ofReal κ*μ A=ENNReal.ofReal (κ*μ.real A):=by rw[ENNReal.ofReal_mul hκ,gJ,ENNReal.ofReal_toReal (cY _ _)]
 rw[e1]
 have fT:∀T:ℕ,μ (A∩Esc X Y R0 n T)<=ENNReal.ofReal (κ*μ.real A):=λT=>by
  have cov:(A∩Esc X Y R0 n T:Set Ω)≤ᵐ[μ](⋃j:ℕ,(A∩Esc X Y R0 n T)∩(Clo X Y R0 n T (1/((j:ℝ)+1)))ᶜ:Set Ω):=by
   filter_upwards[hX,hY] with ω dx dy hω
   obtain⟨_,ν₁,s1⟩:=dx
   obtain⟨_,ν₂,s2⟩:=dy
   obtain⟨δ,hδ,h1⟩:=Sol.close s2 s1 (T:=((n+(T:ℝ≥0):ℝ≥0):ℝ)) (ε:=R0) (by linarith)
   obtain⟨j,hj⟩:=(gv.eventually_le_const hδ).exists
   refine na.2 ⟨j,hω,λhcon=>?_⟩
   obtain⟨s,hs,h2,t,ht,h3⟩:=hcon
   exact absurd (h1 s ⟨dm (by positivity) hs.1,hs.2⟩ (h2.trans hj) t ht) (kr.2 h3)
  refine(jV cov).trans ?_
  have mono:Monotone λj:ℕ=>(A∩Esc X Y R0 n T)∩(Clo X Y R0 n T (1/((j:ℝ)+1)))ᶜ:=λi j hij=>by
   refine inter_subset_inter_right _ (compl_subset_compl.2 ?_)
   rintro ω ⟨s,hs,h2,h3⟩
   refine⟨s,hs,h2.trans ?_,h3⟩
   have:(i:ℝ)<=j:=by exact_mod_cast hij
   gcongr
  rw[mono.measure_iUnion]
  refine iSup_le λj=>?_
  rw[<-ENNReal.ofReal_toReal (cY μ _)]
  refine i8 (es λε hε=>?_)
  exact mS h hX hY L (a:=1/((j:ℝ)+1)) (by positivity) hR10 hR1 hρ0 hρ hA hAρ T hε
 have cov:A∩{ω |∃u:ℝ,(n:ℝ)<=u/\R0<‖Y u.toNNReal ω-X u.toNNReal ω‖}⊆⋃T:ℕ,A∩Esc X Y R0 n T:=by
  rintro ω ⟨hω,u,hu,hr⟩
  obtain⟨T,hT⟩:=qd (u-n)
  exact na.2 ⟨T,hω,u,⟨hu,by push_cast;linarith⟩,hr⟩
 refine(iu cov).trans ?_
 have mono:Monotone λT:ℕ=>A∩Esc X Y R0 n T:=λi j hij=>by
  refine inter_subset_inter_right _ ?_
  rintro ω ⟨u,hu,h3⟩
  have:(i:ℝ)<=j:=by exact_mod_cast hij
  exact⟨u,⟨hu.1,hu.2.trans (by push_cast;linarith)⟩,h3⟩
 rw[mono.measure_iUnion]
 exact iSup_le fT
lemma qV (h:PB μ W) (hX:∀ᵐ ω∂μ,Drv R W X x0 ω) (hY:∀ᵐ ω∂μ,Drv R W Y y0 ω) {U:ℂ× ℂ->ℝ} {p R0 c1 c2:ℝ} (L:Ly R U p R0 c1 c2) :
  ∀ᵐ ω∂μ,∃n:ℕ,∀u:ℝ,(n:ℝ)<=u->‖Y u.toNNReal ω-X u.toNNReal ω‖<=R0:=by
 set Z:Set Ω:={ω |∀n:ℕ,∃u:ℝ,(n:ℝ)<=u/\R0<‖Y u.toNNReal ω-X u.toNNReal ω‖}
 suffices hZ:μ Z=0 by
  filter_upwards[dY.1 hZ] with ω hω
  by_contra! hcon;exact hω hcon
 have hR0:=L.hR0
 choose X' x1 x2 using λn:ℕ=>ga h.c hX (n:ℝ≥0)
 choose Y' y1 y2 using λn:ℕ=>ga h.c hY (n:ℝ≥0)
 refine cZ (ENNReal.le_of_forall_pos_le_add λε hε _=>?_) (zero_le)
 rw[eo]
 have hℓ:0<c1*(R0/2)^p:=iA L.hc1 (Real.rpow_pos_of_pos (bF hR0) _)
 obtain⟨ρ,hρ0,hρ1,hρ2⟩:∃ρ > (0:ℝ),ρ<R0/2/\|c2| * ρ^p/(c1*(R0/2)^p)<=ε:=by
  have h1:Tendsto (λρ:ℝ=>|c2| * ρ^p/(c1*(R0/2)^p)) (𝓝 0) (𝓝 0):=by
   have:=((Real.continuousAt_rpow_const 0 p (Or.inr L.hp.le)).tendsto.const_mul |c2|).div_const (c1*(R0/2)^p)
   rwa [Real.zero_rpow L.hp.ne',cx,zero_div] at this
  have h2:=(h1.mono_left (aZ (s:=Ioi (0:ℝ)))).eventually_le_const (show(0:ℝ)<ε from hε)
  obtain⟨ρ,⟨h3,h4⟩,h5⟩:=((h2.and ((eventually_lt_nhds (bF hR0)).filter_mono aZ)).and (aQ:Ioi (0:ℝ)∈𝓝[>] 0)).exists
  exact⟨ρ,h5,h4,h3⟩
 let P:ℕ→Set Ω:=λn=>{ω | ‖Y' n ω-X' n ω‖<ρ}
 have hP:∀n:ℕ,MeasurableSet[Fs W n] (P n):=λn=>nsub2 (y1 n) (x1 n) l3
 let A:ℕ→Set Ω:=λn=>P n \ ⋃j∈Finset.range n,P j
 have hA:∀n:ℕ,MeasurableSet[Fs W n] (A n):=λn=>(hP n).diff (.biUnion (Finset.range n).countable_toSet λj hj=>
  kh (by exact_mod_cast (cR.1 hj).le) _ (hP j))
 have hdj:Pairwise (Function.onFun Disjoint A):=λi j hij=>by
  refine iG.2 λω h1 h2=>?_
  rcases lt_or_gt_of_ne hij with h | h
  ·exact h2.2 (dX.2 ⟨i,cR.2 h,h1.1⟩)
  ·exact h1.2 (dX.2 ⟨j,cR.2 h,h2.1⟩)
 have cov:Z≤ᵐ[μ](⋃n:ℕ,A n∩{ω |∃u:ℝ,(n:ℝ)<=u/\R0<‖Y u.toNNReal ω-X u.toNNReal ω‖}:Set Ω):=by
  filter_upwards[meet h hX hY hρ0,jn.2 x2,jn.2 y2] with ω h1 h2 h3 hZ
  classical
  have h4:∃n,ω∈P n:=by obtain⟨n,hn⟩:=h1;exact⟨n,by change ‖Y' n ω-X' n ω‖<ρ;rw[<-h2,<-h3];exact hn⟩
  refine na.2 ⟨Nat.find h4,⟨Nat.find_spec h4,λh5=>?_⟩,hZ _⟩
  obtain⟨j,hj,h6⟩:=dX.1 h5
  exact Nat.find_min h4 (cR.1 hj) h6
 calc
  μ Z<=∑' n:ℕ,μ (A n∩{ω |∃u:ℝ,(n:ℝ)<=u/\R0<‖Y u.toNNReal ω-X u.toNNReal ω‖}):=(jV cov).trans (measure_iUnion_le _)
  _<=∑' n:ℕ,(ε:ℝ≥0∞)*μ (A n):=ENNReal.tsum_le_tsum λn=>by
   refine(rf h hX hY L (bF hR0) (half_lt_self hR0) hρ0.le hρ1 (hA n) ?_).trans ?_
   ·filter_upwards[x2 n,y2 n] with ω h1 h2 h3
    rw[h1,h2];exact fy h3.1
   ·gcongr
    exact(i8 hρ2).trans (by simp)
  _=ε*μ (⋃n,A n):=by rw[ENNReal.tsum_mul_left,measure_iUnion hdj λn=>iJ h.m _ _ (hA n)]
  _<=ε:=bK (by positivity) prob_le_one
lemma pp (h:PB μ W) (hX:∀ᵐ ω∂μ,Drv R W X x0 ω) (hY:∀ᵐ ω∂μ,Drv R W Y y0 ω) :
  ∀ᵐ ω∂μ,Tendsto (λt:ℝ≥0=>dist (X t ω) (Y t ω)) atTop (𝓝 0):=by
 obtain⟨U,p,R0,c1,c2,L⟩:=oh R
 have h1:∀j:ℕ,∀ᵐ ω∂μ,∃n:ℕ,∀u:ℝ,(n:ℝ)<=u->‖Y u.toNNReal ω-X u.toNNReal ω‖<=min R0 (1/((j:ℝ)+1)):=λj=>
  qV h hX hY (L.mono (iR L.hR0 (by positivity)) (aO _ _))
 filter_upwards[jn.2 h1] with ω hω
 refine jU.2 λε hε=>?_
 obtain⟨j,hj⟩:=(gv.eventually_lt_const hε).exists
 obtain⟨n,hn⟩:=hω j
 refine⟨n,λt ht=>?_⟩
 have:=hn t (by exact_mod_cast ht.le)
 rw[fa] at this
 rw[aP,cH,al dist_nonneg,jk,aq]
 exact(this.trans (aI _ _)).trans_lt hj
end
end
section
open Complex Metric Set MeasureTheory ProbabilityTheory InnerProductSpace Filter Topology OMA.S_burdzy_synchronous_coupling_bounded_domain
open scoped NNReal ENNReal RealInnerProductSpace
section driver
variable{Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
lemma nh {B:ℝ≥0->Ω->ℝ} (h:IsBrownianReal B μ):∃V:ℝ≥0->Ω->ℝ,(∀t,Measurable (V t))/\(∀ω,Continuous (V · ω))/\∀ᵐ ω∂μ,∀t,V t ω=B t ω:=by
 have hm:∀q:ℚ≥0,AEMeasurable (B q) μ:=λq=>h.toIsPreBrownianReal.aemeasurable _
 have hg:∀ᵐ ω∂μ,Continuous (B · ω)/\∀q:ℚ≥0,B q ω=(hm q).mk _ ω:=h.cont.and (jn.2 λq=>(hm q).ae_eq_mk)
 set N:=toMeasurable μ {ω | ¬(Continuous (B · ω)/\∀q:ℚ≥0,B q ω=(hm q).mk _ ω)}
 have hN:MeasurableSet N:=measurableSet_toMeasurable _ _
 have hN0:μ N=0:=(measure_toMeasurable _).trans (ae_iff.1 hg)
 have good:∀ω∉N,Continuous (B · ω)/\∀q:ℚ≥0,B q ω=(hm q).mk _ ω:=λω hω=>by by_contra hcon;exact hω (subset_toMeasurable _ _ hcon)
 let V:ℝ≥0->Ω->ℝ:=λt=>Nᶜ.indicator (B t)
 have hd:DenseRange ((↑):ℚ≥0->ℝ≥0):=by
  refine Metric.dense_iff.2 λu r hr=>?_
  obtain⟨q,h1,h2⟩:=exists_rat_btwn (show(u:ℝ)<u+r by linarith)
  have hq:0<=q:=by exact_mod_cast u.2.trans h1.le
  let p:ℚ≥0:=⟨q,hq⟩
  have e:((p:ℝ≥0):ℝ)=q:=rfl
  refine⟨p,?_,mem_range_self p⟩
  rw[bV,g9,e,fF];constructor<;>linarith
 have hVc:∀ω,Continuous (V · ω):=λω=>by
  by_cases hω:ω∈N
  ·have:(V · ω)=λ_=>0:=by funext t;simp[V,hω]
   rw[this];exact ai
  ·have:(V · ω)=(B · ω):=by funext t;exact bE hω _
   rw[this];exact(good ω hω).1
 have hVq:∀q:ℚ≥0,Measurable (V q):=λq=>by
  have:V q=Nᶜ.indicator ((hm q).mk _):=by
   funext ω
   by_cases hω:ω∈N
   ·simp[V,hω]
   ·simp only[V,bE (show ω∈Nᶜ from hω)];exact(good ω hω).2 q
  rw[this];exact(hm q).measurable_mk.indicator hN.compl
 refine⟨V,λt=>?_,hVc,?_⟩
 ·obtain⟨u,hu,hl⟩:=pP.1 (hd t)
  choose q hq using hu
  refine measurable_of_tendsto_metrizable (f:=λn=>V (q n)) (λn=>hVq _) (tendsto_pi_nhds.2 λω=>?_)
  have:=((hVc ω).tendsto t).comp hl
  refine this.congr λn=>?_
  simp only[Function.comp,hq]
 ·filter_upwards[dY.1 hN0] with ω hω t
  exact bE hω _
lemma rB {B0 B1:ℝ≥0->Ω->ℝ} (h0:IsBrownianReal B0 μ) (h1:IsBrownianReal B1 μ) (hi:IndepFun (λω t=>B0 t ω) (λω t=>B1 t ω) μ) :
  ∃W:ℝ≥0->Ω->ℂ,PB μ W/\∀ᵐ ω∂μ,∀t,W t ω=⟨B0 t ω,B1 t ω⟩:=by
 obtain⟨V0,a1,a2,a3⟩:=nh h0
 obtain⟨V1,b1,b2,b3⟩:=nh h1
 refine⟨λt ω=>⟨V0 t ω,V1 t ω⟩,⟨λt=>?_,λω=>?_,?_,?_,?_⟩,?_⟩
 ·exact Complex.measurableEquivRealProd.symm.measurable.comp ((a1 t).prodMk (b1 t))
 ·exact Complex.equivRealProdCLM.symm.continuous.comp ((a2 ω).prodMk (b2 ω))
 ·exact h0.toIsPreBrownianReal.congr λt=>by filter_upwards[a3] with ω h;exact(h t).symm
 ·exact h1.toIsPreBrownianReal.congr λt=>by filter_upwards[b3] with ω h;exact(h t).symm
 ·exact hi.congr (by filter_upwards[a3] with ω h;funext t;exact(h t).symm) (by filter_upwards[b3] with ω h;funext t;exact(h t).symm)
 ·filter_upwards[a3,b3] with ω h1 h2 t
  rw[h1,h2]
end driver
def toC:Plane ≃ₗᵢ[ℝ] ℂ:=Complex.orthonormalBasisOneI.repr.symm
lemma nX (x:Plane):toC x=⟨x 0,x 1⟩:=by unfold toC;rw[Complex.orthonormalBasisOneI_repr_symm_apply];apply dF<;>simp
lemma oc {R:Room} {x:ℂ} (hx:x∈frontier R.D) {n:ℂ} (hn:‖n‖=1) (h:∀v:ℂ,0<dt v n->∀ᶠ ε in 𝓝[>] (0:ℝ),x+ε•v∈R.D):n=nn R x:=by
 obtain⟨C,hC1,hC⟩:=jZ R
 have key:∀v:ℂ,0<dt v n->0<=dt v (nn R x):=λv hv=>by
  have h1:∀ᶠ ε in 𝓝[>] (0:ℝ),-(C*‖v‖^2*ε)<=dt v (nn R x):=by
   filter_upwards[h v hv,aQ] with ε h2 h3
   have h3':(0:ℝ)<ε:=h3
   have h4:=hC x hx _ (ag h2)
   rw[cX,il,lL,fo,k9 h3'.le,il] at h4
   have h5:ε * -(C*‖v‖^2*ε)<=ε*dt v (nn R x):=by nlinarith
   exact le_of_mul_le_mul_left h5 h3'
  have h6:Tendsto (λε:ℝ=>-(C*‖v‖^2*ε)) (𝓝[>] 0) (𝓝 0):=by
   have:Continuous λε:ℝ=>-(C*‖v‖^2*ε):=by fun_prop
   have h7:=(this.tendsto 0).mono_left (aZ (s:=Ioi (0:ℝ)))
   simpa using h7
  exact gq h6 h1
 have h1:=dz n;have h2:=dz (nn R x)
 rw[hn] at h1;rw[gh hx] at h2
 set s:=dt n (nn R x)
 have hs1:dt (n-nn R x) (n-nn R x)=2-2*s:=by
  simp only[jw,il _ (n-nn R x)]
  rw[h1,h2,il (nn R x) n];ring
 have hsle:s<=1:=by
  have:0<=dt (n-nn R x) (n-nn R x):=by rw[dz];positivity
  linarith
 have h3:∀δ > (0:ℝ),0<=s-1+δ*s:=λδ hδ=>by
  have e1:∀w:ℂ,dt (n-nn R x+δ•n) w=dt n w-dt (nn R x) w+δ*dt n w:=λw=>by unfold dt;simp;ring
  have:=key (n-nn R x+δ•n) (by rw[e1,h1,il];simp only[dW];change 0<1-s+δ*1;linarith)
  rw[e1,h2] at this;simpa using this
 have h4:1<=s:=by
  refine es λδ hδ=>?_
  have:=h3 δ hδ
  nlinarith
 have h5:‖n-nn R x‖^2=0:=by
  have h6:‖n-nn R x‖^2=2-2*s:=by rw[<-dz,hs1]
  have:0<=‖n-nn R x‖^2:=by positivity
  linarith
 exact dD.1 (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h5))
lemma pV {D:Set Plane} {normal:Plane->Plane} (h1:IsOpen D) (h2:IsConnected D) (h3:Bornology.IsBounded D) (h4:HasSmoothInwardNormal D normal) :
  ∃R:Room,R.D=toC '' D/\∀x∈frontier D,toC (normal x)=nn R (toC x):=by
 have hfr:frontier (toC '' D)=toC '' frontier D:=(toC.toHomeomorph.image_frontier D).symm
 have hio:IsOpen (toC '' D):=toC.toHomeomorph.isOpenMap D h1
 have mem:∀y:ℂ,y∈toC '' D↔toC.symm y∈D:=λy=>⟨λ⟨x,hx,h⟩=>by rw[<-h,toC.symm_apply_apply];exact hx,λh=>⟨_,h,toC.apply_symm_apply y⟩⟩
 have data:∀x∈frontier D,∃(g:ℂ->ℝ) (c:ℝ),AnalyticAt ℝ g (toC x)/\g (toC x)=0/\0<c/\(∀v,fderiv ℝ g (toC x) v=c*dt v (toC (normal x)))/\∀ᶠ y in 𝓝 (toC x),(y∈toC '' D↔0<g y):=λx hx=>by
  obtain⟨_,U,g,c,a1,a2,a3,a4,a5,a6,a7⟩:=h4.2 x hx
  have b1:ContDiffAt ℝ ⊤ g x:=a3.contDiffAt (a1.mem_nhds a2)
  have b2:AnalyticAt ℝ g x:=b1.analyticAt
  have b3:AnalyticAt ℝ g (toC.symm (toC x)):=by rw[toC.symm_apply_apply];exact b2
  refine⟨g∘toC.symm,c,b3.comp (toC.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _),by simp[a5],a6,λv=>?_,?_⟩
  ·have c1:HasFDerivAt g (fderiv ℝ g x) (toC.symm (toC x)):=by rw[toC.symm_apply_apply];exact b2.differentiableAt.hasFDerivAt
   have c2:=c1.comp (toC x) toC.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
   have c3:fderiv ℝ (g∘toC.symm) (toC x)=_:=c2.fderiv
   rw[c3]
   change fderiv ℝ g x (toC.symm v)=_
   rw[a7]
   congr 1
   rw[<-toC.inner_map_map,toC.apply_symm_apply]
   unfold dt;rw[Complex.inner];simp
  ·have c1:∀ᶠ y in 𝓝 (toC x),toC.symm y∈U:=by
    have:=toC.symm.continuous.tendsto (toC x)
    rw[toC.symm_apply_apply] at this
    exact this.eventually (a1.mem_nhds a2)
   filter_upwards[c1] with y hy
   rw[mem];exact a4 _ hy
 obtain⟨R,hR⟩:=mb hio (h2.image _ toC.continuous.continuousOn) (toC.lipschitz.isBounded_image h3) (λy hy=>by
  rw[hfr] at hy;obtain⟨x,hx,rfl⟩:=hy
  obtain⟨g,c,d1,d2,d3,d4,d5⟩:=data x hx
  refine⟨g,d1,d2,λh0=>?_,d5⟩
  have:=d4 (toC (normal x))
  rw[h0,dz,toC.norm_map,(h4.2 x hx).1] at this
  simp at this;linarith)
 refine⟨R,hR,λx hx=>?_⟩
 obtain⟨g,c,d1,d2,d3,d4,d5⟩:=data x hx
 refine oc (by rw[hR,hfr];exact mem_image_of_mem _ hx) (by rw[toC.norm_map];exact(h4.2 x hx).1) λv hv=>?_
 have hl:HasDerivAt (λt:ℝ=>g (toC x+t•v)) (c*dt v (toC (normal x))) 0:=by
  have h5:HasDerivAt (λt:ℝ=>toC x+t•v) v 0:=by simpa using((bu (0:ℝ)).smul_const v).const_add (toC x)
  have h6:HasFDerivAt g (fderiv ℝ g (toC x)) (toC x+(0:ℝ)•v):=by rw[dH,bG];exact d1.differentiableAt.hasFDerivAt
  have h7:=h6.comp_hasDerivAt (0:ℝ) h5
  rw[d4] at h7;exact h7
 have hpos:0<c*dt v (toC (normal x)):=iA d3 hv
 have h8:∀ᶠ t in 𝓝[>] (0:ℝ),0<g (toC x+t•v):=by
  have h9:=hl.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  filter_upwards[h9,aQ] with t h10 h11
  have h12:(0:ℝ)<t:=h11
  simp only[eo,dH,bG,d2,cH,ap] at h10
  exact(mul_pos_iff_of_pos_left (inv_pos.2 h12)).1 h10
 have h10:Tendsto (λt:ℝ=>toC x+t•v) (𝓝[>] 0) (𝓝 (toC x)):=by
  have:Continuous λt:ℝ=>toC x+t•v:=by fun_prop
  have h11:=(this.tendsto 0).mono_left (aZ (s:=Ioi (0:ℝ)))
  simpa using h11
 filter_upwards[h8,h10.eventually d5] with t h11 h12
 rw[hR];exact h12.2 h11
lemma q7 {R:Room} {D:Set Plane} {normal:Plane->Plane} (hR:R.D=toC '' D) (hn:∀x∈frontier D,toC (normal x)=nn R (toC x)) (hop:IsOpen D) (hnm:Measurable normal)
  {x₀:Plane} {B X:ℝ≥0->Plane} {L:StieltjesFunction ℝ} (h:Reflects D normal x₀ B X L) :
  Sol R (λt=>toC (B t.toNNReal)) (λt=>toC (X t.toNNReal)) L.measure:=by
 obtain⟨a1,a2,a3,a4,a5,a6⟩:=h
 have hz:∀ᵐ s∂L.measure,0<=s->X s.toNNReal∈frontier D:=by
  filter_upwards[dY.1 a5] with s hs h0
  rw[hop.frontier_eq];exact⟨a4 _,λh1=>hs ⟨h0,h1⟩⟩
 haveI hat:NullSingletonClass L.measure:=⟨λx=>by rw[StieltjesFunction.measure_singleton,(a2.continuousAt.continuousWithinAt).leftLim_eq,bR,ENNReal.ofReal_zero]⟩
 have hXc:Continuous λt:ℝ=>X t.toNNReal:=a1.comp qi
 have hint:∀s t:ℝ,0<=s->IntegrableOn (λu=>normal (X u.toNNReal)) (Ioc s t) L.measure:=λs t hs=>by
  haveI:IsFiniteMeasure (L.measure.restrict (Ioc s t)):=⟨by rw[bJ];exact bU _ s t⟩
  refine kg (hnm.comp hXc.measurable).aestronglyMeasurable 1 ?_
  filter_upwards[ae_restrict_of_ae hz,jW bg] with u h1 h2
  have h3:=hn _ (h1 (hs.trans h2.1.le))
  change ‖normal (X u.toNNReal)‖<=1;rw[<-toC.norm_map,h3];exact fx R _
 refine⟨inferInstance,hat,toC.continuous.comp hXc,λt=>?_,?_,λs t hs hst=>?_⟩
 ·rw[hR,<-show toC '' closure D=closure (toC '' D) from toC.toHomeomorph.image_closure D];exact mem_image_of_mem _ (a4 _)
 ·convert a5 using 3
  ext s;rw[hR];simp
 ·have ht:=hs.trans hst
  have e1:=a6 s.toNNReal
  have e2:=a6 t.toNNReal
  rw[ml s hs] at e1
  rw[ml t ht] at e2
  have e3:∫u in Ioc 0 t,normal (X u.toNNReal)∂L.measure =∫u in Ioc 0 s,normal (X u.toNNReal)∂L.measure +∫u in Ioc s t,normal (X u.toNNReal)∂L.measure:=by rw[<-setIntegral_union (kP aJ) bg (hint 0 s aJ) (hint s t hs),gO hs hst]
  have e4:∫u in Ioc s t,nn R (toC (X u.toNNReal))∂L.measure=toC (∫u in Ioc s t,normal (X u.toNNReal)∂L.measure):=by
   have h5:=toC.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (hint s t hs)
   refine jo ?_ h5
   refine setIntegral_congr_ae bg ?_
   filter_upwards[hz] with u h1 h2
   exact(hn _ (h1 (hs.trans h2.1.le))).symm
  rw[e4,<-fp,<-fp,<-d8,e1,e2,e3]
  congr 1;abel
lemma rT:¬ (type_of% @OMA.S_burdzy_synchronous_coupling_bounded_domain.main):=by
 rintro⟨D,normal,x₀,y₀,h1,h2,h3,h4,hx₀,hy₀,Ω,mΩ,μ,hμ,B,X,Y,Lx,Ly,hB,hi,hm,hr,hpos⟩
 obtain⟨R,hR,hn⟩:=pV h1 h2 h3 h4
 obtain⟨W,hW,hWB⟩:=rB (hB 0) (hB 1) hi
 have z0:∀ᵐ ω∂μ,B 0 ω=0:=by
  filter_upwards[(hB 0).toIsPreBrownianReal.eval_zero_ae_eq_zero,(hB 1).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω a b
  ext i;fin_cases i
  ·exact a
  ·exact b
 have drv:∀{X:ℝ≥0->Ω->Plane} {x₀:Plane} {L:Ω→StieltjesFunction ℝ},(∀ᵐ ω∂μ,Reflects D normal x₀ (λt=>B t ω) (λt=>X t ω) (L ω)) ->
   ∀ᵐ ω∂μ,Drv R W (λt ω=>toC (X t ω)) (toC x₀) ω:=λ{X x₀ L} h=>by
  filter_upwards[h,hWB,z0] with ω a b c
  refine⟨?_,(L ω).measure,?_⟩
  ·have e:X 0 ω=x₀+B 0 ω +∫(s:ℝ) in Ioc 0 ((0:ℝ≥0):ℝ),normal (X s.toNNReal ω)∂(L ω).measure:=a.2.2.2.2.2 0
   rw[c] at e;simp at e;change toC (X 0 ω)=toC x₀;rw[e]
  ·have s:=q7 hR hn h1 h4.1 a
   have e:(λt:ℝ=>W t.toNNReal ω)=λt:ℝ=>toC (B t.toNNReal ω):=by funext t;rw[b,nX]
   rw[e];exact s
 have key:=pp hW (drv (hr.mono λ_ h=>h.1)) (drv (hr.mono λ_ h=>h.2))
 refine hpos.ne' ?_
 rw[<-ae_iff]
 filter_upwards[key] with ω h
 simpa only[toC.dist_map] using h
end
end
end TW
theorem OMA.disproof : ¬ (type_of% @OMA.S_burdzy_synchronous_coupling_bounded_domain.main) := TW.rT
