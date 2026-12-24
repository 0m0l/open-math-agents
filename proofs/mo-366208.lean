import OMAStatements.S_mo_366208
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Qify
/-! Disproof of MathOverflow 366208 at lam = 8: builds a stationary Exp(1) barrier process and proves E[tau] <= 36/49 with negative stopped drift integral. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Function Real OMA.S_mo_366208
open scoped ENNReal NNReal Topology
open ENNReal (ofReal toReal)
open Real (toNNReal)
open List (ofFn finRange)
open Or (inl inr)
open Nat (floor factorial)
abbrev R:=ℝ
abbrev N:=ℕ
abbrev Z:=ℤ
abbrev K:=ℝ≥0
abbrev E:=ℝ≥0∞
abbrev aa:=MeasurableSpace
abbrev ac:=Finset.range
abbrev ad{a b c}[MeasurableSpace a][MeasurableSpace b][MeasurableSpace c]{g:a×b->c}(h:Measurable g):=(@measurable_fst a b _ _).prodMk h
abbrev af{a b}[MeasurableSpace a][MeasurableSpace b]:=Measurable (α:=a) (β:=b)
abbrev ag{a}[MeasurableSpace a]:=MeasurableSet (α:=a)
abbrev ah{a}{m:MeasurableSpace a}:=@IsProbabilityMeasure a m
abbrev ai{a}{m:MeasurableSpace a}:=@IsFiniteMeasure a m
abbrev aj:=Measure
abbrev ak{a b}[MeasurableSpace a][MeasurableSpace b](f:a->b)(m:Measure a:=by volume_tac):=AEMeasurable f m
abbrev al{a b}[TopologicalSpace a][TopologicalSpace b](f:a->b):=ContinuousWithinAt f
abbrev am{a b}[NormedAddCommGroup a][NormedSpace R a][NormedAddCommGroup b][NormedSpace R b]:=Differentiable R (E:=a) (F:=b)
abbrev an{a}(f:a->R):=Summable f
abbrev ao:=Classical.propDecidable
abbrev ap:=Finset
alias aq:=Filter.Eventually.of_forall
alias ar:=Filter.Tendsto.fst_nhds
alias au:=Filter.Tendsto.snd_nhds
alias av:=Measurable.nat_floor
alias aw:=Measure.QuasiMeasurePreserving.ae
abbrev ax(x:R×R):=ContinuousLinearMap.apply R R x
abbrev ay{a}{b:a->Type*}:=Set.pi (Set.univ:Set a) (α:=b)
abbrev az{a}[Fintype a]{b:a->Type*}[∀i,MeasurableSpace (b i)]:=Measure.pi (α:=b)
alias ⟨aA,_⟩:=Finset.mem_range
alias ⟨_,aB⟩:=Finset.mem_range
alias ⟨_,aC⟩:=sub_nonneg
alias ⟨_,aD⟩:=inv_nonneg
alias ⟨_,aE⟩:=Real.exp_le_one_iff
alias ⟨_,aF⟩:=Nat.cast_le
alias ⟨aG,_⟩:=Subtype.coe_le_coe
alias aH:=MeasureTheory.ae_of_all
alias aI:=measurable_const
alias aJ:=measurable_id
alias aK:=measurable_fst
alias aL:=measurable_snd
alias aM:=measurable_pi_apply
alias aN:=measurable_pi_lambda
alias aO:=continuous_const
alias aP:=continuous_id
alias aQ:=MeasureTheory.integrable_const
abbrev aR:=gaussianReal 0 1
abbrev aS:=gaussianReal
abbrev aT{a}{b:a->Type}[m:∀i,MeasurableSpace (b i)]:=@Measure.infinitePi a b m
abbrev aU:=barrierGenerator
abbrev aV:=IsBoundedC2
abbrev aW{a}{m:MeasurableSpace a}:=IsBarrierProcess (Ω:=a) (mΩ:=m)
abbrev aX{a}{m:MeasurableSpace a}:=@HasStationaryExpLaw a m
abbrev aY:=barrierDrift
alias jr:=Measure.isProbabilityMeasure_map
alias js:=Real.norm_eq_abs
alias jt:=Measure.map_apply
alias ju:=mul_le_mul_of_nonneg_left
alias jv:=measurableSet_eq_fun
alias jw:=Measure.map_map
alias jx:=measurableSet_lt
alias jy:=isProbabilityMeasure_expMeasure
alias jz:=measurableSet_le
alias jA:=Real.exp_pos
alias jB:=indicator_of_notMem
alias jC:=if_pos
alias jD:=if_neg
alias jE:=Real.coe_toNNReal
alias jF:=indicator_of_mem
alias jG:=mul_nonneg
alias jH:=Measure.map_prod_map
alias jI:=Measure.quasiMeasurePreserving_fst
alias jJ:=ENNReal.ofReal_le_ofReal
alias jK:=measurableSet_Ioi
alias jL:=abs_of_nonneg
alias jM:=Nat.lt_floor_add_one
alias jN:=Finset.sum_congr
alias jO:=Integrable.of_bound
alias jP:=mem_preimage
alias jQ:=ENNReal.toReal_ofReal
alias jR:=ENNReal.ofReal_toReal
alias jS:=Measure.restrict_apply
alias jT:=MeasurableSet.iUnion
alias jU:=smul_eq_mul
alias jV:=Nat.cast_nonneg
alias jW:=MeasurableSet.univ
alias jX:=hasDerivAt_id
alias jY:=Measure.smul_apply
alias jZ:=measureReal_def
alias j1:=List.filter_cons
alias j2:=min_eq_right
alias j3:=Measure.infinitePi_pi
alias j4:=Measurable.ite
alias j5:=mul_le_mul_of_nonneg_right
alias j6:=div_le_div_of_nonneg_right
alias j7:=eq_or_lt_of_le
alias j8:=measurable_of_countable
alias j9:=min_le_right
alias ka:=le_rfl
alias kb:=measure_univ
alias kc:=Measure.prod_prod
alias kd:=Real.norm_of_nonneg
alias ke:=ENNReal.ofReal_lt_top
alias kf:=ENNReal.toReal_nonneg
alias kg:=setIntegral_congr_fun
alias kh:=abs_nonneg
alias ki:=integral_indicator
alias kj:=integral_const_mul
alias kk:=Measure.map_id
alias km:=mem_inter_iff
alias kn:=Convex.norm_image_sub_le_of_norm_deriv_le
alias ko:=tendsto_integral_of_dominated_convergence
alias kp:=lintegral_indicator_one
alias kq:=measurableSet_singleton
alias kr:=le_max_left
alias ks:=zero_lt_one
alias kt:=min_le_left
alias ku:=Finset.sum_range_succ
alias kv:=sub_zero
alias kw:=ENNReal.ofReal_lt_ofReal_iff
alias kx:=tendsto_const_nhds
alias ky:=integral_congr_ae
alias kz:=Set.mem_ofPred
alias kA:=max_eq_right
alias kB:=add_nonneg
alias kC:=min_eq_left
alias kD:=Nat.floor_le
alias kE:=ENNReal.ofReal_mul
alias kF:=List.flatMap_singleton
alias kG:=lt_of_le_of_lt
alias kH:=hasDerivAt_const
alias kI:=div_lt_iff₀
alias kJ:=mul_one
alias kK:=measure_ne_top
alias kL:=measurableSet_Ioo
alias kM:=List.mem_cons_self
alias kN:=mul_le_mul
alias kO:=Real.add_one_le_exp
alias kP:=lintegral_indicator
alias kQ:=integral_map
alias kR:=List.map_cons
alias kS:=Real.exp_add
alias kT:=Measure.restrict_apply_univ
alias kU:=measurable_measure_prodMk_left
alias kV:=Measure.prod_apply
alias kW:=mul_zero
alias kX:=lt_of_le_of_ne
alias kY:=ENNReal.ofReal_ne_top
alias kZ:=le_max_right
alias k1:=ENNReal.toReal_mono
alias k2:=List.flatMap_append
alias k3:=mem_insert
alias k4:=sq_nonneg
alias k5:=ae_restrict_mem
alias k6:=Finset.sum_eq_single
alias k7:=mul_comm
alias k8:=integral_sub
alias k9:=le_antisymm
alias la:=measure_mono_null
alias lb:=add_zero
alias lc:=Finset.sum_eq_zero
alias ld:=abs_of_pos
alias lf:=squareCylinders_eq_iUnion_image
alias lg:=Real.volume_singleton
alias lh:=Finset.measurable_sum
alias li:=List.filterMap_cons
alias lj:=lintegral_const_mul
alias lk:=Measure.restrict_congr_set
alias ll:=Finset.prod_congr
alias lm:=div_le_iff₀
alias ln:=ofReal_integral_eq_lintegral_ofReal
alias lo:=Measure.map_fst_prod
alias lp:=Nat.add_le_add_right
alias lq:=Measure.quasiMeasurePreserving_snd
alias ls:=measurable_prodMk_left
alias lu:=List.ofFn_succ
alias lv:=generateFrom_squareCylinders
alias lw:=Finset.mem_range
alias lx:=MeasurableSet.pi
alias ly:=abs_of_nonpos
alias lz:=MeasurableSet.univ_pi
alias lA:=MeasurableSpace.isPiSystem_measurableSet
alias lB:=Real.dist_eq
alias lC:=abs_mul
alias lD:=setIntegral_const
alias lE:=mul_assoc
alias lF:=List.mem_cons_of_mem
alias lG:=norm_nonneg
alias lH:=Measure.prod_eq
alias lI:=lintegral_congr
alias lJ:=ENNReal.ofReal_coe_nnreal
alias lK:=add_le_add
alias lL:=one_mul
alias lM:=zero_le_one
alias lN:=eventually_of_mem
alias lO:=measurableSet_Iic
alias lP:=Real.exp_zero
alias lQ:=mem_univ
alias lR:=lintegral_prod
alias lS:=List.range_succ
alias lT:=MeasurableSet.iInter
alias lU:=Int.lt_floor_add_one
alias lV:=contDiff_succ_iff_deriv
alias lW:=Finset.sum_nonneg
alias lX:=Nat.lt_succ_of_le
alias lY:=measurableSet_Ici
alias lZ:=abs_add_le
alias l0:=sub_self
alias l1:=measurable_of_tendsto_metrizable
alias l2:=one_smul
alias l3:=max_eq_left
alias l4:=Measurable.ennreal_ofReal
alias l5:=lintegral_eq_zero_iff
alias l6:=ENNReal.toReal_le_of_le_ofReal
alias l7:=ENNReal.ofReal_one
alias l8:=Measure.measurePreserving_swap
alias l9:=div_le_one
alias ma:=measureReal_nonneg
alias mb:=tendsto_one_div_add_atTop_nhds_zero_nat
alias mc:=le_div_iff₀
alias md:=measure_mono
alias me:=integral_add
alias mf:=variance_id_gaussianReal
alias mg:=Finset.mem_coe
alias mh:=Nat.succ_le_of_lt
alias mi:=Real.toNNReal_coe
alias mj:=Nat.le_of_lt_succ
alias ml:=ae_restrict_of_ae
alias mm:=measurableSet_Ioc
alias mn:=Real.exp_nonneg
alias mo:=List.sum_nonneg
alias mq:=List.foldl_cons
alias ms:=measurable_from_prod_countable_right
alias mu:=csInf_le
alias mv:=add_sub_cancel_left
alias mw:=ENNReal.ofReal_natCast
alias mx:=Finset.ne_of_mem_erase
alias my:=List.map_map
alias mz:=le_add_of_nonneg_right
alias mB:=abs_sub
alias mC:=setLIntegral_congr_fun
alias mD:=eventually_countable_forall
alias mE:=ContinuousLinearMap.opNorm_le_bound
alias mF:=mem_ofPred_eq
alias mG:=Finset.mul_sum
alias mH:=Bool.false_eq_true
alias mI:=deriv_zero_of_not_differentiableAt
alias mJ:=gaussianReal_map_const_mul
alias mK:=mem_iUnion
alias mL:=measure_lt_top
alias mM:=isPiSystem_squareCylinders
alias mN:=NNReal.continuous_coe
alias mO:=map_measureReal_apply
alias mQ:=Real.sum_le_exp_of_nonneg
alias mR:=Measure.restrict_restrict
alias mS:=ae_restrict_of_forall_mem
alias mT:=probReal_compl_eq_one_sub
alias mU:=Nat.le_of_succ_le
alias mV:=Measure.map_snd_prod
alias mW:=one_ne_zero
alias mX:=withDensity_apply
alias mY:=lt_trichotomy
alias mZ:=integral_id_gaussianReal
alias m3:=continuous_real_toNNReal
alias m4:=exists_nat_gt
alias m5:=intervalIntegral.integral_of_le
alias m6:=Real.toNNReal_of_nonpos
alias m7:=zero_mul
alias m8:=measureReal_mono
alias m9:=integral_mono_of_nonneg
alias na:=ContinuousLinearMap.le_opNorm
alias nb:=measurable_exponentialPDFReal
alias nd:=ENNReal.coe_ne_top
alias nf:=ENNReal.toReal_mul
alias ng:=eventually_gt_nhds
alias nh:=mul_le_of_le_one_right
alias ni:=not_lt_of_ge
alias nj:=measure_biUnion_finset
alias nk:=not_le_of_gt
alias nl:=lt_min
alias nm:=ext_of_generate_finite
alias np:=Finset.sum_comm
alias nq:=Real.volume_Icc
alias nr:=Finset.measurableSet_biUnion
alias ns:=zero_add
alias nt:=integral_nonneg
alias nu:=tendsto_of_tendsto_of_tendsto_of_le_of_le
alias nv:=probReal_univ
alias nw:=measure_empty
alias nx:=Finset.mul_prod_erase
alias ny:=setIntegral_indicator
alias nz:=NNReal.coe_nonneg
alias nA:=Measure.map_congr
alias nB:=List.filter_congr
alias nC:=mul_div_cancel₀
alias nD:=measurableSet_Ico
alias nE:=Measurable.add
alias nF:=Measure.dirac_apply'
alias nG:=Nat.floor_mono
alias nH:=zero_le_two
alias nI:=le_csInf
alias nJ:=Int.floor_le
alias nK:=List.ofFn_eq_map
alias nL:=integral_Ioi_of_hasDerivAt_of_nonneg'
alias nM:=mem_union
alias nN:=integral_mono_ae
alias nO:=le_of_not_ge
alias nP:=MeasurableSet.empty
alias nQ:=Nat.mul_le_mul_left
alias nR:=tendsto_nhds_unique
alias nS:=self_mem_nhdsWithin
alias nT:=abs_zero
alias nU:=mem_compl_iff
alias nV:=Real.volume_Ico
alias nW:=measurable_swap
alias nX:=List.filter_append
alias nY:=eventually_lt_nhds
alias nZ:=integral_prod_symm
alias n0:=pow_le_pow_left₀
alias n1:=nhdsWithin_le_nhds
alias n2:=integrableOn_Ioi_deriv_of_nonneg'
alias n3:=Finset.card_range
alias n4:=Finset.sum_add_distrib
alias n5:=Real.sq_sqrt
alias n6:=Nat.add_sub_of_le
alias n7:=NNReal.coe_le_coe
alias n8:=Prod.ext
alias n9:=Finset.countable_toSet
alias oa:=one_pos
alias ob:=exponentialPDF_eq
alias oc:=integral_prod_mul
alias od:=add_comm
alias oe:=hasDerivAt_pow
alias og:=measurableSet_Icc
alias oh:=neg_zero
alias ok:=inter_subset_left
alias ol:=lt_or_gt_of_ne
alias om:=mem_singleton_iff
alias oo:=lt_of_lt_of_le
alias oq:=mem_insert_of_mem
alias os:=ENNReal.ofReal_lt_iff_lt_toReal
alias ot:=Finset.sum_range_zero
alias ou:=div_nonpos_of_nonpos_of_nonneg
alias ov:=div_lt_one
alias ow:=convex_Icc
alias ox:=norm_integral_le_integral_norm
alias oy:=Int.cast_zero
alias oz:=List.ofFn_get
alias oA:=mul_le_one₀
alias oB:=two_pos
alias oC:=measure_union
alias oD:=charFun_gaussianReal
alias oE:=measurable_const_mul
alias oF:=Finset.measurableSet_biInter
alias oG:=Fin.heq_ext_iff
alias oH:=List.map_append
alias oI:=deriv_const_mul
alias oJ:=Complex.ofReal_zero
alias oK:=List.nodup_finRange
alias oL:=lintegral_mul_const
alias oM:=lt_irrefl
alias oN:=Finset.sum_mul
alias oO:=Nat.one_le_two_pow
alias oP:=ENNReal.ofReal_pow
alias oQ:=zero_sub
alias oR:=pow_zero
alias oS:=pow_succ
alias oT:=squeeze_zero_norm'
alias oU:=mem_iInter
alias oV:=add_sub_cancel
alias oW:=mem_prod
alias oX:=le_max_of_le_right
alias oY:=aestronglyMeasurable_const
alias oZ:=tendsto_integral_filter_of_dominated_convergence
alias o0:=Real.rpow_natCast
alias o1:=Finset.prod_const
alias o2:=norm_add_le
alias o3:=pow_add
alias o4:=not_false_eq_true
alias o5:=div_le_div_iff₀
alias o6:=tendsto_finsetSum
alias o7:=mul_inv_cancel₀
alias o8:=setIntegral_union
alias o9:=Measure.pi_pi
alias pa:=Nat.cast_succ
alias pd:=ENNReal.ofReal_of_nonpos
alias pe:=exists_nat_ge
alias pg:=measure_congr
alias ph:=lt_div_iff₀
alias pj:=sub_sub_sub_cancel_right
alias pk:=ContinuousLinearMap.ext
alias pl:=Finset.sum_const
alias pm:=Function.hfunext
alias pn:=Nat.zero_lt_succ
alias po:=setIntegral_le_integral
alias pp:=le_ciSup
alias ps:=mul_lt_mul_of_pos_right
alias pu:=add_le_add_right
alias pw:=Real.exp_neg
alias py:=Measure.ext_of_charFun
alias pz:=Prod.map_def
alias pA:=Finset.mem_insert_self
alias pB:=pow_one
alias pC:=integrable_map_measure
alias pD:=div_nonneg
alias pE:=mul_lt_mul_of_pos_left
alias pF:=lintegral_smul_measure
alias pG:=Finset.mem_univ
alias pH:=Set.mem_univ_pi
alias pI:=List.length_map
alias pJ:=Nat.zero_lt_one
alias pK:=ContinuousLinearMap.norm_smulRight_apply
alias pL:=Measure.restrict_univ
alias pM:=Int.floor_add_intCast
alias pN:=memLp_id_gaussianReal
alias pO:=ENNReal.tsum_le_tsum
alias pP:=Measurable.indicator
alias pQ:=Nat.pow_le_pow_right
alias pR:=NNReal.coe_sub
alias pS:=NNReal.coe_mul
alias pT:=pow_ne_zero
alias pU:=hasDerivAt_id'
alias pV:=div_eq_mul_inv
alias pW:=integral_const
alias pX:=measureReal_union_le
alias pY:=continuousAt_iff_continuous_left_right
alias pZ:=bot_le
alias p0:=lintegral_withDensity_eq_lintegral_mul
alias p4:=Sigma.ext
alias p5:=norm_smul
alias p6:=abs_neg
alias p7:=tendsto_pow_atTop_nhds_zero_of_lt_one
alias p8:=Finset.sum_filter_add_sum_filter_not
alias p9:=Nat.ceil_lt_add_one
alias qa:=Nat.lt_two_pow_self
alias qd:=measurable_from_nat
alias qe:=norm_setIntegral_le_of_norm_le_const
alias qf:=Measure.pi_eq
alias qg:=le_of_tendsto
alias qh:=integral_mono
alias qi:=lintegral_map
alias qj:=ENNReal.mul_lt_top
alias qk:=ENNReal.coe_lt_top
alias ql:=inter_comm
alias qm:=lintegral_add_left
alias qn:=ae_map_iff
alias qo:=mul_meas_ge_le_integral_of_nonneg
alias qp:=tendsto_pow_atTop_atTop_of_one_lt
alias qq:=norm_integral_le_of_norm_le_const
alias qr:=Finset.prod_apply
alias qs:=Finset.sum_attach
alias qu:=Finset.sum_le_sum
alias qw:=Nat.floor_natCast
alias qx:=Nat.cast_sub
alias qy:=Nat.cast_pow
alias qz:=List.flatMap_cons
alias qA:=List.append_assoc
alias qB:=Finset.mem_insert
alias qC:=mem_Ioi
alias qD:=lt_of_not_ge
alias qE:=mem_Ico
alias qF:=le_trans
alias qG:=nsmul_eq_mul
alias qH:=le_total
alias qI:=mul_pow
alias qJ:=inv_mul_cancel₀
alias qK:=iUnion_const
alias qL:=measureReal_union
alias qM:=measureReal_congr
alias qN:=measurable_of_Iio
alias qO:=Measure.infinitePi_map_restrict
alias qP:=iIndepFun_iff_map_fun_eq_pi_map
alias qQ:=Tendsto.const_mul_atTop_of_neg
alias qR:=Real.exp_nat_mul
alias qS:=Nat.floor_eq_iff
alias qT:=Nat.lt_succ_self
alias qU:=Finset.mem_union
alias qV:=List.map_flatMap
alias qW:=measure_union_le
alias qX:=mul_nonpos_of_nonneg_of_nonpos
alias qY:=pow_succ'
alias qZ:=mul_le_mul_right
alias q3:=Continuous.intervalIntegrable
alias q4:=ENNReal.ofReal_tsum_of_nonneg
alias q5:=Complex.norm_exp_ofReal_mul_I
alias q6:=one_div_pow
alias q7:=le_abs_self
alias q8:=integrable_of_integral_eq_one
alias q9:=Filter.EventuallyEq.deriv_eq
alias ra:=ENNReal.ofReal_le_ofReal_iff
alias rc:=Measure.prod_eq_generateFrom
alias rd:=deriv_mul_const
alias rf:=summable_geometric_of_lt_one
alias rg:=lintegral_const
alias rh:=abs_integral_le_integral_abs
alias ri:=ite_eq_left_iff
alias rj:=div_one
alias rk:=one_div
alias rl:=div_le_div_iff_of_pos_right
alias rm:=norm_integral_le_of_norm_le
alias ro:=mem_Icc
alias rp:=mem_Iio
alias rq:=Finset.sum_div
alias rr:=Filter.eventually_ge_atTop
alias rs:=Real.volume_real_Ioo_of_le
alias rt:=Measurable.mul
alias ru:=zero_div
alias rv:=monotoneOn_of_deriv_nonneg
alias rx:=inv_eq_one_div
alias ry:=csInf_le_csInf
alias rz:=true_and
alias rA:=measureReal_restrict_apply
alias rB:=MeasurableSet.of_discrete
alias rC:=le_of_tendsto_of_tendsto'
alias rD:=tendsto_sub_nhds_zero_iff
alias rE:=Real.rpow_neg
alias rF:=Finset.le_sup
alias rG:=List.sum_cons
alias rH:=integrable_indicator_iff
alias rI:=intervalIntegrable_const
alias rJ:=ge_of_tendsto
alias rK:=lintegral_lintegral_swap
alias rL:=poissonMeasure_singleton
alias rM:=preimage_univ
alias rN:=Measure.prod_apply_symm
alias rO:=Real.toNNReal_of_nonneg
alias rP:=Finset.prod_mul_distrib
alias rQ:=Set.indicator_of_notMem
alias rR:=aestronglyMeasurable_id
alias rS:=mul_div_cancel_right₀
alias rT:=heq_of_eq
alias rU:=tendsto_neg_atTop_atBot
alias rV:=measurable_prodMk_right
alias rW:=Nat.cast_one
alias rX:=Finset.sum_neg_distrib
alias rY:=Fin.ext
alias rZ:=ENNReal.inv_mul_cancel
alias r0:=List.mem_map
alias r1:=ENNReal.tsum_mul_right
alias r2:=List.map_nil
alias r3:=le_of_not_gt
alias r4:=iSup_le
alias r5:=abs_sub_comm
alias r6:=integral_eq_zero_of_ae
alias r7:=div_pos
alias r8:=integral_indicator_one
alias r9:=le_min
alias sa:=sInf_le
alias sb:=Measure.prod_restrict
alias sc:=Measure.eq_infinitePi
alias sd:=List.filterMap_append
alias sg:=MeasurableSet.biInter
alias si:=mul_le_of_le_one_left
alias sj:=le_of_mul_le_mul_left
alias sk:=tendsto_add_atTop_nat
alias sl:=prob_compl_eq_one_sub
alias sm:=Finset.add_sum_erase
alias sn:=Finset.sum_range_sub
alias so:=Nat.le_ceil
alias sr:=Metric.tendsto_atTop
alias ss:=Set.indicator_of_mem
alias st:=add_sub_cancel_right
alias sx:=gt_mem_nhds
alias sy:=subset_univ
alias sz:=min_self
alias sA:=ciSup_le
alias sB:=sub_lt_self
alias sC:=variance_eq_integral
alias sD:=lintegral_countable'
alias sE:=eq_of_abs_sub_le_all
alias sF:=ENNReal.ofReal_zero
alias sG:=ENNReal.toReal_zero
alias sH:=MeasurableSet.const
alias sI:=pow_le_pow_right₀
alias sJ:=ne_top_of_le_ne_top
alias sK:=mem_empty_iff_false
alias sM:=lintegral_prod_symm
namespace N1
lemma de:ah (expMeasure 1):=jy oa
lemma gj:expMeasure 1=volume.withDensity (fun x=>ofReal
   (if 0<=x then exp (-x) else 0)):=by
 unfold expMeasure gammaMeasure;congr 1;ext x;have h:=ob 1 x;unfold exponentialPDF exponentialPDFReal at h;unfold gammaPDF;rw[h]
 simp
lemma d8 (g:R->R):∫x,g x∂(expMeasure 1)=∫x in Ioi (0:R),g x*exp (-x):=by
 have c:af (fun x:R=>ofReal (if 0<=x then exp (-x) else 0)):=l4 (j4 lY (by fun_prop) aI);have b:∀ᵐ x:R,ofReal (if 0<=x then exp (-x) else 0)< ⊤ :=aH _ fun _=>ke;rw[gj,integral_withDensity_eq_integral_toReal_smul c b g]
 have d:(fun x:R=>(ofReal (if 0<=x then exp (-x) else 0)).toReal•g x)=(Ici (0:R)).indicator (fun x=>g x*exp (-x)):=by
  ext x;by_cases a:0<=x
  · rw[jC a,jQ (mn _),jF (mem_Ici.2 a),jU,k7]
  · rw[jD a,sF,sG,zero_smul,jB (fun h=>a (mem_Ici.1 h))]
 rw[d,ki lY,integral_Ici_eq_integral_Ioi]
lemma ek (k:N):IntegrableOn (fun x:R=>x^k*exp (-x)) (Ioi (0:R)):=by
 have b:(0:R)<(k:R)+1:=by positivity
 have a:=Real.GammaIntegral_convergent b;refine a.congr_fun (fun x c=> ?_) jK
 have _:=c;dsimp only;rw[st,o0,k7]
lemma fF (k:N):∫x in Ioi (0:R),x^k*exp (-x)=(factorial k:R):=by
 have b:(0:R)<(k:R)+1:=by positivity
 have h:=Real.integral_rpow_mul_exp_neg_mul_Ioi b oa
 have a:∫x in Ioi (0:R),x^k*exp (-x)=∫x in Ioi (0:R),x^((k:R)+1-1)*exp (-(1*x)):=by
  refine kg jK fun x c=> ?_
  rw[qC] at c;rw[st,o0,lL]
 rw[a,h,rj,Real.one_rpow,lL,Real.Gamma_nat_eq_factorial]
lemma dj (k:N):Integrable (fun x:R=>x^k) (expMeasure 1):=by
 have c:af (fun x:R=>ofReal (if 0<=x then exp (-x) else 0)):=l4 (j4 lY (by fun_prop) aI);have b:∀ᵐ x:R,ofReal (if 0<=x then exp (-x) else 0)< ⊤ :=aH _ fun _=>ke;rw[gj,integrable_withDensity_iff c b]
 have d:(fun x:R=>x^k*(ofReal (if 0<=x then exp (-x) else 0)).toReal)=(Ici (0:R)).indicator (fun x=>x^k*exp (-x)):=by
  ext x;by_cases a:0<=x
  · rw[jC a,jQ (mn _),jF (mem_Ici.2 a)]
  · rw[jD a,sF,sG,kW,jB (fun h=>a (mem_Ici.1 h))]
 rw[d,rH lY];exact(integrableOn_Ici_iff_integrableOn_Ioi).2 (ek k)
lemma dB (k:N):∫x:R,x^k∂(expMeasure 1)=(factorial k:R):=by rw[d8,fF]
lemma fw (j k:N):Integrable (fun p:R×R=>p.1^j*p.2^k)
   ((expMeasure 1).prod (expMeasure 1)):=
 (dj j).mul_prod (dj k)
lemma fM (j k:N):∫p:R×R,p.1^j*p.2^k∂((expMeasure 1).prod (expMeasure 1))=(factorial j:R)*(factorial k:R):=by have:=de;rw[oc (f:=fun x:R=>x^j) (g:=fun y:R=>y^k),dB,dB]
lemma dq {f g:R->R}{c:R}
  (k:∀x,HasDerivAt f (deriv f x) x) (j:∀x,HasDerivAt g (deriv g x) x)
  (n:f c=g c) (m:deriv f c=deriv g c) (x:R):
  HasDerivAt (fun y=>if y<=c then f y else g y)
   (if x<=c then deriv f x else deriv g x) x:=by
 rcases mY x c with hlt | rfl | hgt
 · rw[jC hlt.le]
   refine(k x).congr_of_eventuallyEq ?_
   filter_upwards[nY hlt] with y e using jC e.le
 · rw[jC ka,hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
   intro o a
   have hfl:=(Asymptotics.isLittleO_iff.1
    (hasDerivAt_iff_isLittleO_nhds_zero.1 (k x))) a
   have d:=(Asymptotics.isLittleO_iff.1
    (hasDerivAt_iff_isLittleO_nhds_zero.1 (j x))) a
   filter_upwards[hfl,d] with h b i
   by_cases l:x+h<=x
   · simpa only[jC l,jC (le_refl x)] using b
   · simpa only[jD l,jC (le_refl x),n,m] using i
 · rw[jD hgt.not_ge]
   refine(j x).congr_of_eventuallyEq ?_
   filter_upwards[ng hgt] with y e using jD e.not_ge
lemma gh {f g:R->R}{c:R}
  (r:ContDiff R 2 f) (t:ContDiff R 2 g)
  (v:f c=g c) (s:deriv f c=deriv g c) (q:deriv (deriv f) c=deriv (deriv g) c):
  ContDiff R 2 (fun y=>if y<=c then f y else g y):=by
 have j:am f:=r.differentiable (by norm_num);have k:am g:=t.differentiable (by norm_num);have e:ContDiff R 1 (deriv f):=by have:=(lV (n:=1)).1 r;exact this.2.2
 have d:ContDiff R 1 (deriv g):=by have:=(lV (n:=1)).1 t;exact this.2.2
 have l:am (deriv f):=e.differentiable mW;have m:am (deriv g):=d.differentiable mW;let h:R->R:=fun y=>if y<=c then f y else g y;have o:∀x,HasDerivAt h (if x<=c then deriv f x else deriv g x) x:=dq (fun x=>(j x).hasDerivAt) (fun x=>(k x).hasDerivAt) v s;have b:deriv h=fun x=>if x<=c then deriv f x else deriv g x:=funext fun x=>(o x).deriv
 have i:∀x,HasDerivAt (deriv h)
   (if x<=c then deriv (deriv f) x else deriv (deriv g) x) x:=by
  rw[b]
  exact dq (fun x=>(l x).hasDerivAt)
   (fun x=>(m x).hasDerivAt) s q
 have a:Continuous (deriv (deriv h)):=by
  have p:deriv (deriv h)=fun x=>if x<=c then deriv (deriv f) x else deriv (deriv g) x:=funext fun x=>(i x).deriv;rw[p]
  exact Continuous.if_le e.continuous_deriv_one d.continuous_deriv_one
   aP aO fun x u=>u▸q
 rw[show(2:WithTop ℕ∞)=(1:N)+1 from rfl,lV];refine⟨fun x=>(o x).differentiableAt,by simp,?_⟩
 change ContDiff R 1 (deriv h);rw[contDiff_one_iff_deriv];exact⟨fun x=>(i x).differentiableAt,a⟩
def c9 (g:R->R):Prop:=ContDiff R 2 g∧(∃M:R,∀x:R,|g x| <=M)∧(∃a:R,∀x:R,|deriv g x| <=a)∧(∃b:R,∀x:R,|deriv (deriv g) x| <=b)
lemma df {d c:R->R}
  (h₁:c9 d) (h₂:c9 c):
  aV (fun p:R×R=>d p.1*c p.2):=by
 rcases h₁ with⟨z,⟨y,u⟩,⟨i,s⟩,⟨bc,a0⟩⟩;rcases h₂ with⟨X,⟨x,t⟩,⟨j,w⟩,⟨bs,b1⟩⟩;have e:0<=y:=(kh _).trans (u 0);have k:0<=x:=(kh _).trans (t 0);have l:0<=i:=(kh _).trans (s 0);have m:0<=j:=(kh _).trans (w 0);have b4:0<=bc:=(kh _).trans (a0 0);have cd:0<=bs:=(kh _).trans (b1 0);have b2:am d:=z.differentiable (by norm_num);have bb:am c:=X.differentiable (by norm_num);have b5:am (deriv d):=((lV (n:=1)).1 z).2.2.differentiable mW;have b3:am (deriv c):=((lV (n:=1)).1 X).2.2.differentiable mW;let a:R×R →L[R] R:=ContinuousLinearMap.fst R R R;let b:R×R →L[R] R:=ContinuousLinearMap.snd R R R;let F:R×R->R:=fun p=>d p.1*c p.2
 have cl:∀p:R×R,HasFDerivAt F
   (c p.2•(deriv d p.1•a)+d p.1•(deriv c p.2•b)) p:=by
  intro p;have a1:HasFDerivAt (fun q:R×R=>d q.1) (deriv d p.1•a) p:=(b2 p.1).hasDerivAt.comp_hasFDerivAt p (a.hasFDerivAt);have a2:HasFDerivAt (fun q:R×R=>c q.2) (deriv c p.2•b) p:=(bb p.2).hasDerivAt.comp_hasFDerivAt p (b.hasFDerivAt);exact(a1.mul a2).congr_fderiv (by rw[od])
 have ab:fderiv R F=fun p=>(c p.2*deriv d p.1)•a+(d p.1*deriv c p.2)•b:=by
  ext p:1;rw[(cl p).fderiv];refine pk fun v=> ?_
  simp only[add_apply,smul_apply,jU];ring
 refine⟨(z.comp contDiff_fst).mul (X.comp contDiff_snd),⟨y*x,fun p=> ?_⟩,⟨x*i+y*j,fun p=> ?_⟩,⟨j*i+x*bc+(i*j+y*bs),fun p=> ?_⟩⟩
 · rw[lC]
   exact kN (u p.1) (t p.2) (kh _) e
 · rw[ab]
   refine(o2 _ _).trans (lK ?_ ?_)
   · rw[p5,js,lC]
     have o:‖a‖<=1:=mE a lM
      fun v=>by simpa[a] using norm_fst_le v
     have cf:=kN (t p.2) (s p.1) (kh _) k;exact(kN cf o (lG _) (jG k l)).trans (kJ _).le
   · rw[p5,js,lC]
     have r:‖b‖<=1:=mE b lM
      fun v=>by simpa[b] using norm_snd_le v
     have cf:=kN (u p.1) (w p.2) (kh _) e;exact(kN cf r (lG _) (jG e m)).trans (kJ _).le
 · have o:‖a‖<=1:=mE a lM
    fun v=>by simpa[a] using norm_fst_le v
   have r:‖b‖<=1:=mE b lM
    fun v=>by simpa[b] using norm_snd_le v
   let g:R×R →L[R] R:=(deriv d p.1*deriv c p.2)•b+(c p.2*deriv (deriv d) p.1)•a;let f:R×R →L[R] R:=(deriv c p.2*deriv d p.1)•a+(d p.1*deriv (deriv c) p.2)•b
   have cs:HasFDerivAt (fun q:R×R=>c q.2*deriv d q.1) g p:=(((bb p.2).hasDerivAt.comp_hasFDerivAt p b.hasFDerivAt).mul
     ((b5 p.1).hasDerivAt.comp_hasFDerivAt p a.hasFDerivAt)).congr_fderiv
     (pk fun v=>by
      simp only[g,add_apply,smul_apply,jU,comp_apply];ring)
   have ch:HasFDerivAt (fun q:R×R=>d q.1*deriv c q.2) f p:=(((b2 p.1).hasDerivAt.comp_hasFDerivAt p a.hasFDerivAt).mul
     ((b3 p.2).hasDerivAt.comp_hasFDerivAt p b.hasFDerivAt)).congr_fderiv
     (pk fun v=>by
      simp only[f,add_apply,smul_apply,jU,comp_apply];ring)
   have c0:HasFDerivAt (fderiv R F)
     (ContinuousLinearMap.smulRight g a+ContinuousLinearMap.smulRight f b) p:=by
    rw[ab];exact(cs.smul_const a).add (ch.smul_const b)
   rw[c0.fderiv]
   refine(o2 (ContinuousLinearMap.smulRight g a)
    (ContinuousLinearMap.smulRight f b)).trans (lK ?_ ?_)
   · rw[pK]
     have hn:‖g‖<=j*i+x*bc:=by
      refine(o2 _ _).trans (lK ?_ ?_)
      · rw[p5,js,lC,k7 j i]
        exact(kN (kN (s p.1) (w p.2) (kh _) l)
         r (lG _) (jG l m)).trans (kJ _).le
      · rw[p5,js,lC]
        exact(kN (kN (t p.2) (a0 p.1) (kh _) k)
         o (lG _) (jG k b4)).trans (kJ _).le
     nlinarith[lG g,lG a]
   · rw[pK]
     have hn:‖f‖<=i*j+y*bs:=by
      refine(o2 _ _).trans (lK ?_ ?_)
      · rw[p5,js,lC,k7 i j]
        exact(kN (kN (w p.2) (s p.1) (kh _) m)
         o (lG _) (jG m l)).trans (kJ _).le
      · rw[p5,js,lC]
        exact(kN (kN (u p.1) (b1 p.2) (kh _) e)
         r (lG _) (jG e cd)).trans (kJ _).le
     nlinarith[lG f,lG b]
lemma iN {a b:R×R->R}
  (h₁:aV a) (h₂:aV b):
  aV (fun p=>a p+b p):=by
 rcases h₁ with⟨c,⟨u,l⟩,⟨x,i⟩,⟨v,g⟩⟩;rcases h₂ with⟨d,⟨t,j⟩,⟨z,n⟩,⟨w,o⟩⟩;have r:am a:=c.differentiable (by norm_num);have k:am b:=d.differentiable (by norm_num);have f:am (fderiv R a):=(c.fderiv_right (m:=1) (by norm_num)).differentiable mW;have e:am (fderiv R b):=(d.fderiv_right (m:=1) (by norm_num)).differentiable mW;have s:fderiv R (fun p=>a p+b p)=fun p=>fderiv R a p+fderiv R b p:=funext fun p=>fderiv_add (r p) (k p)
 refine⟨c.add d,⟨u+t,fun p=>(lZ _ _).trans (lK (l p) (j p))⟩,⟨x+z,fun p=>by
   rw[s];exact(o2 _ _).trans (lK (i p) (n p))⟩,
  ⟨v+w,fun p=>by
   have y:fderiv R (fderiv R (fun q=>a q+b q)) p=fderiv R (fderiv R a) p+fderiv R (fderiv R b) p:=by rw[s];exact((f p).hasFDerivAt.add (e p).hasFDerivAt).fderiv
   rw[y]
   exact(o2 (fderiv R (fderiv R a) p)
    (fderiv R (fderiv R b) p)).trans (lK (g p) (o p))⟩⟩
lemma gQ {g:R->R} (b:c9 g):aV (fun p:R×R=>g p.1+g p.2):=by have c:c9 (fun _:R=>(1:R)):=⟨contDiff_const,⟨1,fun _=>by norm_num⟩,⟨0,fun _=>by simp⟩,⟨0,fun _=>by simp⟩⟩;have a:=df b c;have d:=df c b;simp only[kJ,lL] at a d;exact iN a d
def da (a b x:R):R:=(a*x+(b/2)*x^2)/(1+x^4)
lemma h9 (a b:R):c9 (da a b)∧da a b 0=0∧deriv (da a b) 0=a∧deriv (deriv (da a b)) 0=b:=by
 have e:∀x:R,0<1+x^4:=fun x=>by positivity
 have i:∀x:R,1+x^4≠0:=fun x=>(e x).ne'
 have c:∀(k:ℕ) (x:R),k<=4-> |x| ^k<=1+x^4:=by
  intro k x l;by_cases t: |x| <=1
  · calc |x| ^k<=1:=pow_le_one₀ (kh x) t
     _<=1+x^4:=mz (by positivity)
  · push Not at t
    calc |x| ^k<= |x| ^4:=sI t.le l
      _=x^4:=by have:(|x| ^2)^2=(x^2)^2:=(by rw[sq_abs]);linarith
      _<=1+x^4:=le_add_of_nonneg_left lM
 let d1:R->R:=fun x=>(a+b*x-3*a*x^4-b*x^5)/(1+x^4)^2
 have X:∀x:R,HasDerivAt (da a b) (d1 x) x:=by
  intro x;unfold da d1;have r:HasDerivAt (fun y:R=>a*y+(b/2)*y^2) (a+b*x) x:=by have w:=(jX x).const_mul a;have s:=((oe 2 x).const_mul (b/2));exact(w.add s).congr_deriv (by ring)
  have u:HasDerivAt (fun y:R=>1+y^4) (4*x^3) x:=((oe 4 x).const_add 1).congr_deriv (by ring);refine(r.div u (i x)).congr_deriv ?_
  rw[div_eq_div_iff (pT 2 (i x)) (pT 2 (i x))];ring
 have d:deriv (da a b)=d1:=funext fun x=>(X x).deriv
 let d2:R->R:=fun x=>((b-12*a*x^3-5*b*x^4)*(1+x^4) -
   8*x^3*(a+b*x-3*a*x^4-b*x^5))/(1+x^4)^3
 have q:∀x:R,HasDerivAt d1 (d2 x) x:=by
  intro x;unfold d1 d2
  have r:HasDerivAt (fun y:R=>a+b*y-3*a*y^4-b*y^5)
    (b-12*a*x^3-5*b*x^4) x:=by
   have p1:=((pU x).const_mul b).const_add a;have p2:=(oe 4 x).const_mul (3*a);have p3:=(oe 5 x).const_mul b;exact((p1.sub p2).sub p3).congr_deriv (by ring)
  have u:HasDerivAt (fun y:R=>(1+y^4)^2)
    (2*(1+x^4)*(4*x^3)) x:=by
   have v:HasDerivAt (fun y:R=>1+y^4) (4*x^3) x:=((oe 4 x).const_add 1).congr_deriv (by ring);exact(v.pow 2).congr_deriv (by ring)
  have j:(1+x^4)^2≠0:=pT 2 (i x);refine(r.div u j).congr_deriv ?_
  rw[div_eq_div_iff (pT 2 j) (pT 3 (i x))];ring
 have g:deriv (deriv (da a b))=d2:=by rw[d];exact funext fun x=>(q x).deriv
 have hc:ContDiff R 2 (da a b):=by unfold da;exact ContDiff.div (by fun_prop) (by fun_prop) i
 refine⟨⟨hc,⟨|a| + |b| /2,fun x=> ?_⟩,⟨4* |a| +3* |b|,fun x=> ?_⟩,⟨44* |a| +28* |b|,fun x=> ?_⟩⟩,
  by simp[da],by rw[d];simp[d1],by rw[g];simp[d2]⟩
 · unfold da
   rw[abs_div,ld (e x),lm (e x)];have w:=c 1 x (by norm_num);have s:=c 2 x (by norm_num);simp only[pB,sq_abs] at w s
   calc |a*x+b/2*x^2|
       <= |a*x| + |b/2*x^2| :=lZ _ _
     _= |a| * |x| + |b| /2*x^2:=by rw[lC,lC,abs_div,ld (by norm_num:(0:R)<2),jL (k4 x)]
     _<= |a| *(1+x^4)+ |b| /2*(1+x^4):=by gcongr
     _=(|a| + |b| /2)*(1+x^4):=by ring
 · rw[d];unfold d1
   have n:0<(1+x^4)^2:=sq_pos_of_pos (e x);rw[abs_div,ld n,lm n];let D:=1+x^4;have ab:1<=D:=mz (by positivity);have h0:(1:R)<=D^2:=(by nlinarith);have b1: |x| <=D^2:=(show |x| <=D by simpa only[pB] using c 1 x (by norm_num)).trans (by nlinarith);have z: |x| ^4<=D^2:=(c 4 x ka).trans (by nlinarith)
   have bc: |x| ^5<=D^2:=by
    rw[show(5:ℕ)=1+4 from rfl,o3,pB,sq]
    exact kN (by simpa using c 1 x (by norm_num))
     (c 4 x ka) (by positivity) (by positivity)
   have o: |a+b*x-3*a*x^4-b*x^5| <=
     |a| *1+ |b| * |x| +3* |a| * |x| ^4+ |b| * |x| ^5:=by
    calc |a+b*x-3*a*x^4-b*x^5|
        <= |a+b*x-3*a*x^4| + |b*x^5| :=mB _ _
      _<= |a+b*x| + |3*a*x^4| + |b*x^5| :=by gcongr;exact mB _ _
      _<= |a| + |b*x| + |3*a*x^4| + |b*x^5| :=by gcongr;exact lZ _ _
      _= |a| *1+ |b| * |x| +3* |a| * |x| ^4+ |b| * |x| ^5:=by simp only[lC,abs_pow,kJ];norm_num
   have a1:0<= |a| :=kh a;have a0:0<= |b| :=kh b;nlinarith
 · rw[g];unfold d2
   let D:=1+x^4;have m:0<D^3:=pow_pos (e x) 3;rw[abs_div,ld m,lm m];have ab:1<=D:=mz (by positivity)
   have l:∀k≤8,|x| ^k<=D^2:=by
    intro k hkle;by_cases v:k<=4
    · exact(c k x v).trans (by nlinarith)
    · rw[show k=(k-4)+4 by omega,o3,sq]
      exact kN (c (k-4) x (by omega)) (c 4 x ka)
       (by positivity) (by positivity)
   have p:(b-12*a*x^3-5*b*x^4)*(1+x^4) -
     8*x^3*(a+b*x-3*a*x^4-b*x^5)=
     b-20*a*x^3-12*b*x^4+12*a*x^7+3*b*x^8:=by ring
   rw[p]
   have o: |b-20*a*x^3-12*b*x^4+12*a*x^7+3*b*x^8| <=
     |b| +20* |a| * |x| ^3+12* |b| * |x| ^4+12* |a| * |x| ^7+3* |b| * |x| ^8:=by
    calc |b-20*a*x^3-12*b*x^4+12*a*x^7+3*b*x^8|
        <= |b-20*a*x^3-12*b*x^4+12*a*x^7| +
            |3*b*x^8| :=lZ _ _
      _<= |b-20*a*x^3-12*b*x^4| + |12*a*x^7| +
            |3*b*x^8| :=by gcongr;exact lZ _ _
      _<= |b-20*a*x^3| + |12*b*x^4| + |12*a*x^7| +
            |3*b*x^8| :=by gcongr;exact mB _ _
      _<= |b| + |20*a*x^3| + |12*b*x^4| + |12*a*x^7| +
            |3*b*x^8| :=by gcongr;exact mB _ _
      _= |b| +20* |a| * |x| ^3+12* |b| * |x| ^4+
            12* |a| * |x| ^7+3* |b| * |x| ^8:=by
          simp only[lC,abs_pow,ld (by norm_num:(0:R)<20),ld (by norm_num:(0:R)<12),ld (by norm_num:(0:R)<3)]
   have f:D^2<=D^3:=(by nlinarith);have b2:(1:R)<=D^3:=(by nlinarith);have bs: |x| ^3<=D^3:=(l 3 (by omega)).trans f;have z: |x| ^4<=D^3:=(l 4 (by omega)).trans f;have bb: |x| ^7<=D^3:=(l 7 (by omega)).trans f;have a2: |x| ^8<=D^3:=(l 8 (by omega)).trans f;have a1:0<= |a| :=kh a;have a0:0<= |b| :=kh b;nlinarith
def ci (a x:R):R:=if x<=0 then da a (-a^2) x else 1-exp (-a*x)
lemma cq {a x:R} (b:0<=x):ci a x=1-exp (-a*x):=by
 unfold ci;rcases b.eq_or_lt with rfl | hp;· simp[da]
 exact jD hp.not_ge
lemma gv (a y:R):HasDerivAt (fun z=>1-exp (-a*z)) (a*exp (-a*y)) y:=by exact(((jX y).const_mul (-a)).exp.const_sub (1:R)).congr_deriv (by simp;ring)
lemma f4 (a y:R):HasDerivAt (fun z=>a*exp (-a*z)) (-a^2*exp (-a*y)) y:=by exact(((jX y).const_mul (-a)).exp.const_mul a).congr_deriv (by simp;ring)
lemma cV {a x:R} (m:0<=x):deriv (ci a) x=a*exp (-a*x)∧deriv (deriv (ci a)) x= -a^2*exp (-a*x):=by
 obtain⟨⟨e,_,_,_⟩,h0L,h1L,h2L⟩:=h9 a (-a^2);have l:am (da a (-a^2)):=e.differentiable (by norm_num);have j:am (deriv (da a (-a^2))):=((lV (n:=1)).1 e).2.2.differentiable (by norm_num);have d:deriv (fun z=>1-exp (-a*z))=fun z=>a*exp (-a*z):=funext fun y=>(gv a y).deriv;have b:deriv (fun z=>a*exp (-a*z))=fun z=> -a^2*exp (-a*z):=funext fun y=>(f4 a y).deriv;have i:∀y,HasDerivAt (ci a) (if y<=0 then deriv (da a (-a^2)) y else a*exp (-a*y)) y:=fun y=>by have:=dq (f:=da a (-a^2)) (g:=fun z=>1-exp (-a*z)) (c:=0) (fun z=>(l z).hasDerivAt) (fun z=>by rw[d];exact gv a z) (by simp[h0L]) (by rw[h1L,d];simp) y;rwa[d] at this
 have k:∀y,HasDerivAt (deriv (ci a))
   (if y<=0 then deriv (deriv (da a (-a^2))) y else -a^2*exp (-a*y)) y:=fun y=>by
  rw[show deriv (ci a)=fun z=>if z<=0 then deriv (da a (-a^2)) z else a*exp (-a*z) from funext fun z=>(i z).deriv];have:=dq (f:=deriv (da a (-a^2))) (g:=fun z=>a*exp (-a*z)) (c:=0) (fun z=>(j z).hasDerivAt) (fun z=>by rw[b];exact f4 a z) (by simp[h1L]) (by rw[h2L,b];simp) y;rwa[b] at this
 refine⟨?_,?_⟩
 · rw[(i x).deriv];rcases m.eq_or_lt with rfl | hp;· simp[h1L]
   exact jD hp.not_ge
 · rw[(k x).deriv];rcases m.eq_or_lt with rfl | hp;· simp[h2L]
   exact jD hp.not_ge
lemma eR {a:R} (m:0<a):c9 (ci a):=by
 obtain⟨⟨i,⟨n,g⟩,⟨B1,hB1⟩,⟨B2,hB2⟩⟩,h0L,h1L,h2L⟩:=h9 a (-a^2);have j:ContDiff R 2 (fun z:R=>1-exp (-a*z)):=contDiff_const.sub ((contDiff_const.mul contDiff_id).exp);have d:deriv (fun z:R=>1-exp (-a*z))=fun z=>a*exp (-a*z):=funext fun y=>(gv a y).deriv;have e:deriv (deriv (fun z:R=>1-exp (-a*z)))=fun z=> -a^2*exp (-a*z):=by rw[d];exact funext fun y=>(f4 a y).deriv
 have o:ContDiff R 2 (ci a):=gh i j (by simp[h0L])
  (by rw[h1L,d];simp) (by rw[h2L,e];simp)
 have he:∀{x:R},0<x->exp (-a*x)<=1:=fun b=>aE (by nlinarith);refine⟨o,⟨max n 1,fun x=> ?_⟩,⟨max B1 a,fun x=> ?_⟩,⟨max B2 (a^2),fun x=> ?_⟩⟩
 · by_cases b:x<=0
   · simp only[ci,jC b];exact(g x).trans (kr _ _)
   · have c:=qD b
     rw[cq c.le,jL (aC (he c))];exact(sub_le_self 1 (jA _).le).trans (kZ _ _)
 · by_cases b:x<0
   · have:deriv (ci a) x=deriv (da a (-a^2)) x:=q9 (lN (sx b) fun y f=>jC f.le)
     rw[this];exact(hB1 x).trans (kr _ _)
   · have c:=r3 b
     rw[(cV c).1,jL (by positivity)];exact(nh m.le (aE (by nlinarith))).trans (kZ _ _)
 · by_cases b:x<0
   · have k:deriv (ci a)=ᶠ[𝓝 x] deriv (da a (-a^2)):=lN (sx b) fun y f=>q9 (lN (sx f) fun z l=>jC l.le)
     rw[k.deriv_eq];exact(hB2 x).trans (kr _ _)
   · have c:=r3 b
     rw[(cV c).2,neg_mul,p6,lC,jL (k4 a),ld (jA _)];exact(nh (k4 a) (aE (by nlinarith))).trans (kZ _ _)
lemma eh {a:R} (j:0<a):∫x,ci a x∂expMeasure 1=a/(1+a):=by
 rw[d8,kg jK fun x (i:0<x)=>show ci a x*exp (-x)=exp (-x)-exp (-(1+a)*x) by rw[cq i.le,sub_mul,lL,<-kS];exact congrArg (exp (-x)- ·) (congrArg exp (by ring))]
 have b:∀{c:R},0<c->IntegrableOn (fun x=>exp (-c*x)) (Ioi 0)∧∫x in Ioi (0:R),exp (-c*x)=c⁻¹:=fun {c} hc=>by
  have e:∀x∈Ici (0:R),HasDerivAt (fun y=> -exp (-c*y)/c) (exp (-c*x)) x:=fun x _=>by exact(((jX x).const_mul (-c)).exp.neg.div_const c).congr_deriv (by have:=hc.ne';simp;field_simp)
  have g:Tendsto (fun y=> -exp (-c*y)/c) atTop (𝓝 0):=by simpa[comp_def,zero_div] using(Real.tendsto_exp_atBot.comp (qQ (neg_lt_zero.2 hc) tendsto_id)).neg.div_const c
  exact⟨n2 e (fun _ _=>(jA _).le) g,
   by have:=nL e (fun _ _=>(jA _).le) g;simp only[kW,lP,oQ] at this;rw[this,neg_div,neg_neg,rk]⟩
 have d:=b (c:=1) oa;simp only[neg_one_mul,inv_one] at d;have f:=b (c:=1+a) (by linarith);rw[k8 d.1 f.1,d.2,f.2];field_simp;ring
lemma e9 {a x:R} (q:0<a) (i:0<=x):barrierJumpOp (ci a) x=a/(1+a)*exp (-a*x)-((1-exp (-a*x))/a-x*exp (-a*x)):=by
 unfold barrierJumpOp
 have o:∫u in Ioo (0:R) x,(ci a u-ci a x)=x*exp (-a*x)-(1-exp (-a*x))/a:=by
  have b:EqOn (fun u=>ci a u-ci a x) (fun u=>exp (-a*x)-exp (-a*u)) (Ioo 0 x):=fun u n=>by dsimp;rw[cq n.1.le,cq i];ring
  rw[kg kL b,<-integral_Ioc_eq_integral_Ioo, <-m5 i,intervalIntegral.integral_sub rI ((q3 (by fun_prop) 0 x)),intervalIntegral.integral_const,jU]
  have g:∫u in (0:R)..x,exp (-a*u)=(1-exp (-a*x))/a:=by
   have:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun u=> -exp (-a*u)/a) (f':=fun u=>exp (-a*u))
    (fun u _=>by exact(((jX u).const_mul (-a)).exp.neg.div_const a).congr_deriv (by have:=q.ne';simp;field_simp))
    ((q3 (by fun_prop) 0 x))
   rw[this];simp;ring
  rw[g];ring
 have m:∫s in Ioi (0:R),(ci a (x+s)-ci a x)*exp (-s)=a/(1+a)*exp (-a*x):=by
  have b:EqOn (fun s=>(ci a (x+s)-ci a x)*exp (-s))
    (fun s=>exp (-a*x)*(exp (-s)-exp (-(1+a)*s))) (Ioi 0):=fun s p=>by
   dsimp;rw[cq (by linarith[mem_Ioi.1 p]),cq i];have:exp (-a*(x+s))*exp (-s)=exp (-a*x)*exp (-(1+a)*s):=by rw[<-kS,<-kS];congr 1;ring
   linarith
  have j:∀{c:R},0<c->IntegrableOn (fun s=>exp (-c*s)) (Ioi 0)∧∫s in Ioi (0:R),exp (-c*s)=c⁻¹:=fun {c} hc=>by
   have k:∀s∈Ici (0:R),HasDerivAt (fun y=> -exp (-c*y)/c) (exp (-c*s)) s:=fun s _=>by exact(((jX s).const_mul (-c)).exp.neg.div_const c).congr_deriv (by have:=hc.ne';simp;field_simp)
   have l:Tendsto (fun y=> -exp (-c*y)/c) atTop (𝓝 0):=by simpa[comp_def,zero_div] using(Real.tendsto_exp_atBot.comp (qQ (neg_lt_zero.2 hc) tendsto_id)).neg.div_const c
   exact⟨n2 k (fun _ _=>(jA _).le) l,
    by have:=nL k (fun _ _=>(jA _).le) l;simp only[kW,lP,oQ] at this;rw[this,neg_div,neg_neg,rk]⟩
  have d:=j (c:=1) oa;simp only[neg_one_mul,inv_one] at d;have e:=j (c:=1+a) (by linarith);rw[kg jK b,kj,k8 d.1 e.1,d.2,e.2];field_simp;ring
 rw[o,m];ring
abbrev dk:R->R:=ci 6
lemma dL {x:R} (a:0<=x):dk x=1-exp (-6*x):=cq a
lemma c8 {x:R} (b:0<=x):deriv dk x=6*exp (-6*x)∧deriv (deriv dk) x= -36*exp (-6*x):=by simpa[show -(6:R)^2= -36 by norm_num] using cV (a:=6) b
lemma dH:c9 dk:=eR (by norm_num)
def eL (p:R×R):R:=dk p.1*dk p.2
lemma iA {l r:R} (a:0<=l) (b:0<=r):0<=eL (l,r):=jG (by rw[dL a];linarith[aE (show -6*l<=0 by linarith)])
  (by rw[dL b];linarith[aE (show -6*r<=0 by linarith)])
lemma fu:∫x,dk x∂expMeasure 1=6/7:=by simpa using(eh (a:=6) (by norm_num)).trans (by norm_num)
lemma eP {x:R} (b:0<=x):barrierJumpOp dk x=(6/7:R)*exp (-6*x)+x*exp (-6*x)-(1-exp (-6*x))/6:=by linarith[e9 (a:=6) (by norm_num) b]
lemma fb (g:R->R)(c x:R):barrierJumpOp (fun u=>g u*c) x=barrierJumpOp g x*c:=by
 unfold barrierJumpOp;have b:(fun u=>g u*c-g x*c)=fun u=>(g u-g x)*c:=by ext u;ring
 have a:(fun s=>(g (x+s)*c-g x*c)*exp (-s))=fun s=>((g (x+s)-g x)*exp (-s))*c:=by ext s;ring
 rw[b,a,integral_mul_const,integral_mul_const,add_mul]
lemma fd (g:R->R)(c x:R):barrierJumpOp (fun u=>c*g u) x=c*barrierJumpOp g x:=by simp_rw[k7 c];exact fb g c x
lemma fe (lam:R) {b a:R->R}
  (e:am b) (c:am a) (l r:R):
  aU lam (fun p:R×R=>b p.1*a p.2) (l,r)=(1/2:R)*(deriv (deriv b) l*a r-2*deriv b l*deriv a r+b l*deriv (deriv a) r)+lam*(barrierJumpOp b l*a r)+lam*(b l*barrierJumpOp a r):=by
 unfold aU barrierGenerator
 have n:deriv (fun x=>deriv (fun m=>b m*a r) x) l=deriv (deriv b) l*a r:=by
  have h:(fun x=>deriv (fun m=>b m*a r) x)=fun x=>deriv b x*a r:=funext fun x=>rd (e x) (a r);rw[h];by_cases f:DifferentiableAt R (deriv b) l
  · exact rd f (a r)
  · by_cases i:a r=0
    · simp[i]
    · rw[mI f,m7]
      refine mI fun d=>f ?_
      simpa[i] using d.mul_const (a r)⁻¹
 have o:deriv (fun y=>deriv (fun j=>b l*a j) y) r=b l*deriv (deriv a) r:=by
  have h:(fun y=>deriv (fun j=>b l*a j) y)=fun y=>b l*deriv a y:=funext fun y=>oI (b l) (c y);rw[h];by_cases f:DifferentiableAt R (deriv a) r
  · exact oI (b l) f
  · by_cases g:b l=0
    · simp[g]
    · rw[mI f,kW]
      refine mI fun d=>f ?_
      simpa[g] using d.const_mul (b l)⁻¹
 have k:deriv (fun x=>deriv (fun y=>b x*a y) r) l=deriv b l*deriv a r:=by have h:(fun x=>deriv (fun y=>b x*a y) r)=fun x=>b x*deriv a r:=funext fun x=>oI (b x) (c r);rw[h,rd (e l) (deriv a r)]
 simp only[n,o,k,fb,fd];ring
lemma fG {l r:R} (m:0<=l) (e:0<=r):aU 8 eL (l,r)<= -1:=by
 have z:am dk:=dH.1.differentiable (by norm_num);unfold eL;rw[fe 8 z z l r,dL m,dL e,(c8 m).1,(c8 m).2,(c8 e).1,(c8 e).2,eP m,eP e];set p:=exp (-6*l) with b;set q:=exp (-6*r) with c;have a1:0<p:=jA _
 have bc:0<q:=jA _
 have o:p<=1:=aE (by linarith);have f:q<=1:=aE (by linarith)
 have bb:(1+6*l)*p<=1:=by
  have h:=kO (6*l);have i:exp (6*l)*p=1:=by rw[b,<-kS];simp
  nlinarith
 have bs:(1+6*r)*q<=1:=by
  have h:=kO (6*r);have i:exp (6*r)*q=1:=by rw[c,<-kS];simp
  nlinarith
 have v:8*((l+43/42)*p-1/6)<=(48/7)*p:=by linarith
 have y:8*((r+43/42)*q-1/6)<=(48/7)*q:=by linarith
 by_cases u:(1:R)/11<=p+q
 · nlinarith[j5 v (aC f),j5 y (aC o)]
 · push Not at u
   have a:∀(x:R),0<=x->exp (-6*x)<1/11->(1+6*x)*exp (-6*x)<=1/2:=by
    intro x hx hexp
    have t:(11:R)<exp (6*x):=by
     have hm:exp (6*x)*exp (-6*x)=1:=by rw[<-kS];simp
     have g:0<exp (6*x):=jA _
     nlinarith
    have X:(2:R)<=6*x:=by
     by_contra d
     push Not at d;have a0:exp (6*x)<=exp 2:=Real.exp_le_exp.2 d.le;have a2:exp 1<=3:=Real.exp_one_lt_d9.le.trans (by norm_num);have w:exp 2<=9:=by rw[show(2:R)=1+1 by norm_num,kS];nlinarith[jA 1]
     linarith
    have n:=mQ (by linarith:0<=6*x) 4;simp only[ku,ot,factorial,rW,rj,oR,pB,ns] at n;have s:2*(1+6*x)<=exp (6*x):=by have:2*(1+6*x)<=1+6*x+(6*x)^2/2+(6*x)^3/6:=(by nlinarith);linarith
    have hm:exp (6*x)*exp (-6*x)=1:=by rw[<-kS];simp
    have g:0<exp (-6*x):=jA _
    nlinarith
   have b1:(1+6*l)*p<=1/2:=a l m (by linarith);have ab:(1+6*r)*q<=1/2:=a r e (by linarith);have j:8*((l+43/42)*p-1/6)<=(48/7)*p-2/3:=(by linarith);have k:8*((r+43/42)*q-1/6)<=(48/7)*q-2/3:=(by linarith);nlinarith[j5 j (aC f),j5 k (aC o)]
lemma ig {r:Type*}[u:aa r]
  {lam:R}{d:Filtration K u}{P:aj r}[ah P]
  {L a:R->r->R} (c:aW lam d P L a)
  (t:K) {f:R×R->R} (p:aV f)
  (i:Integrable (fun b=>∫s in Icc (0:R) (t:R)∩beforeExit L a b,aU lam f (L s b,a s b)) P):
  ∫b,f (L (min (exitTime L a b) (t:E)).toReal b,a (min (exitTime L a b) (t:E)).toReal b)∂P -
   ∫b,f (L 0 b,a 0 b)∂P=
   ∫b,(∫s in Icc (0:R) (t:R)∩beforeExit L a b,aU lam f (L s b,a s b))∂P:=by
 have v:=c.stopped_martingale f p;have g:∫b,stoppedMartingaleProcess lam L a f t b∂P=∫b,stoppedMartingaleProcess lam L a f 0 b∂P:=by have m:=v.setIntegral_eq (show(0:K)<=t from aG t.2) jW;rw[setIntegral_univ,setIntegral_univ] at m;exact m.symm
 have k:∀b,stoppedMartingaleProcess lam L a f 0 b=0:=by intro b;unfold stoppedMartingaleProcess;dsimp[stoppedMartingaleProcess,aU];have q:(min (exitTime L a b) 0).toReal=0:=(by simp);rw[q,l0,oQ,neg_eq_zero];have o:Icc (0:R) 0∩beforeExit L a b⊆{(0:R)}:=fun s m=>mem_singleton_iff.2 (k9 m.1.2 m.1.1);have j:volume (Icc (0:R) 0∩beforeExit L a b)=0:=la o lg;exact setIntegral_measure_zero _ j
 simp_rw[k,integral_zero] at g;rcases p.2.1 with⟨M,w⟩
 have n:Integrable (fun b=>f (L (min (exitTime L a b) (t:E)).toReal b,a (min (exitTime L a b) (t:E)).toReal b)) P:=jO
   ((v.stronglyAdapted t).mono (d.le t)|>.aestronglyMeasurable.add
    i.aestronglyMeasurable|>.add
    (p.1.continuous.measurable.comp
     (((c.adapted_left 0).mono (d.le 0) ka).prodMk ((c.adapted_right 0).mono (d.le 0) ka))).aestronglyMeasurable|>.congr
    (aH _ fun b=>by
     dsimp only[Pi.add_apply,comp_apply,NNReal.coe_zero]
     unfold stoppedMartingaleProcess;dsimp[stoppedMartingaleProcess,aU];ring))
   M (aH _ fun b=>by rw[js];exact w _)
 have l:Integrable (fun b=>f (L 0 b,a 0 b)) P:=jO
   (p.1.continuous.measurable.comp
    (((c.adapted_left 0).mono (d.le 0) ka).prodMk ((c.adapted_right 0).mono (d.le 0) ka))).aestronglyMeasurable
   M (aH _ fun b=>by rw[js];exact w _)
 have e:∫b,((f (L (min (exitTime L a b) (t:E)).toReal b,a (min (exitTime L a b) (t:E)).toReal b)-f (L 0 b,a 0 b)) -
   ∫s in Icc (0:R) (t:R)∩beforeExit L a b,aU lam f (L s b,a s b))∂P=0:=g
 rw[k8 (f:=fun b=>f (L (min (exitTime L a b) (t:E)).toReal b,a (min (exitTime L a b) (t:E)).toReal b)-f (L 0 b,a 0 b)) (n.sub l) i,k8 n l] at e;linarith[e]
lemma bE {c:Type*}[x:aa c]
  {X:R->c->R} (w:∀t:R,0<=t->af (X t))
  (o:∀u:c,∀t:R,0<=t->al (fun s=>X s u) (Ici t) t):
  af (fun p:R×c=>if 0<=p.1 then X p.1 p.2 else 0):=by
 let a:N->R->R:=fun k s=>((floor (s*(2:R)^k)+1:N):R)/(2:R)^k
 have b:∀k:N,af (fun p:R×c=>if 0<=p.1 then X (a k p.1) p.2 else 0):=by
  intro k;have f:af (fun p:R×c=>X (((floor (p.1*(2:R)^k)+1:N):R)/(2:R)^k) p.2):=by have hfl:af (fun p:R×c=>floor (p.1*(2:R)^k)):=Measurable.nat_floor (measurable_fst.mul_const _);have g:af (fun p:N×c=>X (((p.1+1:N):R)/(2:R)^k) p.2):=ms fun j:N=>w (((j+1:N):R)/(2:R)^k) (by positivity);exact g.comp (hfl.prodMk aL)
  exact j4 (jz aI aK) f aI
 refine l1 b (tendsto_pi_nhds.2 fun p=> ?_)
 by_cases l:0<=p.1
 · simp only[jC l]
   have d:Tendsto (fun k:N=>a k p.1) atTop (𝓝[≥] p.1):=by
    rw[tendsto_nhdsWithin_iff];refine⟨?_,aq fun k=> ?_⟩
    · have i:∀k:N,|a k p.1-p.1| <=(1/2:R)^k:=by
       intro k;have e:(0:R)<(2:R)^k:=(by positivity);have n:=jM (p.1*(2:R)^k);have v:=kD (jG l e.le);have q:p.1<=a k p.1:=by dsimp only[a];rw[mc e];exact_mod_cast n.le
       have m:a k p.1-p.1<=(1:R)/(2:R)^k:=by dsimp only[a];rw[div_sub' e.ne',rl e];push_cast;linarith
       rw[jL (aC q),q6];exact m
      have r:Tendsto (fun k:N=>(1/2:R)^k) atTop (𝓝 0):=p7 (by norm_num) (by norm_num)
      exact tendsto_iff_norm_sub_tendsto_zero.2
       (squeeze_zero (fun _=>lG _)
        (fun k=>(js _).trans_le (i k)) r)
    · dsimp only[a,mem_Ici]
      have e:(0:R)<(2:R)^k:=by positivity
      exact(mc e).2
       (by exact_mod_cast (jM (p.1*(2:R)^k)).le)
   exact(o p.2 p.1 l).tendsto.comp d
 · simp only[jD l];exact kx
lemma ff {c:Type*}[i:aa c]
  {X:R->c->R} (f:∀t:R,0<=t->af (X t))
  (e:∀a:c,∀t:R,0<=t->al (fun s=>X s a) (Ici t) t)
  {τ:c->R} (d:af τ) (b:∀a,0<=τ a):
  af (fun a=>X (τ a) a):=by
 have g:=bE f e;have j:=g.comp (d.prodMk aJ)
 convert j using 1
 ext a;exact(jC (b a)).symm
lemma fH (lam:R) {g:R->R} (i:am g)(l r:R):aU lam (fun p:R×R=>g p.1+g p.2) (l,r)=(1/2:R)*(deriv (deriv g) l+deriv (deriv g) r)+lam*barrierJumpOp g l+lam*barrierJumpOp g r:=by
 unfold aU barrierGenerator;have f:deriv (fun x=>deriv (fun d=>g d+g r) x) l=deriv (deriv g) l:=by have h:(fun x=>deriv (fun d=>g d+g r) x)=deriv g:=funext fun x=>deriv_add_const (g r);rw[h]
 have j:deriv (fun y=>deriv (fun a=>g l+g a) y) r=deriv (deriv g) r:=by have h:(fun y=>deriv (fun a=>g l+g a) y)=deriv g:=funext fun y=>deriv_const_add (g l);rw[h]
 have b:deriv (fun x=>deriv (fun y=>g x+g y) r) l=0:=by have h:(fun x=>deriv (fun y=>g x+g y) r)=fun _=>deriv g r:=funext fun x=>deriv_const_add (g x);rw[h,deriv_const]
 have e:barrierJumpOp (fun u=>g u+g r) l=barrierJumpOp g l:=by unfold barrierJumpOp;simp only[add_sub_add_right_eq_sub]
 have c:barrierJumpOp (fun u=>g l+g u) r=barrierJumpOp g r:=by unfold barrierJumpOp;simp only[add_sub_add_left_eq_sub]
 have _:=i;rw[f,j,b,e,c];ring
lemma cS {g:Type*}[r:aa g]
  {l:Filtration K r}{P:aj g}[ah P]
  {L a:R->g->R} (b:aW 8 l P L a) (e:aX P L a)
  (t:K) (j k:N):
  Integrable (fun q:R×g=>(L q.1 q.2)^j*(a q.1 q.2)^k)
   ((volume.restrict (Icc (0:R) (t:R))).prod P):=by
 have u:af (fun q:R×g=>if 0<=q.1 then L q.1 q.2 else 0):=bE
   (fun s hs=>((b.adapted_left ⟨s,hs⟩).mono (l.le ⟨s,hs⟩) ka))
   (fun c s hs=>(b.cadlag_left c).1 s hs)
 have n:af (fun q:R×g=>if 0<=q.1 then a q.1 q.2 else 0):=bE
   (fun s hs=>((b.adapted_right ⟨s,hs⟩).mono (l.le ⟨s,hs⟩) ka))
   (fun c s hs=>(b.cadlag_right c).1 s hs)
 have i:AEStronglyMeasurable (fun q:R×g=>(L q.1 q.2)^j*(a q.1 q.2)^k)
   ((volume.restrict (Icc (0:R) (t:R))).prod P):=by
  have w:af (fun q:R×g=>(if 0<=q.1 then L q.1 q.2 else 0)^j*(if 0<=q.1 then a q.1 q.2 else 0)^k):=(u.pow_const j).mul (n.pow_const k);refine w.aestronglyMeasurable.congr ?_
  have v:∀ᵐ q:R×g∂((volume.restrict (Icc (0:R) (t:R))).prod P),q.1∈Icc (0:R) (t:R):=aw jI (k5 og);filter_upwards[v] with q x
  simp only[jC x.1]
 rw[integrable_prod_iff i];refine⟨?_,?_⟩
 · filter_upwards[k5 og] with s hs
   have d:=e s hs.1
   exact(pC (by fun_prop) d.aemeasurable).1
    (d.map_eq.symm▸fw j k)
 · have o:(fun _:R=>(factorial j:R)*(factorial k:R)) =ᵐ[volume.restrict (Icc (0:R) (t:R))]
     fun s=>∫c,‖(L s c)^j*(a s c)^k‖∂P:=by
    filter_upwards[k5 og] with s hs
    have m:∀c,‖(L s c)^j*(a s c)^k‖=(L s c)^j*(a s c)^k:=fun c=>kd (jG (pow_nonneg (b.nonneg_left s hs.1 c) j)
      (pow_nonneg (b.nonneg_right s hs.1 c) k))
    simp_rw[m];have d:=e s hs.1
    rw[show(∫c,(L s c)^j*(a s c)^k∂P)=∫p:R×R,p.1^j*p.2^k∂(P.map fun c=>(L s c,a s c)) from
       (kQ d.aemeasurable (f:=fun p:R×R=>p.1^j*p.2^k)
        (by fun_prop)).symm,
     d.map_eq,fM]
   exact(aQ ((factorial j:R)*(factorial k:R))).congr o
lemma iJ {f:R×R->R} (g:ContDiff R 2 f)(p:R×R):deriv (fun x=>deriv (fun j=>f (j,p.2)) x) p.1=(fderiv R (fderiv R f) p (1,0)) (1,0)∧deriv (fun x=>deriv (fun y=>f (x,y)) p.2) p.1=(fderiv R (fderiv R f) p (1,0)) (0,1)∧deriv (fun y=>deriv (fun i=>f (p.1,i)) y) p.2=(fderiv R (fderiv R f) p (0,1)) (0,1):=by
 have c:am f:=g.differentiable (by norm_num);have a:am (fderiv R f):=(g.fderiv_right (m:=1) (by norm_num)).differentiable mW;have b:∀q:R×R,deriv (fun x=>f (x,q.2)) q.1=fderiv R f q (1,0)∧deriv (fun y=>f (q.1,y)) q.2=fderiv R f q (0,1):=fun q=>⟨((c q).hasFDerivAt.comp_hasDerivAt q.1 ((jX q.1).prodMk (kH q.1 q.2))).deriv,((c q).hasFDerivAt.comp_hasDerivAt q.2 ((kH q.2 q.1).prodMk (jX q.2))).deriv⟩
 have d:∀e:R×R,deriv (fun x=>fderiv R f (x,p.2) e) p.1=(fderiv R (fderiv R f) p (1,0)) e:=fun e=>((ax e).hasFDerivAt.comp_hasDerivAt p.1
   ((a p).hasFDerivAt.comp_hasDerivAt p.1 ((jX p.1).prodMk (kH p.1 p.2)))).deriv
 exact⟨(congrArg (deriv · p.1) (funext fun x=>(b (x,p.2)).1)).trans (d (1,0)),(congrArg (deriv · p.1) (funext fun x=>(b (x,p.2)).2)).trans (d (0,1)),(congrArg (deriv · p.2) (funext fun y=>(b (p.1,y)).2)).trans
   (((ax ((0,1):R×R)).hasFDerivAt.comp_hasDerivAt p.2
    ((a p).hasFDerivAt.comp_hasDerivAt p.2 ((kH p.2 p.1).prodMk (jX p.2)))).deriv)⟩
lemma bK (lam:R) {f:R×R->R} (hf:aV f):Continuous (aU lam f):=by
 rcases hf with⟨z,⟨M,hM⟩,_,_⟩;have v:Continuous (fderiv R (fderiv R f)):=((z.fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuous
 have w:∀(F:R×R->R),Continuous F->(∀p,|F p| <=M)->Continuous (fun p:R×R=>barrierJumpOp (fun u=>F (u,p.2)) p.1):=fun F n g=>by
  refine Continuous.add (continuous_iff_continuousAt.2 fun d=> ?_) ?_
  · let i:R:= |d.1| +2
    have x:∀ᶠ p:R×R in 𝓝 d,∫u in Ioo (0:R) p.1,(F (u,p.2)-F p)=∫u in Ioo (0:R) i,(Ioo (0:R) p.1).indicator (fun u=>F (u,p.2)-F p) u:=by
     filter_upwards[continuous_fst.continuousAt (Metric.ball_mem_nhds d.1 ks)] with p q
     have h': |p.1-d.1| <1:=(by simpa[Real.dist_eq] using q);have ab:p.1<=i:=by dsimp[i];linarith[abs_sub_lt_iff.1 h',q7 d.1]
     rw[ny kL,inter_eq_self_of_subset_right (Ioo_subset_Ioo_right ab)]
    refine(MeasureTheory.continuousAt_of_dominated
     (F:=fun(p:R×R) u=>(Ioo (0:R) p.1).indicator (fun u=>F (u,p.2)-F p) u)
     (bound:=fun _=>2*M) (aq fun p=>((n.comp (continuous_id.prodMk aO)).sub
      aO).aestronglyMeasurable.indicator kL)
     (aq fun p=>aH _ fun u=>by
      rw[js];by_cases h:u∈Ioo (0:R) p.1
      · rw[jF h];linarith[mB (F (u,p.2)) (F p),g (u,p.2),g p]
      · rw[jB h,nT];linarith[kh (F p),g p])
     (aQ _) ?_).congr (x.mono fun _ e=>e.symm)
    have l:volume {u:R | ¬(u≠0∧u≠d.1)}=0:=la (s:={u:R | ¬(u≠0∧u≠d.1)}) (t:={0,d.1}) (fun u r=>by simp only[mF,not_and_or,not_not] at r;exact r) ((Set.toFinite ({0,d.1}:Set R)).measure_zero volume)
    filter_upwards[ml (ae_iff.2 l)] with u ⟨hu0,hup⟩
    by_cases y:u∈Ioo (0:R) d.1
    · exact(((n.comp (continuous_const.prodMk continuous_snd)).sub n).continuousAt).congr
       (lN (continuous_fst.continuousAt (Ioi_mem_nhds y.2)) fun p (q:u<p.1)=>(jF (show u∈Ioo 0 p.1 from⟨y.1,q⟩) (fun u=>F (u,p.2)-F p)).symm)
    · have X:∀ᶠ p:R×R in 𝓝 d,u∉Ioo (0:R) p.1:=if r:0<u then lN (continuous_fst.continuousAt (Iio_mem_nhds (kX (not_lt.1 fun h=>y ⟨r,h⟩) hup.symm)))
        fun _ q h=>q.not_gt h.2
       else aq fun _ h=>r h.1
      exact continuousAt_const.congr (X.mono fun _ q=>(jB q _).symm)
  · exact MeasureTheory.continuous_of_dominated (bound:=fun s=>2*M*exp (-s))
     (fun p=>by fun_prop) (fun p=>mS jK fun s _=>by
      rw[js,lC,ld (jA _)]
      exact j5 ((mB _ _).trans (by linarith[g (p.1+s,p.2),g p])) (mn _))
     ((by simpa using ek 0:IntegrableOn (fun s=>exp (-s)) (Ioi 0)).const_mul (2*M))
     (aH _ fun _=>by fun_prop)
 have o:∀j k:R×R,Continuous (fun p=>(fderiv R (fderiv R f) p j) k):=fun j k=>(ax k).continuous.comp ((ContinuousLinearMap.apply R (R×R →L[R] R) j).continuous.comp v);have y:=o (1,0) (1,0);have h2:=o (1,0) (0,1);have h3:=o (0,1) (0,1);have h4:=w f z.continuous hM;have h5:=(w (f∘Prod.swap) (z.continuous.comp continuous_swap) fun p=>hM p.swap).comp continuous_swap
 rw[show aU lam f=fun p=>(1/2:R)*((fderiv R (fderiv R f) p (1,0)) (1,0) -
   2*(fderiv R (fderiv R f) p (1,0)) (0,1)+(fderiv R (fderiv R f) p (0,1)) (0,1))+
   lam*barrierJumpOp (fun u=>f (u,p.2)) p.1+lam*barrierJumpOp (fun u=>f (p.1,u)) p.2 from
  funext fun p=>by obtain⟨a,b,c⟩:=iJ z p;unfold aU barrierGenerator;rw[a,b,c]]
 fun_prop
lemma cX {lam:R} (i:0<=lam) {f:R×R->R} (hf:aV f):∃c C₁:R,0<=c∧0<=C₁∧∀l r:R,0<=l->0<=r->
   |aU lam f (l,r)| <=c+C₁*(l+r):=by
 rcases hf with⟨hc,⟨M,m⟩,_,⟨a,b⟩⟩;have ab:0<=M:=(kh _).trans (m (0,0));have k:0<=a:=(lG (fderiv R (fderiv R f) (0,0))).trans (b (0,0));refine⟨2*a+4*lam*M,2*lam*M,by positivity,by positivity,fun l r hl z=> ?_⟩
 have q:∀u v:R×R,‖u‖=1->‖v‖=1-> |(fderiv R (fderiv R f) (l,r) u) v| <=a:=fun u v hu hv=>by
  have w:=(na (fderiv R (fderiv R f) (l,r) u) v).trans
   (j5 (na (fderiv R (fderiv R f) (l,r)) u) (lG v))
  rw[js,hu,hv,kJ,kJ] at w;exact w.trans (b (l,r))
 have t:∀(g:R->R) {x:R},0<=x->(∀y,|g y| <=M)-> |barrierJumpOp g x| <=2*M*x+2*M:=fun g {x} hx hg=>(lZ _ _).trans (lK
   ((rm (aQ (2*M)) (aH _ fun u=>by
    rw[js];linarith[mB (g u) (g x),hg u,hg x])).trans_eq
    (by rw[lD,jU,Measure.real,Real.volume_Ioo,kv,jQ hx,k7]))
   ((rm (f:=fun s=>(g (x+s)-g x)*exp (-s))
    (((by simpa using ek 0:IntegrableOn (fun s=>exp (-s)) (Ioi 0))).const_mul (2*M))
    (mS jK fun s _=>by
     rw[js,lC,ld (jA _)]
     exact j5 ((mB _ _).trans (by linarith[hg (x+s),hg x])) (mn _))).trans_eq
    (by rw[kj,show∫s in Ioi (0:R),exp (-s)=1 by simpa using fF 0,kJ])))
 obtain⟨o,p,n⟩:=iJ hc (l,r);have e:=q (1,0) (1,0) (by simp) (by simp);have d:=q (1,0) (0,1) (by simp) (by simp);have j:=q (0,1) (0,1) (by simp) (by simp)
 have hd: |(1/2:R)*((fderiv R (fderiv R f) (l,r) (1,0)) (1,0) -
   2*(fderiv R (fderiv R f) (l,r) (1,0)) (0,1)+(fderiv R (fderiv R f) (l,r) (0,1)) (0,1))| <=2*a:=
  abs_le.2 ⟨by linarith[abs_le.1 e,abs_le.1 d,abs_le.1 j],by linarith[abs_le.1 e,abs_le.1 d,abs_le.1 j]⟩
 unfold aU barrierGenerator;rw[o,p,n];have X:=lZ ((1/2:R)*((fderiv R (fderiv R f) (l,r) (1,0)) (1,0)-2*(fderiv R (fderiv R f) (l,r) (1,0)) (0,1)+(fderiv R (fderiv R f) (l,r) (0,1)) (0,1))+lam*barrierJumpOp (fun u=>f (u,r)) l) (lam*barrierJumpOp (fun u=>f (l,u)) r);have t2:=lZ ((1/2:R)*((fderiv R (fderiv R f) (l,r) (1,0)) (1,0)-2*(fderiv R (fderiv R f) (l,r) (1,0)) (0,1)+(fderiv R (fderiv R f) (l,r) (0,1)) (0,1))) (lam*barrierJumpOp (fun u=>f (u,r)) l);rw[lC lam,jL i] at X t2;nlinarith[t (fun u=>f (u,r)) hl fun u=>m (u,r),t (fun u=>f (l,u)) z fun u=>m (l,u)]
lemma ii {i:Type*}[ab:aa i]
  {r:Filtration K ab}{P:aj i}[ah P]
  {L a:R->i->R} (b:aW 8 r P L a)
  (m:aX P L a) (u:af (exitTime L a))
  (t:K) {f:R×R->R} (z:aV f):
  ∫c,f (L (min (exitTime L a c) (t:E)).toReal c,a (min (exitTime L a c) (t:E)).toReal c)∂P -
   ∫c,f (L 0 c,a 0 c)∂P=
   ∫q in {q:R×i | q.1∈beforeExit L a q.2},aU 8 f (L q.1 q.2,a q.1 q.2)
     ∂((volume.restrict (Icc (0:R) (t:R))).prod P):=by
 let g:=(volume.restrict (Icc (0:R) (t:R))).prod P;let S:Set (R×i):={q | q.1∈beforeExit L a q.2}
 have hS:ag S:=(jz aI aK).inter
   (jx (l4 aK) (u.comp aL))
 have a0:=bE
  (fun s hs=>((b.adapted_left ⟨s,hs⟩).mono (r.le ⟨s,hs⟩) ka))
  (fun c s hs=>(b.cadlag_left c).1 s hs)
 have X:=bE
  (fun s hs=>((b.adapted_right ⟨s,hs⟩).mono (r.le ⟨s,hs⟩) ka))
  (fun c s hs=>(b.cadlag_right c).1 s hs)
 have d:∀ᵐ q:R×i∂g,q.1∈Icc (0:R) (t:R):=aw jI (k5 og)
 have o:AEStronglyMeasurable
   (S.indicator fun q:R×i=>aU 8 f (L q.1 q.2,a q.1 q.2)) g:=by
  have h0:af (fun q:R×i=>aU 8 f
    (if 0<=q.1 then L q.1 q.2 else 0,if 0<=q.1 then a q.1 q.2 else 0)):=
   (bK 8 z).measurable.comp (a0.prodMk X)
  refine(h0.indicator hS).aestronglyMeasurable.congr ?_
  filter_upwards[d] with q v
  by_cases l:q∈S
  · simp only[jF l,jC v.1]
  · simp only[jB l]
 obtain⟨n,p,_,_,y⟩:=cX (by norm_num:(0:R)<=8) z;have w:Integrable (fun q:R×i=>n+p*(L q.1 q.2+a q.1 q.2)) g:=by have h0:Integrable (fun _:R×i=>n) g:=aQ n;have h1:Integrable (fun q:R×i=>L q.1 q.2) g:=(by simpa only[pB,oR,kJ] using cS b m t 1 0);have h2:Integrable (fun q:R×i=>a q.1 q.2) g:=(by simpa only[oR,pB,lL] using cS b m t 0 1);exact h0.add ((h1.add h2).const_mul p)
 have k:Integrable
   (S.indicator fun q:R×i=>aU 8 f (L q.1 q.2,a q.1 q.2)) g:=by
  refine w.mono' o ?_
  filter_upwards[d] with q v
  by_cases l:q∈S
  · rw[jF l,js]
    exact y _ _ (b.nonneg_left q.1 v.1 q.2) (b.nonneg_right q.1 v.1 q.2)
  · rw[jB l,norm_zero]
    have hl:=b.nonneg_left q.1 v.1 q.2;have hr:=b.nonneg_right q.1 v.1 q.2;positivity
 have j:∀c,∫s in Icc (0:R) (t:R)∩beforeExit L a c,aU 8 f (L s c,a s c)=∫s,S.indicator (fun q:R×i=>aU 8 f (L q.1 q.2,a q.1 q.2)) (s,c)
    ∂(volume.restrict (Icc (0:R) (t:R))):=by
  intro c
  have x:ag (beforeExit L a c):=(jz aI aJ).inter
    (jx (l4 aJ) aI)
  change _=∫s,(beforeExit L a c).indicator
   (fun s=>aU 8 f (L s c,a s c)) s∂(volume.restrict (Icc (0:R) (t:R)))
  rw[ki x,mR x,ql]
 have e:Integrable (fun c=>∫s in Icc (0:R) (t:R)∩beforeExit L a c,aU 8 f (L s c,a s c)) P:=by simp_rw[j];exact k.integral_prod_right
 rw[ig b t z e];simp_rw[j];rw[<-nZ _ k,ki hS]
lemma eA {τ:E} (t:K):(volume (Icc (0:R) (t:R)∩{s:R | 0<=s∧ofReal s<τ})).toReal=(min τ (t:E)).toReal:=by
 by_cases c:(t:E)<=τ
 · rw[j2 c]
   have e:Icc (0:R) (t:R)∩{s:R | 0<=s∧ofReal s<τ}=Ico (0:R) (t:R)∪(if(t:E)<τ then {(t:R)} else ∅):=by
    ext s;simp only[km,ro,mF,nM,qE];constructor
    · rintro⟨⟨a,j⟩,_,b⟩
      rcases j.eq_or_lt with rfl | hlt'
      · right
        have g:(t:E)<τ:=(by rwa[lJ] at b);simp[g]
      · exact inl ⟨a,hlt'⟩
    · rintro(⟨a,hlt'⟩ | h)
      · refine⟨⟨a,hlt'.le⟩,a,?_⟩
        exact((kw (a.trans_lt hlt')).2 hlt').trans_le
         (by simpa only[lJ] using c)
      · split_ifs at h with g
        · rw[mem_singleton_iff.1 h]
          exact⟨⟨t.2,ka⟩,t.2,by rwa[lJ]⟩
        · exact False.elim h
   have d:volume (if(t:E)<τ then {(t:R)} else ∅)=0:=by split_ifs<;>simp
   have i:volume (Ico (0:R) (t:R)∪if(t:E)<τ then {(t:R)} else ∅)=volume (Ico (0:R) (t:R)):=k9 ((qW _ _).trans (by rw[d,lb]))
     (md subset_union_left)
   rw[e,i,nV,kv,lJ]
 · push Not at c
   rw[kC c.le];have hfin:τ≠ ⊤ :=ne_top_of_lt c;have f:τ.toReal<(t:R):=by have:=(ENNReal.toReal_lt_toReal hfin nd).2 c;simpa using this
   have e:Icc (0:R) (t:R)∩{s:R | 0<=s∧ofReal s<τ}=Ico (0:R) τ.toReal:=by
    ext s;simp only[km,ro,mF,qE];constructor
    · rintro⟨⟨a,_⟩,_,b⟩
      exact⟨a,(os a hfin).1 b⟩
    · rintro⟨a,b⟩
      exact⟨⟨a,(b.trans f).le⟩,a,(os a hfin).2 b⟩
   rw[e,nV,kv,jQ kf]
lemma gW {r:Type*}[ch:aa r]
  {ab:Filtration K ch}{P:aj r}[ah P]
  {L a:R->r->R} (c:aW 8 ab P L a)
  (i:aX P L a) (d:af (exitTime L a)):
  (∀t:K,∫b,(min (exitTime L a b) (t:E)).toReal∂P<=(36:R)/49)∧(∀ᵐ b∂P,exitTime L a b< ⊤)∧Integrable (fun b=>(exitTime L a b).toReal) P∧∫b,(exitTime L a b).toReal∂P<=(36:R)/49:=by
 have x:aV eL:=df dH dH;have b2:∫b,eL (L 0 b,a 0 b)∂P=(36:R)/49:=by have:=de;rw[<-kQ (i 0 ka).aemeasurable x.1.continuous.aestronglyMeasurable,(i 0 ka).map_eq];unfold eL;rw[oc (f:=dk) (g:=dk),fu];norm_num
 have u:∀t:K,∫b,(min (exitTime L a b) (t:E)).toReal∂P<=(36:R)/49:=by
  intro t;have cs:=ii c i d t x;let j:=(volume.restrict (Icc (0:R) (t:R))).prod P;let S:Set (R×r):={q | q.1∈beforeExit L a q.2}
  have hS:ag S:=(jz aI aK).inter
    (jx (l4 aK) (d.comp aL))
  have c0:0<=∫b,eL
    (L (min (exitTime L a b) (t:E)).toReal b,a (min (exitTime L a b) (t:E)).toReal b)∂P:=
   nt fun b=>iA
    (c.nonneg_left _ kf b)
    (c.nonneg_right _ kf b)
  have e:∀ᵐ q:R×r∂j.restrict S,q.1∈Icc (0:R) (t:R):=ml (aw jI (k5 og))
  have bb:∫q in S,aU 8 eL (L q.1 q.2,a q.1 q.2)∂j<=∫_ in S,(-1:R)∂j:=by
   obtain⟨X,z,_,_,bc⟩:=cX (by norm_num:(0:R)<=8) x
   have cl:=bE
    (fun s hs=>((c.adapted_left ⟨s,hs⟩).mono (ab.le ⟨s,hs⟩) ka))
    (fun b s hs=>(c.cadlag_left b).1 s hs)
   have b5:=bE
    (fun s hs=>((c.adapted_right ⟨s,hs⟩).mono (ab.le ⟨s,hs⟩) ka))
    (fun b s hs=>(c.cadlag_right b).1 s hs)
   have a1:Integrable (fun q:R×r=>X+z*(L q.1 q.2+a q.1 q.2))
     (j.restrict S):=by
    have h1:Integrable (fun q:R×r=>L q.1 q.2) j:=by
     simpa only[pB,oR,kJ] using
      cS c i t 1 0
    have h2:Integrable (fun q:R×r=>a q.1 q.2) j:=by
     simpa only[oR,pB,lL] using
      cS c i t 0 1
    exact((aQ X).add ((h1.add h2).const_mul z)).integrableOn
   have a0:IntegrableOn
     (fun q:R×r=>aU 8 eL (L q.1 q.2,a q.1 q.2)) S j:=by
    refine a1.mono' ?_ ?_
    · exact((bK 8 x).measurable.comp
       (cl.prodMk b5)).aestronglyMeasurable.congr
       (by
    filter_upwards[e] with q hq;simp[hq.1])
    · filter_upwards[e] with q hq
      rw[js];exact bc _ _ (c.nonneg_left q.1 hq.1 q.2) (c.nonneg_right q.1 hq.1 q.2)
   refine nN a0 (aQ _) ?_
   filter_upwards[e] with q hq
   exact fG (c.nonneg_left q.1 hq.1 q.2)
    (c.nonneg_right q.1 hq.1 q.2)
  have b1:∫_ in S,(-1:R)∂j= -∫b,(min (exitTime L a b) (t:E)).toReal∂P:=by
   have hi:Integrable (S.indicator fun _:R×r=>(-1:R)) j:=(aQ (-1:R)).indicator hS;rw[<-ki hS,nZ _ hi]
   have h1:∀b,∫s,S.indicator (fun _:R×r=>(-1:R)) (s,b)
     ∂(volume.restrict (Icc (0:R) (t:R)))=
     -(min (exitTime L a b) (t:E)).toReal:=by
    intro b
    have a2:ag (beforeExit L a b):=(jz aI aJ).inter
      (jx (l4 aJ) aI)
    change∫s,(beforeExit L a b).indicator (fun _:R=>(-1:R)) s
     ∂(volume.restrict (Icc (0:R) (t:R)))=_
    rw[ki a2,mR a2,ql,lD,jU,mul_neg_one,neg_inj,Measure.real];exact eA t
   simp_rw[h1,integral_neg]
  linarith
 have o:∫⁻ b,exitTime L a b∂P<=ofReal ((36:R)/49):=by
  have bs:(fun b=>exitTime L a b)=fun b=>⨆ n:N,min (exitTime L a b) ((n:K):E):=by
   ext b;refine k9 ?_ (r4 fun _=>kt _ _)
   rcases eq_or_ne (exitTime L a b) ⊤ with htop | hfin
   · rw[htop]
     have h1:(⊤ :E)=⨆ n:N,(n:E):=ENNReal.iSup_natCast.symm
     nth_rw 1 [h1]
     exact r4 fun n:N=>by simpa using le_iSup (fun k:N=>min (⊤ :E) ((k:K):E)) n
   · obtain⟨n,hn⟩:=pe (exitTime L a b).toReal
     have cd:exitTime L a b<=((n:K):E):=by rw[<-jR hfin];exact(jJ hn).trans (by simp)
     exact le_iSup_of_le n (by rw[kC cd])
  rw[bs,lintegral_iSup
   (fun n=>d.min aI)
   (fun m n b3 b=>min_le_min_left _ (ENNReal.coe_le_coe.2 (aF b3)))]
  refine r4 fun n=> ?_
  have y:∀b,min (exitTime L a b) ((n:K):E)≠ ⊤ :=fun b=>sJ nd (j9 _ _)
  have w:Integrable (fun b=>(min (exitTime L a b) ((n:K):E)).toReal) P:=jO (d.min aI).ennreal_toReal.aestronglyMeasurable
    (n:R) (aH _ fun b=>by
     rw[kd kf]
     exact(k1 nd (j9 _ _)).trans (by simp))
  have cf:=ln w
   (aH _ fun _=>kf)
  have b4:∫⁻ b,ofReal (min (exitTime L a b) ((n:K):E)).toReal∂P=∫⁻ b,min (exitTime L a b) ((n:K):E)∂P:=lI fun b=>jR (y b);rw[<-b4,<-cf];exact jJ (u n)
 have l:∀ᵐ b∂P,exitTime L a b< ⊤ :=ae_lt_top d (o.trans_lt ke).ne
 have p:Integrable (fun b=>(exitTime L a b).toReal) P:=integrable_toReal_of_lintegral_ne_top d.aemeasurable
   (o.trans_lt ke).ne
 have v:∫b,(exitTime L a b).toReal∂P<=(36:R)/49:=by
  rw[integral_toReal d.aemeasurable l]
  exact(k1 kY o).trans
   (by rw[jQ (by norm_num)])
 exact⟨u,l,p,v⟩
lemma iU {u:R} (e:0<=u):1-u<=exp (-u)∧exp (-u)<=1-u+u^2/2∧0<=1-(1+u)*exp (-u)∧1-(1+u)*exp (-u)<=u^2/2∧u^2/2-u^3/3<=1-(1+u)*exp (-u):=by
 have j:1-u<=exp (-u):=by linarith[kO (-u)]
 have a:∀(g c:R->R),(∀s,HasDerivAt g (c s) s)->(∀s,0<s->0<=c s)->g 0<=g u:=fun g c d m=>rv (convex_Ici 0)
   (fun s _=>(d s).continuousAt.continuousWithinAt) (fun s _=>(d s).differentiableAt.differentiableWithinAt)
   (fun s b=>by rw[(d s).deriv];exact m s (by simpa using b)) (mem_Ici.2 ka) (mem_Ici.2 e) e
 have f:exp (-u)<=1-u+u^2/2:=by
  have:=a (fun s=>1-s+s^2/2-exp (-s)) (fun s=>s-1+exp (-s))
   (fun s=>((((kH s (1:R)).sub (jX s)).add (((jX s).pow 2).div_const 2)).sub (jX s).neg.exp).congr_deriv (by dsimp;ring))
   (fun s _=>by linarith[kO (-s)])
  simp only[kv,ne_eq,OfNat.ofNat_ne_zero,o4,zero_pow,ru,lb,oh,lP] at this;linarith
 have k:0<=1-(1+u)*exp (-u):=by rw[sub_nonneg,pw,<-pV,l9 (jA u)];linarith[kO u]
 have i:1-(1+u)*exp (-u)<=u^2/2:=by
  have:=a (fun s=>s^2/2-1+(1+s)*exp (-s)) (fun s=>s*(1-exp (-s)))
   (fun s=>(((((jX s).pow 2).div_const 2).sub (kH s (1:R))).add (((kH s (1:R)).add (jX s)).mul (jX s).neg.exp)).congr_deriv (by dsimp;ring))
   (fun s b=>jG b.le (aC (aE (by linarith))))
  simp only[ne_eq,OfNat.ofNat_ne_zero,o4,zero_pow,ru,oQ,lb,oh,lP,kJ,neg_add_cancel] at this;linarith
 have l:u^2/2-u^3/3<=1-(1+u)*exp (-u):=by
  have:=a (fun s=>1-(1+s)*exp (-s)-s^2/2+s^3/3) (fun s=>s*(s-1+exp (-s)))
   (fun s=>(((((kH s (1:R)).sub (((kH s (1:R)).add (jX s)).mul (jX s).neg.exp)).sub (((jX s).pow 2).div_const 2)).add (((jX s).pow 3).div_const 3)).congr_deriv (by dsimp;ring)))
   (fun s b=>jG b.le (by linarith[kO (-s)]))
  simp only[lb,oh,lP,kJ,l0,ne_eq,OfNat.ofNat_ne_zero,o4,zero_pow,ru] at this;linarith
 exact⟨j,f,k,i,l⟩
def bN (a x:R):R:=(1/a)*ci a x
def ev (a x:R):R:=(1-(1+a*x)*exp (-a*x))/a^2
lemma cj {a:R} (b:0<a):c9 (bN a)∧∫x,bN a x∂expMeasure 1=1/(1+a)∧∀{x:R},0<=x->0<=bN a x∧bN a x<=x∧x-a*x^2/2<=bN a x∧bN a x<=1/a∧0<=ev a x∧ev a x<=x^2/2∧x^2/2-a*x^3/3<=ev a x∧deriv (bN a) x=exp (-a*x)∧deriv (deriv (bN a)) x= -a*exp (-a*x)∧barrierJumpOp (bN a) x=1/(1+a)*exp (-a*x)-ev a x:=by
 obtain⟨i,⟨p,o⟩,⟨B1,h1⟩,⟨B2,h2⟩⟩:=eR b;have d:∀y,deriv (bN a) y=(1/a)*deriv (ci a) y:=fun y=>oI (1/a) (i.differentiable (by norm_num) y);have f:∀y,deriv (deriv (bN a)) y=(1/a)*deriv (deriv (ci a)) y:=fun y=>by rw[funext d];exact oI (1/a) (((lV (n:=1)).1 i).2.2.differentiable (by norm_num) y)
 have g:c9 (bN a):=⟨contDiff_const.mul i,⟨|1/a| *p,fun y=>by rw[bN,lC];gcongr;exact o y⟩,⟨|1/a| *B1,fun y=>by rw[d,lC];gcongr;exact h1 y⟩,⟨|1/a| *B2,fun y=>by rw[f,lC];gcongr;exact h2 y⟩⟩
 refine⟨g,?_,fun {x} hx=> ?_⟩
 · unfold bN;rw[kj,eh b];field_simp
 obtain⟨l,m,j,k,q⟩:=iU (u:=a*x) (jG b.le hx);have he:exp (-(a*x))=exp (-a*x):=by ring_nf
 rw[he] at l m j k q;have c:bN a x=(1-exp (-a*x))/a:=by rw[bN,cq hx];ring
 have e:0<a^2:=sq_pos_of_pos b
 refine⟨by rw[c];exact pD (by linarith[aE (show -a*x<=0 by nlinarith)]) b.le,
  by rw[c,lm b];linarith,
  by rw[c,mc b];nlinarith,
  by rw[c,rl b];linarith[jA (-a*x)],
  pD j e.le,
  by rw[ev,lm e];nlinarith,
  by rw[ev,mc e];nlinarith,
  by rw[d,(cV hx).1];field_simp,
  by rw[f,(cV hx).2];field_simp,
  by unfold bN;rw[fd,e9 b hx,ev];field_simp;ring⟩
lemma gR {a l r:R} (e:0<a) (f:0<=l) (d:0<=r): -1+8*aY l r-17*a*(l+r+l^2+r^2)<= -(a/2)*(exp (-a*l)*bN a r+bN a l*exp (-a*r)) -
    exp (-a*l)*exp (-a*r)+
   8*((1/(1+a)*exp (-a*l)-ev a l)*bN a r+bN a l*(1/(1+a)*exp (-a*r)-ev a r)):=by
 obtain⟨_,_,b⟩:=cj e
 have c:∀{x y:R},0<=x->0<=y->y-a*(y+y^2+x^2)<=1/(1+a)*exp (-a*x)*bN a y:=fun {x y} hx hy=>by
  have o:1-a<=1/(1+a):=by rw[mc (by positivity)];nlinarith[k4 a]
  have n:1-a*x<=exp (-a*x):=(by linarith[kO (-a*x)]);have g:0<=1/(1+a)*exp (-a*x):=jG (by positivity) (jA _).le
  have q:1-a-a*x<=1/(1+a)*exp (-a*x):=by
   by_cases j:0<=1-a*x
   · exact qF (by nlinarith[jG e.le hx]) (kN o n j (by positivity))
   · linarith
  refine(show y-a*(y+y^2+x^2)<=y-a*(y+x*y+y^2/2) by
   nlinarith[k4 (x-y),k4 y]).trans ?_
  by_cases t:0<=1-a-a*x
  · by_cases i:0<=y-a*y^2/2
    · exact qF (by nlinarith[jG (k4 a) (jG (k4 y) (show 0<=1+x by linarith))])
       (kN q (b hy).2.2.1 i g)
    · exact qF (by nlinarith[jG e.le (jG hx hy)]) (jG g (b hy).1)
  · exact qF (by nlinarith[qX hy (show 1-a-a*x<=0 by linarith),k4 y])
     (jG g (b hy).1)
 have k:exp (-a*l)<=1:=aE (by nlinarith);have m:exp (-a*r)<=1:=aE (by nlinarith);have u:ev a l*bN a r<=l^2/2*r:=kN (b f).2.2.2.2.2.1 (b d).2.1 (b d).1 (by positivity);have s:bN a l*ev a r<=l*(r^2/2):=kN (b f).2.1 (b d).2.2.2.2.2.1 (b d).2.2.2.2.1 f;unfold aY barrierDrift;have d1:exp (-a*l)*bN a r<=r:=(si (b d).1 k).trans (b d).2.1;have d2:bN a l*exp (-a*r)<=l:=(nh (b f).1 m).trans (b f).2.1;have:a*(r+l)<=2*a*(l+r+l^2+r^2):=by nlinarith[jG e.le (k4 l),jG e.le (k4 r)]
 have p:a*(r+r^2+l^2)+a*(l+l^2+r^2)=a*(l+r+2*l^2+2*r^2):=by ring
 have:8*(a*(l+r+2*l^2+2*r^2))+a/2*(r+l)<=17*a*(l+r+l^2+r^2):=by nlinarith[jG e.le f,jG e.le d,jG e.le (k4 l),jG e.le (k4 r)]
 linarith[c f d,c d f,oA k (jA _).le m,ju (lK d1 d2) (show 0<=a/2 by positivity)]
lemma iu {Ω:Type*}[k0:aa Ω]
  {fs:Filtration K k0}{P:aj Ω}[ah P]
  {L c:R->Ω->R} (i:aW 8 fs P L c)
  (X:aX P L c) (ab:af (exitTime L c)):
  ∫g,(∫s in beforeExit L c g,aY (L s g) (c s g))∂P<0:=by
 have:=de;obtain⟨f3,ft,_,_⟩:=gW i X ab;let μ:aj (R×Ω):=(volume:aj R).prod P;let S:Set (R×Ω):={q | q.1∈beforeExit L c q.2}
 have hS:ag S:=(jz aI aK).inter
  (jx (ENNReal.measurable_ofReal.comp aK) (ab.comp aL))
 let e:=μ.restrict S
 have hD:=bE
  (fun s hs=>(i.adapted_left ⟨s,hs⟩).mono (fs.le ⟨s,hs⟩) ka) (fun g s hs=>(i.cadlag_left g).1 s hs)
 have hj:=bE
  (fun s hs=>(i.adapted_right ⟨s,hs⟩).mono (fs.le ⟨s,hs⟩) ka) (fun g s hs=>(i.cadlag_right g).1 s hs)
 have cd:ak (fun q:R×Ω=>L q.1 q.2) e:=hD.aemeasurable.congr ((k5 hS).mono fun q hq=>jC hq.1);have b5:ak (fun q:R×Ω=>c q.1 q.2) e:=hj.aemeasurable.congr ((k5 hS).mono fun q hq=>jC hq.1);have j:∀ᵐ q:R×Ω∂e,0<=q.1∧0<=L q.1 q.2∧0<=c q.1 q.2:=(k5 hS).mono fun q hq=>⟨hq.1,i.nonneg_left _ hq.1 _,i.nonneg_right _ hq.1 _⟩;let w:K->Ω->R:=fun t g=>(min (exitTime L c g) (t:E)).toReal;have fa:∀t g,0<=L (w t g) g:=fun t g=>i.nonneg_left _ kf g;have c2:∀t g,0<=c (w t g) g:=fun t g=>i.nonneg_right _ kf g
 have fE:∀(t:K) {h:R×Ω->R},∫q in S,h q∂(((volume:aj R).restrict (Icc (0:R) t)).prod P)=∫q in Icc (0:R) t×ˢuniv,h q∂e:=fun t=>by
  have hb:((volume:aj R).restrict (Icc (0:R) t)).prod P=μ.restrict (Icc (0:R) t×ˢuniv):=by have:=sb (μ:=(volume:aj R)) (ν:=P) (Icc (0:R) t) (univ:Set Ω);rwa[pL] at this
  intro h;rw[hb,mR hS,ql,<-mR (measurableSet_Icc.prod jW)]
 have cl:e univ<=ofReal (36/49):=by
  have:∀n:N,e (Icc (0:R) (n:K)×ˢuniv)<=ofReal (36/49):=fun n=>by
   have hm:ag (S∩Icc (0:R) (n:K)×ˢuniv):=hS.inter (measurableSet_Icc.prod jW);rw[jS (measurableSet_Icc.prod jW),ql,rN hm]
   have hI:∀g,volume ((fun s=>(s,g)) ⁻¹' (S∩Icc (0:R) (n:K)×ˢuniv))=ofReal (w (n:K) g):=fun g=>by
    rw[show(fun s=>(s,g)) ⁻¹' (S∩Icc (0:R) (n:K)×ˢuniv)=Icc 0 (n:R)∩beforeExit L c g by
     ext s;simp[S,and_comm]]
    have hv:=eA (τ:=exitTime L c g) (n:K);change(volume (Icc 0 (n:R)∩beforeExit L c g)).toReal=w (n:K) g at hv;rw[<-hv,jR (kG (md ok) measure_Icc_lt_top).ne]
   simp_rw[hI]
   rw[<-ln
    (jO ((ab.min aI).ennreal_toReal.aestronglyMeasurable) n
     (aH _ fun g=>by rw[kd kf];exact l6 (jV n) ((j9 _ _).trans (by rw[mw];rfl))))
    (aH _ fun _=>kf)]
   exact jJ (f3 n)
  have hh:(univ:Set (R×Ω)) =ᵐ[e]⋃n:N,Icc (0:R) (n:K)×ˢuniv:=Filter.eventuallyEq_iff_exists_mem.2 ⟨{q | 0<=q.1},j.mono fun _ h=>h.1,fun q (hq:0<=q.1)=>propext ⟨fun _=>let ⟨n,hn⟩:=pe q.1;mem_iUnion.2 ⟨n,⟨hq,by exact_mod_cast hn⟩,trivial⟩,fun _=>trivial⟩⟩
  have hZ:Monotone (fun n:N=>Icc (0:R) (n:K)×ˢ(univ:Set Ω)):=fun a b mp q hq=>⟨⟨hq.1.1,hq.1.2.trans (by exact_mod_cast mp)⟩,trivial⟩;rw[pg hh,hZ.measure_iUnion];exact r4 this
 have:ai e:=⟨kG cl ke⟩;have oi:Integrable (fun _:R×Ω=>(1:R)) e:=aQ 1
 have gu:∀(F:N->R×Ω->R) (G:R×Ω->R) (B:R),(∀n,ak (F n) e)->(∀ᵐ q∂e,0<=G q∧Tendsto (fun n=>F n q) atTop (𝓝 (G q)))->(∀n:N,∫q in Icc (0:R) (n:K)×ˢuniv,F n q∂e<=B)->(∀n,∀ᵐ q∂e,0<=F n q)->(∀n,IntegrableOn (F n) (Icc (0:R) (n:K)×ˢuniv) e)->Integrable G e∧∫q,G q∂e<=B:=by
  intro F G B fk c0 hbd hnnF hintF;have i1:ak G e:=aemeasurable_of_tendsto_metrizable_ae atTop fk (c0.mono fun _ h=>h.2);let H:N->R×Ω->E:=fun n q=>(Icc (0:R) (n:K)×ˢuniv).indicator (fun q=>ofReal (F n q)) q;have lr:∀n,ak (H n) e:=fun n=>(fk n).ennreal_ofReal.indicator (measurableSet_Icc.prod jW)
  have hX:∫⁻ q,ofReal (G q)∂e<=ofReal B:=by
   have fc:∫⁻ q,ofReal (G q)∂e<=∫⁻ q,liminf (fun n=>H n q) atTop∂e:=lintegral_mono_ae ((j.and c0).mono fun q ⟨hq,_,ht⟩=>by
     have h4:(fun n:N=>H n q)=ᶠ[atTop] fun n=>ofReal (F n q):=by obtain⟨d,hN⟩:=pe q.1;exact Filter.eventually_atTop.2 ⟨d,fun n hn=>jF (show q∈Icc (0:R) (n:K)×ˢuniv from⟨⟨hq.1,hN.trans (by exact_mod_cast hn)⟩,trivial⟩) _⟩
     exact(((ENNReal.continuous_ofReal.tendsto (G q)).comp ht).liminf_eq.symm.trans (liminf_congr h4.symm)).le)
   refine fc.trans ((lintegral_liminf_le' lr).trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n=> ?_)))
   dsimp only[H];rw[kP (measurableSet_Icc.prod jW),<-ln (hintF n) (ml (hnnF n))];exact jJ (hbd n)
  have mt:0<=B:=qF (integral_nonneg_of_ae (ml (hnnF 0))) (hbd 0)
  have gm:Integrable G e:=⟨i1.aestronglyMeasurable,by
   refine kG (lintegral_mono_ae (c0.mono fun q hq=> ?_)) (kG hX ke)
   rw[<-ofReal_norm,kd hq.1]⟩
  refine⟨gm,?_⟩
  rw[<-ra mt,ln gm (c0.mono fun _ h=>h.1)];exact hX
 have m:∀n:N,(0:R)<1/((n:R)+1):=fun n=>by positivity
 have ch:Tendsto (fun n:N=>(1:R)/((n:R)+1)) atTop (𝓝 0):=mb
 have bb:∀x:R,0<=x->Tendsto (fun n:N=>ev (1/((n:R)+1)) x) atTop (𝓝 (x^2/2)):=fun x hx=>nu
   (by have h:=(kx (x:=x^2/2)).sub (ch.mul_const (x^3/3));simp only[m7,kv] at h;simpa only[mul_div_assoc] using h) kx
   (fun n=>((cj (m n)).2.2 hx).2.2.2.2.2.2.1) (fun n=>((cj (m n)).2.2 hx).2.2.2.2.2.1)
 have cs:∀x:R,0<=x->Tendsto (fun n:N=>bN (1/((n:R)+1)) x) atTop (𝓝 x):=fun x hx=>nu
   (by have h:=(kx (x:=x)).sub (ch.mul_const (x^2/2));simp only[m7,kv] at h;simpa only[mul_div_assoc] using h) kx
   (fun n=>((cj (m n)).2.2 hx).2.2.1) (fun n=>((cj (m n)).2.2 hx).2.1)
 have fg:∀a>0,Continuous (ev a):=fun a _=>by unfold ev;fun_prop
 have hf:∀a>0,Continuous (bN a):=fun a ha=>(cj ha).1.1.continuous;have bs:∀(f:R×Ω->R) (C:R) (n:N),ak f e->(∀ᵐ q∂e,|f q| <=C)->IntegrableOn f (Icc (0:R) (n:K)×ˢuniv) e:=fun f C _ ih h3=>(jO (μ:=e) ih.aestronglyMeasurable C (h3.mono fun _ h=>by rwa[js])).integrableOn;have a2:∀{a x:R},0<a->0<=x-> |ev a x| <=1/a^2:=fun {a x} ha hx=>by rw[jL ((cj ha).2.2 hx).2.2.2.2.1,ev];exact j6 (by linarith[jG (show 0<=1+a*x by nlinarith) (jA (-a*x)).le]) (k4 a)
 have cf:Integrable (fun q=>(L q.1 q.2)^2+(c q.1 q.2)^2) e∧∫q,((L q.1 q.2)^2+(c q.1 q.2)^2)∂e<=4:=by
  let F:N->R×Ω->R:=fun n q=>ev (1/((n:R)+1)) (L q.1 q.2)+ev (1/((n:R)+1)) (c q.1 q.2)
  have hF:∀n,IntegrableOn (F n) (Icc (0:R) (n:K)×ˢuniv) e:=fun n=>bs _ (2/(1/((n:R)+1))^2) n
    (((fg _ (m n)).measurable.comp_aemeasurable cd).add ((fg _ (m n)).measurable.comp_aemeasurable b5))
    (j.mono fun q hq=>(lZ _ _).trans (by have b1:=a2 (m n) hq.2.1;have b2:=a2 (m n) hq.2.2;rw[show(2:R)/(1/((n:R)+1))^2=1/(1/((n:R)+1))^2+1/(1/((n:R)+1))^2 by ring];linarith))
  obtain⟨hi,fc⟩:=gu F (fun q=>((L q.1 q.2)^2+(c q.1 q.2)^2)/2) 2
   (fun n=>((fg _ (m n)).measurable.comp_aemeasurable cd).add ((fg _ (m n)).measurable.comp_aemeasurable b5))
   (j.mono fun q hq=>⟨by positivity,by convert (bb _ hq.2.1).add (bb _ hq.2.2) using 1;ring⟩)
   (fun n=>by
    set a:=(1:R)/((n:R)+1);have ha:=m n;obtain⟨b4,e3,y⟩:=cj ha;let fn:R×R->R:=fun p=>bN a p.1+bN a p.2;have hc:aV fn:=gQ b4;have b3:=ii i X ab (n:K) hc;rw[fE] at b3
    have h0:∫g,fn (L 0 g,c 0 g)∂P=2*(1/(1+a)):=by
     rw[<-kQ (X 0 ka).aemeasurable hc.1.continuous.aestronglyMeasurable,(X 0 ka).map_eq]
     have hV:Integrable (bN a) (expMeasure 1):=
      let ⟨B,hB⟩:=b4.2.1;jO b4.1.continuous.aestronglyMeasurable B (aH _ fun x=>by rw[js];exact hB x)
     rw[show fn=fun p:R×R=>bN a p.1+bN a p.2 from rfl,me (by simpa only[kJ] using hV.mul_prod (aQ (1:R) (μ:=expMeasure 1))) (by simpa only[lL] using(aQ (1:R) (μ:=expMeasure 1)).mul_prod hV)];have hU:=oc (μ:=expMeasure 1) (ν:=expMeasure 1) (bN a) (fun _:R=>(1:R));have ho:=oc (μ:=expMeasure 1) (ν:=expMeasure 1) (fun _:R=>(1:R)) (bN a);simp only[kJ,lL,pW,nv,jU] at hU ho;rw[hU,ho,e3];ring
    have m2:∫g,fn (L 0 g,c 0 g)∂P<=2:=by rw[h0];have:1/(1+a)<=1:=(l9 (by linarith:0<1+a)).2 (by linarith);linarith
    have hM:0<=∫g,fn (L (w n g) g,c (w n g) g)∂P:=nt fun g=>kB (y (fa n g)).1 (y (c2 n g)).1;have hk:∀ᵐ q∂e.restrict (Icc (0:R) (n:K)×ˢuniv),aU 8 fn (L q.1 q.2,c q.1 q.2)<=16-8*F n q:=(ml j).mono fun q ⟨_,z,v⟩=>by rw[fH 8 (b4.1.differentiable (by norm_num)) (L q.1 q.2) (c q.1 q.2),(y z).2.2.2.2.2.2.2.2.1,(y v).2.2.2.2.2.2.2.2.1,(y z).2.2.2.2.2.2.2.2.2,(y v).2.2.2.2.2.2.2.2.2];have e1:1/(1+a)*exp (-a*L q.1 q.2)<=1:=oA ((l9 (by linarith:0<1+a)).2 (by linarith)) (jA _).le (aE (by nlinarith));have e2:1/(1+a)*exp (-a*c q.1 q.2)<=1:=oA ((l9 (by linarith:0<1+a)).2 (by linarith)) (jA _).le (aE (by nlinarith));have:=jG ha.le (jA (-a*L q.1 q.2)).le;have:=jG ha.le (jA (-a*c q.1 q.2)).le;dsimp[F];linarith
    have fm:IntegrableOn (fun q=>aU 8 fn (L q.1 q.2,c q.1 q.2)) (Icc (0:R) (n:K)×ˢuniv) e:=bs _ (a+16+16*(1/a^2)) n ((bK 8 hc).measurable.comp_aemeasurable (cd.prodMk b5))
      (j.mono fun q ⟨_,z,v⟩=>by
       have h1:∀x:R,0<=x-> |-(a/2)*exp (-a*x)+8*(1/(1+a)*exp (-a*x)-ev a x)| <=a/2+8+8*(1/a^2):=fun x hx=>by have e0:0<=exp (-a*x):=(jA _).le;have e1:exp (-a*x)<=1:=aE (by nlinarith);have u1:1/(1+a)*exp (-a*x)<=1:=oA ((l9 (by linarith:0<1+a)).2 (by linarith)) e0 e1;have u0:0<=1/(1+a)*exp (-a*x):=jG (by positivity) e0;have a0:0<=a/2*exp (-a*x):=jG (by positivity) e0;have a1:a/2*exp (-a*x)<=a/2:=nh (by positivity) e1;have d0:0<=ev a x:=(y hx).2.2.2.2.1;have d1:ev a x<=1/a^2:=(q7 _).trans (a2 ha hx);exact abs_le.2 ⟨by linarith,by linarith⟩
       rw[fH 8 (b4.1.differentiable (by norm_num)),(y z).2.2.2.2.2.2.2.2.1,(y v).2.2.2.2.2.2.2.2.1,(y z).2.2.2.2.2.2.2.2.2,(y v).2.2.2.2.2.2.2.2.2];have hb:(1/2:R)*(-a*exp (-a*L q.1 q.2)+ -a*exp (-a*c q.1 q.2))+8*(1/(1+a)*exp (-a*L q.1 q.2)-ev a (L q.1 q.2))+8*(1/(1+a)*exp (-a*c q.1 q.2)-ev a (c q.1 q.2))=(-(a/2)*exp (-a*L q.1 q.2)+8*(1/(1+a)*exp (-a*L q.1 q.2)-ev a (L q.1 q.2)))+(-(a/2)*exp (-a*c q.1 q.2)+8*(1/(1+a)*exp (-a*c q.1 q.2)-ev a (c q.1 q.2))):=by ring
       rw[hb];linarith[lZ (-(a/2)*exp (-a*L q.1 q.2)+8*(1/(1+a)*exp (-a*L q.1 q.2)-ev a (L q.1 q.2))) (-(a/2)*exp (-a*c q.1 q.2)+8*(1/(1+a)*exp (-a*c q.1 q.2)-ev a (c q.1 q.2))),h1 (L q.1 q.2) z,h1 (c q.1 q.2) v])
    have gT:IntegrableOn (fun _:R×Ω=>(16:R)) (Icc (0:R) (n:K)×ˢuniv) e:=integrableOn_const (hs:=kK _ _);have dl:∫q in Icc (0:R) (n:K)×ˢuniv,aU 8 fn (L q.1 q.2,c q.1 q.2)∂e<=∫q in Icc (0:R) (n:K)×ˢuniv,(16-8*F n q)∂e:=nN fm (gT.sub ((hF n).const_mul 8)) hk;rw[show(∫q in Icc (0:R) (n:K)×ˢuniv,(16-8*F n q)∂e)=16*e.real (Icc (0:R) (n:K)×ˢuniv)-8*∫q in Icc (0:R) (n:K)×ˢuniv,F n q∂e by rw[k8 gT ((hF n).const_mul 8),lD,jU,k7 _ (16:R),kj]] at dl;have hv:e.real (Icc (0:R) (n:K)×ˢuniv)<=36/49:=by rw[jZ];exact l6 (by norm_num) ((md (sy _)).trans cl)
    linarith)
   (fun n=>j.mono fun q hq=>kB ((cj (m n)).2.2 hq.2.1).2.2.2.2.1 ((cj (m n)).2.2 hq.2.2).2.2.2.2.1)
   hF
  exact⟨(hi.const_mul 2).congr (aH _ fun q=>by dsimp;ring),by have h2:=kj (2:R) (fun q:R×Ω=>((L q.1 q.2)^2+(c q.1 q.2)^2)/2) (μ:=e);rw[show(fun q:R×Ω=>2*(((L q.1 q.2)^2+(c q.1 q.2)^2)/2))=fun q=>(L q.1 q.2)^2+(c q.1 q.2)^2 by ext q;ring] at h2;linarith⟩
 have bc:Integrable (fun q=>L q.1 q.2+c q.1 q.2) e∧∫q,(L q.1 q.2+c q.1 q.2)∂e<=6:=by
  have hg:∀ᵐ q∂e,L q.1 q.2+c q.1 q.2<=2+((L q.1 q.2)^2+(c q.1 q.2)^2):=j.mono fun q _=>by nlinarith[k4 (L q.1 q.2-1),k4 (c q.1 q.2-1)]
  have g1:Integrable (fun q=>2+((L q.1 q.2)^2+(c q.1 q.2)^2)) e:=(aQ (2:R)).add cf.1
  have hi:Integrable (fun q=>L q.1 q.2+c q.1 q.2) e:=g1.mono' (cd.add b5).aestronglyMeasurable
   ((j.and hg).mono fun q ⟨hq,hp⟩=>by rw[kd (by linarith)];exact hp)
  refine⟨hi,(nN hi g1 hg).trans ?_⟩
  rw[me (aQ (2:R)) cf.1,pW,jU];have hv:e.real univ<=36/49:=l6 (by norm_num) cl;linarith[cf.2]
 have ej:∀{a:R} (ha:0<a) (n:N),
   let ga:R×R->R:=fun p=>bN a p.1*bN a p.2
   IntegrableOn (fun q=>aU 8 ga (L q.1 q.2,c q.1 q.2)) (Icc (0:R) (n:K)×ˢuniv) e∧
   ∫g,ga (L (w n g) g,c (w n g) g)∂P-(1/(1+a))^2=∫q in Icc (0:R) (n:K)×ˢuniv,aU 8 ga (L q.1 q.2,c q.1 q.2)∂e∧
   ∀{l r:R},0<=l->0<=r->aU 8 ga (l,r)= -(a/2)*(exp (-a*l)*bN a r+bN a l*exp (-a*r)) -
      exp (-a*l)*exp (-a*r)+
     8*((1/(1+a)*exp (-a*l)-ev a l)*bN a r+bN a l*(1/(1+a)*exp (-a*r)-ev a r)):=by
  intro a ha n ga;obtain⟨b4,e3,y⟩:=cj ha;have gd:aV ga:=df b4 b4;have dr:∀{l r:R},0<=l->0<=r->aU 8 ga (l,r)= -(a/2)*(exp (-a*l)*bN a r+bN a l*exp (-a*r))-exp (-a*l)*exp (-a*r)+8*((1/(1+a)*exp (-a*l)-ev a l)*bN a r+bN a l*(1/(1+a)*exp (-a*r)-ev a r)):=fun {l r} z v=>by have hd:=b4.1.differentiable (by norm_num);rw[fe 8 hd hd l r,(y z).2.2.2.2.2.2.2.1,(y v).2.2.2.2.2.2.2.1,(y z).2.2.2.2.2.2.2.2.1,(y v).2.2.2.2.2.2.2.2.1,(y z).2.2.2.2.2.2.2.2.2,(y v).2.2.2.2.2.2.2.2.2];ring
  have h0:∫g,ga (L 0 g,c 0 g)∂P=(1/(1+a))^2:=by rw[<-kQ (X 0 ka).aemeasurable gd.1.continuous.aestronglyMeasurable,(X 0 ka).map_eq];exact(oc (μ:=expMeasure 1) (ν:=expMeasure 1) (bN a) (bN a)).trans (by rw[e3,sq])
  obtain⟨hL,hy,_,_,hw⟩:=cX (by norm_num:(0:R)<=8) gd
  have hi:IntegrableOn (fun q=>aU 8 ga (L q.1 q.2,c q.1 q.2)) (Icc (0:R) (n:K)×ˢuniv) e:=(((aQ hL).add (bc.1.const_mul hy)).mono'
    ((bK 8 gd).measurable.comp_aemeasurable (cd.prodMk b5)).aestronglyMeasurable
    (j.mono fun q ⟨_,z,v⟩=>(js _).trans_le (hw _ _ z v))).integrableOn
  have b3:=ii i X ab (n:K) gd;rw[fE,h0] at b3;exact⟨hi,b3,dr⟩
 have hC:Integrable (fun q=>(L q.1 q.2)^2*c q.1 q.2+L q.1 q.2*(c q.1 q.2)^2) e:=by
  let F:N->R×Ω->R:=fun n q=>let a:=(1:R)/((n:R)+1)
   ev a (L q.1 q.2)*bN a (c q.1 q.2)+bN a (L q.1 q.2)*ev a (c q.1 q.2)
  have fk:∀n,ak (F n) e:=fun n=>(((fg _ (m n)).measurable.comp_aemeasurable cd).mul ((hf _ (m n)).measurable.comp_aemeasurable b5)).add
    (((hf _ (m n)).measurable.comp_aemeasurable cd).mul ((fg _ (m n)).measurable.comp_aemeasurable b5))
  have hF:∀n,IntegrableOn (F n) (Icc (0:R) (n:K)×ˢuniv) e:=fun n=>by
   set a:=(1:R)/((n:R)+1);have ha:=m n
   exact bs _ (2*((1/a^2)*(1/a))) n (fk n) (j.mono fun q ⟨_,z,v⟩=>by
    obtain⟨_,_,hp⟩:=cj ha;rw[jL (kB (jG (hp z).2.2.2.2.1 (hp v).1) (jG (hp z).1 (hp v).2.2.2.2.1))];have b1:ev a (L q.1 q.2)*bN a (c q.1 q.2)<=1/a^2*(1/a):=kN ((q7 _).trans (a2 ha z)) (hp v).2.2.2.1 (hp v).1 (by positivity);have b2:bN a (L q.1 q.2)*ev a (c q.1 q.2)<=1/a*(1/a^2):=kN (hp z).2.2.2.1 ((q7 _).trans (a2 ha v)) (hp v).2.2.2.2.1 (by positivity)
    exact show ev a (L q.1 q.2)*bN a (c q.1 q.2)+bN a (L q.1 q.2)*ev a (c q.1 q.2)<=_ by linarith)
  have hK:=gu F (fun q=>((L q.1 q.2)^2*c q.1 q.2+L q.1 q.2*(c q.1 q.2)^2)/2) 7 fk
   (j.mono fun q ⟨_,z,v⟩=>⟨by positivity,by
    have h1:=(bb _ z).mul (cs _ v);have h2:=(cs _ z).mul (bb _ v)
    convert h1.add h2 using 1;ring⟩)
   (fun n=>by
    set a:=(1:R)/((n:R)+1);have ha:=m n;obtain⟨_,_,hp⟩:=cj ha;obtain⟨fm,b3,dr⟩:=ej ha n;have hM:0<=∫g,bN a (L (w n g) g)*bN a (c (w n g) g)∂P:=nt fun g=>jG (hp (fa n g)).1 (hp (c2 n g)).1;have nc:(1/(1+a))^2<=1:=by nlinarith[show 0<=1/(1+a) by positivity,(l9 (show 0<1+a by linarith)).2 (show 1<=1+a by linarith)]
    have dl:=nN fm ((bc.1.const_mul 8).integrableOn.sub ((hF n).const_mul 8))
     ((ml j).mono fun q ⟨_,z,v⟩=>by
      change aU 8 (fun p=>bN a p.1*bN a p.2) (L q.1 q.2,c q.1 q.2)<=_;rw[dr z v];have u1:1/(1+a)*exp (-a*L q.1 q.2)<=1:=oA ((l9 (by linarith:0<1+a)).2 (by linarith)) (jA _).le (aE (by nlinarith));have u2:1/(1+a)*exp (-a*c q.1 q.2)<=1:=oA ((l9 (by linarith:0<1+a)).2 (by linarith)) (jA _).le (aE (by nlinarith));have:=jG (jA (-a*L q.1 q.2)).le (hp v).1;have:=jG (hp z).1 (jA (-a*c q.1 q.2)).le;have:=jG (jA (-a*L q.1 q.2)).le (jA (-a*c q.1 q.2)).le;have v1:=si (hp v).1 u1;have v2:=nh (hp z).1 u2;have w0:=jG (show 0<=a/2 by positivity) (kB (jG (jA (-a*L q.1 q.2)).le (hp v).1) (jG (hp z).1 (jA (-a*c q.1 q.2)).le))
      dsimp[F];linarith[(hp z).2.1,(hp v).2.1,jG (jA (-a*L q.1 q.2)).le (jA (-a*c q.1 q.2)).le])
    have it:∫q in Icc (0:R) (n:K)×ˢuniv,(8*(L q.1 q.2+c q.1 q.2)-8*F n q)∂e=8*(∫q in Icc (0:R) (n:K)×ˢuniv,(L q.1 q.2+c q.1 q.2)∂e)-8*∫q in Icc (0:R) (n:K)×ˢuniv,F n q∂e:=(k8 (bc.1.const_mul 8).integrableOn ((hF n).const_mul 8)).trans (by rw[kj,kj]);have ei:∫q in Icc (0:R) (n:K)×ˢuniv,aU 8 _ (L q.1 q.2,c q.1 q.2)∂e<=8*(∫q in Icc (0:R) (n:K)×ˢuniv,(L q.1 q.2+c q.1 q.2)∂e)-8*∫q in Icc (0:R) (n:K)×ˢuniv,F n q∂e:=it▸dl;have hA:∫q in Icc (0:R) (n:K)×ˢuniv,(L q.1 q.2+c q.1 q.2)∂e<=6:=(po bc.1 (j.mono fun _ ⟨_,z,v⟩=>kB z v)).trans bc.2
    dsimp only at b3 ei;linarith)
   (fun n=>j.mono fun q ⟨_,z,v⟩=>kB
    (jG ((cj (m n)).2.2 z).2.2.2.2.1 ((cj (m n)).2.2 v).1)
    (jG ((cj (m n)).2.2 z).1 ((cj (m n)).2.2 v).2.2.2.2.1))
   hF
  exact(hK.1.const_mul 2).congr (aH _ fun q=>by dsimp;ring)
 have o:Integrable (fun q=>aY (L q.1 q.2) (c q.1 q.2)) e:=(bc.1.sub (hC.const_mul (1/2))).congr (aH _ fun q=>by dsimp[aY,barrierDrift];ring)
 have m1:∫q,aY (L q.1 q.2) (c q.1 q.2)∂e<0:=by
  set a:R:=1/1000;have ha:0<a:=(by norm_num);obtain⟨b4,_,hp⟩:=cj ha;let ga:R×R->R:=fun p=>bN a p.1*bN a p.2;have hE:∀{l r:R},0<=l->0<=r-> -1+8*aY l r-17*a*(l+r+l^2+r^2)<=aU 8 ga (l,r):=fun z v=>by rw[(ej ha 0).2.2 z v];exact gR ha z v
  have g3:∀n:N,8*∫q in Icc (0:R) (n:K)×ˢuniv,aY (L q.1 q.2) (c q.1 q.2)∂e<=∫g,ga (L (w n g) g,c (w n g) g)∂P-(1/(1+a))^2+36/49+170*a:=fun n=>by
   obtain⟨fm,b3,_⟩:=ej ha n;let c1:R×Ω->R:=fun q=>(L q.1 q.2+c q.1 q.2)+((L q.1 q.2)^2+(c q.1 q.2)^2);have g2:Integrable c1 e:=bc.1.add cf.1;have f2:Integrable (fun _:R×Ω=>(-1:R)) e:=aQ (-1);have kl:IntegrableOn (fun q=>(-1+8*aY (L q.1 q.2) (c q.1 q.2))-17*a*c1 q) (Icc (0:R) (n:K)×ˢuniv) e:=((f2.add (o.const_mul 8)).sub (g2.const_mul (17*a))).integrableOn;have dl:=nN kl fm ((ml j).mono fun q ⟨_,z,v⟩=>by simpa only[c1,<-add_assoc] using hE z v);have hG:∫q in Icc (0:R) (n:K)×ˢuniv,((-1+8*aY (L q.1 q.2) (c q.1 q.2))-17*a*c1 q)∂e= -e.real (Icc (0:R) (n:K)×ˢuniv)+8*(∫q in Icc (0:R) (n:K)×ˢuniv,aY (L q.1 q.2) (c q.1 q.2)∂e)-17*a*∫q in Icc (0:R) (n:K)×ˢuniv,c1 q∂e:=by have h1:=k8 (μ:=e.restrict (Icc (0:R) (n:K)×ˢuniv)) (f2.add (o.const_mul 8)).integrableOn (g2.const_mul (17*a)).integrableOn;have h2:=me (μ:=e.restrict (Icc (0:R) (n:K)×ˢuniv)) f2.integrableOn (o.const_mul 8).integrableOn;exact h1.trans (by dsimp only[Pi.add_apply];rw[h2,lD,jU,mul_neg,kJ,kj,kj])
   have ei: -e.real (Icc (0:R) (n:K)×ˢuniv)+8*(∫q in Icc (0:R) (n:K)×ˢuniv,aY (L q.1 q.2) (c q.1 q.2)∂e)-17*a*∫q in Icc (0:R) (n:K)×ˢuniv,c1 q∂e<=∫q in Icc (0:R) (n:K)×ˢuniv,aU 8 ga (L q.1 q.2,c q.1 q.2)∂e:=hG▸dl;have hv:e.real (Icc (0:R) (n:K)×ˢuniv)<=36/49:=l6 (by norm_num) ((md (sy _)).trans cl);have he:∫q in Icc (0:R) (n:K)×ˢuniv,c1 q∂e<=10:=(po g2 (j.mono fun q ⟨_,z,v⟩=>kB (by linarith) (by positivity))).trans (by rw[me bc.1 cf.1];linarith[bc.2,cf.2])
   have oj:17*a*∫q in Icc (0:R) (n:K)×ˢuniv,c1 q∂e<=170*a:=(by nlinarith);have mA:∫q in Icc (0:R) (n:K)×ˢuniv,aU 8 ga (L q.1 q.2,c q.1 q.2)∂e=∫g,ga (L (w n g) g,c (w n g) g)∂P-(1/(1+a))^2:=b3.symm;rw[mA] at ei;linarith
  have mP:Tendsto (fun n:N=>∫g,ga (L (w n g) g,c (w n g) g)∂P) atTop (𝓝 0):=by
   have hT:∀g,exitTime L c g< ⊤ ->ga (L (exitTime L c g).toReal g,c (exitTime L c g).toReal g)=0:=fun g hfin=>by
    let A:={u:E | ∃t:R,0<=t∧u=ofReal t∧L t g*c t g=0};have h5:A.Nonempty:=by by_contra h;unfold exitTime at hfin;change sInf A< ⊤ at hfin;rw[Set.not_nonempty_iff_eq_empty.1 h,_root_.sInf_empty] at hfin;exact oM _ hfin
    have hO:∀k:N,∃t:R,0<=t∧(exitTime L c g).toReal<=t∧t<=(exitTime L c g).toReal+1/((k:R)+1)∧L t g*c t g=0:=fun k=>by
     obtain⟨u,⟨t,f1,rfl,hz⟩,hu⟩:=exists_lt_of_csInf_lt h5
      (ENNReal.lt_add_right hfin.ne (ENNReal.ofReal_pos.2 (by positivity:(0:R)<1/((k:R)+1))).ne')
     refine⟨t,f1,(l6 f1 (mu (OrderBot.bddBelow A) ⟨t,f1,rfl,hz⟩)),?_,hz⟩
     have:=(ENNReal.toReal_le_toReal (kY) (ENNReal.add_ne_top.2 ⟨hfin.ne,kY⟩)).2 hu.le;rwa[jQ f1,ENNReal.toReal_add hfin.ne kY,jQ (by positivity)] at this
    choose ts f1 hge fc hz using hO
    have hJ:Tendsto ts atTop (𝓝[≥] (exitTime L c g).toReal):=tendsto_nhdsWithin_iff.2
     ⟨nu kx
      (by simpa only[lb] using(kx (x:=(exitTime L c g).toReal)).add ch) hge fc,Filter.Eventually.of_forall hge⟩
    have hA:L (exitTime L c g).toReal g*c (exitTime L c g).toReal g=0:=nR ((((i.cadlag_left g).1 _ kf).tendsto.comp hJ).mul
      (((i.cadlag_right g).1 _ kf).tendsto.comp hJ))
      (by simp[hz])
    have i2:bN a 0=0:=(by simp[bN,cq le_rfl]);rcases mul_eq_zero.1 hA with h | h<;>simp[ga,h,i2]
   have mr:∀n:N,AEStronglyMeasurable (fun g=>ga (L (w n g) g,c (w n g) g)) P:=fun n=>(df b4 b4).1.continuous.comp_aestronglyMeasurable
     ((ff (fun s hs=>(i.adapted_left ⟨s,hs⟩).mono (fs.le ⟨s,hs⟩) ka)
       (fun g s hs=>(i.cadlag_left g).1 s hs) ((ab.min aI).ennreal_toReal)
       (fun _=>kf)).prodMk
      (ff (fun s hs=>(i.adapted_right ⟨s,hs⟩).mono (fs.le ⟨s,hs⟩) ka)
       (fun g s hs=>(i.cadlag_right g).1 s hs) ((ab.min aI).ennreal_toReal)
       (fun _=>kf))).aestronglyMeasurable
   simpa only[integral_zero] using ko (f:=fun _:Ω=>(0:R)) (fun _=>(1/a)^2) mr (aQ _)
    (fun n=>aH _ fun g=>by
     rw[kd (jG (hp (fa n g)).1 (hp (c2 n g)).1),sq]
     exact kN (hp (fa n g)).2.2.2.1 (hp (c2 n g)).2.2.2.1 (hp (c2 n g)).1 (by positivity))
    (ft.mono fun g hfin=>tendsto_const_nhds.congr' <| by
     obtain⟨d,hN⟩:=pe (exitTime L c g).toReal;refine Filter.eventually_atTop.2 ⟨d,fun n hn=> ?_⟩
     have fc:exitTime L c g<=((n:K):E):=by rw[<-jR hfin.ne];exact(jJ (hN.trans (aF hn))).trans (by rw[mw];exact ka)
     have hu:w (n:K) g=(exitTime L c g).toReal:=congrArg toReal (kC fc)
     exact(by dsimp;rw[hu,hT g hfin]))
  have h8:Tendsto (fun n:N=>8*∫q in Icc (0:R) (n:K)×ˢuniv,aY (L q.1 q.2) (c q.1 q.2)∂e)
    atTop (𝓝 (8*∫q,aY (L q.1 q.2) (c q.1 q.2)∂e)):=by
   refine Tendsto.const_mul 8 ?_
   simp_rw[<-ki (measurableSet_Icc.prod jW)]
   exact ko (fun q=>‖aY (L q.1 q.2) (c q.1 q.2)‖)
    (fun n=>o.aestronglyMeasurable.indicator (measurableSet_Icc.prod jW)) o.norm
    (fun _=>aH _ fun q=>norm_indicator_le_norm_self (fun q:R×Ω=>aY (L q.1 q.2) (c q.1 q.2)) q)
    (j.mono fun q hq=>tendsto_const_nhds.congr' <| by
     obtain⟨d,hN⟩:=pe q.1
     exact Filter.eventually_atTop.2 ⟨d,fun n hn=>(jF (show q∈Icc (0:R) (n:K)×ˢuniv from⟨⟨hq.1,hN.trans (by exact_mod_cast hn)⟩,trivial⟩) (fun q:R×Ω=>aY (L q.1 q.2) (c q.1 q.2))).symm⟩)
  have c0:=rC h8 (((mP.sub_const ((1/(1+a))^2)).add_const (36/49)).add_const (170*a)) g3;have m0:(0:R)-(1/(1+a))^2+36/49+170*a<0:=by dsimp[a];norm_num
  linarith
 have hR:∫q,S.indicator (fun q=>aY (L q.1 q.2) (c q.1 q.2)) q∂μ=∫g,(∫s in beforeExit L c g,aY (L s g) (c s g))∂P:=by
  rw[nZ _ ((rH hS).2 o)];refine ky (aH _ fun g=> ?_)
  have j0:ag (beforeExit L c g):=(jz aI aJ).inter (jx ENNReal.measurable_ofReal aI)
  change(∫s,S.indicator (fun q=>aY (L q.1 q.2) (c q.1 q.2)) (s,g))=∫s in beforeExit L c g,aY (L s g) (c s g)
  rw[<-ki j0];refine ky (aH _ fun s=> ?_);by_cases hs:s∈beforeExit L c g
  · exact(jF (show(s,g)∈S from hs) _).trans (jF hs (fun s=>aY (L s g) (c s g))).symm
  · exact(jB (show(s,g)∉S from hs) _).trans (jB hs (fun s=>aY (L s g) (c s g))).symm
 rwa[<-hR,ki hS]
end N1
namespace N2
abbrev dT:Type:=(ℕ×ℕ)->R
def c3:aj dT:=aT (fun _:ℕ×ℕ=>aR)
lemma bj:ah c3:=by unfold c3;infer_instance
lemma gX (a:N×N):HasLaw (fun b:dT=>b a) (aR) c3:=(measurePreserving_eval_infinitePi (fun _:N×N=>aR) a).hasLaw
lemma iv (I:ap (N×N)):iIndepFun (fun i:I=>fun e:dT=>e i.1) c3:=by
 have:=bj;have a:c3.map I.restrict=az (fun _:I=>aR):=by simpa only[c3] using(qO (fun _:N×N=>aR) (I:=I))
 have d:iIndepFun (fun i:I=>fun x:(I->R)=>x i)
   (az (fun _:I=>aR)):=
  iIndepFun_pi (X:=fun _ (r:R)=>r) fun _=>aemeasurable_id
 rw[qP (fun _=>(aM _).aemeasurable)]
 have c:=(qP
  (fun _:I=>(aM _).aemeasurable)).1 d
 have b:c3.map (fun e (i:I)=>e i.1)=(az (fun _:I=>aR)).map (fun x (i:I)=>x i):=by rw[<-a,jw (by fun_prop) (by fun_prop)];rfl
 rw[b,c];congr 1;ext i:1;rw[<-a,jw (by fun_prop) (by fun_prop)];rfl
lemma i7 (c:N×N) {a:R} (q:0<=a):c3.real {b:dT | a<= |b c|}<=2*exp (-a^2/2):=by
 have:=bj;have g:=(gX c).map_eq
 have d:∀X:dT->R,c3.map X=aR->c3.real {b | a<=X b}<=exp (-a^2/2):=by
  intro X hX;have r:ak X c3:=aemeasurable_of_map_neZero (by rw[hX];infer_instance)
  have f:∫b,exp (a*X b)∂c3=exp (a^2/2):=by have h:=mgf_gaussianReal hX a;simp only[mgf,m7,NNReal.coe_one,lL,ns] at h;exact h
  have p:Integrable (fun b=>exp (-a^2/2)*exp (a*X b)) c3:=q8
    (by rw[kj,f,<-kS];ring_nf;exact lP)
  have l:Integrable (fun b=>exp (a*X b)) c3:=(p.const_mul (exp (a^2/2))).congr (aH _ fun b=>by
    dsimp only;rw[<-lE,<-kS];ring_nf;simp)
  have o:=qo
   (aH _ fun _=>mn _) l (exp (a^2))
  have m:{b | a<=X b}⊆{b | exp (a^2)<=exp (a*X b)}:=fun b i=>Real.exp_le_exp.2 (by rw[sq];exact ju i q)
  have n:exp (a^2)*c3.real {b | a<=X b}<=exp (a^2/2):=(ju (m8 m) (mn _)).trans
    (o.trans f.le)
  have k:exp (a^2/2)=exp (a^2)*exp (-a^2/2):=by rw[<-kS];ring_nf
  exact sj (n.trans_eq k) (jA _)
 have j:c3.map (fun b:dT=> -b c)=aR:=by rw[show(fun b:dT=> -b c)=(fun x=> -x)∘(fun b:dT=>b c) from rfl, <-jw (by fun_prop) (by fun_prop),g,gaussianReal_map_neg,oh]
 have e:{b:dT | a<= |b c|}⊆{b | a<=b c}∪{b | a<= -b c}:=fun b i=>by
  rcases le_abs.1 (show a<= |b c| from i) with h1 | h2
  · exact inl h1
  · exact inr h2
 calc c3.real {b | a<= |b c|}
     <=c3.real ({b | a<=b c}∪{b | a<= -b c}):=m8 e
   _<=c3.real {b | a<=b c}+c3.real {b | a<= -b c}:=pX _ _
   _<=exp (-a^2/2)+exp (-a^2/2):=
       lK (d _ g) (d _ j)
   _=2*exp (-a^2/2):=by ring
lemma gC (I:ap (N×N)) (c:(N×N)->R):HasLaw (fun b:dT=>∑i∈I,c i*b i)
   (aS 0 ⟨∑i∈I,(c i)^2,lW fun _ _=>k4 _⟩) c3:=by
 have:=bj;have k:af (fun b:dT=>∑i∈I,c i*b i):=by fun_prop
 let v:K:=⟨∑i∈I,(c i)^2,lW fun _ _=>k4 _⟩;change HasLaw _ (aS 0 v) c3;refine⟨k.aemeasurable,py (funext fun j=> ?_)⟩
 have e:iIndepFun (fun i:I=>fun b:dT=>c i.1*b i.1) c3:=(iv I).comp (fun i x=>c i.1*x) (fun _=>by fun_prop);have d:(fun b:dT=>∑i∈I,c i*b i)=∑i:I,(fun b:dT=>c i.1*b i.1):=by ext b;rw[Finset.sum_apply,Finset.sum_coe_sort I (fun i=>c i*b i)]
 rw[d,e.charFun_map_sum_eq_prod (fun i:I=>((aM (a:=i.1):af fun b:dT=>b i.1).const_mul (c i.1)).aemeasurable),oD]
 have g:∀i:I,charFun (c3.map fun b:dT=>c i.1*b i.1) j=Complex.exp (-(((c i.1)^2:R):ℂ)*(j:ℂ)^2/2):=by
  intro i;have f:c3.map (fun b:dT=>c i.1*b i.1)=(aR).map (fun x=>c i.1*x):=by rw[<-(gX i.1).map_eq];exact(jw (by fun_prop:af fun x:R=>c i.1*x) (aM (a:=i.1):af fun b:dT=>b i.1)).symm
  rw[f,mJ,oD];simp only[kW,oJ,m7,oQ,NNReal.coe_mk,kJ,Complex.ofReal_pow];ring_nf
 rw[qr];simp_rw[g,<-Complex.exp_sum];congr 1;simp only[oJ,kW,m7,oQ]
 change∑x:I,-(((c x.1^2:R):ℂ))*(j:ℂ)^2/2= -(↑(∑i∈I,(c i)^2)*(j:ℂ)^2/2)
 rw[Finset.univ_eq_attach,Complex.ofReal_sum,<-qs I (fun i=>((c i^2:R):ℂ)),oN,rq,<-rX];exact jN rfl fun i _=>by push_cast;ring
def hH (x:R):R:=max 0 (1- |2*x-1|)
lemma d6:Continuous hH∧(∀x,0<=hH x∧hH x<=1)∧(∀x,x<=0->hH x=0)∧(∀x,1<=x->hH x=0)∧hH (1/2)=1∧(∀x∈Icc (0:R) (1/2),hH x=2*x)∧(∀x∈Icc (1/2:R) 1,hH x=2*(1-x)):=by
 unfold hH
 refine⟨by fun_prop,fun x=>⟨kr _ _,max_le lM (by linarith[kh (2*x-1)])⟩,fun x a=>l3 (by rw[ly (by linarith)];linarith),fun x a=>l3 (by rw[jL (by linarith)];linarith),
  by norm_num,
  fun x a=>by rw[ly (by linarith[a.2]),kA (by linarith[a.1])];ring,
  fun x a=>by
   rw[jL (by linarith[a.1]),kA (by linarith[a.2])];ring⟩
def bX (n k:ℕ) (u:R):R:=Real.rpow 2 (-(((n:R)+2)/2))*hH ((2:R)^n*u-(k:R))
def cJ (m n:ℕ) (u:R)(a:dT):R:=∑k∈ac (2^n),bX n k u*a (m,2^n+k)
def fY (m a:ℕ) (u:R)(b:dT):R:=u*b (m,0)+∑n∈ac a,cJ m n u b
def cY (m:ℕ) (b:dT):Prop:=∃a:ℕ,∀n≥a,∀k<2^n,|b (m,2^n+k)| <=(n:R)+1
lemma fN {m n:N}{u:R}{f:dT}{B:R} (v:0<=B)
  (p:∀k<2^n,|f (m,2^n+k)| <=B):
  |cJ m n u f| <=Real.rpow 2 (-(((n:R)+2)/2))*B:=by
 unfold cJ bX;have e:0<=Real.rpow 2 (-(((n:R)+2)/2)):=Real.rpow_nonneg (by norm_num) _
 by_cases q:0<=u
 · let a:N:=floor ((2:R)^n*u)
   have c:∀k∈ac (2^n),k≠a->Real.rpow 2 (-(((n:R)+2)/2))*hH ((2:R)^n*u-(k:R))*f (m,2^n+k)=0:=by
    intro k _ d;rcases ol d with hlt | hgt
    · have o:(k:R)+1<=(2:R)^n*u:=(show(k:R)+1<=(a:R) by exact_mod_cast mh hlt).trans
        (kD (by positivity))
      rw[d6.2.2.2.1 _ (by linarith),kW,m7]
    · have o:(2:R)^n*u<(k:R):=(jM _).trans_le (by have l:a+1<=k:=hgt;change(a:R)+1<=(k:R);exact_mod_cast l)
      rw[d6.2.2.1 _ (by linarith),kW,m7]
   by_cases b:a<2^n
   · rw[k6 a (fun k i d=>c k i d)
      (fun g=>False.elim (g (aB b))),
      lC,lC,jL e,jL (d6.2.1 _).1]
     calc Real.rpow 2 (-(((n:R)+2)/2))*hH ((2:R)^n*u-(a:R))*
           |f (m,2^n+a)|
         <=Real.rpow 2 (-(((n:R)+2)/2))*1*B:=kN (ju (d6.2.1 _).2 e)
             (p a b) (kh _) (jG e lM)
       _=Real.rpow 2 (-(((n:R)+2)/2))*B:=by ring
   · rw[lc (fun k i=>c k i fun j=>b (j▸aA i)),nT]
     positivity
 · push Not at q
   have r:∀k∈ac (2^n),Real.rpow 2 (-(((n:R)+2)/2))*hH ((2:R)^n*u-(k:R))*f (m,2^n+k)=0:=by
    intro k _
    have:(2:R)^n*u-(k:R)<=0:=by have t:(2:R)^n*u<=0:=qX (by positivity) q.le;have s:(0:R)<=(k:R):=jV k;linarith
    rw[d6.2.2.1 _ this,kW,m7]
   rw[lc r,nT];positivity
lemma eS:an (fun n:N=>Real.rpow 2 (-(((n:R)+2)/2))*((n:R)+1)):=by
 let r:R:=(sqrt 2)⁻¹;have b:0<r:=inv_pos.2 (Real.sqrt_pos.2 oB)
 have c:r<1:=inv_lt_one_of_one_lt₀ (by
  rw[Real.lt_sqrt lM];norm_num)
 have a:∀n:N,Real.rpow 2 (-(((n:R)+2)/2))*((n:R)+1)=(1/2:R)*((n:R)^1*r^n+r^n):=by
  intro n;have f: -(((n:R)+2)/2)=(-1:R)+(-(1/2:R))*(n:R):=(by ring);have g:(2:R)^(-(((n:R)+2)/2))=(1/2:R)*r^n:=by rw[f,Real.rpow_add oB,Real.rpow_mul nH,o0,rE nH,Real.rpow_one,rk,rE nH];norm_num[r,Real.sqrt_eq_rpow]
  change(2:R)^(-(((n:R)+2)/2))*((n:R)+1)=_
  rw[g,pB];ring
 have d:an (fun n:N=>(n:R)^1*r^n):=summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa[kd b.le]);have e:an (fun n:N=>r^n):=rf b.le c;exact((d.add e).mul_left (1/2:R)).congr fun n=>(a n).symm
lemma iV (m:ℕ):∀ᵐ b∂c3,cY m b:=by
 have:=bj;let c:ℕ->Set dT:=fun n=>⋃k∈ac (2^n),{b:dT | (n:R)+1< |b (m,2^n+k)|}
 have i:∑' n:ℕ,c3 (c n)≠ ⊤ :=by
  have r:∀n:ℕ,c3 (c n)<=ofReal (4*(1/2:R)^n):=by
   intro n;refine(measure_biUnion_finset_le (ac (2^n)) _).trans ?_
   have g:∀k∈ac (2^n),c3 {b:dT | (n:R)+1< |b (m,2^n+k)|}<=ofReal (2*exp (-((n:R)+1)^2/2)):=by
    intro k _
    have j:{b:dT | (n:R)+1< |b (m,2^n+k)|}⊆{b:dT | (n:R)+1<= |b (m,2^n+k)|}:=fun _ (h:(n:R)+1<_)=>show(n:R)+1<=_ from h.le;refine(md j).trans ?_
    rw[<-jR (kK c3 _)];exact jJ (i7 (m,2^n+k) (by positivity))
   refine(qu g).trans ?_
   rw[pl,n3,qG, <-mw (2^n),<-kE (jV _)];refine jJ ?_
   push_cast
   have u:(2:R)^n*exp (-((n:R)+1)^2/2)<=2*(1/2:R)^n:=by
    have d:(0:R)<(2:R)^n:=(by positivity);rw[q6,mul_one_div,mc d,mul_right_comm,<-o3,show n+n=2*n by omega]
    have q:(2:R)^(2*n)<=2*exp (((n:R)+1)^2/2):=by
     by_cases l:n<=2
     · interval_cases n
       · push_cast;norm_num;have:(0:R)<exp (1/2):=jA _;have:=kO (1/2:R);linarith
       · norm_num;linarith[mQ (by norm_num:(0:R)<=2) 2]
       · norm_num;have h:=mQ (by norm_num:(0:R)<=9/2) 3
         simp only[ku,ot,factorial] at h;norm_num at h;linarith
     · push Not at l
       have o:(2:R)<=exp 1:=(by linarith[kO 1]);have s:(2:R)^(2*n)<=exp ((2*n:ℕ):R):=by rw[<-kJ ((2*n:ℕ):R),qR];exact n0 nH o _
       have w:(3:R)<=(n:R):=(by exact_mod_cast l);have y:(2:R)^(2*n)<=exp (((n:R)+1)^2/2):=s.trans (Real.exp_le_exp.2 (by push_cast;nlinarith))
       linarith[jA (((n:R)+1)^2/2)]
    have z:exp (((n:R)+1)^2/2)*exp (-((n:R)+1)^2/2)=1:=by rw[<-kS];ring_nf;exact lP
    nlinarith[jA (-((n:R)+1)^2/2)]
   linarith
  have e:an (fun n:ℕ=>(4:R)*(1/2:R)^n):=(rf (by norm_num) (by norm_num)).mul_left 4;refine sJ ?_ (pO r)
  rw[<-q4 (fun _=>by positivity) e];exact kY
 have t:∀ᵐ b∂c3,b∉limsup c atTop:=by rw[ae_iff];simpa using measure_limsup_atTop_eq_zero i
 filter_upwards[t] with b f
 rw[mem_limsup_iff_frequently_mem,Filter.frequently_atTop] at f;push Not at f;rcases f with⟨a,x⟩;refine⟨a,fun n l k v=>not_lt.1 fun p=>x n l ?_⟩
 exact mem_biUnion (aB v) p
def dh (m:ℕ) (u:R)(b:dT):R:=({a:dT | cY m a}).indicator
  (fun a=>u*a (m,0)+∑' n:ℕ,cJ m n u a) b
lemma gJ (m:N):ag {b:dT | cY m b}:=by
 have c:{b:dT | cY m b}=⋃a:N,⋂n:N,⋂(_:a<=n),⋂k:N,⋂(_:k<2^n),{b:dT | |b (m,2^n+k)| <=(n:R)+1}:=by ext b;simp[cY]
 rw[c];exact jT fun a=>lT fun n=>lT fun _=>lT fun k=>lT fun _=>jz (measurable_norm.comp (aM _)) aI
lemma gY (m:N)(b:dT):dh m 0 b=0:=by
 unfold dh;by_cases c:b∈{a:dT | cY m a}
 · rw[jF c]
   have d:∀n,cJ m n 0 b=0:=fun n=>lc fun k _=>by unfold bX;rw[kW,oQ,d6.2.2.1 _ (neg_nonpos.2 (jV k)),kW,m7]
   simp[d]
 · exact jB c (fun a=>0*a (m,0)+∑' n:N,cJ m n 0 a)
lemma eB (m:N)(c:dT):Continuous (fun u=>dh m u c):=by
 unfold dh;by_cases e:c∈{b:dT | cY m b}
 · rw[show(fun u=>({b:dT | cY m b}).indicator
     (fun b=>u*b (m,0)+∑' n:N,cJ m n u b) c)=
     (fun u=>u*c (m,0)+∑' n:N,cJ m n u c) from
     funext fun u=>jF e _]
   rcases e with⟨a,l⟩;refine(continuous_id.mul aO).add ?_
   let B:N->R:=fun n=>if a<=n then Real.rpow 2 (-(((n:R)+2)/2))*((n:R)+1)
    else Real.rpow 2 (-(((n:R)+2)/2))*∑k∈ac (2^n),|c (m,2^n+k)|
   have d:an B:=by
    refine eS.congr_atTop ?_
    filter_upwards[rr a] with n g
    simp[B,g]
   refine continuous_tsum (fun n=> ?_) d (fun n u=> ?_)
   · unfold cJ bX
     have o:=d6.1;fun_prop
   · rw[js];dsimp only[B]
     split_ifs with g
     · exact fN (by positivity) (l n g)
     · refine fN (lW fun _ _=>kh _) fun k i=>Finset.single_le_sum (f:=fun k=> |c (m,2^n+k)|) (fun _ _=>kh _) (aB i)
 · have j:(fun u=>({b:dT | cY m b}).indicator
     (fun b=>u*b (m,0)+∑' n:N,cJ m n u b) c)=fun _=>(0:R):=
    funext fun u=>jB e
     (fun b=>u*b (m,0)+∑' n:N,cJ m n u b)
   rw[j];exact aO
lemma gk (m:N)(u:R):af (dh m u):=by
 unfold dh;have i:∀n,af (cJ m n u):=fun n=>by unfold cJ;fun_prop
 let G:Set dT:={c | cY m c};have j:ag G:=gJ m
 have f:(fun c:dT=>G.indicator
   (fun d=>u*d (m,0)+∑' n:N,cJ m n u d) c)=
   G.indicator (fun c=>u*c (m,0)+G.indicator (fun d=>∑' n:N,cJ m n u d) c):=by
  ext c;by_cases e:c∈G<;>simp[e]
 change af (fun c:dT=>G.indicator _ c);rw[f];refine pP (nE ((aM (a:=(m,0)):af fun c:dT=>c (m,0)).const_mul u) ?_) j
 have g:∀c:dT,cY m c->Tendsto (fun b:N=>∑n∈ac b,cJ m n u c) atTop
    (𝓝 (∑' n:N,cJ m n u c)):=by
  intro c ⟨b,hN⟩
  have l:an (fun n:N=>cJ m n u c):=by
   refine Summable.of_norm_bounded_eventually_nat eS ?_
   filter_upwards[rr b] with n k
   rw[js];exact fN (by positivity) (hN n k)
  exact l.hasSum.tendsto_sum_nat
 exact l1
  (fun b=>(lh _ fun n _=>i n).indicator j)
  (tendsto_pi_nhds.2 fun c=>by
   by_cases e:c∈G
   · simp only[jF e];exact g c e
   · simp only[jB e];exact kx)
lemma gD {m m0 j:N}{c:dT} (l:cY m c):dh m ((j:R)/(2:R)^m0) c=fY m m0 ((j:R)/(2:R)^m0) c:=by
 unfold dh fY;rw[jF (show c∈{f:dT | cY m f} from l)];congr 1;refine tsum_eq_sum fun n o=> ?_
 have e:m0<=n:=not_lt.1 (by simpa using o);unfold cJ bX;refine lc fun k _=> ?_
 have b:(2:R)^n*((j:R)/(2:R)^m0)=((2^(n-m0)*j:N):R):=by push_cast;have d:(2:R)^n=(2:R)^(n-m0)*(2:R)^m0:=(by rw[<-o3,Nat.sub_add_cancel e]);rw[d];field_simp
 rw[b];set q:N:=2^(n-m0)*j
 have g:hH ((q:R)-(k:R))=0:=by
  by_cases a:q<=k
  · exact d6.2.2.1 _ (sub_nonpos.2 (aF a))
  · have:k+1<=q:=mh (not_le.1 a)
    have i:(k:R)+1<=(q:R):=(by exact_mod_cast this);exact d6.2.2.2.1 _ (by linarith)
 rw[g,kW,m7]
lemma el:∀(m0 i j:ℕ),i<=2^m0->j<=2^m0->((i:R)/(2:R)^m0)*((j:R)/(2:R)^m0)+∑n∈ac m0,∑k∈ac (2^n),bX n k ((i:R)/(2:R)^m0)*bX n k ((j:R)/(2:R)^m0)=min ((i:R)/(2:R)^m0) ((j:R)/(2:R)^m0)
 | 0,i,j,hi,hj=>by
   simp only[oR,rj,Finset.range_zero,Finset.sum_empty,lb]
   interval_cases i<;>interval_cases j<;>norm_num
 | m0+1,i,j,hi,hj=>by
   let c:R->R->R:=fun s t=>s*t+∑n∈ac m0,∑k∈ac (2^n),bX n k s*bX n k t;let d:ℕ->ℕ->R:=fun m p=>(p:R)/(2:R)^m;have e:=d6;have f:∀p:ℕ,d (m0+1) (2*p)=d m0 p:=fun p=>by dsimp[d];push_cast;rw[qY];field_simp
   have o:∀p k:ℕ,bX m0 k (d m0 p)=0:=fun p k=>by
    unfold bX;dsimp[d];rw[nC _ (by positivity)]
    have:hH ((p:R)-(k:R))=0:=if h:p<=k then e.2.2.1 _ (sub_nonpos.2 (by exact_mod_cast h))
     else e.2.2.2.1 _ (by linarith[show(k:R)+1<=p from by exact_mod_cast mh (not_le.1 h)])
    rw[this,kW]
   have x:∀p k:ℕ,bX m0 k (d (m0+1) (2*p+1))=if k=p then(2:R)^(-(((m0:R)+2)/2)) else 0:=fun p k=>by
    unfold bX;dsimp[d];have a2:(2:R)^m0*((2*p+1:ℕ)/(2:R)^(m0+1))-k=(p:R)-k+1/2:=by push_cast;rw[oS];field_simp;ring
    rw[a2];by_cases h:k=p
    · subst h;rw[jC rfl,l0,ns,e.2.2.2.2.1,kJ]
    · rw[jD h]
      have:hH ((p:R)-k+1/2)=0:=if hlt:p<k then e.2.2.1 _ (by linarith[show(p:R)+1<=k from by exact_mod_cast mh hlt])
       else e.2.2.2.1 _ (by linarith[show(k:R)+1<=p from by exact_mod_cast mh (kX (not_lt.1 hlt) h)])
      rw[this,kW]
   have r:∀(p:ℕ) (t:R),c (d (m0+1) (2*p+1)) t=(c (d m0 p) t+c (d m0 (p+1)) t)/2:=fun p t=>by
    have hm:d (m0+1) (2*p+1)=(d m0 p+d m0 (p+1))/2:=by dsimp[d];push_cast;rw[oS];field_simp;ring
    have hs:∀n∈ac m0,∀k,bX n k (d (m0+1) (2*p+1))=(bX n k (d m0 p)+bX n k (d m0 (p+1)))/2:=fun n hn k=>by
     have b5:=aA hn;unfold bX;rw[<-mul_add,mul_div_assoc];congr 1;let M:ℕ:=2^(m0-1-n);have hM:(0:R)<M:=(by positivity);have bs:(2:R)^m0=(2:R)^n*(2*(M:R)):=by dsimp[M];push_cast;rw[k7 (2:R),<-oS,<-o3];congr 1;omega
     set z:ℤ:=(p:ℤ)-(k:ℤ)*(2*(M:ℤ));have ha:(2:R)^n*d m0 p-k=(z:R)/(2*M):=by dsimp[d,z];rw[bs];push_cast;field_simp
     have hb:(2:R)^n*d m0 (p+1)-k=((z:R)+1)/(2*M):=by dsimp[d,z];rw[bs];push_cast;field_simp;ring
     have hc:(2:R)^n*d (m0+1) (2*p+1)-k=((z:R)+1/2)/(2*M):=by rw[hm,show(2:R)^n*((d m0 p+d m0 (p+1))/2)-k=(((2:R)^n*d m0 p-k)+((2:R)^n*d m0 (p+1)-k))/2 by ring,ha,hb];ring
     rw[ha,hb,hc];by_cases h1:z<= -1
     · have hz:(z:R)<= -1:=by exact_mod_cast h1
       rw[e.2.2.1 _ (ou (by linarith) (by positivity)),e.2.2.1 _ (ou (by linarith) (by positivity)),e.2.2.1 _ (ou (by linarith) (by positivity))];norm_num
     · by_cases h2:z<(M:ℤ)
       · have a0:(0:R)<=z:=by exact_mod_cast (show(0:ℤ)<=z by omega)
         have ab:(z:R)+1<=M:=(by exact_mod_cast h2);have l:∀w:R,0<=w->w<=M->w/(2*M)∈Icc (0:R) (1/2):=fun w b1 bb=>⟨by positivity,(o5 (by positivity) oB).2 (by linarith)⟩;rw[e.2.2.2.2.2.1 _ (l _ (by linarith) (by linarith)),e.2.2.2.2.2.1 _ (l _ a0 (by linarith)),e.2.2.2.2.2.1 _ (l _ (by linarith) ab)];ring
       · by_cases h3:z<2*(M:ℤ)
         · have a0:(M:R)<=z:=by exact_mod_cast (not_lt.1 h2)
           have ab:(z:R)+1<=2*M:=(by exact_mod_cast h3);have l:∀w:R,(M:R)<=w->w<=2*M->w/(2*M)∈Icc (1/2:R) 1:=fun w b1 bb=>⟨(o5 oB (by positivity)).2 (by linarith),(l9 (by positivity)).2 bb⟩;rw[e.2.2.2.2.2.2 _ (l _ (by linarith) (by linarith)),e.2.2.2.2.2.2 _ (l _ a0 (by linarith)),e.2.2.2.2.2.2 _ (l _ (by linarith) ab)];ring
         · have hz:2*(M:R)<=z:=by exact_mod_cast (not_lt.1 h3)
           rw[e.2.2.2.1 _ ((one_le_div (by positivity)).2 (by linarith)),e.2.2.2.1 _ ((one_le_div (by positivity)).2 hz),e.2.2.2.1 _ ((one_le_div (by positivity)).2 (by linarith))];norm_num
    dsimp only[c];rw[hm,show(d m0 p*t+∑n∈Finset.range m0,∑k∈Finset.range (2^n),bX n k (d m0 p)*bX n k t+(d m0 (p+1)*t+∑n∈ac m0,∑k∈ac (2^n),bX n k (d m0 (p+1))*bX n k t))/2=(d m0 p+d m0 (p+1))/2*t+(∑n∈ac m0,∑k∈ac (2^n),bX n k (d m0 p)*bX n k t+∑n∈ac m0,∑k∈ac (2^n),bX n k (d m0 (p+1))*bX n k t)/2 by ring, <-n4,rq];congr 1;exact jN rfl fun n hn=>by rw[<-n4,rq];exact jN rfl fun k _=>by rw[<-hm,hs n hn k];ring
   have v:∀s t,c s t=c t s:=fun s t=>by dsimp only[c];rw[k7 s t];congr 1;exact jN rfl fun _ _=>jN rfl fun _ _=>k7 _ _
   have u:∀a b,a<=2^m0->b<=2^m0->c (d m0 a) (d m0 b)=(min a b:ℕ)/(2:R)^m0:=fun a b ha hb=>(el m0 a b ha hb).trans (by
     rcases qH a b with h | h
     · rw[kC h,kC (j6 (by exact_mod_cast h) (by positivity))]
     · rw[j2 h,j2 (j6 (by exact_mod_cast h) (by positivity))])
   have g:∀p q:ℕ,p<2^m0->q<=2^m0->c (d (m0+1) (2*p+1)) (d m0 q)=min (d (m0+1) (2*p+1)) (d (m0+1) (2*q)):=fun p q X y=>by
    rw[r p,u p q X.le y,u (p+1) q X y];dsimp only[d];by_cases h:p<q
    · rw[kC h.le,kC h,kC (j6 (by exact_mod_cast (show 2*p+1<=2*q by omega)) (by positivity))]
      push_cast;rw[oS];field_simp;ring
    · rw[j2 (by omega),j2 (by omega),j2 (j6 (by exact_mod_cast (show 2*q<=2*p+1 by omega)) (by positivity))]
      push_cast;rw[oS];field_simp;ring
   have a1:c (d (m0+1) i) (d (m0+1) j)+∑k∈ac (2^m0),bX m0 k (d (m0+1) i)*bX m0 k (d (m0+1) j)=min (d (m0+1) i) (d (m0+1) j):=by
    have b2:i=2*(i/2)∨i=2*(i/2)+1:=(by omega);have b3:j=2*(j/2)∨j=2*(j/2)+1:=(by omega);have b4:2^(m0+1)=2*2^m0:=qY 2 m0;rcases b2 with ei | oi<;>rcases b3 with ej | oj
    · rw[ei,ej,f,f,lc fun k _=>by rw[o,m7],lb]
      exact el m0 _ _ (by omega) (by omega)
    · rw[ei,oj,f,lc fun k _=>by rw[o,m7],lb,v,g _ _ (by omega) (by omega),min_comm,f]
    · rw[oi,ej,lc fun k _=>by rw[f,o,kW],lb,f (j/2),g _ _ (by omega) (by omega),f]
    · set p:=i/2;set q:=j/2
      have X:p<2^m0:=(by omega);have y:q<2^m0:=(by omega);rw[oi,oj,r p,v (d m0 p),v (d m0 (p+1)),r q,r q,u q p y.le X.le,u (q+1) p y X.le,u q (p+1) y.le X,u (q+1) (p+1) y X]
      have bc:∑k∈ac (2^m0),bX m0 k (d (m0+1) (2*p+1))*bX m0 k (d (m0+1) (2*q+1))=if p=q then 1/(2:R)^(m0+2) else 0:=by
       simp_rw[x];by_cases he:p=q
       · rw[he,jC rfl,k6 q (fun k _ hk=>by simp[hk])
          (fun h=>(h (aB y)).elim),jC rfl,<-Real.rpow_add oB]
         rw[show -(((m0:R)+2)/2)+ -(((m0:R)+2)/2)= -(((m0+2:ℕ):R)) by push_cast;ring,rE nH,o0,rk]
       · rw[jD he];exact lc fun k _=>by by_cases h:k=p<;>simp[h,he]
      rw[bc];dsimp only[d];rcases mY p q with h | h | h
      · rw[jD h.ne,lb,j2 h.le,j2 (by omega),j2 h,j2 (by omega),kC (j6 (by exact_mod_cast (show 2*p+1<=2*q+1 by omega)) (by positivity))]
        push_cast;rw[oS];field_simp;ring
      · rw[h,jC rfl,sz,j2 (by omega),kC (by omega),sz,sz]
        push_cast;rw[show m0+2=m0+1+1 by omega,oS (2:R) (m0+1),oS (2:R) m0];field_simp;ring
      · rw[jD h.ne',lb,kC h.le,kC h,kC (by omega),kC (by omega),j2 (j6 (by exact_mod_cast (show 2*q+1<=2*p+1 by omega)) (by positivity))]
        push_cast;rw[oS];field_simp;ring
   simpa only[ku,c,d,<-add_assoc] using a1
def bm (t:R)(a:dT):R:=if t<=0 then 0
 else(∑m∈ac (floor t),dh m 1 a)+dh (floor t) (t-(floor t:R)) a
lemma dC {t:R} (b:t<=0) (a:dT):bm t a=0:=jC b
lemma gK {t:R} (b:0<=t) (a:dT):bm t a=(∑m∈ac (floor t),dh m 1 a)+dh (floor t) (t-(floor t:R)) a:=by
 unfold bm;rcases b.eq_or_lt with rfl | hpos
 · simp[gY]
 · exact jD hpos.not_ge
lemma jq (k:N)(a:dT):bm (k:R) a=∑m∈ac k,dh m 1 a:=by rw[gK (jV k),qw,l0,gY,lb]
lemma e4 {m:N}{t:R} (b:(m:R)<=t) (c:t<=(m:R)+1) (a:dT):bm t a=(∑j∈ac m,dh j 1 a)+dh m (t-(m:R)) a:=by
 rcases c.eq_or_lt with rfl | hlt
 · rw[show(m:R)+1=((m+1:N):R) by push_cast;ring,jq,ku,show((m+1:N):R)-(m:R)=1 by push_cast;ring]
 · have hfl:floor t=m:=qS (by linarith[jV (α:=R) m])|>.2
    ⟨b,hlt⟩
   rw[gK (by linarith[jV (α:=R) m]),hfl]
lemma dF (a:dT):Continuous (fun t=>bm t a):=by
 rw[continuous_iff_continuousAt];intro t;by_cases l:t<0
 · exact continuousAt_const.congr (by
    filter_upwards[nY l] with s c using(dC c.le a).symm)
 · push Not at l
   by_cases f:t=0
   · subst f
     rw[pY];refine⟨continuousWithinAt_const.congr (fun s c=>dC c a) (dC ka a), ?_⟩
     have d:al (fun s=>dh 0 s a) (Ici 0) 0:=(eB 0 a).continuousAt.continuousWithinAt;refine d.congr_of_eventuallyEq ?_ (by simp[dC le_rfl,gY])
     filter_upwards[Ico_mem_nhdsGE oa] with s c
     simpa using e4 (m:=0) (by simpa using c.1) (by simpa using c.2.le) a
   · have i:0<t:=kX l (Ne.symm f)
     let m:=floor t;by_cases b:t=(m:R)
     · have e:1<=m:=by
        by_contra o;have:m=0:=(by omega);rw[this,Nat.cast_zero] at b;exact f b
       rw[pY];refine⟨?_,?_⟩
       · have d:al (fun s=>(∑j∈ac (m-1),dh j 1 a)+dh (m-1) (s-((m-1:ℕ):R)) a) (Iic t) t:=by
          have:=eB (m-1) a;fun_prop
         have g:bm t a=(∑j∈ac (m-1),dh j 1 a)+dh (m-1) (t-((m-1:ℕ):R)) a:=e4 (by rw[b];exact_mod_cast Nat.sub_le m 1)
           (by rw[b,qx e];push_cast;ring_nf;rfl) a
         refine d.congr_of_eventuallyEq ?_ g
         filter_upwards[Icc_mem_nhdsLE (show((m-1:ℕ):R)<t by
          rw[b];exact_mod_cast Nat.sub_lt e oa)] with s c
         exact e4 c.1 (c.2.trans (by rw[b,qx e];push_cast;linarith)) a
       · have d:al (fun s=>(∑j∈ac m,dh j 1 a)+dh m (s-(m:R)) a) (Ici t) t:=by
          have:=eB m a;fun_prop
         refine d.congr_of_eventuallyEq ?_
          (e4 (by linarith) (by linarith) a)
         filter_upwards[Icc_mem_nhdsGE (by linarith:t<(m:R)+1)] with s c
         exact e4 (by linarith[c.1]) c.2 a
     · have n:(m:R)<t:=kX (kD i.le) (Ne.symm b)
       have k:t<(m:R)+1:=jM t;have d:ContinuousAt (fun s=>(∑j∈ac m,dh j 1 a)+dh m (s-(m:R)) a) t:=by have:=eB m a;fun_prop
       refine d.congr ?_
       filter_upwards[Ioo_mem_nhds n k] with s c
       exact(e4 c.1.le c.2.le a).symm
lemma co (t:R):af (bm t):=by
 by_cases b:t<=0
 · have h:bm t=fun _=>0:=funext fun a=>dC b a
   rw[h];exact aI
 · push Not at b
   have h:bm t=fun a=>(∑m∈ac (floor t),dh m 1 a)+dh (floor t) (t-(floor t:R)) a:=funext fun a=>gK b.le a;rw[h]
   exact(lh _ fun m _=>gk m 1).add
    (gk (floor t) (t-(floor t:R)))
lemma dg {α:Type*} (I:ap α) (a:α->R) (t:α->K):HasLaw (fun q:dT=>∑i∈I,a i*bm (t i:R) q)
   (aS 0 (toNNReal
    (∑i∈I,∑j∈I,a i*a j*min (t i:R) (t j:R)))) c3:=by
 have:=bj;have hm:af (fun q:dT=>∑i∈I,a i*bm (t i:R) q):=lh I fun i _=>(co _).const_mul (a i);refine⟨hm.aemeasurable,py (funext fun ξ=> ?_)⟩
 let c:α->ℕ:=fun i=>floor (t i:R);let M:ℕ:=I.sup c+1;let cf:ℕ->α->ℕ:=fun b i=>floor (((t i:R)-c i)*(2:R)^b);let l:ℕ->α->R:=fun b i=>(cf b i:R)/(2:R)^b;let g:ℕ->α->R:=fun b i=>(c i:R)+l b i
 have bb:∀b i,cf b i<=2^b:=fun b i=>by
  have e2:(t i:R)-(c i:R)<1:=by dsimp[c];linarith[jM (t i:R)]
  exact le_of_lt ((Nat.floor_lt (jG (aC (kD (t i).2)) (by positivity))).2
   (by change((t i:R)-(c i:R))*(2:R)^b<((2^b:ℕ):R);push_cast;nlinarith[pow_pos (oB:(0:R)<2) b]))
 have a1:∀b i,l b i<=1:=fun b i=>(l9 (by positivity)).2 (by exact_mod_cast bb b i)
 have cl:∀i,Tendsto (fun b=>g b i) atTop (𝓝 (t i:R)):=fun i=>tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _=>lG _) (fun b=>by
   have X:(0:R)<(2:R)^b:=(by positivity);have h1:(cf b i:R)/(2:R)^b<=(t i:R)-(c i:R):=(lm X).2 (kD (jG (aC (kD (t i).2)) X.le));have h3:(t i:R)-(c i:R)<((cf b i:R)+1)/(2:R)^b:=(ph X).2 (jM _);rw[js,r5,jL (show 0<=(t i:R)-g b i by dsimp[g,l];linarith),q6]
   show(t i:R)-g b i<=1/(2:R)^b;dsimp[g,l];rw[add_div] at h3;linarith)
   (p7 (by norm_num:(0:R)<=1/2) (by norm_num)))
 let ab:ℕ->R->ℕ->R:=fun b u r=>if r=0 then u else∑n∈ac b,∑k∈ac (2^n),if r=2^n+k then bX n k u else 0;let d:ℕ->α->ℕ×ℕ->R:=fun b i w=>if w.1<c i then(if w.2=0 then 1 else 0) else if w.1=c i then ab b (l b i) w.2 else 0;let o:ℕ->ap (ℕ×ℕ):=fun b=>ac M×ˢac (2^b);let e:ℕ->ℕ×ℕ->R:=fun b w=>∑i∈I,a i*d b i w;have z:∀{b n k},n∈ac b->k∈ac (2^n)->2^n+k∈(ac (2^b)).erase 0:=fun {b n k} hn hk=>by have:=pQ oB (aA hn);have:0<2^n:=oO;rw[Finset.mem_erase,lw];rw[qY] at*;have:=aA hk;omega
 have s:∀{p:ℕ}{x:R},p<M->∑m∈ac M,(if m<p then(1:R) else if m=p then x else 0)=(p:R)+x:=fun {p x} hp=>by
  rw[<-p8 (Finset.range M) (· <p),show(Finset.range M).filter (· <p)=Finset.range p by ext;simp[Finset.mem_range];omega,jN rfl fun m hm=>jC (aA hm),pl,n3,qG,kJ,k6 p (fun m hm b1=>by simp[(Finset.mem_filter.1 hm).2,b1])
    (fun h=>(h (Finset.mem_filter.2 ⟨aB hp,oM _⟩)).elim),jD (oM _),jC rfl]
 have a2:∀b q,(∀m,cY m q)->∑i∈I,a i*bm (g b i) q=∑w∈o b,e b w*q w:=fun b q hg=>by
  simp_rw[e,oN,lE];rw[np];refine jN rfl fun i hi=> ?_
  have cd:c i<M:=lX (rF hi)
  rw[<-mG,e4 (m:=c i) (by dsimp[g,l];linarith[show 0<=l b i by positivity])
   (by dsimp[g];linarith[a1 b i]),mv,
   jN rfl fun m _=>(by simpa[fY] using gD (m0:=0) (j:=1) (hg m):dh m 1 q=q (m,0)),
   gD (hg (c i)),Finset.sum_product];congr 1
  rw[<-p8 (Finset.range M) (· <c i),show(Finset.range M).filter (· <c i)=Finset.range (c i) by ext;simp[Finset.mem_range];omega]
  congr 1
  · exact jN rfl fun m hm=>by
     rw[k6 0 (fun r _ hr=>by simp[d,aA hm,hr])
      (fun h=>(h (aB oO)).elim)];simp[d,aA hm]
  · rw[k6 (c i) (fun m hm b1=>lc fun r _=>by
      simp[d,(Finset.mem_filter.1 hm).2,b1])
     (fun h=>(h (Finset.mem_filter.2 ⟨aB cd,oM _⟩)).elim),
     <-sm _ _ (aB (oO (n:=b)))]
    simp only[d,oM,↓reduceIte,ab,fY,cJ];congr 1
    have ei:∀r∈(ac (2^b)).erase 0,(if r=0 then l b i else
      ∑n∈ac b,∑k∈ac (2^n),if r=2^n+k then bX n k (l b i) else 0)*q (c i,r)=
      ∑n∈ac b,∑k∈ac (2^n),if r=2^n+k then bX n k (l b i)*q (c i,r) else 0:=fun r hr=>by
     rw[jD (mx hr),oN];exact jN rfl fun _ _=>(oN _ _ _).trans (jN rfl fun _ _=>by split_ifs<;>simp)
    rw[jN rfl ei,np];refine jN rfl fun n hn=> ?_
    rw[np];exact jN rfl fun k hk=>by rw[k6 (2^n+k) (fun r _ hr=>jD hr) (fun h=>(h (z hn hk)).elim),jC rfl]
 have ch:∀b,∑w∈o b,(e b w)^2=∑i∈I,∑j∈I,a i*a j*min (g b i) (g b j):=fun b=>by
  have d0:(0:ℕ)∈ac (2^b):=aB oO
  have c1:∀{a0 bc y bs},bc<2^a0->bs<2^y->2^a0+bc=2^y+bs->a0=y∧bc=bs:=by
   intro a0 bc y bs h1 X he;rcases mY a0 y with h | rfl | h
   · have:=pQ oB h;rw[qY] at this;omega
   · exact⟨rfl,by omega⟩
   · have:=pQ oB h;rw[qY] at this;omega
  have b4:∀u,∑r∈ac (2^b),(if r=0 then(1:R) else 0)*ab b u r=u:=fun u=>by rw[k6 0 (fun r _ hr=>by simp[hr]) (fun h=>(h d0).elim)];simp[ab]
  have c2:∀i j,∑r∈ac (2^b),ab b (l b i) r*ab b (l b j) r=min (l b i) (l b j):=fun i j=>by
   rw[<-sm _ _ d0,<-el b _ _ (bb b i) (bb b j)];simp only[ab,↓reduceIte];congr 1
   have e0:∀r∈(ac (2^b)).erase 0,(if r=0 then l b i else∑n∈ac b,∑k∈ac (2^n),if r=2^n+k then bX n k (l b i) else 0)*(if r=0 then l b j else∑n∈ac b,∑k∈ac (2^n),if r=2^n+k then bX n k (l b j) else 0)=∑n∈ac b,∑k∈ac (2^n),if r=2^n+k then bX n k (l b i)*bX n k (l b j) else 0:=fun r hr=>by
    rw[jD (mx hr),jD (mx hr)];by_cases hx:∃n∈ac b,∃k∈ac (2^n),r=2^n+k
    · rcases hx with⟨b5,cs,b2,b3,rfl⟩
      have c0:∀f:ℕ->ℕ->R,∑n∈ac b,∑k∈ac (2^n),(if 2^b5+b2=2^n+k then f n k else 0)=f b5 b2:=fun f=>by rw[k6 b5 (fun n _ b1=>lc fun k hk=>jD fun h=>b1 (c1 (aA hk) (aA b3) h.symm).1) (fun h=>(h cs).elim),k6 b2 (fun k _ b1=>jD (by omega)) (fun h=>(h b3).elim),jC rfl]
      rw[c0,c0,c0]
    · push Not at hx
      simp[Finset.sum_eq_zero fun n hn=>Finset.sum_eq_zero fun k hk=>if_neg (hx n hn k hk)]
   rw[jN rfl e0,np];refine jN rfl fun n hn=> ?_
   rw[np];exact jN rfl fun k hk=>by rw[k6 (2^n+k) (fun r _ hr=>jD hr) (fun h=>(h (z hn hk)).elim),jC rfl]
  simp_rw[show∀w,(e b w)^2=∑i∈I,∑j∈I,a i*a j*(d b i w*d b j w) from fun w=>by
   simp only[e,sq,oN,mG];exact jN rfl fun _ _=>jN rfl fun _ _=>by ring]
  rw[np];refine jN rfl fun i hi=> ?_
  rw[np];refine jN rfl fun j hj=> ?_
  rw[<-mG,Finset.sum_product];congr 1;have cd:c i<M:=lX (rF hi);have ej:c j<M:=lX (rF hj);rcases mY (c i) (c j) with h | h | h
  · refine(jN rfl fun m _=> ?_).trans ((s cd).trans
     (kC (by dsimp[g];linarith[show(c i:R)+1<=c j from by exact_mod_cast h,a1 b i,show 0<=l b j by positivity])).symm)
    by_cases h1:m<c i
    · simp[d,h1,h1.trans h]
    · by_cases X:m=c i
      · simp_rw[d,jD h1,jC X,jC (X▸h),k7 (ab b _ _)];simpa[X] using b4 (l b i)
      · simp[d,h1,X]
  · refine(jN rfl fun m _=> ?_).trans ((s cd).trans (by dsimp[g];rw[<-h,min_add_add_left]))
    by_cases h1:m<c i
    · simp[d,<-h,h1]
    · by_cases X:m=c i
      · simp_rw[d,<-h,jD h1,jC X];exact c2 i j
      · simp[d,<-h,h1,X]
  · refine(jN rfl fun m _=> ?_).trans ((s ej).trans
     (j2 (by dsimp[g];linarith[show(c j:R)+1<=c i from by exact_mod_cast h,a1 b j,show 0<=l b i by positivity])).symm)
    by_cases h1:m<c j
    · simp[d,h1,h1.trans h]
    · by_cases X:m=c j
      · simp_rw[d,jC (X▸h),jD h1,jC X];simpa[X] using b4 (l b j)
      · simp[d,h1,X]
 have e1:∀b,∫q,Complex.exp (((ξ*∑i∈I,a i*bm (g b i) q:R):ℂ)*Complex.I)∂c3=Complex.exp (-((∑i∈I,∑j∈I,a i*a j*min (g b i) (g b j):R):ℂ)*(ξ:ℂ)^2/2):=fun b=>by
  have hl:HasLaw (fun q:dT=>∑i∈I,a i*bm (g b i) q)
    (aS 0 ⟨_,lW fun _ _=>k4 _⟩) c3:=
   (gC (o b) (e b)).congr ((ae_all_iff.2 iV).mono (a2 b))
  have hc:=congrArg (fun μ=>charFun μ ξ) hl.map_eq;let vN:K:=⟨∑w∈o b,(e b w)^2,lW fun _ _=>k4 _⟩;change charFun (c3.map _) ξ=charFun (aS 0 vN) ξ at hc;rw[charFun_apply_real,kQ hl.aemeasurable (by fun_prop),oD] at hc;simp only[oJ,kW,m7,oQ,show(vN:R)=_ from ch b] at hc;rw[show -(↑(∑i∈I,∑j∈I,a i*a j*min (g b i) (g b j))*(ξ:ℂ)^2/2)= -↑(∑i∈I,∑j∈I,a i*a j*min (g b i) (g b j))*(ξ:ℂ)^2/2 by ring] at hc;rw[<-hc];exact ky (aH _ fun _=>by push_cast;ring)
 have dl:Tendsto (fun b=>∑i∈I,∑j∈I,a i*a j*min (g b i) (g b j)) atTop
   (𝓝 (∑i∈I,∑j∈I,a i*a j*min (t i:R) (t j:R))):=
  o6 I fun i _=>o6 I fun j _=>((cl i).min (cl j)).const_mul _
 have dr:Tendsto (fun b=>∫q,Complex.exp (((ξ*∑i∈I,a i*bm (g b i) q:R):ℂ)*Complex.I)∂c3)
   atTop (𝓝 (charFun (c3.map fun q=>∑i∈I,a i*bm (t i:R) q) ξ)):=by
  rw[charFun_apply_real,kQ hm.aemeasurable (by fun_prop)]
  refine ko (fun _=>(1:R))
   (fun b=>((Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
    ((lh I fun i _=>(co _).const_mul (a i)).const_mul ξ)).mul_const Complex.I)).aestronglyMeasurable))
   (aQ 1) (fun _=>aH _ fun _=>(q5 _).le) (aH _ fun q=> ?_)
  exact(((by fun_prop:Continuous fun r:R=>Complex.exp ((ξ:ℂ)*r*Complex.I)).continuousAt.tendsto.comp
   (o6 I fun i _=>((dF q).continuousAt.tendsto.comp (cl i)).const_mul (a i))).congr
   fun _=>by dsimp;push_cast;rfl)
 refine nR dr (Tendsto.congr (fun b=>(e1 b).symm) ?_)
 rw[oD];simp only[oJ,kW,m7,oQ,jE _ (rJ dl (aq fun b=>by rw[<-ch b];exact lW fun _ _=>k4 _))]
 exact((by fun_prop:Continuous fun v:R=>Complex.exp (-((v:ℂ)*(ξ:ℂ)^2/2))).continuousAt.tendsto.comp dl).congr
  fun _=>by dsimp;ring_nf
lemma dG:IsBrownianReal (fun t:K=>bm (t:R)) c3:=by
 have:=bj
 have e:IsGaussianProcess (fun t:K=>bm (t:R)) c3:=by
  refine⟨fun I=>⟨⟨fun L=> ?_⟩⟩⟩
  have l:∀a:dT,L (I.restrict (fun t:K=>bm (t:R) a))=∑i∈I.attach,L (Pi.single i 1)*bm (i.1:R) a:=by
   intro a;have v:I.restrict (fun t:K=>bm (t:R) a)=∑i∈I.attach,bm (i.1:R) a•Pi.single (M:=fun _:I=>R) i 1:=by ext j;simp[Finset.sum_apply,Pi.single_apply]
   conv_lhs=>rw[v,map_sum]
   exact jN rfl fun i _=>by rw[map_smul,jU,k7]
  have m:=dg I.attach (fun i=>L (Pi.single i 1)) (fun i=>i.1);have g:(c3.map fun a=>I.restrict (fun t:K=>bm (t:R) a)).map L=c3.map (fun a=>∑i∈I.attach,L (Pi.single i 1)*bm (i.1:R) a):=by have z:af (fun a:dT=>I.restrict (fun t:K=>bm (t:R) a)):=aN _ fun i:I=>co (i.1:R);rw[jw L.continuous.measurable z];congr 1;ext a;exact l a
  have c:(c3.map fun a=>I.restrict (fun t:K=>bm (t:R) a)).map L=aS 0 (toNNReal (∑i∈I.attach,∑j∈I.attach,L (Pi.single i 1)*L (Pi.single j 1)*min (i.1:R) (j.1:R))):=g.trans m.map_eq;have hi:∫x,L x∂(c3.map fun a=>I.restrict (fun t:K=>bm (t:R) a))=0:=by have:=kQ (μ:=c3.map fun a=>I.restrict (fun t:K=>bm (t:R) a)) L.continuous.aemeasurable (rR (μ:=(c3.map fun a=>I.restrict (fun t:K=>bm (t:R) a)).map L));rw[c] at this;change(∫y:R,y∂aS 0 _)=_ at this;rw[mZ] at this;exact this.symm
  have hv:Var[L;c3.map fun a=>I.restrict (fun t:K=>bm (t:R) a)]=(toNNReal (∑i∈I.attach,∑j∈I.attach,L (Pi.single i 1)*L (Pi.single j 1)*min (i.1:R) (j.1:R)):R):=by rw[<-variance_id_map L.continuous.aemeasurable,c,mf]
  rw[c,hi,hv,mi]
 have p:IsPreBrownianReal (fun t:K=>bm (t:R)) c3:=by
  refine e.isPreBrownianReal_of_covariance (fun t=> ?_) (fun s t d=> ?_)
  · have hl:HasLaw (bm (t:R)) (aS 0 t) c3:=by
     have h:=dg ({0}:ap N) (fun _=>1) (fun _=>t);simpa using h
    rw[hl.integral_eq,mZ]
  · have u:HasLaw (bm (t:R)) (aS 0 t) c3:=by
     simpa using dg ({0}:ap N) (fun _=>1) (fun _=>t)
    have X:HasLaw (bm (s:R)) (aS 0 s) c3:=by simpa using dg ({0}:ap N) (fun _=>1) (fun _=>s)
    have w:HasLaw (fun a=>bm (t:R) a-bm (s:R) a) (aS 0 (t-s)) c3:=by
     have h:=dg ({0,1}:ap N)
      (fun i=>if i=0 then 1 else -1) (fun i=>if i=0 then t else s)
     have o:(fun a:dT=>∑i∈({0,1}:ap N),(if i=0 then(1:R) else -1)*bm ((if i=0 then t else s:K):R) a)=fun a=>bm (t:R) a-bm (s:R) a:=by ext a;simp;abel
     have k:toNNReal (∑i∈({0,1}:ap N),∑j∈({0,1}:ap N),(if i=0 then(1:R) else -1)*(if j=0 then(1:R) else -1)*min ((if i=0 then t else s:K):R) ((if j=0 then t else s:K):R))=t-s:=by
      have b:(s:R)<=(t:R):=d;have r:∑i∈({0,1}:ap N),∑j∈({0,1}:ap N),(if i=0 then(1:R) else -1)*(if j=0 then(1:R) else -1)*min ((if i=0 then t else s:K):R) ((if j=0 then t else s:K):R)=(t:R)-(s:R):=by simp only[Finset.sum_insert (by norm_num:(0:N)∉({1}:ap N)),Finset.sum_singleton,↓reduceIte,mW,sz,j2 b,kC b];ring
      rw[r];ext;simp[NNReal.coe_sub d,aC b]
     rwa[o,k] at h
    have f:=w.variance_eq.trans mf;have q:=u.variance_eq.trans mf;have n:=X.variance_eq.trans mf
    rw[show(fun a=>bm (t:R) a-bm (s:R) a)=bm (t:R)-bm (s:R) from rfl,variance_sub (e.hasGaussianLaw_eval t).memLp_two
      (e.hasGaussianLaw_eval s).memLp_two,q,n,pR d,
     covariance_comm] at f
    linarith
 exact⟨p,aH _ fun a=>(dF a).comp mN⟩
end N2
namespace N3
lemma iB {w:Type*}[aa w]{P:aj w}
  [ah P] {m:ℕ}{X:Fin m->w->R}
  (hm:∀i,af (X i))
  (ab:iIndepFun X P)
  (c2:∀i,P.map (X i)=P.map (fun d=> -X i d))
  (g:R):
  P {d | ∃j≤m,g<=∑i:Fin m,if i.1<j then X i d else 0}<=2*P {d | g<=∑i:Fin m,X i d}:=by
 let S:ℕ->w->R:=fun j d=>∑i:Fin m,if i.1<j then X i d else 0;have c1:S m=fun d=>∑i:Fin m,X i d:=by ext d;exact jN rfl fun i _=>jC i.2
 have f:∀j,af (S j):=fun j=>by
  refine lh _ fun i _=> ?_
  by_cases h:i.1<j<;>simp[h,hm i]
 let b:ℕ->Set w:=fun j=>{d | g<=S j d∧∀k<j,S k d<g}
 have l:∀j,ag (b j):=fun j=>by
  refine(jz aI (f j)).inter ?_
  have dl:{d | ∀k<j,S k d<g}=⋂k∈ac j,{d | S k d<g}:=by ext d;simp
  change ag {d | ∀k<j,S k d<g};rw[dl];exact oF _ fun k _=>jx (f k) aI
 have n:Pairwise (Function.onFun Disjoint b):=fun p r b3=>Set.disjoint_left.2 fun d h1 h2=>by
   rcases ol b3 with h | h
   · exact ni h1.1 (h2.2 p h)
   · exact ni h2.1 (h1.2 r h)
 have cs:{d | ∃j≤m,g<=S j d}=⋃j∈ac (m+1),b j:=by
  ext d;constructor
  · rintro⟨j,s,hj⟩
    classical
    have b4:∃k,k<=m∧g<=S k d:=⟨j,s,hj⟩;let fk:=Nat.find b4;have o:=Nat.find_spec b4;refine mem_biUnion (aB (lX o.1)) ⟨o.2,fun k hk=> ?_⟩
    exact not_le.1 fun e1=>Nat.find_min b4 hk ⟨hk.le.trans o.1,e1⟩
  · intro h
    rcases mem_iUnion₂.1 h with⟨j,hj,ch⟩;exact⟨j,mj (aA hj),ch.1⟩
 let a:ℕ->w->R:=fun j d=>∑i:Fin m,if j<=i.1 then X i d else 0
 have fa:∀j≤m,∀d,S j d+a j d=S m d:=fun j _ d=>by
  rw[c1];dsimp only[S,a];rw[<-n4];refine jN rfl fun i _=> ?_
  by_cases h:i.1<j
  · rw[jC h,jD (not_le.2 h),lb]
  · rw[jD h,jC (not_lt.1 h),ns]
 have a2:∀j≤m,(1:E)<=2*P {d | 0<=a j d}:=by
  intro j _
  have b1:P.map (a j)=P.map (fun d=> -a j d):=by
   have bb:af (a j):=by
    refine lh _ fun i _=> ?_
    by_cases h:j<=i.1<;>simp[h,hm i]
   refine py (funext fun ξ=> ?_)
   let Y:Fin m->w->R:=fun i d=>if j<=i.1 then X i d else 0;let c:Fin m->w->R:=fun i d=> -(if j<=i.1 then X i d else 0)
   have fc:iIndepFun Y P:=ab.comp (fun i x=>if j<=i.1 then x else 0) (fun i=>by
     by_cases h:j<=i.1;· simpa only[jC h] using measurable_id'
     · simpa only[jD h] using(aI:af fun _:R=>(0:R)))
   have d0:iIndepFun c P:=ab.comp (fun i x=> -(if j<=i.1 then x else 0)) (fun i=>by
     by_cases h:j<=i.1;· simpa only[jC h] using measurable_neg
     · simpa only[jD h,oh] using(aI:af fun _:R=>(0:R)))
   have e0:∀i,ak (Y i) P:=fun i=>by
    by_cases h:j<=i.1;· simpa only[Y,jC h] using(hm i).aemeasurable
    · simpa only[Y,jD h] using(aemeasurable_const:ak (fun _:w=>(0:R)) P)
   have fg:∀i,ak (c i) P:=fun i=>by
    by_cases h:j<=i.1;· simpa only[c,jC h] using(show af fun d=> -X i d from(hm i).neg).aemeasurable
    · simpa only[c,jD h,oh] using(aemeasurable_const:ak (fun _:w=>(0:R)) P)
   have c0:P.map (a j)=P.map (∑i:Fin m,Y i):=by congr 1;ext d;simp[a,Y]
   have cl:P.map (fun d=> -a j d)=P.map (∑i:Fin m,c i):=by congr 1;ext d;simp[a,c,Finset.sum_neg_distrib]
   rw[c0,cl,fc.charFun_map_sum_eq_prod e0,d0.charFun_map_sum_eq_prod fg,qr,qr];refine ll rfl fun i _=> ?_
   congr 1;by_cases h:j<=i.1
   · simpa[Y,c,h] using c2 i
   · simp[Y,c,h]
  have bb:af (a j):=by
   refine lh _ fun i _=> ?_
   by_cases h:j<=i.1<;>simp[h,hm i]
  have a1:P {d | a j d<=0}=P {d | 0<=a j d}:=by have h1:P {d | 0<=a j d}=(P.map (a j)) (Ici 0):=(jt bb lY).symm;have h2:P {d | 0<= -a j d}=(P.map (fun d=> -a j d)) (Ici 0):=(jt bb.neg lY).symm;rw[h1,b1,<-h2];congr 1;ext d;simp
  calc(1:E)=P univ:=measure_univ.symm
    _<=P ({d | 0<=a j d}∪{d | a j d<=0}):=
        md fun d _=>(qH 0 (a j d)).imp id id
    _<=P {d | 0<=a j d}+P {d | a j d<=0}:=qW _ _
    _=2*P {d | 0<=a j d}:=by rw[a1,two_mul]
 have v:∀j≤m,P (b j∩{d | 0<=a j d})=P (b j)*P {d | 0<=a j d}:=by
  intro j _
  let e:ap (Fin m):=Finset.univ.filter fun i:Fin m=>i.1<j;let t:ap (Fin m):=Finset.univ.filter fun i:Fin m=>j<=i.1;have b5:Disjoint e t:=Finset.disjoint_left.2 fun i h1 h2=>ni (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2;have ei:IndepFun (fun d (i:e)=>X i.1 d) (fun d (i:t)=>X i.1 d) P:=ab.indepFun_finset e t b5 hm;let fE:(e->R)->Prop:=fun y=>(g<=∑i:e,y i)∧∀k<j,(∑i:e,if i.1.1<k then y i else 0)<g
  have q:∀k≤j,∀d,S k d=∑i:e,if i.1.1<k then X i.1 d else 0:=by
   intro k hkj d;change _=∑i∈e.attach,if i.1.1<k then X i.1 d else 0;rw[qs e (fun i=>if i.1<k then X i d else 0)];dsimp only[S,e];symm
   refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ e3=> ?_
   have: ¬i.1<j:=fun h=>e3 (Finset.mem_filter.2 ⟨pG _,h⟩);exact jD (by omega)
  have bc:b j=(fun d (i:e)=>X i.1 d) ⁻¹' {y | fE y}:=by ext d;simp only[b,fE,jP,mF];rw[q j ka d];have h1:(∑i:e,if i.1.1<j then X i.1 d else 0)=∑i:e,X i.1 d:=jN rfl fun i _=>jC (Finset.mem_filter.1 i.2).2;rw[h1];exact and_congr_right' (forall₂_congr fun k hk=>by rw[q k hk.le d])
  have cd:ag {y:e->R | fE y}:=by
   have ha:ag {y:e->R | g<=∑i:e,y i}:=jz aI (by fun_prop);have hb:{y:e->R | ∀k<j,(∑i:e,if i.1.1<k then y i else 0)<g}=⋂k∈ac j,{y:e->R | (∑i:e,if i.1.1<k then y i else 0)<g}:=by ext y;simp
   refine ha.inter ?_;change ag {y:e->R | ∀k<j,(∑i:e,if i.1.1<k then y i else 0)<g};rw[hb]
   exact oF _ fun k _=>jx (lh _ fun i _=>by
     by_cases h:i.1.1<k;· simpa only[jC h] using(aM i:af fun y:e->R=>y i)
     · simpa only[jD h] using(aI:af fun _:e->R=>(0:R))) aI
  have bs:{d | 0<=a j d}=(fun d (i:t)=>X i.1 d) ⁻¹'
    {z:t->R | 0<=∑i:t,z i}:=by
   ext d;suffices a j d=∑i:t,X i.1 d by simp[this]
   change _=∑i∈t.attach,X i.1 d;rw[qs t (fun i=>X i d)];dsimp only[a,t];rw[<-Finset.sum_filter]
  have cf:ag {z:t->R | 0<=∑i:t,z i}:=jz aI (by fun_prop);rw[bc,bs];exact ei.measure_inter_preimage_eq_mul _ _ cd cf
 let F:ℕ->Set w:=fun j=>b j∩{d | 0<=a j d}
 have u:∀j,ag (F j):=fun j=>(l j).inter (jz aI (lh _ fun i _=>by
   by_cases h:j<=i.1<;>simp[h,hm i]))
 have a0:Pairwise (Function.onFun Disjoint F):=fun p r b3=>(n b3).mono ok ok;have b2:(⋃j∈ac (m+1),F j)⊆{d | g<=∑i:Fin m,X i d}:=by intro d e2;rcases mem_iUnion₂.1 e2 with⟨j,hj,ch,dr⟩;have s:j<=m:=mj (aA hj);change g<=(fun ej=>∑i:Fin m,X i ej) d;rw[<-c1,<-fa j s d];have:g<=S j d:=ch.1;have:0<=a j d:=dr;linarith
 rw[cs,nj (fun p _ r _ h=>n h) (fun j _=>l j)]
 calc ∑j∈ac (m+1),P (b j)
     <=∑j∈ac (m+1),2*P (F j):=by
       refine qu fun j hj=> ?_
       have s:j<=m:=mj (aA hj);dsimp only[F];rw[v j s,<-lE,k7 2,lE];simpa only[lL,k7 (P (b j))] using qZ (a2 j s) (P (b j))
   _=2*∑j∈ac (m+1),P (F j):=(mG _ _ _).symm
   _=2*P (⋃j∈ac (m+1),F j):=by rw[nj (fun p _ r _ h=>a0 h) (fun j _=>u j)]
   _<=2*P {d | g<=∑i:Fin m,X i d}:=qZ (md b2) 2
def bz (h:K)(k j:ℕ):K:=⟨(j:R)*(h:R)/(2:R)^k,by positivity⟩
def cL (h:K) (β:K->R):R:=⨆ k:ℕ,⨆ j:Fin (2^k+1),|β (bz h k j.1)|
lemma e5 (h:K):af (cL h):=.iSup fun k=>.iSup fun j=>(aM (bz h k j.1)).abs
lemma gZ (h:K) (β:K->R):0<=cL h β:=by
 have b:∀k:N,BddAbove (range fun j:Fin (2^k+1)=> |β (bz h k j.1)|):=fun _=>(Set.finite_range _).bddAbove;by_cases a:BddAbove (range fun k:N=>⨆ j:Fin (2^k+1),|β (bz h k j.1)|)
 · exact(kh (β (bz h 0 0))).trans
    ((pp (b 0) ⟨0,by positivity⟩).trans (pp a 0))
 · unfold cL;rw[ciSup_of_not_bddAbove a,Real.sSup_empty]
lemma di {h:K}{β:K->R} (e:Continuous β)
  {s:K} (hs:s<=h): |β s| <=cL h β:=by
 have l:IsCompact (Icc (0:K) h):=isCompact_Icc;obtain⟨M,hM⟩:∃M,∀u∈Icc (0:K) h,|β u| <=M:=by obtain⟨p,_,m⟩:=l.exists_isMaxOn (nonempty_Icc.2 ((pZ:(0:K)<=h))) e.abs.continuousOn;exact⟨|β p|,fun u hu=>m hu⟩
 have c:∀k (j:Fin (2^k+1)),bz h k j.1∈Icc (0:K) h:=fun k j=>by
  refine⟨pZ,aG ?_⟩
  change(j.1:R)*(h:R)/(2:R)^k<=(h:R)
  rw[lm (by positivity)];have hj:(j.1:R)<=(2:R)^k:=(by exact_mod_cast mj j.2);nlinarith[nz h]
 have d:∀k,BddAbove (range fun j:Fin (2^k+1)=> |β (bz h k j.1)|):=fun _=>(Set.finite_range _).bddAbove
 have g:BddAbove (range fun k:N=>⨆ j:Fin (2^k+1),|β (bz h k j.1)|):=⟨max M 0,by
   rintro _ ⟨k,rfl⟩
   exact sA fun j=>(hM _ (c k j)).trans (kr _ _)⟩
 rcases j7 (pZ:(0:K)<=h) with hh0 | hh
 · have y:s=0:=k9 (hs.trans hh0.symm.le) pZ
   have w:bz h 0 0=0:=by unfold bz;ext;simp;rfl
   rw[y]
   calc |β 0| = |β (bz h 0 0)| :=by rw[w]
     _<=⨆ j:Fin (2^0+1),|β (bz h 0 j.1)| :=pp (d 0) ⟨0,by simp⟩
     _<=cL h β:=pp g 0
 · have f:(0:R)<(h:R):=hh
   let b:N->N:=fun k=>floor ((s:R)/(h:R)*(2:R)^k)
   have n:∀k,b k<=2^k:=fun k=>by
    by_cases q:s=h
    · simp only[b,q,div_self f.ne',lL];exact_mod_cast (qw (2^k)).le
    · have o:(s:R)<(h:R):=kX hs (Subtype.coe_injective.ne q)
      have z:(s:R)/(h:R)<1:=(ov f).2 o;refine le_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
      push_cast;nlinarith[pow_pos (oB:(0:R)<2) k]
   have i:Tendsto (fun k:N=>bz h k (b k)) atTop (𝓝 s):=by
    refine NNReal.tendsto_coe.1 ?_
    rw[<-rD]
    refine oT (a:=fun k:N=>(h:R)/(2:R)^k)
     (aq fun k=> ?_) ?_
    · change |(b k:R)*(h:R)/(2:R)^k-(s:R)| <=(h:R)/(2:R)^k
      have t:(0:R)<(2:R)^k:=(by positivity);have h1:(b k:R)<=(s:R)/(h:R)*(2:R)^k:=kD (by positivity);have v:(s:R)/(h:R)*(2:R)^k<(b k:R)+1:=jM _
      have r:=j5 h1 f.le;have x:=j5 v.le f.le;rw[show(s:R)/(h:R)*(2:R)^k*(h:R)=(s:R)*(2:R)^k by field_simp] at r x;rw[abs_le];constructor
      · have:(s:R)*(2:R)^k-(h:R)<=(b k:R)*(h:R):=by linarith
        have hd:=j6 this t.le;rw[sub_div,rS _ t.ne'] at hd;linarith
      · have:(b k:R)*(h:R)/(2:R)^k<=(s:R):=(lm t).2 r
        linarith[pD f.le t.le]
    · have X:Tendsto (fun k:N=>((2:R)^k)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (qp (by norm_num:(1:R)<2))
      simpa only[pV,kW] using X.const_mul (h:R)
   exact qg (e.abs.continuousAt.tendsto.comp i)
    (aq fun k=>(pp (d k) ⟨b k,lX (n k)⟩).trans (pp g k))
lemma gL {Ω:Type*}[aa Ω]{P:aj Ω}[ah P]
  {B:K->Ω->R} (hB:IsBrownianReal B P) (_hcont:∀d,Continuous (fun t=>B t d))
  (hm:∀t,af (B t)) (h:K) (hh:0<h) {v:R} (dl:0<v)
  (l:∀a≥0,(aR).real (Ici a)<=exp (-a^2/2)):
  P.real {d | v<=cL h (fun t=>B t d)}<=4*exp (-v^2/(2*(h:R))):=by
 have w:(0:R)<(h:R):=hh
 have bs:∀(k:ℕ) {c:R},0<c->P {d | ∃j≤2^k,c<= |B (bz h k j) d|}<=ofReal (4*exp (-c^2/(2*(h:R)))):=fun k {c} _hc=>by
  let m:=2^k;have c2:bz h k m=h:=by ext;change(m:R)*(h:R)/(2:R)^k=(h:R);dsimp[m];push_cast;field_simp
  have p:∀s:R,s^2=1->P {d | ∃j≤m,c<=s*B (bz h k j) d}<=2*ofReal (exp (-c^2/(2*(h:R)))):=fun s cd=>by
   let X:Fin m->Ω->R:=fun i d=>s*(B (bz h k (i.1+1)) d-B (bz h k i.1) d);have b3:∀i,af (X i):=fun i=>((hm _).sub (hm _)).const_mul s
   have bb:iIndepFun X P:=(hB.toIsPreBrownianReal.hasIndepIncrements m (fun j=>bz h k j.1) fun z a1 q=>aG (by
      change(z.1:R)*(h:R)/(2:R)^k<=(a1.1:R)*(h:R)/(2:R)^k
      have:(z.1:R)<=a1.1:=aF q;gcongr)).comp
     (fun _ x=>s*x) fun _=>oE s
   have bc:∀i,P.map (X i)=P.map (fun d=> -X i d):=fun i=>by
    have hl:P.map (X i)=_:=((hB.toIsPreBrownianReal.hasLaw_sub (bz h k (i.1+1))
     (bz h k i.1)).map_eq▸(jw (oE s) ((hm _).sub (hm _))).symm).trans
     (mJ s)
    have cf:P.map (fun d=> -X i d)=(P.map (X i)).map (fun x=> -x):=(jw measurable_neg (b3 i)).symm;rw[cf,hl,show(fun x:R=> -x)=fun x=>(-1:R)*x from funext fun _=>by ring,mJ];simp
   have a0:∀ᵐ d∂P,∀j≤m,(∑i:Fin m,if i.1<j then X i d else 0)=s*B (bz h k j) d:=by
    filter_upwards[hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with d h0 j a2
    have cs:bz h k 0=0:=by unfold bz;ext;simp;rfl
    have hf:(∑i:Fin m,if i.1<j then X i d else 0)=∑r∈ac j,(s*B (bz h k (r+1)) d-s*B (bz h k r) d):=by
     induction j with
     | zero=>simp
     | succ n ih=>
      rw[ku,<-ih (mU a2),<-mul_sub]
      have:∀i:Fin m,(if i.1<n+1 then X i d else 0)=(if i.1<n then X i d else 0)+if i=⟨n,a2⟩ then X i d else 0:=fun i=>by
       by_cases h1:i.1<n
       · rw[jC (Nat.lt_succ_of_lt h1),jC h1,jD (fun e=>h1.ne (congrArg Fin.val e)),lb]
       · by_cases h2:i.1=n
         · rw[show i=⟨n,a2⟩ from rY h2,jC n.lt_succ_self,jD (oM n),jC rfl,ns]
         · rw[jD (by omega),jD h1,jD (fun e=>h2 (congrArg Fin.val e)),lb]
      simp_rw[this,n4,Finset.sum_ite_eq',pG,jC];rfl
    rw[hf,sn (fun r=>s*B (bz h k r) d),cs,h0,kW,kv]
   have h1:P {d | ∃j≤m,c<=s*B (bz h k j) d}=P {d | ∃j≤m,c<=∑i:Fin m,if i.1<j then X i d else 0}:=pg (a0.mono fun d o=>propext
     ⟨fun⟨j,hj,hl⟩=>⟨j,hj,by rwa[o j hj]⟩,fun⟨j,hj,hl⟩=>⟨j,hj,by rwa[<-o j hj]⟩⟩)
   have h2:P {d | c<=∑i:Fin m,X i d}=P {d | c<=s*B h d}:=pg (a0.mono fun d o=>by
     have hs:(∑i:Fin m,X i d)=s*B h d:=by rw[<-c2,<-o m ka];exact jN rfl fun i _=>(jC i.2).symm
     exact propext ⟨fun r:c<=_=>show c<=_ by rwa[<-hs],fun r:c<=_=>show c<=_ by rwa[hs]⟩)
   refine(h1▸h2▸iB b3 bb bc c).trans (qZ ?_ 2)
   have y:0<sqrt (h:R):=Real.sqrt_pos.2 w;let b:Ω->R:=fun d=>((sqrt (h:R))⁻¹*s)*B h d;have dr:af b:=(hm h).const_mul _
   have b1:P.map b=aR:=by
    rw[show P.map b=(P.map (B h)).map (fun x=>((sqrt (h:R))⁻¹*s)*x) from
     (jw (oE _) (hm h)).symm,
     (hB.toIsPreBrownianReal.hasLaw_eval h).map_eq,mJ,kW]
    congr 1;ext;push_cast;rw[qI,cd,kJ,inv_pow,n5 w.le,qJ w.ne']
   have c0:{d | c<=s*B h d}=b ⁻¹' Ici (c/sqrt (h:R)):=by
    ext d;simp only[b,mF,jP,mem_Ici,div_eq_inv_mul,lE]
    exact⟨fun hr=>ju hr (aD y.le),fun hr=>by
     have:=ju hr y.le
     rwa[<-lE,o7 y.ne',lL,<-lE,o7 y.ne',lL] at this⟩
   rw[c0,<-jR (kK P _)];refine jJ ?_
   change P.real (b ⁻¹' _)<=_
   rw[<-mO dr lY,b1];exact(l _ (by positivity)).trans_eq (by congr 1;rw[div_pow,n5 w.le];ring)
  calc P {d | ∃j≤m,c<= |B (bz h k j) d|}
      <=P {d | ∃j≤m,c<=1*B (bz h k j) d}+P {d | ∃j≤m,c<=(-1)*B (bz h k j) d}:=(md (t:={d | ∃j≤m,c<=1*B (bz h k j) d}∪{d | ∃j≤m,c<=(-1)*B (bz h k j) d}) fun d (u:∃j≤m,_)=>let⟨j,hj,hl⟩:=u;(le_abs.1 hl).imp (fun u=>show∃j≤m,c<=1*B (bz h k j) d from⟨j,hj,by linarith⟩) (fun u=>show∃j≤m,c<=(-1)*B (bz h k j) d from⟨j,hj,by linarith⟩)).trans
          (qW _ _)
    _<=2*ofReal (exp (-c^2/(2*(h:R))))+
        2*ofReal (exp (-c^2/(2*(h:R)))):=
        lK (p 1 (by norm_num)) (p (-1) (by norm_num))
    _=ofReal (4*exp (-c^2/(2*(h:R)))):=by rw[<-add_mul,kE (by norm_num)];norm_num
 have b5:∀c,0<c->c<v->P.real {d | v<=cL h (fun t=>B t d)}<=4*exp (-c^2/(2*(h:R))):=fun c hc b2=>by
  let A:ℕ->Set Ω:=fun k=>{d | ∃j≤2^k,c<= |B (bz h k j) d|}
  have ch:Monotone A:=fun g f q d ⟨j,hj,hle⟩=>⟨j*2^(f-g),(Nat.mul_le_mul_right (2^(f-g)) hj).trans_eq
    (by rw[<-o3,n6 q]),by
    rwa[show bz h f (j*2^(f-g))=bz h g j by
     ext;change((j*2^(f-g):ℕ):R)*(h:R)/(2:R)^f=(j:R)*(h:R)/(2:R)^g
     rw[show(2:R)^f=(2:R)^g*(2:R)^(f-g) by rw[<-o3,n6 q]]
     push_cast;field_simp]⟩
  have b4:{d | v<=cL h (fun t=>B t d)}⊆⋃k,A k:=fun d o=>by
   by_contra hn
   exact ni (sA fun k=>sA fun j=>nO fun hl=>hn (mem_iUnion.2 ⟨k,j.1,mj j.2,hl⟩)) (b2.trans_le o)
  rw[jZ]
  exact(k1 kY ((md b4).trans
   (ch.measure_iUnion▸r4 fun k=>bs k hc))).trans (jQ (by positivity)).le
 let ab:ℕ->R:=fun n=>(1-1/((n:R)+2))*v
 have cl:Tendsto ab atTop (𝓝 v):=by
  have c1:Tendsto (fun n:ℕ=>(1:R)/((n:R)+2)) atTop (𝓝 0):=((mb (𝕜:=R)).comp (sk 1)).congr fun n=>by dsimp;push_cast;ring
  have ht:=(kx (x:=(1:R)).sub c1).mul_const v;rwa[kv,lL] at ht
 refine rJ (((by fun_prop:Continuous fun x:R=>4*exp (-x^2/(2*(h:R)))).continuousAt.tendsto).comp cl)
  (aq fun n=>b5 (ab n)
   (mul_pos (by rw[sub_pos,ov (by positivity)];linarith) dl)
   (by nlinarith[sB (1:R) (show(0:R)<1/((n:R)+2) by positivity)]))
lemma gS {o:Type*}[aa o]{P:aj o}
  [ah P] {B:K->o->R} (X:IsBrownianReal B P)
  (l:∀b,Continuous (fun t=>B t b)) (z:∀t,af (B t))
  (h:K) (e:∀a≥0,(aR).real (Ici a)<=exp (-a^2/2)):
  Integrable (fun b=>(cL h (fun t=>B t b))^2) P∧Integrable (fun b=>cL h (fun t=>B t b)) P:=by
 let S:o->R:=fun b=>cL h (fun t=>B t b);have m:af S:=(e5 h).comp (aN _ z)
 have p:Integrable (fun b=>(S b)^2) P:=by
  rcases j7 (pZ:(0:K)<=h) with rfl | hh
  · exact(aQ 0).congr (X.toIsPreBrownianReal.eval_zero_ae_eq_zero.mono fun b q=>by
     simp[S,cL,show∀k j,bz 0 k j=0 from fun _ _=>by unfold bz;ext;simp;rfl,q])
  · refine⟨(m.pow_const 2).aestronglyMeasurable,kG (lintegral_mono (g:=fun b=>1+∑' n:ℕ,((n+2:ℕ):E)^2*{d | ((n+1:ℕ):R)<=S d}.indicator 1 b) fun b=> ?_) ?_⟩
    · dsimp only
      rw[Real.enorm_of_nonneg (k4 _)];have q:0<=S b:=gZ h _
      rcases Nat.eq_zero_or_pos (floor (S b)) with hm0 | hmp
      · have:S b<1:=by simpa[hm0] using jM (S b)
        exact((jJ (by nlinarith:(S b)^2<=1)).trans_eq l7).trans le_self_add
      · set k:=floor (S b)-1
        have s:b∈{d | ((k+1:ℕ):R)<=S d}:=by change((k+1:ℕ):R)<=S b;rw[Nat.sub_add_cancel hmp];exact kD q
        have w:(S b)^2<=(((k+2:ℕ)^2:ℕ):R):=by rw[qy];exact n0 q (by rw[show k+2=floor (S b)+1 by omega];exact_mod_cast (jM (S b)).le) 2
        refine((jJ w).trans ?_).trans le_add_self
        rw[mw,qy];exact(show((k+2:ℕ):E)^2<=((k+2:ℕ):E)^2*{d | ((k+1:ℕ):R)<=S d}.indicator 1 b by rw[jF s,Pi.one_apply,kJ]).trans (ENNReal.le_tsum k)
    · have i:∀n:ℕ,ag {d | ((n+1:ℕ):R)<=S d}:=fun _=>jz aI m
      rw[qm aI,rg,kb,kJ,lintegral_tsum (f:=fun(n:ℕ) b=>((n+2:ℕ):E)^2*{d | ((n+1:ℕ):R)<=S d}.indicator 1 b) fun n=>((measurable_const.indicator (i n)).const_mul _).aemeasurable];refine ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,?_⟩
      let c:R:=1/(2*(h:R));have hc:0<c:=by have:(0:R)<h:=hh;positivity
      have v:an (fun n:ℕ=>((n+2:ℕ):R)^2*(4*exp (-((n+1:ℕ):R)^2/(2*(h:R))))):=by
       refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun n=> ?_)
        ((((Real.summable_nat_pow_inv.2 one_lt_two).comp_injective Nat.succ_injective).mul_left (96/c^3)).congr fun _=>rfl)
       let x:R:=((n+1:ℕ):R);have hx:1<=x:=by dsimp[x];push_cast;linarith
       have r:0<c*x^2:=(by positivity);have y:=mQ r.le 4;simp only[ku,ot,factorial] at y;push_cast at y;have he:exp (-(x^2)/(2*(h:R)))<=6/(c*x^2)^3:=by rw[show -(x^2)/(2*(h:R))= -(c*x^2) by dsimp[c];ring,pw,rx,o5 (jA _) (by positivity)];linarith[k4 (c*x^2)]
       have ab:((n+2:ℕ):R)<=2*x:=by dsimp[x];push_cast;linarith
       have h2:((n+2:ℕ):R)^2<=4*x^2:=(by nlinarith);refine(kN h2 (ju he (by positivity)) (by positivity) (by positivity)).trans ?_
       rw[show 4*x^2*(4*(6/(c*x^2)^3))=(96/c^3)*(x^4)⁻¹ by field_simp;ring]
       exact ju (by change(x^4)⁻¹<=(x^2)⁻¹;exact inv_anti₀ (by positivity) (sI hx (by omega))) (by positivity)
      refine kG (pO fun n=> ?_)
       (by rw[<-q4 (fun _=>by positivity) v];exact ke)
      have u:af ({d | ((n+1:ℕ):R)<=S d}.indicator (1:o->E)):=measurable_const.indicator (i n);rw[lj _ u,kp (i n), <-jR (kK P _),kE (by positivity)]
      exact mul_le_mul' (by rw[<-qy,<-mw,qy])
       (jJ (gL X l z h hh (by positivity) e))
 exact⟨p,(p.add (aQ 1)).mono' m.aestronglyMeasurable (aH _ fun b=>by
  rw[kd (gZ h _)];change S b<=(S b)^2+1;nlinarith[k4 (S b-1)])⟩
def bW (h:K)(a b:R)(k:ℕ) (β:K->R):ℕ:=by
 classical
 exact((ac (2^k+1)).filter
  fun j=>j=2^k∨β (bz h k j)<a∨b<β (bz h k j)).min'
  ⟨2^k,Finset.mem_filter.2 ⟨aB (qT _),inl rfl⟩⟩
lemma ck (h:K)(a b:R)(k:N) (β:K->R):
  let j:=bW h a b k β
  j<=2^k∧(j=2^k∨β (bz h k j)<a∨b<β (bz h k j))∧∀i<j,a<=β (bz h k i)∧β (bz h k i)<=b:=by
 classical
 dsimp only[bW]
 set S:=(ac (2^k+1)).filter
  fun j=>j=2^k∨β (bz h k j)<a∨b<β (bz h k j)
 have e:=Finset.min'_mem S
  ⟨2^k,Finset.mem_filter.2 ⟨aB (qT _),inl rfl⟩⟩
 rcases Finset.mem_filter.1 e with⟨n,d⟩;refine⟨mj (aA n),d,fun i m=> ?_⟩
 have f:i∉S:=fun g=>nk m (Finset.min'_le S i g);have l:i∈ac (2^k+1):=aB (lt_trans m (aA n));have c: ¬(i=2^k∨β (bz h k i)<a∨b<β (bz h k i)):=fun o=>f (Finset.mem_filter.2 ⟨l,o⟩);push Not at c;exact⟨c.2.1,c.2.2⟩
lemma ew (h:K)(a b:R)(k:ℕ):af (bW h a b k):=by
 refine measurable_to_countable' fun j=> ?_
 by_cases q:j<=2^k
 · have c:∀i,ag
     {d:K->R | i=2^k∨d (bz h k i)<a∨b<d (bz h k i)}:=fun i=>
    sH _|>.union
     ((jx (aM _) aI).union
      (jx aI (aM _)))
   have m:bW h a b k ⁻¹' {j}={d | j=2^k∨d (bz h k j)<a∨b<d (bz h k j)}∩⋂i∈ac j,{d | i=2^k∨d (bz h k i)<a∨b<d (bz h k i)}ᶜ:=by
    ext d;simp only[jP,om,km,oU,lw,nU,mF];obtain⟨r,p,hmin⟩:=ck h a b k d;constructor
    · rintro rfl
      refine⟨p,fun i o n=> ?_⟩
      rcases n with rfl | h1 | h2
      · omega
      · linarith[(hmin i o).1]
      · linarith[(hmin i o).2]
    · rintro⟨l,g⟩
      refine k9 ?_ (not_lt.1 fun f=>g _ f p)
      by_contra f;push Not at f;rcases l with rfl | h1 | h2
      · omega
      · linarith[(hmin j f).1]
      · linarith[(hmin j f).2]
   rw[m];exact(c j).inter (oF _ fun i _=>(c i).compl)
 · convert nP
   ext d;simp only[jP,om,sK,iff_false];exact fun e=>q (e▸(ck h a b k d).1)
lemma f5 {Ω:Type*}[aa Ω]{P:aj Ω}
  [ah P] {B:K->Ω->R} (hB:IsBrownianReal B P)
  (hm:∀t,af (B t)) (h:K) (a b:R) (k:ℕ):
  (∫d,B (bz h k (bW h a b k (fun t=>B t d))) d∂P=0)∧(∫d,(B (bz h k (bW h a b k (fun t=>B t d))) d)^2∂P<=(h:R)):=by
 let m:=2^k;let p:Ω->ℕ:=fun d=>bW h a b k (fun t=>B t d);have ch:af p:=(ew h a b k).comp (aN _ hm);let t:ℕ->K:=bz h k
 have o:Monotone t:=fun i j fn=>aG (by
  change(i:R)*(h:R)/(2:R)^k<=(j:R)*(h:R)/(2:R)^k;gcongr)
 have cs:∀{c:Ω->R}{v:K},HasLaw c (aS 0 v) P->Integrable (fun d=>c d^2) P:=fun {c v} hl=>by have hg:Integrable (fun x:R=>x^2) (aS 0 v):=(pN 2).integrable_sq;have hi:Integrable (fun x:R=>x^2) (P.map c):=hl.map_eq▸hg;exact(pC hi.aestronglyMeasurable hl.aemeasurable).1 hi
 have b3:∀j,Integrable (B (t j)) P:=fun j=>hB.toIsPreBrownianReal.integrable_eval (t j)
 have b4:∀{F:ℕ->Ω->R},(∀j,Integrable (F j) P)->∀n,Integrable (fun d=>F (min (p d) n) d) P:=fun {F} hFi n=>(integrable_finsetSum (ac (n+1)) fun j _=>(hFi j).indicator
   (jv (ch.min aI) aI)).congr (aH _ fun d=>by
   change(∑j∈ac (n+1),{c1 | min (p c1) n=j}.indicator (F j) d)=_
   rw[k6 (min (p d) n) (fun j _ fc=>jB (fun e=>fc e.symm) _)
    (fun hn=>(hn (aB (lX (j9 _ _)))).elim),
    jF (show d∈{c1 | min (p c1) n=min (p d) n} from rfl)])
 have a2:=b4 b3;have ab:=b4 (F:=fun j d=>(B (t j) d)^2) fun j=>cs (hB.toIsPreBrownianReal.hasLaw_eval (t j))
 have u:∀n,Integrable (fun d=>(t (min (p d) n):R)) P:=fun n=>jO (((qd:af fun j:ℕ=>(t j:R)).comp (ch.min aI)).aestronglyMeasurable)
   (t n:R) (aH _ fun d=>by
    rw[js,jL (nz _)];exact NNReal.coe_le_coe.2 (o (j9 _ _)))
 have ej:∀n≤m,∫d,B (t (min (p d) n)) d∂P=0∧∫d,((B (t (min (p d) n)) d)^2-(t (min (p d) n):R))∂P=0:=by
  intro n hnm;induction n with
  | zero=>
   have fm:t 0=0:=by dsimp[t];unfold bz;ext;simp;rfl
   have h0:=hB.toIsPreBrownianReal.eval_zero_ae_eq_zero;simp only[Nat.min_zero,fm,NNReal.coe_zero,kv];exact⟨r6 h0,r6 (h0.mono fun _ e=>by simp[e])⟩
  | succ n ih=>
   obtain⟨fk,fg⟩:=ih (mU hnm);let A:Set Ω:={d | n<p d};let w:Ω->R:=fun d=>B (t (n+1)) d-B (t n) d;let q:Ω->Iic (t n)->R:=fun d s=>B s.1 d;have X:t n<=t (n+1):=o n.le_succ
   have l:HasLaw w (aS 0 (t (n+1)-t n)) P:=by
    convert hB.toIsPreBrownianReal.hasLaw_sub (t (n+1)) (t n) using 2
    · rfl
    · ext;exact(pR X).trans ((jL (aC (NNReal.coe_le_coe.2 X))).symm.trans (NNReal.dist_eq _ _).symm)
   have bb:IndepFun w q P:=by
    rw[show w=(fun f:K->R=>f (t (n+1)-t n))∘fun d r=>B (t n+r) d-B (t n) d by
     ext d;simp[w,add_tsub_cancel_of_le X]]
    exact(hB.toIsPreBrownianReal.indepFun_shift (t n)).comp (aM _) aJ
   let Sp:Set (Iic (t n)->R):=⋂i:Fin (n+1),{y | a<=y ⟨t i.1,o (mj i.2)⟩∧y ⟨t i.1,o (mj i.2)⟩<=b}
   have cl:ag Sp:=lT fun _=>(jz aI (aM _)).inter
     (jz (aM _) aI)
   have bs:A=q ⁻¹' Sp:=by
    ext d;simp only[A,Sp,q,mF,jP,oU];obtain⟨_,hc,hmin⟩:=ck h a b k (fun r=>B r d);refine⟨fun hl i=>hmin i.1 (oo i.2 hl),fun ha=>by_contra fun hl=> ?_⟩
    have ho:=ha ⟨p d,by omega⟩;rcases hc with he | h1 | h2
    · change p d=m at he;omega
    · linarith[ho.1]
    · linarith[ho.2]
   have c0:ag A:=bs▸cl.preimage (aN _ fun s=>hm s.1);have bc:∫d,w d∂P=0:=by have:=kQ l.aemeasurable (rR (μ:=P.map w));rw[l.map_eq] at this;exact(this.symm.trans mZ)
   have dl:∫d,w d^2∂P=(t (n+1):R)-(t n:R):=by have hv:=variance_id_map l.aemeasurable;rw[l.map_eq,mf,sC l.aemeasurable,bc] at hv;simp only[kv] at hv;rw[<-hv,pR X]
   have a1:Integrable w P:=(b3 (n+1)).sub (b3 n);have b2:Integrable (fun d=>w d^2) P:=cs l
   have b1:∀g:(Iic (t n)->R)->R,af g->IndepFun w (A.indicator (g∘q)) P:=fun g hg=>by
     rw[show A.indicator (g∘q)=Sp.indicator g∘q by
      ext d;by_cases hw:q d∈Sp<;>simp[bs,hw]]
     exact bb.comp aJ (hg.indicator cl)
   have a0:IndepFun w (A.indicator fun _=>(1:R)) P:=b1 _ aI;have cd:IndepFun w (A.indicator (B (t n))) P:=b1 (fun y=>y ⟨t n,mem_Iic.2 ka⟩) (aM _);have b5:IndepFun (fun d=>w d^2) (A.indicator fun _=>(1:R)) P:=a0.comp (by fun_prop:af fun x:R=>x^2) aJ;have z:Integrable (A.indicator fun _=>(1:R)) P:=(aQ (1:R)).indicator c0;have e2:Integrable (fun d=>w d*A.indicator (fun _=>(1:R)) d) P:=a0.integrable_mul a1 z;have dr:Integrable (fun d=>2*(w d*A.indicator (B (t n)) d)) P:=(cd.integrable_mul a1 ((b3 n).indicator c0)).const_mul 2;have cf:Integrable (fun d=>w d^2*A.indicator (fun _=>(1:R)) d) P:=b5.integrable_mul b2 z;have e0:Integrable (fun d=>B (t (min (p d) n)) d^2-(t (min (p d) n):R)) P:=(ab n).sub (u n);refine⟨?_,?_⟩
   · rw[show(fun d=>B (t (min (p d) (n+1))) d)=fun d=>B (t (min (p d) n)) d+w d*A.indicator (fun _=>(1:R)) d from funext fun d=>by
      by_cases hw:n<p d
      · rw[j2 (mh hw),j2 hw.le,jF (s:=A) hw];dsimp[w];ring
      · rw[kC (by omega),kC (by omega),jB (s:=A) hw];ring,
      me (a2 n) e2,fk,
      a0.integral_fun_mul_eq_mul_integral a1.aestronglyMeasurable z.aestronglyMeasurable,bc];ring
   · have fa:(fun d=>B (t (min (p d) (n+1))) d^2-(t (min (p d) (n+1)):R))=fun d=>(B (t (min (p d) n)) d^2-(t (min (p d) n):R))+2*(w d*A.indicator (B (t n)) d)+(w d^2*A.indicator (fun _=>(1:R)) d -
         ((t (n+1):R)-(t n:R))*A.indicator (fun _=>(1:R)) d):=funext fun d=>by
      by_cases hw:n<p d
      · rw[j2 (mh hw),j2 hw.le,jF (s:=A) hw,jF (s:=A) hw];dsimp[w];ring
      · rw[kC (by omega),kC (by omega),jB (s:=A) hw,jB (s:=A) hw];ring
     have cz:=z.const_mul ((t (n+1):R)-(t n:R));rw[fa];refine((me (e0.add dr) (cf.sub cz)).trans (congrArg₂ (·+·) (me e0 dr) (k8 cf cz))).trans ?_;rw[kj,kj ((t (n+1):R)-(t n:R)),fg,cd.integral_fun_mul_eq_mul_integral a1.aestronglyMeasurable ((b3 n).indicator c0).aestronglyMeasurable,b5.integral_fun_mul_eq_mul_integral b2.aestronglyMeasurable z.aestronglyMeasurable,bc,dl];ring
 obtain⟨e1,ei⟩:=ej m ka;have c2:∀d,min (p d) m=p d:=fun d=>kC (ck h a b k (fun r=>B r d)).1;simp_rw[c2] at e1 ei;have d0:Integrable (fun d=>(t (p d):R)) P:=by simpa only[c2] using u m
 have e3:t m=h:=by ext;change(m:R)*h/2^k=h;dsimp[m];push_cast;field_simp
 refine⟨e1,(sub_eq_zero.1 ((k8 (by simpa only[c2] using ab m) d0).symm.trans ei)).trans_le ?_⟩
 simpa using qh d0 (aQ (h:R)) fun d=>e3▸o (ck h a b k (B · d)).1
def cp (h:K)(l r:R) (β:K->R):K:=⟨sInf (insert (h:R) {s∈Icc (0:R) (h:R) |
   β (toNNReal s)<= -l∨r<=β (toNNReal s)}),
  Real.sInf_nonneg fun s a=>by
   rcases a with rfl | ⟨hsI,_⟩
   · exact h.2
   · exact hsI.1⟩
lemma gw {h:K}{l r:R} (hl:0<l) (hr:0<r) {β:K->R}
  (b:Continuous β) (h0:β 0=0):
  let τ:=cp h l r β
  τ<=h∧ -l<=β τ∧β τ<=r∧(∀s<τ,-l<β s∧β s<r)∧(τ<h->β τ= -l∨β τ=r):=by
 let S:Set R:=insert (h:R)
  {s∈Icc (0:R) (h:R) | β (toNNReal s)<= -l∨r<=β (toNNReal s)}
 have d:BddBelow S:=⟨0,fun s t=>by rcases t with rfl | ⟨hi,_⟩;exact h.2;exact hi.1⟩
 have c:cp h l r β<=h:=aG (mu d (k3 _ _));have a:∀s<cp h l r β,-l<β s∧β s<r:=fun s t=>by have v:(s:R)∉S:=fun hm=>nk (show(s:R)<sInf S from t) (mu d hm);have y:(s:R)∈Icc (0:R) (h:R):=⟨s.2,(t.trans_le c).le⟩;have k: ¬(β (toNNReal (s:R))<= -l∨r<=β (toNNReal (s:R))):=fun u=>v (oq _ ⟨y,u⟩);rw[mi] at k;push Not at k;exact k
 have g: -l<=β (cp h l r β)∧β (cp h l r β)<=r:=by
  set τ:=cp h l r β;rcases j7 ((pZ:(0:K)<=τ)) with q | i
  · have m:τ=0:=q.symm;rw[m,h0];exact⟨by linarith,by linarith⟩
  · let j:N->K:=fun n=>⟨(1-1/((n:R)+2))*(τ:R),jG
      (aC ((l9 (by positivity)).2 (by linarith))) τ.2⟩
    have p:Tendsto j atTop (𝓝 τ):=by
     refine NNReal.tendsto_coe.1 ?_
     have w:Tendsto (fun n:N=>(1:R)/((n:R)+2)) atTop (𝓝 0):=by have:=(mb (𝕜:=R)).comp (sk 1);exact this.congr fun n=>by dsimp;push_cast;ring
     have z:=(kx (x:=(1:R)).sub w).mul_const (τ:R);rw[kv,lL] at z;exact z
    have f:∀n,j n<τ:=fun n=>Subtype.coe_lt_coe.1 (by
     change(1-1/((n:R)+2))*(τ:R)<(τ:R)
     have:1-1/((n:R)+2)<1:=sB 1 (by positivity);have X:(0:R)<(τ:R):=i
     nlinarith)
    exact⟨rJ (b.continuousAt.tendsto.comp p)
      (aq fun n=>(a _ (f n)).1.le),
     qg (b.continuousAt.tendsto.comp p)
      (aq fun n=>(a _ (f n)).2.le)⟩
 refine⟨c,g.1,g.2,a,fun f=> ?_⟩
 have e:IsClosed S:=by
  refine isClosed_singleton.union ?_
  have u:Continuous (fun s:R=>β (toNNReal s)):=b.comp m3
  exact isClosed_Icc.inter
   ((isClosed_le u aO).union (isClosed_le aO u))
 have o:((cp h l r β:K):R)∈S:=e.csInf_mem ⟨(h:R),k3 _ _⟩ d;rcases o with heq | ⟨_,hhit⟩
 · exact False.elim ((Subtype.coe_lt_coe.2 f).ne heq)
 · rw[mi] at hhit
   exact hhit.imp (fun h1=>k9 h1 g.1) (fun h2=>k9 g.2 h2)
lemma f6 {h:K}{l r:R}{β:K->R}
  (b:Continuous β) (c:cL h β<min l r):
  cp h l r β=h:=by
 refine k9 (aG (mu
  ⟨0,fun s hs=>by rcases hs with rfl | ⟨hi,_⟩;exact h.2;exact hi.1⟩ (k3 _ _))) ?_
 refine aG (nI ⟨(h:R),k3 _ _⟩ fun s hs=> ?_)
 rcases hs with rfl | ⟨hsI,hhit⟩
 · exact ka
 · have d: |β (toNNReal s)| <=cL h β:=di b (by
     exact aG ((rO hsI.1).trans_le hsI.2))
   have a:=d.trans_lt c;rw[lt_min_iff] at a;rcases hhit with h1 | h2
   · linarith[(abs_lt.1 a.1).1]
   · linarith[(abs_lt.1 a.2).2]
def dM (h:K)(a b:R) (β:K->R):K:=⟨⨅ k:ℕ,(bz h k (bW h a b k β):R),Real.iInf_nonneg fun k=>(bz h k _).2⟩
lemma b6 {h:K}{a b:R}{β:K->R}
  (a0:Continuous β):
  Tendsto (fun k:ℕ=>bz h k (bW h a b k β)) atTop (𝓝 (dM h a b β))∧(dM h a b β:R)=sInf (insert (h:R)
    {s∈Icc (0:R) (h:R) | β (toNNReal s)<a∨b<β (toNNReal s)}):=by
 let t:ℕ->K:=fun k=>bz h k (bW h a b k β)
 have o:Antitone t:=fun d c v=>aG (by
  obtain⟨cl,cf,_⟩:=ck h a b d β;obtain⟨_,_,bb⟩:=ck h a b c β;let z:=bW h a b d β*2^(c-d)
  have hd:bz h c z=t d:=by
   ext;change(z:R)*(h:R)/(2:R)^c=(bW h a b d β:R)*(h:R)/(2:R)^d
   have hp:(2:R)^c=(2:R)^d*(2:R)^(c-d):=(by rw[<-o3,n6 v]);dsimp only[z];push_cast;rw[hp];field_simp
  have c0:bW h a b c β<=z:=by
   by_contra r;push Not at r;have i:=bb z r;rw[hd] at i;rcases cf with heq | h1 | l
   · have cd:z=2^c:=by
      dsimp[z];rw[heq,<-o3,n6 v]
     have:=(ck h a b c β).1;omega
   · linarith[i.1]
   · linarith[i.2]
  rw[<-hd]
  change(bW h a b c β:R)*(h:R)/(2:R)^c<=(z:R)*(h:R)/(2:R)^c
  gcongr)
 have p:Tendsto t atTop (𝓝 (dM h a b β)):=by
  refine NNReal.tendsto_coe.1 ?_
  exact tendsto_atTop_ciInf (fun d c v=>Subtype.coe_le_coe.2 (o v))
   ⟨0,by rintro _ ⟨k,rfl⟩;exact(t k).2⟩
 refine⟨p,?_⟩
 let U:Set R:=insert (h:R)
  {s∈Icc (0:R) (h:R) | β (toNNReal s)<a∨b<β (toNNReal s)}
 have X:BddBelow U:=⟨0,fun s hs=>by rcases hs with rfl | ⟨hi,_⟩;exact h.2;exact hi.1⟩
 refine k9 ?_ ?_
 · refine nI ⟨(h:R),k3 _ _⟩ fun s hs=> ?_
   rcases hs with rfl | ⟨⟨hs0,hsh⟩,hhit⟩
   · refine(ciInf_le ⟨0,by rintro _ ⟨k,rfl⟩;exact(t k).2⟩ 0).trans ?_
     change(bW h a b 0 β:R)*(h:R)/(2:R)^0<=(h:R)
     have a1:(bW h a b 0 β:R)<=1:=(by exact_mod_cast (ck h a b 0 β).1);simp only[oR,rj];nlinarith[nz h]
   · rcases j7 (pZ:(0:K)<=h) with hh0 | hh
     · have y:(h:R)=0:=by rw[<-hh0];rfl
       have b2:s=0:=k9 (hsh.trans y.le) hs0;rw[b2]
       exact(ciInf_le ⟨0,by rintro _ ⟨k,rfl⟩;exact(t k).2⟩ 0).trans
        (le_of_eq (show(bW h a b 0 β:R)*(h:R)/(2:R)^0=0 by rw[y];ring))
     · have g:(0:R)<(h:R):=hh
       refine le_of_forall_pos_lt_add fun ε c1=> ?_
       have a2:IsOpen {u:R | β (toNNReal u)<a∨b<β (toNNReal u)}:=by have hc:Continuous (fun u:R=>β (toNNReal u)):=a0.comp m3;exact(isOpen_lt hc aO).union (isOpen_lt aO hc)
       rcases Metric.isOpen_iff.1 a2 s hhit with⟨δ,dl,ab⟩;let m:=min ε δ/2;have b4:0<m:=by positivity
       obtain⟨k,hk⟩:∃k:ℕ,(h:R)/(2:R)^k<m:=by
        obtain⟨k,hk⟩:=exists_pow_lt_of_lt_one (r7 b4 g) (by norm_num:(1/2:R)<1);refine⟨k,?_⟩
        rw[q6] at hk;have l:(0:R)<(2:R)^k:=(by positivity);have n:=pE hk g;rw[nC _ g.ne',mul_one_div] at n;exact n
       let j:=min (2^k) (Nat.ceil (s/(h:R)*(2:R)^k));have l:(0:R)<(2:R)^k:=by positivity
       have w:j=2^k∨β (bz h k j)<a∨b<β (bz h k j):=by
        by_cases b1:j=2^k
        · exact inl b1
        · right
          have e:j=Nat.ceil (s/(h:R)*(2:R)^k):=j2 (nO fun b3=>b1 (kC b3));have b5:s<=(bz h k j:R):=by change s<=(j:R)*(h:R)/(2:R)^k;rw[e,mc l];have:=j5 (so (s/(h:R)*(2:R)^k)) g.le;have he:s/(h:R)*(2:R)^k*(h:R)=s*(2:R)^k:=(by field_simp);linarith
          have ch:(bz h k j:R)<s+m:=by
           change(j:R)*(h:R)/(2:R)^k<s+m
           rw[e]
           have q:(Nat.ceil (s/(h:R)*(2:R)^k):R)<s/(h:R)*(2:R)^k+1:=by
            rcases j7 hs0 with rfl | hsp
            · simp
            · exact p9 (by positivity)
           have hm':=ps q g;rw[show(s/(h:R)*(2:R)^k+1)*(h:R)=s*(2:R)^k+(h:R) by field_simp] at hm';rw[kI l];have n:(h:R)<m*(2:R)^k:=(kI l).1 hk;nlinarith
          have bs:dist (bz h k j:R) s<δ:=by
           rw[lB,jL (by linarith)];have:m<δ:=by dsimp[m];linarith[j9 ε δ]
           linarith
          have hb:=ab bs;change β (toNNReal (bz h k j:R))<a∨b<β (toNNReal (bz h k j:R)) at hb;rwa[mi] at hb
       have x:(t k:R)<=(bz h k j:R):=by
        suffices bW h a b k β<=j by change(bW h a b k β:R)*(h:R)/(2:R)^k<=(j:R)*(h:R)/(2:R)^k;gcongr
        by_contra r;push Not at r;have i:=(ck h a b k β).2.2 j r;rcases w with heq | h1 | l
        · have:=(ck h a b k β).1;omega
        · linarith[i.1]
        · linarith[i.2]
       have bc:(bz h k j:R)<s+ε:=by
        have:m<ε:=by dsimp[m];linarith[kt ε δ]
        by_cases f:Nat.ceil (s/(h:R)*(2:R)^k)<=2^k
        · have e:j=Nat.ceil (s/(h:R)*(2:R)^k):=j2 f
          change(j:R)*(h:R)/(2:R)^k<s+ε
          rw[e]
          have q:(Nat.ceil (s/(h:R)*(2:R)^k):R)<s/(h:R)*(2:R)^k+1:=by
           rcases j7 hs0 with rfl | hsp
           · simp
           · exact p9 (by positivity)
          rw[kI l];have hm':=ps q g;rw[show(s/(h:R)*(2:R)^k+1)*(h:R)=s*(2:R)^k+(h:R) by field_simp] at hm';have n:(h:R)<m*(2:R)^k:=(kI l).1 hk;nlinarith
        · have e:j=2^k:=kC (nO f)
          change(j:R)*(h:R)/(2:R)^k<s+ε
          rw[e];push_cast;rw[mul_div_cancel_left₀ _ l.ne']
          have q:(2:R)^k<s/(h:R)*(2:R)^k+1:=by
           have h1:(2^k:ℕ)<Nat.ceil (s/(h:R)*(2:R)^k):=not_le.1 f;have c2:(2:R)^k+1<=(Nat.ceil (s/(h:R)*(2:R)^k):R):=by exact_mod_cast mh h1
           have cs:(Nat.ceil (s/(h:R)*(2:R)^k):R)<s/(h:R)*(2:R)^k+1:=by
            rcases j7 hs0 with rfl | hsp
            · simp at h1
            · exact p9 (by positivity)
           linarith
          have hm':=ps q g;rw[show(s/(h:R)*(2:R)^k+1)*(h:R)=s*(2:R)^k+(h:R) by field_simp] at hm';have n:(h:R)<m*(2:R)^k:=(kI l).1 hk;nlinarith
       exact((ciInf_le ⟨0,by rintro _ ⟨k,rfl⟩;exact(t k).2⟩ k).trans x).trans_lt bc
 · refine le_ciInf fun k=> ?_
   obtain⟨a1,hc,_⟩:=ck h a b k β;refine mu X ?_
   rcases hc with heq | h1 | l
   · left;change(bW h a b k β:R)*(h:R)/(2:R)^k=(h:R)
     rw[heq];push_cast;field_simp
   · right;refine⟨⟨(t k).2,?_⟩,inl (by rwa[mi])⟩
     change(bW h a b k β:R)*(h:R)/(2:R)^k<=(h:R)
     rw[lm (by positivity)];have:(bW h a b k β:R)<=(2:R)^k:=(by exact_mod_cast a1);nlinarith[nz h]
   · right;refine⟨⟨(t k).2,?_⟩,inr (by rwa[mi])⟩
     change(bW h a b k β:R)*(h:R)/(2:R)^k<=(h:R)
     rw[lm (by positivity)];have:(bW h a b k β:R)<=(2:R)^k:=(by exact_mod_cast a1);nlinarith[nz h]
lemma dI {h:K}{l r:R} (hl:0<l) (hr:0<r)
  {β:K->R} (c:Continuous β):
  let d:N->R:=fun m=>min l r/((m:R)+2)
  Tendsto (fun m:N=>dM h (-l+d m) (r-d m) β) atTop (𝓝 (cp h l r β)):=by
 intro d;have i:∀m,0<d m:=fun m=>r7 (nl hl hr) (by positivity);have e:Antitone d:=fun ab z q=>div_le_div_of_nonneg_left (nl hl hr).le (by positivity) (by gcongr)
 have p:Monotone (fun m=>dM h (-l+d m) (r-d m) β):=fun ab z q=>by
  rw[<-n7,(b6 c).2,(b6 c).2]
  refine ry ⟨0,fun s j=>by rcases j with rfl | ⟨hi,_⟩;exact h.2;exact hi.1⟩
   ⟨(h:R),k3 _ _⟩ fun s j=> ?_
  rcases j with rfl | ⟨hi,hhit⟩
  · exact k3 _ _
  · exact oq _ ⟨hi,hhit.imp (fun h1=>by linarith[e q])
     (fun h2=>by linarith[e q])⟩
 have g:∀m,dM h (-l+d m) (r-d m) β<=cp h l r β:=fun m=>by
  rw[<-n7,(b6 c).2]
  exact ry ⟨0,fun s j=>by rcases j with rfl | ⟨hi,_⟩;exact h.2;exact hi.1⟩
   ⟨(h:R),k3 _ _⟩ fun s j=>by
    rcases j with rfl | ⟨hi,hhit⟩
    · exact k3 _ _
    · exact oq _ ⟨hi,hhit.imp (fun h1=>by linarith[i m])
       (fun h2=>by linarith[i m])⟩
 have b3:(⨆ m:N,(dM h (-l+d m) (r-d m) β:R))=(cp h l r β:R):=by
  have w:BddAbove (range fun m:N=>(dM h (-l+d m) (r-d m) β:R)):=⟨(cp h l r β:R),by rintro _ ⟨m,rfl⟩;exact g m⟩
  refine k9 (sA fun m=>g m) ?_
  by_contra b5;push Not at b5;set v:=(⨆ m:N,(dM h (-l+d m) (r-d m) β:R));let a:R:=(v+(cp h l r β:R))/2;have a2:0<=v:=(dM h (-l+d 0) (r-d 0) β).2.trans (pp w 0);have o:a<(cp h l r β:R):=by dsimp[a];linarith
  have bc:v<a:=by dsimp[a];linarith
  have b:0<=a:=by dsimp[a];linarith
  have t:IsCompact (Icc (0:K) ⟨a,b⟩):=isCompact_Icc;have b2:(Icc (0:K) ⟨a,b⟩).Nonempty:=nonempty_Icc.2 (pZ)
  have X:∀u∈Icc (0:K) ⟨a,b⟩,-l<β u∧β u<r:=fun u hu=>by
   have y:u<cp h l r β:=kG hu.2 (Subtype.coe_lt_coe.1 o)
   have f:cp h l r β<=h:=aG (mu
     ⟨0,fun s j=>by rcases j with rfl | ⟨hi,_⟩;exact h.2;exact hi.1⟩ (k3 _ _))
   have cd:(u:R)∉insert (h:R)
     {s∈Icc (0:R) (h:R) | β (toNNReal s)<= -l∨r<=β (toNNReal s)}:=
    fun hm=>nk (Subtype.coe_lt_coe.2 y)
     (mu ⟨0,fun s j=>by rcases j with rfl | ⟨hi,_⟩;exact h.2;exact hi.1⟩ hm)
   have b1: ¬(β u<= -l∨r<=β u):=fun hc=>cd (oq _
    ⟨⟨u.2,(y.trans_le f).le⟩,by rwa[mi]⟩)
   push Not at b1;exact b1
  obtain⟨k,a1,hmin⟩:=t.exists_isMinOn b2 c.continuousOn;obtain⟨n,a0,b4⟩:=t.exists_isMaxOn b2 c.continuousOn;let δ:=min (β k+l) (r-β n);have cf:0<δ:=nl (by linarith[(X k a1).1]) (by linarith[(X n a0).2]);obtain⟨m,hm⟩:=m4 (min l r/δ);have ch:d m<δ:=by dsimp only[d];rw[kI (by positivity)];have:=(kI cf).1 hm;nlinarith
  have bb:a<=(dM h (-l+d m) (r-d m) β:R):=by
   rw[(b6 c).2];refine nI ⟨(h:R),k3 _ _⟩ fun s j=> ?_
   rcases j with rfl | ⟨⟨hs0,_⟩,hhit⟩
   · have f:(cp h l r β:R)<=(h:R):=mu
      ⟨0,fun s j=>by rcases j with rfl | ⟨hi,_⟩;exact h.2;exact hi.1⟩ (k3 _ _)
     linarith
   · by_contra bs;push Not at bs
     have x:toNNReal s∈Icc (0:K) ⟨a,b⟩:=⟨pZ,aG ((rO hs0).trans_le bs.le)⟩;rcases hhit with h1 | h2
     · have:β k<=β (toNNReal s):=hmin x
       have:δ<=β k+l:=kt _ _
       linarith
     · have:β (toNNReal s)<=β n:=b4 x
       have:δ<=r-β n:=j9 _ _
       linarith
  linarith[pp w m]
 refine NNReal.tendsto_coe.1 ?_;rw[<-b3]
 exact tendsto_atTop_ciSup (fun ab z q=>Subtype.coe_le_coe.2 (p q))
  ⟨(cp h l r β:R),by rintro _ ⟨m,rfl⟩;exact g m⟩
lemma f7 {x:Type*}[aa x]{P:aj x}
  [ah P] {B:K->x->R} (hB:IsBrownianReal B P)
  (d:∀c,Continuous (fun t=>B t c)) (h0:∀c,B 0 c=0)
  (hm:∀t,af (B t))
  (o:∀a≥0,(aR).real (Ici a)<=exp (-a^2/2))
  (h:K) {l r:R} (hl:0<l) (hr:0<r):
  let τ:x->K:=fun c=>cp h l r (fun t=>B t c)
  af τ∧af (fun c=>B (τ c) c)∧(∫c,B (τ c) c∂P=0)∧(∫c,(B (τ c) c)^2∂P<=(h:R)):=by
 intro τ;have g:=gS hB d hm h o
 have j:∀a b,af (fun c=>dM h a b (fun t=>B t c)):=fun a b=>l1
   (fun k=>((qd:af (bz h k)).comp ((ew h a b k).comp
    (aN _ hm))))
   (tendsto_pi_nhds.2 fun c=>(b6 (d c)).1)
 have e:∀n:x->K,af n->af (fun c=>B (n c) c):=fun n bb=>by
  let y:N->x->R:=fun k c=>B ⟨(floor ((n c:R)*(2:R)^k):R)/(2:R)^k,
   by positivity⟩ c
  have bc:∀k,af (y k):=fun k=>by let a1:x->N:=fun c=>floor ((n c:R)*(2:R)^k);have a2:af a1:=av ((measurable_subtype_coe.comp bb).mul_const _);have ab:af (fun c=>(a1 c,c)):=a2.prodMk aJ;have bs:af (fun p:N×x=>B ⟨(p.1:R)/(2:R)^k,by positivity⟩ p.2):=ms fun r=>hm ⟨(r:R)/(2:R)^k,by positivity⟩;exact bs.comp ab
  refine l1 bc (tendsto_pi_nhds.2 fun c=> ?_)
  refine(d c).continuousAt.tendsto.comp ?_
  refine NNReal.tendsto_coe.1 ?_
  rw[<-rD]
  refine squeeze_zero_norm (f:=fun k:N=>(floor ((n c:R)*(2:R)^k):R)/(2:R)^k-(n c:R)) (fun k=> ?_)
   (tendsto_inv_atTop_zero.comp (qp (by norm_num:(1:R)<2)):Tendsto (fun k:N=>((2:R)^k)⁻¹) atTop (𝓝 0))
  have h2:(0:R)<(2:R)^k:=(by positivity);have h1:=kD (show 0<=(n c:R)*(2:R)^k by positivity);have b3:=jM ((n c:R)*(2:R)^k);change |(floor ((n c:R)*(2:R)^k):R)/(2:R)^k-(n c:R)| <=((2:R)^k)⁻¹;have b4:(floor ((n c:R)*(2:R)^k):R)/(2:R)^k<=(n c:R):=(lm h2).2 h1;have b2:(n c:R)-1/(2:R)^k<=(floor ((n c:R)*(2:R)^k):R)/(2:R)^k:=by have:=j6 (show(n c:R)*(2:R)^k-1<=(floor ((n c:R)*(2:R)^k):R) by linarith) h2.le;rwa[sub_div,rS _ h2.ne'] at this
  rw[rx,abs_le];exact⟨by linarith,by linarith[r7 (oa:(0:R)<1) h2]⟩
 have i:∀a b,(∫c,B (dM h a b (fun t=>B t c)) c∂P=0)∧(∫c,(B (dM h a b (fun t=>B t c)) c)^2∂P<=(h:R)):=fun a b=>by
  let fk:N->x->R:=fun k c=>B (bz h k (bW h a b k (fun t=>B t c))) c
  have v:∀k,af (fk k):=fun k=>e _ ((qd:af (bz h k)).comp ((ew h a b k).comp
    (aN _ hm)))
  have q:∀k c,|fk k c| <=cL h (fun t=>B t c):=fun k c=>di (d c) (aG (by
    change(bW h a b k (fun t=>B t c):R)*(h:R)/(2:R)^k<=(h:R)
    rw[lm (by positivity)];have:(bW h a b k (fun t=>B t c):R)<=(2:R)^k:=by exact_mod_cast (ck h a b k _).1
    nlinarith[nz h]))
  have u:∀c,Tendsto (fun k=>fk k c) atTop
    (𝓝 (B (dM h a b (fun t=>B t c)) c)):=fun c=>
   (d c).continuousAt.tendsto.comp (b6 (d c)).1
  have a0:Tendsto (fun k=>∫c,fk k c∂P) atTop
    (𝓝 (∫c,B (dM h a b (fun t=>B t c)) c∂P)):=
   ko _ (fun k=>(v k).aestronglyMeasurable)
    g.2 (fun k=>aH _ fun c=>by rw[js];exact q k c)
    (aH _ u)
  have X:Tendsto (fun k=>∫c,(fk k c)^2∂P) atTop
    (𝓝 (∫c,(B (dM h a b (fun t=>B t c)) c)^2∂P)):=
   ko _
    (fun k=>((v k).pow_const 2).aestronglyMeasurable) g.1
    (fun k=>aH _ fun c=>by
     rw[kd (k4 _),<-sq_abs]
     exact n0 (kh _) (q k c) 2)
    (aH _ fun c=>(u c).pow 2)
  exact⟨nR a0 (tendsto_const_nhds.congr fun k=>(f5 hB hm h a b k).1.symm),qg X (aq fun k=>(f5 hB hm h a b k).2)⟩
 let ε:N->R:=fun m=>min l r/((m:R)+2);let n:N->x->K:=fun m c=>dM h (-l+ε m) (r-ε m) (fun t=>B t c)
 have z:af τ:=l1 (fun m=>j _ _)
   (tendsto_pi_nhds.2 fun c=>dI hl hr (d c))
 have w:∀m c,|B (n m c) c| <=cL h (fun t=>B t c):=fun m c=>di (d c) (by
   have h1:n m c<=τ c:=by
    rw[<-n7,(b6 (d c)).2]
    exact ry ⟨0,fun s hs=>by rcases hs with rfl | ⟨hi,_⟩;exact h.2;exact hi.1⟩
     ⟨(h:R),k3 _ _⟩ fun s hs=>by
      rcases hs with rfl | ⟨hi,hhit⟩
      · exact k3 _ _
      · have b1:0<ε m:=r7 (nl hl hr) (by positivity)
        exact oq _ ⟨hi,hhit.imp (fun a=>by linarith) (fun a=>by linarith)⟩
   exact h1.trans (gw hl hr (d c) (h0 c)).1)
 have a0:Tendsto (fun m=>∫c,B (n m c) c∂P) atTop (𝓝 (∫c,B (τ c) c∂P)):=ko _
   (fun m=>(e _ (j _ _)).aestronglyMeasurable) g.2
   (fun m=>aH _ fun c=>by rw[js];exact w m c)
   (aH _ fun c=>(d c).continuousAt.tendsto.comp
    (dI hl hr (d c)))
 have X:Tendsto (fun m=>∫c,(B (n m c) c)^2∂P) atTop (𝓝 (∫c,(B (τ c) c)^2∂P)):=ko _
   (fun m=>((e _ (j _ _)).pow_const 2).aestronglyMeasurable) g.1
   (fun m=>aH _ fun c=>by
    rw[kd (k4 _),<-sq_abs]
    exact n0 (kh _) (w m c) 2)
   (aH _ fun c=>((d c).continuousAt.tendsto.comp
    (dI hl hr (d c))).pow 2)
 exact⟨z,e _ z,nR a0 (tendsto_const_nhds.congr fun m=>(i _ _).1.symm),qg X (aq fun m=>(i _ _).2)⟩
lemma gl {Ω:Type*}[aa Ω]{P:aj Ω}
  [ah P] {B:K->Ω->R} (hB:IsBrownianReal B P)
  (m:∀d,Continuous (fun t=>B t d)) (h0:∀d,B 0 d=0)
  (hm:∀t,af (B t))
  (i:∀a≥0,(aR).real (Ici a)<=exp (-a^2/2))
  {g:R->R} (hg:ContDiff R 2 g) {j f:R} (fa:0<=j) (cd:∀z,|g z| <=j)
  (p:0<=f)
  (e2:∀z,|deriv (deriv g) z| <=f) {l r:R} (hl:0<l) (hr:0<r):
  (∀h:K,
   |∫d,(g (B (cp h l r (fun t=>B t d)) d)-g 0)∂P| <=f*(h:R))∧
  Tendsto (fun h:R=>h⁻¹*∫d,(g (B (cp (toNNReal h) l r (fun t=>B t d)) d)-g 0)∂P)
   (𝓝[>] 0) (𝓝 ((1/2:R)*deriv (deriv g) 0)):=by
 have bc:am g:=hg.differentiable (by norm_num);have c1:am (deriv g):=((contDiff_succ_iff_deriv.1 hg).2.2).differentiable mW
 have X:∀z:R,|g z-g 0-deriv g 0*z| <=f*z^2:=fun z=>by
  have cl:∀u,|deriv g u-deriv g 0| <=f* |u| :=fun u=>by
   rcases qH 0 u with n | n
   · have k:=kn (fun x _=>c1 x)
      (fun x _=>by rw[js];exact e2 x) (ow 0 u)
      (left_mem_Icc.2 n) (right_mem_Icc.2 n)
     simpa[Real.norm_eq_abs,abs_of_nonneg n] using k
   · have k:=kn (fun x _=>c1 x)
      (fun x _=>by rw[js];exact e2 x) (ow u 0)
      (right_mem_Icc.2 n) (left_mem_Icc.2 n)
     simpa[Real.norm_eq_abs,abs_sub_comm,abs_of_nonpos n] using k
  let φ:R->R:=fun u=>g u-g 0-deriv g 0*u;have q:∀u,HasDerivAt φ (deriv g u-deriv g 0) u:=fun u=>((bc u).hasDerivAt.sub_const (g 0)).sub (((pU u).const_mul (deriv g 0)).congr_deriv (kJ _));rcases qH 0 z with hz | hz
  · have k:=kn (fun x _=>(q x).differentiableAt)
     (s:=Icc 0 z)
     (fun x hx=>by
      rw[(q x).deriv,js]
      exact(cl x).trans (ju
       (by rw[jL hx.1];exact hx.2) p))
     (ow 0 z) (left_mem_Icc.2 hz) (right_mem_Icc.2 hz)
    have a1:φ 0=0:=(by simp[φ]);rw[a1,kv,kv,js,js,jL hz] at k;dsimp only[φ] at k;exact k.trans_eq (by ring)
  · have k:=kn (fun x _=>(q x).differentiableAt)
     (s:=Icc z 0)
     (fun x hx=>by
      rw[(q x).deriv,js]
      exact(cl x).trans (ju
       (by rw[ly hx.2];exact neg_le_neg hx.1) p))
     (ow z 0) (right_mem_Icc.2 hz) (left_mem_Icc.2 hz)
    have a1:φ 0=0:=(by simp[φ]);rw[a1,js,js,kv,kv,ly hz] at k;refine k.trans (le_of_eq ?_);ring
 have dl:∀ε>0,∃η>0,∀z,|z| <η->
   |g z-g 0-deriv g 0*z-(1/2:R)*deriv (deriv g) 0*z^2| <=ε*z^2:=by
  intro ε ab;have fn:ContinuousAt (deriv (deriv g)) 0:=(contDiff_succ_iff_deriv.1 (show ContDiff R (0+1) (deriv g) from(contDiff_succ_iff_deriv.1 hg).2.2)).2.2.continuous.continuousAt;rcases Metric.continuousAt_iff.1 fn ε ab with⟨η,d0,b1⟩;refine⟨η,d0,fun z hz=> ?_⟩
  let ψ:R->R:=fun u=>g u-g 0-deriv g 0*u-(1/2:R)*deriv (deriv g) 0*u^2
  have y:∀u,HasDerivAt ψ (deriv g u-deriv g 0-deriv (deriv g) 0*u) u:=fun u=>by
   have hp:HasDerivAt (fun w:R=>(1/2:R)*deriv (deriv g) 0*w^2)
     (deriv (deriv g) 0*u) u:=by
    simpa using(((oe 2 u).const_mul ((1/2:R)*deriv (deriv g) 0)).congr_deriv
     (by ring))
   exact(((bc u).hasDerivAt.sub_const (g 0)).sub
    (((pU u).const_mul (deriv g 0)).congr_deriv (by simp))).sub hp
  have a2:∀u,|u| <η-> |deriv g u-deriv g 0-deriv (deriv g) 0*u| <=ε* |u| :=by
   intro u n;let κ:R->R:=fun w=>deriv g w-deriv g 0-deriv (deriv g) 0*w
   have b4:∀w,HasDerivAt κ (deriv (deriv g) w-deriv (deriv g) 0) w:=fun w=>((c1 w).hasDerivAt.sub_const _).sub
     (((pU w).const_mul _).congr_deriv (by simp))
   have cs:κ 0=0:=(by simp[κ]);rcases qH 0 u with hu0 | hu0
   · have k:=kn (fun w _=>(b4 w).differentiableAt)
      (s:=Icc 0 u) (fun w hw=>by
       rw[(b4 w).deriv,js]
       exact(b1 (by
               rw[lB,kv,jL hw.1]
               exact hw.2.trans_lt (by rwa[jL hu0] at n))).le)
      (ow 0 u) (left_mem_Icc.2 hu0) (right_mem_Icc.2 hu0)
     simpa[κ,cs,Real.norm_eq_abs,abs_of_nonneg hu0] using k
   · have k:=kn (fun w _=>(b4 w).differentiableAt)
      (s:=Icc u 0) (fun w hw=>by
       rw[(b4 w).deriv,js]
       refine(b1 (by
                rw[lB,kv,ly hw.2];have: -u<η:=by rwa[ly hu0] at n
                linarith[hw.1])).le)
      (ow u 0) (right_mem_Icc.2 hu0) (left_mem_Icc.2 hu0)
     simpa[κ,cs,Real.norm_eq_abs,abs_of_nonpos hu0] using k
  have cf:ψ 0=0:=(by simp[ψ]);rcases qH 0 z with hz0 | hz0
  · have k:=kn (fun u _=>(y u).differentiableAt)
     (s:=Icc 0 z) (fun u n=>by
      rw[(y u).deriv,js];have bb: |u| <η:=by rw[jL n.1];exact n.2.trans_lt (by rwa[jL hz0] at hz)
      exact(a2 u bb).trans (ju
       (by rw[jL n.1];exact n.2) ab.le))
     (ow 0 z) (left_mem_Icc.2 hz0) (right_mem_Icc.2 hz0)
    rw[cf,kv,kv,js,js,jL hz0] at k;simpa only[ψ,sq,lE] using k
  · have k:=kn (fun u _=>(y u).differentiableAt)
     (s:=Icc z 0) (fun u n=>by
      rw[(y u).deriv,js];have: -z<η:=(by rwa[ly hz0] at hz);have bb: |u| <η:=by rw[ly n.2];linarith[n.1]
      exact(a2 u bb).trans (ju
       (by rw[ly n.2];exact neg_le_neg n.1) ab.le))
     (ow z 0) (right_mem_Icc.2 hz0) (left_mem_Icc.2 hz0)
    rw[cf,js,js,kv,kv,ly hz0] at k;exact k.trans (le_of_eq (by ring))
 have b3:∀h:K,
   |∫d,(g (B (cp h l r (fun t=>B t d)) d)-g 0)∂P| <=f*(h:R):=fun h=>by
  obtain⟨_,a0,fk,fg⟩:=f7 hB m h0 hm i h hl hr;let c:Ω->R:=fun d=>B (cp h l r (fun t=>B t d)) d;have ch:∀d,|c d| <=max l r:=fun d=>by obtain⟨_,k,h2,_,_⟩:=gw hl hr (m d) (h0 d);rw[abs_le];exact⟨by linarith[kr l r],by linarith[kZ l r]⟩
  have b2:Integrable c P:=jO a0.aestronglyMeasurable (max l r)
   (aH _ fun d=>by rw[js];exact ch d)
  have bs:Integrable (fun d=>(c d)^2) P:=jO (a0.pow_const 2).aestronglyMeasurable ((max l r)^2)
    (aH _ fun d=>by
     rw[kd (k4 _),<-sq_abs]
     exact n0 (kh _) (ch d) 2)
  have b5:Integrable (fun d=>g (c d)-g 0) P:=by
   refine Integrable.mono' ((b2.const_mul |deriv g 0|).add (bs.const_mul f)|>.congr
     (aH _ fun _=>rfl)|>fun _=>
     ((b2.norm.const_mul |deriv g 0|).add (bs.const_mul f)))
    ((bc.continuous.measurable.comp a0).sub aI).aestronglyMeasurable
    (aH _ fun d=> ?_)
   rw[js];have f2:=X (c d)
   have: |g (c d)-g 0| <= |deriv g 0*c d| + |g (c d)-g 0-deriv g 0*c d| :=by
    calc |g (c d)-g 0| = |deriv g 0*c d+(g (c d)-g 0-deriv g 0*c d)| :=by ring_nf
      _<=_:=lZ _ _
   rw[lC] at this;change |g (c d)-g 0| <= |deriv g 0| *‖c d‖+f*(c d)^2;rw[js];linarith
  have fs:∫d,(g (c d)-g 0)∂P=∫d,(g (c d)-g 0-deriv g 0*c d)∂P:=(by rw[k8 b5 (b2.const_mul _),kj,fk,kW,kv]);rw[fs]
  calc |∫d,(g (c d)-g 0-deriv g 0*c d)∂P|
      <=∫d,|g (c d)-g 0-deriv g 0*c d| ∂P:=rh
    _<=∫d,f*(c d)^2∂P:=
        qh (b5.sub (b2.const_mul _)).abs (bs.const_mul f) fun d=>X (c d)
    _=f*∫d,(c d)^2∂P:=kj _ _
    _<=f*(h:R):=ju fg p
 refine⟨b3,?_⟩
 have o:Tendsto (fun h:R=>h⁻¹*∫d,(g (B (toNNReal h) d)-g 0)∂P)
   (𝓝[>] 0) (𝓝 ((1/2:R)*deriv (deriv g) 0)):=by
  let γ:=aR;have ei:Integrable id γ:=(pN 1).integrable ka;have ej:Integrable (fun z:R=>z^2) γ:=(pN 2).integrable_sq
  have e3:∀ᶠ h:R in 𝓝[>] 0,h⁻¹*∫d,(g (B (toNNReal h) d)-g 0)∂P=∫z,h⁻¹*(g (sqrt h*z)-g 0-deriv g 0*(sqrt h*z))∂γ:=by
   filter_upwards[nS] with h (hh:0<h)
   have e1:γ.map (sqrt h* ·)=P.map (B (toNNReal h)):=by rw[(hB.toIsPreBrownianReal.hasLaw_eval _).map_eq,mJ,kW];congr 1;ext;simp[Real.sq_sqrt hh.le,hh.le]
   have b5:Integrable (fun z=>g (sqrt h*z)-g 0) γ:=((ei.norm.const_mul (|deriv g 0| *sqrt h)).add (ej.const_mul (f*h))).mono' (by fun_prop)
     (aH _ fun z=>by
      have hr:=X (sqrt h*z);rw[qI,n5 hh.le] at hr;have ht: |g (sqrt h*z)-g 0| <= |deriv g 0| *sqrt h* |z| + |g (sqrt h*z)-g 0-deriv g 0*(sqrt h*z)| :=by have h0:=lZ (deriv g 0*(sqrt h*z)) (g (sqrt h*z)-g 0-deriv g 0*(sqrt h*z));rw[show deriv g 0*(sqrt h*z)+(g (sqrt h*z)-g 0-deriv g 0*(sqrt h*z))=g (sqrt h*z)-g 0 by ring,lC,lC,jL (Real.sqrt_nonneg h),<-lE] at h0;exact h0
      rw[js];change |g (sqrt h*z)-g 0| <=(|deriv g 0| *sqrt h)*‖z‖+(f*h)*z^2
      rw[js];nlinarith)
   have fE:Integrable (fun z=>deriv g 0*(sqrt h*z)) γ:=(ei.const_mul (deriv g 0*sqrt h)).congr (aH _ fun z=>by dsimp;ring)
   have dr:Continuous (fun x=>g x-g 0):=bc.continuous.sub aO;have c0:=k8 b5 fE;rw[show∫z,deriv g 0*(sqrt h*z)∂γ=0 by simp_rw[<-lE];rw[kj,mZ,kW],kv] at c0
   rw[show(∫d,(g (B (toNNReal h) d)-g 0)∂P)=∫z,(g (sqrt h*z)-g 0)∂γ from
     (kQ (hm _).aemeasurable dr.aestronglyMeasurable).symm.trans
      (e1▸kQ (by fun_prop) dr.aestronglyMeasurable),<-c0,<-kj]
  have hv:∫z:R,z^2∂γ=1:=by
   have h:Var[id;γ]=((1:K):R):=mf
   rw[sC aemeasurable_id,show∫x:R,id x∂γ=0 from mZ] at h;simpa using h
  rw[show(1/2:R)*deriv (deriv g) 0=∫z,(1/2:R)*deriv (deriv g) 0*z^2∂γ by rw[kj,hv,kJ]]
  refine Tendsto.congr' (e3.mono fun _ e=>e.symm) <| oZ (fun z=>f*z^2)
   (aq fun _=>by fun_prop)
   (lN nS fun h (hh:0<h)=>aH _ fun z=>by
    have hr:=X (sqrt h*z);rw[qI,n5 hh.le] at hr;rw[js,lC,ld (inv_pos.2 hh)]
    exact(ju hr (aD hh.le)).trans_eq (by field_simp))
   (ej.const_mul f) (aH _ fun z=>Metric.tendsto_nhds.2 fun ε ab=> ?_)
  by_cases hz:z=0
  · exact lN nS fun _ _=>by simpa[hz] using ab
  · obtain⟨η,d0,ft⟩:=dl (ε/(2*z^2)) (by positivity)
    filter_upwards[Ioo_mem_nhdsGT (show 0<(η/ |z|)^2 by positivity)] with h ⟨hh0,hh2⟩
    have k:=ft (sqrt h*z) (by
     rw[lC,ld (Real.sqrt_pos.2 hh0)]
     exact(ph (abs_pos.2 hz)).1 ((Real.sqrt_lt_sqrt hh0.le hh2).trans_eq (Real.sqrt_sq (by positivity))))
    have f1:=hh0.ne'
    rw[lB,show h⁻¹*(g (sqrt h*z)-g 0-deriv g 0*(sqrt h*z)) -
      (1/2:R)*deriv (deriv g) 0*z^2=h⁻¹*(g (sqrt h*z)-g 0 -
      deriv g 0*(sqrt h*z)-(1/2:R)*deriv (deriv g) 0*(sqrt h*z)^2) by
     rw[qI,n5 hh0.le];field_simp,lC,ld (inv_pos.2 hh0)]
    exact((ju k (aD hh0.le)).trans_eq
     (by rw[qI,n5 hh0.le];field_simp)).trans_lt (half_lt_self ab)
 let δ:=min l r;have fm:0<δ:=nl hl hr
 suffices hd:Tendsto (fun h:R=>h⁻¹*(∫d,(g (B (cp (toNNReal h) l r (B · d)) d)-g 0)∂P -
   ∫d,(g (B (toNNReal h) d)-g 0)∂P)) (𝓝[>] 0) (𝓝 0) by simpa[mul_sub] using o.add hd
 refine oT (a:=fun h:R=>64*j/δ^4*h)
  (lN nS fun h (hh:0<h)=> ?_)
  (by have ht:Tendsto (fun h:R=>h) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id;simpa only[kW] using ht.const_mul (64*j/δ^4))
 obtain⟨_,a0,_,_⟩:=f7 hB m h0 hm i (toNNReal h) hl hr;let b:Set Ω:={d | δ<=cL (toNNReal h) (B · d)};have e0:ag b:=jz aI ((e5 _).comp (aN _ hm))
 have v:∀{Y:Ω->R},af Y->Integrable (fun d=>g (Y d)-g 0) P:=fun {Y} hmY=>jO ((bc.continuous.measurable.comp hmY).sub aI).aestronglyMeasurable (2*j)
   (aH _ fun d=>by rw[js];linarith[mB (g (Y d)) (g 0),cd (Y d),cd 0])
 have k:=(abs_integral_le_integral_abs.trans (qh ((v a0).sub (v (hm (toNNReal h)))).abs
  (((aQ (1:R)).indicator e0).const_mul (2*j)) fun d=>show |(g (B (cp (toNNReal h) l r (B · d)) d)-g 0)-(g (B (toNNReal h) d)-g 0)| <=2*j*b.indicator 1 d by
   by_cases c2:d∈b
   · rw[jF c2,Pi.one_apply,kJ,pj]
     linarith[mB (g (B (cp (toNNReal h) l r (B · d)) d)) (g (B (toNNReal h) d)),cd (B (cp (toNNReal h) l r (B · d)) d),cd (B (toNNReal h) d)]
   · rw[jB c2,kW,f6 (m d) (not_le.1 c2),l0,nT])).trans
  (show _<=2*j*(4*exp (-δ^2/(2*h))) by
    rw[kj,show(∫d,b.indicator (fun _=>(1:R)) d∂P)=P.real b from r8 e0]
    exact ju (by simpa only[jE h hh.le] using gL hB m hm (toNNReal h) (Real.toNNReal_pos.2 hh) fm i) (by positivity))
 let x:=δ^2/(2*h);have ht:=mQ (show 0<=x by positivity) 3;simp only[ku,ot,factorial] at ht;push_cast at ht;have hx:0<x:=by positivity
 have fc:exp (-δ^2/(2*h))<=2/x^2:=by rw[show -δ^2/(2*h)= -x by dsimp[x];ring,pw,rx,o5 (jA _) (by positivity)];linarith
 rw[js,lC,ld (inv_pos.2 hh),<-k8 (v a0) (v (hm _))];have h8:2*j*(4*exp (-δ^2/(2*h)))<=8*j*(2/x^2):=by linarith[ju fc (show 0<=8*j by positivity)]
 exact(ju (k.trans h8) (aD hh.le)).trans_eq (by dsimp only[x];field_simp;ring)
end N3
namespace N4
def dw (S x:R):R:=if S<=0 then 0
 else
  let y:=x-2*S*(Int.floor (x/(2*S)):R)
  if y<=S then y else 2*S-y
def bG (sv:R×R):R×R:=(dw sv.1 sv.2,sv.1-dw sv.1 sv.2)
def cm (l r:R)(b:Bool):R×R:=(l+r,if b then l else l+2*r)
def a8 (sv:R×R):R×R:=if sv.1<=0 then(0,0)
 else(sv.1,sv.2-2*sv.1*(Int.floor (sv.2/(2*sv.1)):R))
lemma g0 {S:R} (d:0<=S) (x:R):0<=dw S x∧dw S x<=S:=by
 unfold dw;rcases j7 d with rfl | hSp
 · simp
 · rw[jD (not_le.2 hSp)];dsimp only
   have a:0<2*S:=(by linarith);have c:=ju (nJ (x/(2*S))) a.le;have b:=pE (lU (x/(2*S))) a;rw[nC _ a.ne'] at c b;split_ifs with hy<;>constructor<;>linarith
lemma gn {S x:R} (b:0<=x) (a:x<=S):dw S x=x:=by
 unfold dw;rcases j7 (b.trans a) with hS0 | hSp
 · rw[jC hS0.symm.le];linarith
 · rw[jD (not_le.2 hSp)];dsimp only
   have hfl:Int.floor (x/(2*S))=0:=Int.floor_eq_iff.2 ⟨by push_cast;positivity,by push_cast;rw[kI (by linarith)];linarith⟩
   rw[hfl,oy,kW,kv,jC a]
lemma fi {S x:R} (a:S<=x) (b:x<=2*S):dw S x=2*S-x:=by
 unfold dw;rcases j7 (show 0<=S by linarith) with hS0 | hSp
 · rw[jC hS0.symm.le];linarith
 · rw[jD (not_le.2 hSp)];dsimp only
   rcases j7 b with rfl | hlt
   · rw[div_self (by linarith),Int.floor_one,Int.cast_one,kJ,l0,jC (by linarith)]
   · have c:0<=x:=hSp.le.trans a
     have hfl:Int.floor (x/(2*S))=0:=Int.floor_eq_iff.2 ⟨by push_cast;positivity,by push_cast;rw[ns];exact(ov (by linarith)).2 hlt⟩
     rw[hfl,oy,kW,kv];split_ifs with h<;>linarith
lemma eW (S x:R)(k:Z):dw S (x+2*S*(k:R))=dw S x:=by
 unfold dw;by_cases a:S<=0
 · simp[a]
 · push Not at a
   have c:(2*S)≠0:=(by linarith);rw[jD (not_le.2 a),jD (not_le.2 a)];dsimp only;have b:(x+2*S*(k:R))/(2*S)=x/(2*S)+(k:R):=(by field_simp);have d:x+2*S*(k:R)-2*S*(Int.floor ((x+2*S*(k:R))/(2*S)):R)=x-2*S*(Int.floor (x/(2*S)):R):=by rw[b,pM];push_cast;ring
   rw[d]
lemma jd (S e d:R): |dw S e-dw S d| <= |e-d| :=by
 by_cases r:S<=0
 · simp[dw,r]
 · push Not at r
   have i:0<2*S:=by linarith
   have g:∀x,dw S x=sInf ((fun k:Z=> |x-2*S*(k:R)|) '' univ):=fun x=>by
    let c:=Int.floor (x/(2*S));let y:=x-2*S*(c:R);have p:0<=y:=by have:=ju (nJ (x/(2*S))) i.le;rw[nC _ i.ne'] at this;dsimp[y,c];linarith
    have t:y<2*S:=by have:=pE (lU (x/(2*S))) i;rw[nC _ i.ne'] at this;dsimp[y,c];linarith
    have o:dw S x=if y<=S then y else 2*S-y:=by unfold dw;rw[jD (not_le.2 r)]
    rw[o];have f:BddBelow ((fun k:Z=> |x-2*S*(k:R)|) '' univ):=⟨0,by rintro _ ⟨k,-,rfl⟩;exact kh _⟩
    refine k9 ?_ ?_
    · refine nI ⟨_,⟨0,lQ _,rfl⟩⟩ ?_
      rintro _ ⟨k,-,rfl⟩
      have n:x-2*S*(k:R)=y-2*S*((k-c:Z):R):=by dsimp[y];push_cast;ring
      dsimp only;rw[n];set m:Z:=k-c;by_cases j:m<=0
      · have hm':(m:R)<=0:=Int.cast_nonpos.2 j
        have u:y<=y-2*S*(m:R):=(by nlinarith);rw[jL (by linarith)];split_ifs<;>linarith
      · have v:(1:R)<=(m:R):=by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 j)
        have s:y-2*S*(m:R)<=y-2*S:=(by nlinarith);rw[ly (by linarith)];split_ifs<;>linarith
    · split_ifs with z
      · refine(mu f ⟨c,lQ _,rfl⟩).trans_eq ?_
        exact jL p
      · refine(mu f ⟨c+1,lQ _,rfl⟩).trans_eq ?_
        have:x-2*S*((c+1:Z):R)= -(2*S-y):=by dsimp[y];push_cast;ring
        dsimp only;rw[this,p6,jL (by linarith)]
   have l:∀a b,dw S a-dw S b<= |a-b| :=fun a b=>by
    rw[g a,g b,sub_le_iff_le_add,od];have f:BddBelow ((fun k:Z=> |a-2*S*(k:R)|) '' univ):=⟨0,by rintro _ ⟨k,-,rfl⟩;exact kh _⟩
    have q:((fun k:Z=> |b-2*S*(k:R)|) '' univ).Nonempty:=⟨_,⟨0,lQ _,rfl⟩⟩;suffices sInf ((fun k:Z=> |a-2*S*(k:R)|) '' univ)- |a-b| <=sInf ((fun k:Z=> |b-2*S*(k:R)|) '' univ) by linarith
    refine nI q ?_
    rintro _ ⟨k,-,rfl⟩
    have X:sInf ((fun k:Z=> |a-2*S*(k:R)|) '' univ)<= |a-2*S*(k:R)| :=mu f ⟨k,lQ _,rfl⟩;have w: |a-2*S*(k:R)| <= |a-b| + |b-2*S*(k:R)| :=(by simpa using abs_sub_le a b (2*S*(k:R)));linarith
   exact abs_le.2 ⟨by linarith[l d e,r5 e d],l e d⟩
lemma fO:ContinuousOn (fun p:R×R=>dw p.1 p.2) {p | 0<=p.1}:=by
 intro⟨c,d⟩ (g:0<=c);refine Metric.continuousWithinAt_iff.2 fun s n=> ?_
 rcases j7 g with hS0 | hSp
 · refine⟨s,n,fun p (l:0<=p.1) j=> ?_⟩
   have v:dw c d=0:=by rw[<-hS0];simp[dw]
   obtain⟨t,u⟩:=g0 l p.2;rw[v,lB,kv,jL t];have m: |p.1-c| <s:=(kr _ _).trans_lt j;rw[<-hS0,kv,jL l] at m;exact u.trans_lt m
 ·
   have f:∀S>0,∀x,dw S x=S*dw 1 (x/S):=fun S l x=>by
    unfold dw;rw[jD (not_le.2 l),jD (by norm_num: ¬(1:R)<=0)];dsimp only;have j:x/(2*S)=(x/S)/(2*1):=(by field_simp);rw[j];set k:=Int.floor (x/S/(2*1));have e:(x-2*S*(k:R)<=S)↔(x/S-2*1*(k:R)<=1):=(by rw[<-l9 l,sub_div,show 2*S*(k:R)/S=2*1*(k:R) by field_simp]);by_cases i:x/S-2*1*(k:R)<=1
    · rw[jC (e.2 i),jC i];field_simp
    · rw[jD (mt e.1 i),jD i];field_simp
   have i:ContinuousAt (fun p:R×R=>p.1*dw 1 (p.2/p.1)) (c,d):=by
    have o:Continuous (dw 1):=(LipschitzWith.of_dist_le_mul (K:=1) fun a b=>by
      simpa[Real.dist_eq] using jd 1 a b).continuous
    exact continuousAt_fst.mul
     ((o.continuousAt.comp (continuousAt_snd.div continuousAt_fst hSp.ne')))
   have q:ContinuousAt (fun p:R×R=>dw p.1 p.2) (c,d):=i.congr (by
     filter_upwards[(continuous_fst.continuousAt (x:=(c,d))).eventually
      (ng hSp)] with p y
     exact(f p.1 y p.2).symm)
   exact Metric.continuousAt_iff.1 q s n|>fun⟨w,r,hb⟩=>⟨w,r,fun p _ j=>hb j⟩
lemma eX:af (fun p:R×R=>dw p.1 p.2):=by
 unfold dw;refine j4 (jz aK aI) aI ?_
 have hfl:af (fun p:R×R=>(Int.floor (p.2/(2*p.1)):R)):=(j8 fun k:Z=>(k:R)).comp
   (Int.measurable_floor.comp (measurable_snd.div (measurable_fst.const_mul 2)))
 have a:af (fun p:R×R=>p.2-2*p.1*(Int.floor (p.2/(2*p.1)):R)):=measurable_snd.sub ((measurable_fst.const_mul 2).mul hfl)
 exact j4 (jz a aK) a
  ((measurable_fst.const_mul 2).sub a)
lemma dW {sv:R×R} (c:0<=sv.1):0<=(bG sv).1∧0<=(bG sv).2∧(bG sv).1+(bG sv).2=sv.1:=by obtain⟨a,b⟩:=g0 c sv.2;exact⟨a,aC b,by simp[bG]⟩
lemma cv {l r:R} (c:0<=l) (d:0<=r) (b:Bool):bG (cm l r b)=(l,r):=by
 unfold bG cm;dsimp only;cases b
 · simp only[mH,↓reduceIte]
   have a:dw (l+r) (l+2*r)=l:=by rw[fi (by linarith) (by linarith)];ring
   rw[a];ext<;>ring
 · simp only[↓reduceIte];rw[gn c (by linarith),mv]
lemma en {sv:R×R} (a:0<=sv.1):bG (a8 sv)=bG sv:=by
 unfold a8;by_cases b:sv.1<=0
 · have he:sv.1=0:=k9 b a
   unfold bG dw;simp[he]
 · rw[jD b];unfold bG;dsimp only
   have:=eW sv.1 sv.2 (-Int.floor (sv.2/(2*sv.1)));push_cast at this;rw[show sv.2-2*sv.1*(Int.floor (sv.2/(2*sv.1)):R)=sv.2+2*sv.1* -(Int.floor (sv.2/(2*sv.1)):R) by ring,this]
lemma gx (sv:R×R)(a:R):a8 ((a8 sv).1,(a8 sv).2+a)=a8 (sv.1,sv.2+a):=by
 unfold a8;by_cases b:sv.1<=0
 · simp[b]
 · push Not at b
   have d:(2*sv.1)≠0:=(by linarith);simp only[not_le.2 b,↓reduceIte];ext;· rfl
   dsimp only;set k:=Int.floor (sv.2/(2*sv.1));have c:(sv.2-2*sv.1*(k:R)+a)/(2*sv.1)=(sv.2+a)/(2*sv.1)+((-k:Z):R):=by push_cast;field_simp;ring
   rw[c,pM];push_cast;ring
lemma fx {l r:R} (e:0<=l) (f:0<=r) (b:Bool):a8 (cm l r b)=if l+r<=0 then(0,0)
   else(l+r,if b then l else if l=0 then 0 else l+2*r):=by
 unfold a8 cm;dsimp only;by_cases c:l+r<=0
 · simp[c]
 · push Not at c
   rw[jD (not_le.2 c),jD (not_le.2 c)];ext;· rfl
   cases b<;>simp only[mH,↓reduceIte]
   · by_cases a:l=0
     · subst a;simp only[ns,↓reduceIte];rw[div_self (show 2*r≠0 by linarith),Int.floor_one,Int.cast_one,kJ,l0]
     · have d:0<l:=kX e (Ne.symm a)
       rw[jD a]
       have hfl:Int.floor ((l+2*r)/(2*(l+r)))=0:=Int.floor_eq_iff.2 ⟨by push_cast;positivity,
         by push_cast;rw[ns,ov (by linarith)];linarith⟩
       rw[hfl,oy,kW,kv]
   · have hfl:Int.floor (l/(2*(l+r)))=0:=Int.floor_eq_iff.2 ⟨by push_cast;positivity,
       by push_cast;rw[ns,ov (by linarith)];linarith⟩
     rw[hfl,oy,kW,kv]
def bF:aj R:=volume.restrict (Ico (0:R) 1)
instance iS:ah bF:=⟨by simp[bF,Real.volume_Ico]⟩
def cx:aj Bool:=((1/2:E)•Measure.dirac true)+((1/2:E)•Measure.dirac false)
instance iK:ah cx:=⟨by
 simp only[cx,Measure.coe_add,Measure.coe_smul,Pi.add_apply,Pi.smul_apply,nF _ jW,Set.indicator_univ,Pi.one_apply,jU,kJ]
 exact ENNReal.add_halves 1⟩
def bg (v:R):R:=if 0<v∧v<1 then -log v else 0
lemma br (v:R):0<=bg v:=by
 unfold bg;split_ifs with h
 · exact neg_nonneg.2 (Real.log_nonpos h.1.le h.2.le)
 · exact ka
lemma bt:af bg:=j4 (kL) Real.measurable_log.neg aI
lemma eM:HasLaw bg (expMeasure 1) bF:=by
 have:=jy oa;refine⟨bt.aemeasurable,Measure.ext_of_Iic _ _ fun z=> ?_⟩
 rw[jt bt lO];by_cases j:z<0
 · have o:bF (bg ⁻¹' Iic z)=0:=la (fun v (l:bg v<=z)=>False.elim (ni (br v) (l.trans_lt j))) nw
   have n:expMeasure 1 (Iic z)=0:=by
    rw[expMeasure,gammaMeasure,mX _ lO];refine(l5 (nb 1).ennreal_ofReal).2 ?_
    filter_upwards[k5 lO] with x (m:x<=z)
    change exponentialPDF 1 x=0;simp[exponentialPDF_eq,show ¬0<=x by linarith]
   rw[o,n]
 · push Not at j
   have g:(bg ⁻¹' Iic z)∩Ico 0 1={0}∪Ico (exp (-z)) 1:=by
    ext v;simp only[km,jP,mem_Iic,qE,nM,om,bg];constructor
    · rintro⟨l,k,b⟩
      rcases j7 k with hv0' | a
      · exact inl hv0'.symm
      · right;rw[jC ⟨a,b⟩] at l
        exact⟨by rw[<-Real.log_le_log_iff (jA _) a,Real.log_exp];linarith,b⟩
    · rintro(rfl | ⟨hve,b⟩)
      · rw[jD (fun h=>oM 0 h.1)];exact⟨j,ka,ks⟩
      · have a:0<v:=(jA _).trans_le hve
        refine⟨?_,a.le,b⟩
        rw[jC ⟨a,b⟩];have:=Real.log_le_log (jA _) hve;rw[Real.log_exp] at this;linarith
   have i:bF (bg ⁻¹' Iic z)=ofReal (1-exp (-z)):=by
    rw[bF,jS (bt lO),g,oC (Set.disjoint_singleton_left.2 fun h=>nk (jA _) h.1)
      nD,lg,ns,nV]
   have f:expMeasure 1 (Iic z)=ofReal (1-exp (-z)):=by
    have c:expMeasure 1 (Iic z)=1-expMeasure 1 (Ioi z):=by rw[<-compl_Ioi,sl jK]
    have e:expMeasure 1 (Ioi z)=ofReal (exp (-z)):=by
     rw[expMeasure,gammaMeasure,mX _ jK]
     have d:∫⁻ x in Ioi z,gammaPDF 1 1 x=∫⁻ x in Ioi z,ofReal (exp (-x)):=mC jK fun x (m:z<x)=>by
       change exponentialPDF 1 x=_
       rw[exponentialPDF_of_nonneg (j.trans m.le)];simp
     rw[d,<-ln
      ((integrableOn_exp_neg_Ioi z)) (aH _ fun _=>(jA _).le),
      integral_exp_neg_Ioi]
    rw[c,e,<-l7, <-ENNReal.ofReal_sub _ (jA _).le]
   rw[i,f]
lemma i8 (c:R):bF.map (fun u=>u+c-(Int.floor (u+c):R))=bF:=by
 let f:R->R:=fun u=>u+c-(Int.floor (u+c):R)
 have n:af f:=(measurable_id'.add_const c).sub ((j8 fun k:Z=>(k:R)).comp
   (Int.measurable_floor.comp (measurable_id'.add_const c)))
 have:ah (bF.map f):=jr n.aemeasurable;let r:R:=c-(Int.floor c:R);have w:0<=r:=aC (nJ c);have y:r<1:=sub_lt_iff_lt_add'.2 (lU c)
 have g:∀u∈Ico (0:R) 1,f u=if u<1-r then u+r else u+r-1:=by
  intro u ⟨e,d⟩;have t:u+c=(u+r)+(Int.floor c:R):=by change u+c=u+(c-↑⌊c⌋)+↑⌊c⌋;ring
  dsimp only[f];rw[t,pM];push_cast;split_ifs with h
  · have x:Int.floor (u+r)=0:=Int.floor_eq_iff.2 ⟨by push_cast;linarith,by push_cast;linarith⟩
    rw[x];push_cast;ring
  · have j:Int.floor (u+r)=1:=Int.floor_eq_iff.2 ⟨by push_cast;linarith,by push_cast;linarith⟩
    rw[j];push_cast;ring
 refine Measure.ext_of_Iic _ _ fun z=> ?_
 rw[jt n lO];by_cases o:z<0
 · have j:bF (f ⁻¹' Iic z)=0:=la (fun u (s:f u<=z)=>ni (aC (nJ (u+c))) (s.trans_lt o)) nw
   have m:bF (Iic z)=0:=by rw[bF,jS lO];refine la (fun u ⟨(j:u<=z),(m:0<=u),_⟩=>by linarith) nw
   rw[j,m]
 · push Not at o
   by_cases l:1<=z
   · have j:bF (f ⁻¹' Iic z)=1:=by
      rw[show bF (f ⁻¹' Iic z)=bF univ from pg (aH _ fun u=>propext ⟨fun _=>trivial,fun _=>(sub_lt_iff_lt_add'.2
        (lU (u+c))).le.trans l⟩),kb]
     have m:bF (Iic z)=1:=(by rw[bF,jS lO,inter_eq_right.2 fun u s=>s.2.le.trans l,nV,kv,l7]);rw[j,m]
   · push Not at l
     have q:bF (Iic z)=ofReal z:=by
      rw[bF,jS lO];have he:Iic z∩Ico 0 1=Icc 0 z:=by ext u;simp only[km,mem_Iic,qE,ro];exact⟨fun⟨a,b,_⟩=>⟨b,a⟩,fun⟨a,b⟩=>⟨b,a,b.trans_lt l⟩⟩
      rw[he,nq,kv]
     rw[q,bF,jS (n lO)];by_cases v:r<=z
     · have he:f ⁻¹' Iic z∩Ico 0 1=Icc 0 (z-r)∪Ico (1-r) 1:=by
        ext u;simp only[km,jP,mem_Iic,qE,nM,ro];constructor
        · rintro⟨i,e,d⟩
          rw[g u ⟨e,d⟩] at i;by_cases h:u<1-r
          · rw[jC h] at i;exact inl ⟨e,by linarith⟩
          · exact inr ⟨not_lt.1 h,d⟩
        · rintro(⟨e,huz⟩ | ⟨hur,d⟩)
          · have d:u<1:=by linarith
            refine⟨?_,e,d⟩;rw[g u ⟨e,d⟩,jC (by linarith)];linarith
          · have e:0<=u:=by linarith
            refine⟨?_,e,d⟩;rw[g u ⟨e,d⟩,jD (not_lt.2 hur)];linarith
       rw[he,oC (Set.disjoint_left.2 fun u j m=>by linarith[j.2,m.1])
        nD,nq,nV,kv,
        <-ENNReal.ofReal_add (by linarith) (by linarith)]
       congr 1;ring
     · push Not at v
       have he:f ⁻¹' Iic z∩Ico 0 1=Icc (1-r) (1-r+z):=by
        ext u;simp only[km,jP,mem_Iic,qE,ro];constructor
        · rintro⟨i,e,d⟩
          rw[g u ⟨e,d⟩] at i;by_cases h:u<1-r
          · rw[jC h] at i;linarith
          · rw[jD h] at i;exact⟨not_lt.1 h,by linarith⟩
        · rintro⟨j,m⟩
          have p:u∈Ico (0:R) 1:=⟨by linarith,by linarith⟩;refine⟨?_,p⟩;rw[g u p,jD (not_lt.2 j)];linarith
       rw[he,nq];congr 1;ring
def be:aj (R×R×Bool):=(expMeasure 1).prod ((expMeasure 1).prod cx)
instance ia:ah be:=by have:=jy oa;unfold be;infer_instance
def ba:aj (R×R):=be.map (fun p=>a8 (cm p.1 p.2.1 p.2.2))
lemma bf:af a8:=by
 unfold a8;refine j4 (jz aK aI) aI ?_
 exact ad (measurable_snd.sub ((measurable_fst.const_mul 2).mul
  ((j8 fun k:Z=>(k:R)).comp
   (Int.measurable_floor.comp (measurable_snd.div (measurable_fst.const_mul 2))))))
lemma bL:af (fun p:R×R×Bool=>cm p.1 p.2.1 p.2.2):=by
 unfold cm;refine(measurable_fst.add (measurable_fst.comp aL)).prodMk ?_
 exact j4 (jv (measurable_snd.comp aL) aI)
  aK (measurable_fst.add ((measurable_fst.comp aL).const_mul 2))
instance ij:ah ba:=jr (bf.comp bL).aemeasurable
lemma f8:ba.map bG=(expMeasure 1).prod (expMeasure 1):=by
 have:=jy oa;have d:af bG:=eX.prodMk (measurable_fst.sub eX);unfold ba;have g:af (fun p:R×R×Bool=>a8 (cm p.1 p.2.1 p.2.2)):=bf.comp bL;rw[jw d g]
 have f:∀ᵐ p:R×R×Bool∂be,0<=p.1∧0<=p.2.1:=by
  have he:∀ᵐ x:R∂expMeasure 1,0<=x:=by
   have i:ag {x:R | ¬0<=x}:=measurableSet_Ici.compl;rw[ae_iff,expMeasure,gammaMeasure,mX _ i];refine(l5 (nb 1).ennreal_ofReal).2 ?_
   filter_upwards[k5 i] with x l
   change exponentialPDF 1 x=0;simp[exponentialPDF_eq,show ¬0<=x from l]
  have m:∀ᵐ p:R×R×Bool∂be,0<=p.1:=aw jI he
  have k:∀ᵐ p:R×R×Bool∂be,0<=p.2.1:=aw
    (Measure.quasiMeasurePreserving_fst.comp lq) he
  filter_upwards[m,k] with p a b using ⟨a,b⟩
 have e:be.map (bG∘fun p:R×R×Bool=>a8 (cm p.1 p.2.1 p.2.2))=be.map (fun p:R×R×Bool=>(p.1,p.2.1)):=nA (f.mono fun p ⟨hl,hr⟩=>by
   simp only[comp_apply,en (show 0<=(cm p.1 p.2.1 p.2.2).1 from kB hl hr),cv hl hr])
 rw[e];symm;refine lH fun A B n o=> ?_
 have j:af (fun p:R×R×Bool=>(p.1,p.2.1)):=ad (measurable_fst.comp aL);rw[jt j (n.prod o)];have:(fun p:R×R×Bool=>(p.1,p.2.1)) ⁻¹' (A×ˢB)=A×ˢ(B×ˢuniv):=by ext ⟨a,b,c⟩;simp
 rw[this,be,kc,kc,kb,kJ]
lemma hP (δ:R):ba.map (fun sv=>a8 (sv.1,sv.2+δ))=ba:=by
 have:=jy oa;let gd:R->E:=fun s=>(Ioi (0:R)).indicator (fun s=>ofReal (s*exp (-s))) s;have a2:af gd:=(by fun_prop:af fun s:R=>ofReal (s*exp (-s))).indicator jK;let i:aj R:=volume.withDensity gd
 have ej:ai i:=⟨by
  rw[mX _ jW,pL,kP jK];refine kG (setLIntegral_mono' (g:=fun s=>ofReal (2*exp (-(1/2)*s))) jK fun s (o:0<s)=>jJ ?_) ?_
  · have:s/2<=exp (s/2):=(by linarith[kO (s/2)])
    have h1:(s/2)*exp (-(s/2))<=1:=by rw[pw,<-pV,l9 (jA _)];exact this
    have h2:s*exp (-s)=2*((s/2)*exp (-(s/2)))*exp (-(1/2)*s):=by rw[lE,lE,<-kS];ring_nf
    rw[h2];nlinarith[jA (-(1/2:R)*s)]
  · rw[<-ln ((integrableOn_exp_mul_Ioi (by norm_num: -(1/2:R)<0) 0).const_mul 2)
     (mS jK fun _ _=>by positivity)]
    exact ke⟩
 let y:R×R->R×R:=fun su=>(su.1,2*su.1*su.2);have e:af y:=by fun_prop
 have a1:∀f:R->E,af f->∫⁻ x,f x∂expMeasure 1=∫⁻ x in Ioi (0:R),ofReal (exp (-x))*f x:=fun f hf=>by
   have cs:af (gammaPDF 1 1):=(nb 1).ennreal_ofReal;rw[expMeasure,gammaMeasure,p0 _ cs hf,lk Ioi_ae_eq_Ici,<-kP lY]
   change∫⁻ x,gammaPDF 1 1 x*f x=_
   exact lI fun x=>by change exponentialPDF 1 x*f x=_;by_cases hx:0<=x<;>simp[hx,exponentialPDF_eq]
 have dl:∀{c:R},0<c->∀f:R->E,af f->ofReal c*(∫⁻ u in Ioo (0:R) 1,f (c*u))=∫⁻ v in Ioo (0:R) c,f v:=fun {c} hc f hf=>by
  have w:=qi (μ:=volume) (f:=(Ioo 0 c).indicator f) (hf.indicator kL) (oE c);rw[Real.map_volume_mul_left hc.ne',pF,jU,abs_inv,ld hc,ENNReal.ofReal_inv_of_pos hc] at w
  symm;rw[<-kP kL,show∫⁻ v,(Ioo 0 c).indicator f v=ofReal c*∫⁻ u,(Ioo 0 c).indicator f (c*u) by
   rw[<-w,<-lE,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_lt_top.ne,lL],
   <-kP kL];congr 1
  symm;exact lI fun u=>by
   by_cases hu:u∈Ioo (0:R) 1
   · simp[hu,show c*u∈Ioo 0 c from⟨mul_pos hc hu.1,by nlinarith[hu.2]⟩]
   · simp[hu,show c*u∉Ioo 0 c from fun h=>hu ⟨(mul_pos_iff_of_pos_left hc).1 h.1,by nlinarith[h.2]⟩]
 have b5:ba=(i.prod bF).map y:=by
  ext d hE;let k:R×R->E:=d.indicator 1;have m:af k:=measurable_const.indicator hE;have b1:af (a8∘fun p:R×R×Bool=>cm p.1 p.2.1 p.2.2):=bf.comp bL;have a0:af (fun p:R×R×Bool=>a8 (cm p.1 p.2.1 p.2.2)):=b1;rw[ba,jt a0 hE,jt e hE,<-kp (a0 hE),<-kp (e hE)];let g:R×R×Bool->E:=fun p=>k (a8 (cm p.1 p.2.1 p.2.2));have X:af g:=m.comp b1
  change∫⁻ p,g p∂be=∫⁻ su,k (y su)∂(i.prod bF)
  rw[be,lR _ X.aemeasurable];have z:∀b,af (fun l=>∫⁻ r,g (l,r,b)∂expMeasure 1):=fun b=>(X.comp (ad (measurable_snd.prodMk aI))).lintegral_prod_right'
  simp_rw[show∀l,∫⁻ rb,g (l,rb)∂((expMeasure 1).prod cx)=(1/2:E)*(∫⁻ r,g (l,r,true)∂expMeasure 1)+(1/2:E)*(∫⁻ r,g (l,r,false)∂expMeasure 1) from
   fun l=>(sM _ (X.comp ls).aemeasurable).trans
    (by simp[cx,lintegral_add_measure,lintegral_smul_measure,lintegral_dirac])]
  rw[qm ((z true).const_mul _),lj _ (z true),lj _ (z false)]
  have b2:∀F:R×R->E,af F->(∫⁻ l in Ioi (0:R),∫⁻ r in Ioi (0:R),ofReal (exp (-(l+r)))*F (l+r,l))=∫⁻ s in Ioi (0:R),ofReal (exp (-s))*∫⁻ l in Ioo (0:R) s,F (s,l):=fun F n=>by
   have h1:∀l>(0:R),(∫⁻ r in Ioi (0:R),ofReal (exp (-(l+r)))*F (l+r,l))=∫⁻ s in Ioi (0:R),{p:R×R | 0<p.1∧p.1<p.2}.indicator
      (fun p=>ofReal (exp (-p.2))*F (p.2,p.1)) (l,s):=fun l j=>by
    have hm:=(measurePreserving_add_right volume l).lintegral_comp
     (f:=(Ioi l).indicator fun s=>ofReal (exp (-s))*F (s,l))
     ((measurable_id.neg.exp.ennreal_ofReal.mul (n.comp (measurable_id.prodMk aI))).indicator jK)
    rw[<-kP jK,<-kP jK];refine(lI fun r=> ?_).trans (hm.trans (lI fun s=> ?_))
    · by_cases hr:0<r
      · rw[jF (mem_Ioi.2 hr),jF (mem_Ioi.2 (by linarith))];simp[add_comm r l]
      · rw[jB (show r∉Ioi 0 from hr),jB (show r+l∉Ioi l from fun h:l<r+l=>by linarith)]
    · by_cases o:l<s
      · simp[mem_Ioi.2 o,mem_Ioi.2 (j.trans o),j,o]
      · by_cases d0:0<s<;>simp[mem_Ioi,o,d0,j]
   have b4:af (uncurry fun l s:R=>{p:R×R | 0<p.1∧p.1<p.2}.indicator (fun p=>ofReal (exp (-p.2))*F (p.2,p.1)) (l,s)):=(measurable_snd.neg.exp.ennreal_ofReal.mul (n.comp (measurable_snd.prodMk aK))).indicator
     ((jx aI aK).inter (jx aK aL))
   rw[mC jK h1,rK b4.aemeasurable];refine mC jK fun s _=> ?_
   have ei:af ((Ioo (0:R) s).indicator fun l=>F (s,l)):=(n.comp (measurable_const.prodMk aJ)).indicator kL;rw[<-kP jK,<-kP kL,<-lj _ ei]
   exact lI fun l=>by
    by_cases j:0<l∧l<s
    · simp[mem_Ioo.2 j,mem_Ioi.2 j.1,j]
    · by_cases bb:0<l
      · simp[mem_Ioo,mem_Ioi,bb,show ¬l<s from fun h=>j ⟨bb,h⟩]
      · simp[mem_Ioo,mem_Ioi,bb]
  have hb:∀(b:Bool) (F:R×R->E),af F->(∀l>0,∀r>0,g (l,r,b)=F (l+r,l))->∫⁻ l,(∫⁻ r,g (l,r,b)∂expMeasure 1)∂expMeasure 1=∫⁻ s in Ioi (0:R),ofReal (exp (-s))*∫⁻ l in Ioo (0:R) s,F (s,l):=fun b F n hF=>by
   rw[a1 _ (z b),<-b2 F n];refine mC jK fun l (j:0<l)=> ?_
   have bc:af (fun r=>g (l,r,b)):=X.comp (measurable_const.prodMk (measurable_id.prodMk aI));have c0:af (fun x=>ofReal (exp (-x))*g (l,x,b)):=measurable_id.neg.exp.ennreal_ofReal.mul bc;rw[a1 _ bc,<-lj _ c0];exact mC jK fun r (hr:0<r)=>by rw[<-lE,<-kE (jA _).le,<-kS,neg_add,hF l j r hr]
  rw[hb true k m (fun l j r hr=>by dsimp[g];rw[fx j.le hr.le true,jD (by linarith)];simp),hb false (fun p=>k (p.1,2*p.1-p.2)) (m.comp (by fun_prop)) (fun l j r hr=>by
    dsimp[g];rw[fx j.le hr.le false,jD (by linarith),jD j.ne'];congr 2;dsimp;ring)]
  have ch:∀F:R×R->E,af F->af (fun s=>ofReal (exp (-s))*∫⁻ l in Ioo (0:R) s,F (s,l)):=fun F n=>measurable_id.neg.exp.ennreal_ofReal.mul ((show(fun s=>∫⁻ l in Ioo (0:R) s,F (s,l))=fun s=>∫⁻ l,{q:R×R | 0<q.2∧q.2<q.1}.indicator F (s,l) from funext fun s=>by
     rw[<-kP kL];exact lI fun l=>by
      by_cases h:0<l∧l<s
      · rw[jF (show l∈Ioo 0 s from h),jF (show(s,l)∈{q:R×R | 0<q.2∧q.2<q.1} from h)]
      · rw[jB (show l∉Ioo 0 s from h),jB (show(s,l)∉{q:R×R | 0<q.2∧q.2<q.1} from h)])▸
    (n.indicator ((jx aI aL).inter (jx aL aK))).lintegral_prod_right')
  have cd:=ch k m;have dr:=ch (fun p=>k (p.1,2*p.1-p.2)) (m.comp (by fun_prop));rw[<-lj _ cd,<-lj _ dr,<-qm (cd.const_mul _),lR _ (show af (fun su=>k (y su)) from m.comp e).aemeasurable,p0 _ a2 (show af (fun su=>k (y su)) from m.comp e).lintegral_prod_right',show(gd*fun s=>∫⁻ u,k (y (s,u))∂bF)=(Ioi 0).indicator (fun s=>ofReal (s*exp (-s))*∫⁻ u,k (y (s,u))∂bF) from funext fun s=>by by_cases o:0<s<;>simp[gd,mem_Ioi,o],kP jK]
  refine mC jK fun s (o:0<s)=> ?_
  let f:R->E:=fun v=>k (s,v);have b3:af f:=m.comp (measurable_const.prodMk aJ)
  have bs:(∫⁻ l in Ioo (0:R) s,f (2*s-l))=∫⁻ v in Ioo s (2*s),f v:=by
   have c1:=(Measure.measurePreserving_sub_left volume (2*s)).lintegral_comp (f:=(Ioo s (2*s)).indicator f) (b3.indicator kL);rw[<-kP kL,<-kP kL,<-c1]
   exact lI fun l=>by
    by_cases j:l∈Ioo (0:R) s
    · simp[j,show 2*s-l∈Ioo s (2*s) from⟨by linarith[j.2],by linarith[j.1]⟩]
    · simp[j,show 2*s-l∉Ioo s (2*s) from fun h=>j ⟨by linarith[h.2],by linarith[h.1]⟩]
  have c2:(∫⁻ v in Ioo (0:R) s,f v)+(∫⁻ v in Ioo s (2*s),f v)=∫⁻ v in Ioo (0:R) (2*s),f v:=by
   rw[<-lintegral_union kL (disjoint_left.2 fun _ a b=>by linarith[a.2,b.1]),lk (ae_eq_set.2 ⟨la (s:=(Ioo 0 s∪Ioo s (2*s)) \ Ioo 0 (2*s)) (t:=∅)
     (fun v ⟨h,hn⟩=>hn (h.elim (fun a=>⟨a.1,by linarith[a.2]⟩) fun a=>⟨by linarith[a.1],a.2⟩)) nw,
     la (s:=Ioo 0 (2*s) \ (Ioo 0 s∪Ioo s (2*s))) (t:={s})
      (fun v ⟨⟨a,b⟩,hn⟩=>show v=s from k9 (not_lt.1 fun h=>hn (inr ⟨h,b⟩)) (not_lt.1 fun h=>hn (inl ⟨a,h⟩))) lg⟩)]
  change(1/2:E)*(_*∫⁻ l in Ioo 0 s,f l)+(1/2:E)*(_*∫⁻ l in Ioo 0 s,f (2*s-l))=_
  rw[bs,<-lE,<-lE,<-mul_add,c2,<-dl (by linarith:0<2*s) f b3,bF,<-lk Ioo_ae_eq_Ico,kE o.le,kE nH,ENNReal.ofReal_ofNat,k7 (ofReal s)];simp only[<-lE];congr 2;rw[k7 (1/2:E),lE,rk,rZ (by norm_num) (by norm_num),kJ]
 have ab:af (fun sv:R×R=>a8 (sv.1,sv.2+δ)):=bf.comp (by fun_prop);rw[b5,jw ab e];ext d hE;rw[jt (ab.comp e) hE,jt e hE, <-kp ((ab.comp e) hE),<-kp (e hE),lR _ (measurable_one.indicator ((ab.comp e) hE)).aemeasurable,lR _ (measurable_one.indicator (e hE)).aemeasurable]
 refine lintegral_congr_ae ((ae_iff.2 (by
  have cl:ag {s:R | ¬0<s}:=measurableSet_Ioi.compl;dsimp only[i];rw[mX _ cl]
  exact(l5 a2).2 ((k5 measurableSet_Ioi.compl).mono fun s o=>jB o _))).mono fun s (o:0<s)=> ?_)
 let sh:R->R:=fun u=>u+δ/(2*s)-Int.floor (u+δ/(2*s));have cf:af sh:=(measurable_id.add_const _).sub ((j8 _).comp (Int.measurable_floor.comp (measurable_id.add_const _)));have w:=qi (μ:=bF) (f:=fun u=>d.indicator 1 (y (s,u))) ((measurable_const.indicator hE).comp (e.comp (by fun_prop))) cf;rw[i8 (δ/(2*s))] at w;refine Eq.trans ?_ w.symm
 exact lI fun u=>congrArg (d.indicator 1) (by
  show a8 (s,2*s*u+δ)=y (s,sh u);unfold a8 y sh;rw[jD (not_le.2 o)];congr 1;have:2*s≠0:=by linarith
  rw[show(2*s*u+δ)/(2*s)=u+δ/(2*s) by field_simp];field_simp)
abbrev dp:=R×Bool
abbrev Ev:=R×dp
abbrev bl:=Σ n:ℕ,Fin n->Ev
abbrev bi:=ℕ×(ℕ->Ev)
def eN (p q:Ev):Prop:=p.1<q.1∨(p.1=q.1∧(p.2.1<q.2.1∨(p.2.1=q.2.1∧(p.2.2=false∨q.2.2=true))))
lemma jj:∀p q:Ev,eN p q∨eN q p:=fun p q=>by
 rcases mY p.1 q.1 with h | h | h
 · exact inl (inl h)
 · rcases mY p.2.1 q.2.1 with h2 | h2 | h2
   · exact inl (inr ⟨h,inl h2⟩)
   · cases hp:p.2.2<;>cases hq:q.2.2
     · exact inl (inr ⟨h,inr ⟨h2,inl hp⟩⟩)
     · exact inl (inr ⟨h,inr ⟨h2,inl hp⟩⟩)
     · exact inr (inr ⟨h.symm,inr ⟨h2.symm,inl hq⟩⟩)
     · exact inl (inr ⟨h,inr ⟨h2,inr hq⟩⟩)
   · exact inr (inr ⟨h.symm,inl h2⟩)
 · exact inr (inl h)
lemma jk:∀{a b c:Ev},eN a b->eN b c->eN a c:=by
 intro a b c h1 h2;rcases h1 with h1 | ⟨e1,h1⟩<;>rcases h2 with h2 | ⟨f1,h2⟩
 · exact inl (h1.trans h2)
 · exact inl (f1▸h1)
 · exact inl (e1.symm▸h2)
 · refine inr ⟨e1.trans f1,?_⟩
   rcases h1 with h1 | ⟨e2,h1⟩<;>rcases h2 with h2 | ⟨f2,h2⟩
   · exact inl (h1.trans h2)
   · exact inl (f2▸h1)
   · exact inl (e2.symm▸h2)
   · refine inr ⟨e2.trans f2,?_⟩
     cases ha:a.2.2<;>cases hb:b.2.2<;>cases hc:c.2.2<;>simp_all
lemma fB:∀{a b:Ev},eN a b->eN b a->a=b:=by
 rintro⟨k,i,j⟩ ⟨t2,v2,b2⟩ h1 h2
 have c:k=t2:=by rcases h1 with h | ⟨e,_⟩<;>rcases h2 with g | ⟨f,_⟩<;>linarith
 subst c;simp only[eN,oM,rz,false_or] at h1 h2;have d:i=v2:=by rcases h1 with h | ⟨e,_⟩<;>rcases h2 with g | ⟨f,_⟩<;>linarith
 subst d;simp only[oM,rz,false_or] at h1 h2;cases j<;>cases b2<;>simp_all
lemma ik:ag {a:Ev×Ev | eN a.1 a.2}:=by
 have e:af (fun a:Ev×Ev=>a.1.1):=measurable_fst.comp aK;have c:af (fun a:Ev×Ev=>a.2.1):=measurable_fst.comp aL;have d:af (fun a:Ev×Ev=>a.1.2.1):=measurable_fst.comp (measurable_snd.comp (aK (α:=Ev) (β:=Ev)));have b:af (fun a:Ev×Ev=>a.2.2.1):=measurable_fst.comp (measurable_snd.comp (aL (α:=Ev) (β:=Ev)));have f:af (fun a:Ev×Ev=>a.1.2.2):=measurable_snd.comp (measurable_snd.comp (aK (α:=Ev) (β:=Ev)));have g:af (fun a:Ev×Ev=>a.2.2.2):=measurable_snd.comp (measurable_snd.comp (aL (α:=Ev) (β:=Ev)))
 exact(jx e c).union ((jv e c).inter
  ((jx d b).union ((jv d b).inter
   ((jv f aI).union
    (jv g aI)))))
def cc (l:List Ev):List Ev:= @List.insertionSort Ev eN (fun p q=>ao (eN p q)) l
lemma bJ (l:List Ev):List.Perm (cc l) l:= @List.perm_insertionSort Ev eN (fun p q=>ao (eN p q)) l
lemma ct (l:List Ev):List.Pairwise eN (cc l):=by have:Std.Total eN:=⟨jj⟩;have:IsTrans Ev eN:=⟨fun _ _ _=>jk⟩;exact @List.pairwise_insertionSort Ev eN (fun p q=>ao (eN p q)) _ _ l
lemma eC {a b:List Ev} (c:List.Perm a b):cc a=cc b:=by
 have:Std.Antisymm eN:=⟨fun _ _=>fB⟩
 exact((bJ a).trans (c.trans (bJ b).symm)).eq_of_pairwise
  (fun _ _ _ _=>fB) (ct a) (ct b)
lemma i9 (a:R)(l:List Ev):cc (l.map fun e=>(e.1-a,e.2))=(cc l).map fun e=>(e.1-a,e.2):=by
 have b:∀p q:Ev,eN (p.1-a,p.2) (q.1-a,q.2)↔eN p q:=fun p q=>by simp only[eN,sub_lt_sub_iff_right,sub_left_inj]
 have c:List.Perm (cc (l.map fun e=>(e.1-a,e.2)))
   ((cc l).map fun e=>(e.1-a,e.2)):=
  (bJ _).trans ((bJ l).symm.map _)
 exact c.eq_of_pairwise (fun _ _ _ _=>fB) (ct _)
  (List.pairwise_map.2 ((ct l).imp fun {p q} h=>(b p q).2 h))
def bM (l:List Ev):bl:=⟨l.length,l.get⟩
def a4 (s:bl):List Ev:=ofFn s.2
lemma bh (l:List Ev):a4 (bM l)=l:=oz l
lemma eO {a b:List Ev}:bM a=bM b↔a=b:=⟨fun h=>by simpa only[bh] using congrArg a4 h,fun h=>h▸rfl⟩
lemma gi (n:N):af (fun x:Fin n->Ev=>bM (ofFn x)):=by
 have c:(fun x:Fin n->Ev=>bM (ofFn x))= @Sigma.mk N (fun k=>Fin k->Ev) n:=by
  ext x:1;unfold bM;refine p4 List.length_ofFn (pm (by simp) fun i j b=>rT ?_)
  have a:i.1=j.1:=(oG List.length_ofFn).1 b;simp[a]
 rw[c];exact fun _ d=>MeasurableSpace.measurableSet_iInf.1 d n
lemma dy:∀n:N,af (fun x:Fin n->Ev=>bM (cc (ofFn x))):=by
 classical
 have v:∀k:N,∃l:Ev->(Fin k->Ev)->(Fin (k+1)->Ev),af (uncurry l)∧∀a y,ofFn (l a y)=List.orderedInsert eN a (ofFn y):=by
  intro k;induction k with
  | zero=>
   refine⟨fun a _ _=>a,aN _ fun _=>aK,fun a y=>by simp⟩
  | succ k ih=>
   obtain⟨l,d,c⟩:=ih;let e:∀{m:N},Ev->(Fin m->Ev)->(Fin (m+1)->Ev):=fun a t=>Fin.cases a t
   have g:∀{m:N}{w:Type}[aa w]
     {h:w->Ev}{t:w->Fin m->Ev},
     af h->af t->af (fun z=>e (h z) (t z)):=by
    intro m w _ h t hh ht;refine aN _ fun i=>Fin.cases ?_ (fun j=> ?_) i
    · exact hh
    · exact(aM j).comp ht
   let q:Ev->(Fin (k+1)->Ev)->(Fin (k+2)->Ev):=fun a y=>if eN a (y 0) then e a y else e (y 0) (l a (Fin.tail y))
   have hm':af (uncurry q):=by
    have u:af (fun z:Ev×(Fin (k+1)->Ev)=>z.2 0):=(aM (0:Fin (k+1))).comp aL;have X:af (fun z:Ev×(Fin (k+1)->Ev)=>Fin.tail z.2):=aN _ fun j:Fin k=>(aM j.succ).comp aL
    exact j4 (ik.preimage (ad u))
     (g aK aL)
     (g u (d.comp (ad X)))
   refine⟨q,hm',fun a y=> ?_⟩
   have p:∀{m:N} (b:Ev) (t:Fin m->Ev),ofFn (e b t)=b :: ofFn t:=by intro m b t;rw[lu];rfl
   dsimp only[q];split_ifs with h
   · rw[p,lu,List.orderedInsert,jC h,<-lu]
   · rw[p,c a (Fin.tail y),lu,List.orderedInsert,jD h];rfl
 have r:∀n:N,∃s:(Fin n->Ev)->(Fin n->Ev),af s∧∀x,ofFn (s x)=cc (ofFn x):=by
  intro n;induction n with
  | zero=>refine⟨id,aJ,fun x=>by simp[cc]⟩
  | succ k ih=>
   obtain⟨s,o,f⟩:=ih;obtain⟨l,d,c⟩:=v k
   refine⟨fun x=>l (x 0) (s (Fin.tail x)),show af (uncurry l∘fun x:Fin (k+1)->Ev=>(x 0,s (Fin.tail x))) from
     d.comp ((aM (0:Fin (k+1))).prodMk
      (o.comp (aN _ fun j:Fin k=>aM j.succ))),
    fun x=> ?_⟩
   have ab:cc (ofFn x)=List.orderedInsert eN (x 0) (cc (ofFn (Fin.tail x))):=by rw[lu];rfl
   rw[c,f,ab]
 intro n;obtain⟨s,o,f⟩:=r n;simpa only[comp_def,f] using(gi n).comp o
def dm (a:R)(s:bl):bl:=⟨s.1,fun i=>((s.2 i).1-a,(s.2 i).2)⟩
lemma cW (a:R):af (dm a):=fun _ b=>MeasurableSpace.measurableSet_iInf.2 fun n=>(aN _ fun i:Fin n=>((measurable_fst.comp (aM i)).sub_const a).prodMk
    (measurable_snd.comp (aM i)))
   (MeasurableSpace.measurableSet_iInf.1 b n)
def b8 (S:Set Ev)(c:bi):bl:=by
 classical
 exact bM (cc ((finRange c.1).filterMap fun i=>if c.2 i.1∈S then some (c.2 i.1) else none))
def fj (c:bi):bl:=bM (cc (ofFn fun i:Fin c.1=>c.2 i.1))
lemma cT:af fj:=ms fun n=>(dy n).comp (aN _ fun i:Fin n=>aM i.1)
lemma dJ {S:Set Ev}{n:N}{x:N->Ev}{T:ap (Fin n)}
  (g:∀i:Fin n,x i.1∈S↔i∈T)
  {k:N} (e:Fin k ≃ T):
  b8 S (n,x)=bM (cc (ofFn fun j:Fin k=>x (e j).1.1)):=by
 classical
 unfold b8;dsimp only;rw[eO];refine eC ?_
 have q:((finRange n).filterMap fun i=>if x i.1∈S then some (x i.1) else none)=((finRange n).filter fun i=> @ite Bool (i∈T) (ao _) true false).map (fun i:Fin n=>x i.1):=by
  induction (finRange n) with
  | nil=>simp
  | cons a l ih=>
   by_cases b:a∈T
   · simp[b,(g a).2 b,ih]
   · have c:x a.1∉S:=mt (g a).1 b
     simp[b,c,ih]
 rw[q];have o:(ofFn fun j:Fin k=>x (e j).1.1)=((finRange k).map fun j=>(e j).1).map (fun i:Fin n=>x i.1):=by rw[nK,my];rfl
 rw[o];refine List.Perm.map _ ?_
 refine(List.perm_ext_iff_of_nodup ((oK n).filter _)
  ((oK k).map fun d f m=>e.injective (Subtype.ext m))).2 fun i=> ?_
 simp only[List.mem_filter,List.mem_finRange,rz,ri,mH,imp_false,not_not,r0];exact⟨fun p=>⟨e.symm ⟨i,p⟩,by simp⟩,by rintro⟨j,rfl⟩;exact(e j).2⟩
lemma dz {S:Set Ev} (l:ag S):af (b8 S):=by
 classical
 refine ms fun n=> ?_
 let B:ap (Fin n)->Set (N->Ev):=fun T=>⋂i:Fin n,if i∈T then {x | x i.1∈S} else {x | x i.1∉S}
 have k:∀T,ag (B T):=fun T=>lT fun i=>by
   by_cases f:i∈T
   · simpa only[jC f] using(show ag {x:N->Ev | x i.1∈S} from l.preimage (aM i.1))
   · simpa only[jD f] using(show ag {x:N->Ev | x i.1∉S} from l.compl.preimage (aM i.1))
 have b:∀T x,x∈B T↔∀i:Fin n,x i.1∈S↔i∈T:=fun T x=>by
  simp only[B,oU];refine forall_congr' fun i=> ?_
  by_cases f:i∈T<;>simp[f]
 intro a hE;have c:(fun x:N->Ev=>b8 S (n,x)) ⁻¹' a=⋃T:ap (Fin n),B T∩(fun x=>b8 S (n,x)) ⁻¹' a:=by ext x;simp only[jP,mK,km];exact⟨fun h=>⟨Finset.univ.filter fun i:Fin n=>x i.1∈S,(b _ _).2 fun i=>by simp,h⟩,fun⟨_,_,h⟩=>h⟩
 rw[c];refine jT fun T=> ?_
 let e:Fin T.card ≃ T:=(Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm;let m:(N->Ev)->bl:=fun x=>bM (cc (ofFn fun j:Fin T.card=>x (e j).1.1))
 have d:af m:=(dy T.card).comp
   (aN _ fun j=>aM (e j).1.1)
 have g:B T∩(fun x=>b8 S (n,x)) ⁻¹' a=B T∩m ⁻¹' a:=by ext x;simp only[km,jP];exact and_congr_right fun o=>by rw[dJ ((b T x).1 o) e]
 rw[g];exact(k T).inter (d hE)
def c5 (r:K) (μ:aj Ev):aj bi:=(poissonMeasure r).prod (aT fun _:ℕ=>μ)
instance iO (r:K) (μ:aj Ev) [ah μ]:ah (c5 r μ):=by unfold c5;infer_instance
lemma ds (r:K) (μ:aj Ev) [ah μ]
  {b:Set bl} (l:ag b):
  ((c5 r μ).map fj) b=∑' k:N,ofReal (exp (-(r:R))*(r:R)^k/(k.factorial:R))*(az fun _:Fin k=>μ) {y:Fin k->Ev | bM (cc (ofFn y))∈b}:=by
 rw[jt cT l,<-kp (cT l),c5,lR _ (measurable_one.indicator (cT l)).aemeasurable,sD];refine tsum_congr fun k=> ?_
 rw[k7,rL];change ofReal (exp (-(r:R))*(r:R)^k/(k.factorial:R))*_=_
 congr 1;rw[show(fun a:N->Ev=>(fj ⁻¹' b).indicator (1:bi->E) (k,a))=((fun a:N->Ev=>(k,a)) ⁻¹' (fj ⁻¹' b)).indicator 1 from rfl,kp ((cT l).preimage ls)];let e:(N->Ev)->(Fin k->Ev):=fun x i=>x i.1
 have c:(aT fun _:N=>μ).map e=az fun _:Fin k=>μ:=by
  let I:ap N:=ac k;let d:(I->Ev)->(Fin k->Ev):=fun z i=>z ⟨i.1,aB i.2⟩;have n:e=d∘I.restrict:=rfl;have o:(aT fun _:N=>μ).map e=((aT fun _:N=>μ).map I.restrict).map d:=(jw (f:=(I.restrict:(N->Ev)->I->Ev)) (g:=d) (aN _ fun i=>aM _) (aN _ fun a:I=>aM a.1)).symm;rw[o,qO];let j:I ≃ Fin k:=⟨fun a=>⟨a.1,aA a.2⟩,fun i=>⟨i.1,aB i.2⟩,fun⟨_,_⟩=>rfl,fun⟨_,_⟩=>rfl⟩
  exact(qf (μ:=fun _:Fin k=>μ) fun A q=>by
   have m:af d:=aN _ fun i=>aM _
   rw[jt m (lz q)];have:d ⁻¹' ay A=ay (fun a:I=>A (j a)):=by ext z;simp only[d,j,jP,pH];exact⟨fun h a=>h ⟨a.1,aA a.2⟩,fun h i=>h ⟨i.1,aB i.2⟩⟩
   rw[this,o9];exact j.prod_comp (fun i=>μ (A i))).symm
 have p:ag {y:Fin k->Ev | bM (cc (ofFn y))∈b}:=(dy k) l;rw[<-c,jt (by fun_prop) p];rfl
lemma i3 (r:K) {μ m f:aj Ev}
  [ah μ] [ah m] [ah f]
  {S:Set Ev} (hS:ag S) {p:R} (dr:0<=p) (fc:p<=1)
  (ch:μ.restrict S=ofReal p•m)
  (cl:μ.restrict Sᶜ=ofReal (1-p)•f):
  let e:K:=r*toNNReal p;let d:K:=r*toNNReal (1-p)
  (c5 r μ).map (fun c=>(b8 S c,b8 Sᶜ c))=((c5 e m).map fj).prod ((c5 d f).map fj):=by
 classical
 intro e d;have fk:af (fun c:bi=>(b8 S c,b8 Sᶜ c)):=(dz hS).prodMk (dz hS.compl);refine(lH fun b1 bc a0 a1=> ?_).symm
 let o:ℕ->E:=fun k=>(az fun _:Fin k=>m) {y | bM (cc (ofFn y))∈b1};let q:ℕ->E:=fun l=>(az fun _:Fin l=>f) {z | bM (cc (ofFn z))∈bc};let X:K->ℕ->E:=fun u k=>ofReal (exp (-(u:R))*(u:R)^k/k.factorial);rw[ds e m a0,ds d f a1];change _=(∑' k,X e k*o k)*(∑' l,X d l*q l)
 have e2:(∑' k,X e k*o k)*(∑' l,X d l*q l)=∑' n,∑k∈ac (n+1),X e k*o k*(X d (n-k)*q (n-k)):=by
  let ab:(Σ n:ℕ,Fin (n+1)) ≃ ℕ×ℕ:=⟨fun⟨n,k⟩=>(k.1,n-k.1),fun⟨k,l⟩=>⟨k+l,⟨k,by omega⟩⟩,fun⟨n,⟨k,hk⟩⟩=>p4 (by dsimp;omega) (oG (by dsimp;omega)|>.2 rfl),fun⟨k,l⟩=>by dsimp;ext<;>omega⟩
  have fg:(∑' k,X e k*o k)*(∑' l,X d l*q l)=∑' kl:ℕ×ℕ,X e kl.1*o kl.1*(X d kl.2*q kl.2):=by rw[ENNReal.tsum_prod'];simp_rw[ENNReal.tsum_mul_left];rw[r1]
  rw[fg,<-ab.tsum_eq fun kl=>X e kl.1*o kl.1*(X d kl.2*q kl.2),ENNReal.tsum_sigma']
  exact tsum_congr fun n=>(tsum_fintype _).trans (Fin.sum_univ_eq_sum_range
   (fun k=>X e k*o k*(X d (n-k)*q (n-k))) (n+1))
 have b5:=fk (a0.prod a1);rw[e2,jt fk (a0.prod a1),<-kp b5,c5,lR _ (measurable_one.indicator b5).aemeasurable,sD];refine tsum_congr fun n=> ?_
 let cs:=aT fun _:ℕ=>μ;let W:Set (ℕ->Ev):={x | b8 S (n,x)∈b1∧b8 Sᶜ (n,x)∈bc};have e3:ag W:=b5.preimage ls;rw[k7,rL r n,show(fun y:ℕ->Ev=>((fun c=>(b8 S c,b8 Sᶜ c)) ⁻¹' (b1×ˢbc)).indicator 1 (n,y))=W.indicator 1 from rfl,kp e3];let B:ap (Fin n)->Set (ℕ->Ev):=fun T=>{x | ∀i:Fin n,x i.1∈S↔i∈T}
 have ft:∀T,ag (B T):=fun T=>by
  rw[show B T=⋂i:Fin n,(fun x:ℕ->Ev=>x i.1) ⁻¹' if i∈T then S else Sᶜ by
   ext x;simp only[B,oU,jP];exact forall_congr' fun i=>by by_cases hi:i∈T<;>simp[hi]]
  exact lT fun i=>(by by_cases hi:i∈T<;>simp[hi,hS,hS.compl]:ag _).preimage (aM i.1)
 have dl:cs W=∑T:ap (Fin n),cs (B T∩W):=by
  conv_lhs=>rw[show W=⋃T∈(Finset.univ:ap (ap (Fin n))),B T∩W by
   ext x;simp only[pG,iUnion_true,mK,km]
   exact⟨fun hx=>⟨Finset.univ.filter fun i=>x i.1∈S,fun i=>by simp,hx⟩,fun⟨_,_,hx⟩=>hx⟩]
  exact nj (fun gd _ ga _ h=>Set.disjoint_left.2 fun x h1 h2=>h (Finset.ext fun i=>(h1.1 i).symm.trans (h2.1 i))) fun T _=>(ft T).inter e3
 have ej:cs.map (fun(x:ℕ->Ev) (i:Fin n)=>x i.1)=az fun _:Fin n=>μ:=by
  let I:=ac n;let ab:I ≃ Fin n:=⟨fun a=>⟨a.1,aA a.2⟩,fun i=>⟨i.1,aB i.2⟩,fun⟨_,_⟩=>rfl,fun⟨_,_⟩=>rfl⟩;have fa:af (fun(z:I->Ev) (i:Fin n)=>z (ab.symm i)):=(by fun_prop);rw[show(fun(x:ℕ->Ev) (i:Fin n)=>x i.1)=(fun z i=>z (ab.symm i))∘I.restrict from rfl, <-jw fa (by fun_prop), @Measure.infinitePi_map_restrict ℕ (fun _=>Ev) _ (fun _=>μ) _ I]
  exact(qf (μ:=fun _:Fin n=>μ) fun A hA=>by
   rw[jt fa (lz hA),show(fun(z:I->Ev) (i:Fin n)=>z (ab.symm i)) ⁻¹' ay A=ay fun a:I=>A (ab a) by
     ext z;simp only[jP,pH];exact⟨fun h a=>h (ab a),fun h i=>h (ab.symm i)⟩,
    o9];exact ab.prod_comp fun i=>μ (A i)).symm
 have c0:∀T:ap (Fin n),cs (B T∩W)=ofReal (p^T.card*(1-p)^(n-T.card))*(o T.card*q (n-T.card)):=fun T=>by
  have e1:Tᶜ.card=n-T.card:=(by simp[Finset.card_compl]);let bb:Fin T.card ≃ T:=(Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm;let a2:Fin (n-T.card) ≃ (Tᶜ:ap (Fin n)):=(Fintype.equivFinOfCardEq ((Fintype.card_coe Tᶜ).trans e1)).symm;let b3:Set (Fin T.card->Ev):={y | bM (cc (ofFn y))∈b1};let b2:Set (Fin (n-T.card)->Ev):={z | bM (cc (ofFn z))∈bc};have cd:ag b3:=dy T.card a0;have b4:ag b2:=dy (n-T.card) a1;let sp:(Fin n->Ev)->(Fin T.card->Ev)×(Fin (n-T.card)->Ev):=fun w=>(fun j=>w (bb j).1,fun j=>w (a2 j).1);have c1:af sp:=(by fun_prop);have c2:ag (sp ⁻¹' (b3×ˢb2)):=(cd.prod b4).preimage c1;let P0:Set (Fin n->Ev):=ay fun i=>if i∈T then S else Sᶜ
  have f3:B T∩W=(fun(x:ℕ->Ev) (i:Fin n)=>x i.1) ⁻¹' (sp ⁻¹' (b3×ˢb2)∩P0):=by
   ext x;have bs:(∀i:Fin n,x i.1∈S↔i∈T)↔(fun i:Fin n=>x i.1)∈P0:=⟨fun h i _=>by by_cases hi:i∈T<;>simp[hi,h i],fun h i=>by have:=h i trivial;by_cases hi:i∈T<;>simp_all⟩
   refine⟨fun⟨hb,h1,h2⟩=>⟨⟨?_,?_⟩,bs.1 hb⟩,fun⟨⟨h1,h2⟩,hp⟩=>⟨bs.2 hp,?_,?_⟩⟩
   · rw[dJ hb bb] at h1;exact h1
   · rw[dJ (fun i:Fin n=>by simp[mem_compl_iff,hb i]) a2] at h2;exact h2
   · rwa[dJ (bs.2 hp) bb]
   · rwa[dJ (fun i:Fin n=>by simp[mem_compl_iff,bs.2 hp i]) a2]
  let b:Fin n->aj Ev:=fun i=>if i∈T then m else f;have:∀i,ah (b i):=fun i=>by by_cases hi:i∈T<;>simp only[b,hi,↓reduceIte]<;>infer_instance
  let cf:Fin n->E:=fun i=>ofReal (if i∈T then p else 1-p)
  have gm:∀i,SigmaFinite (cf i•b i):=fun i=>by
   have:ai (cf i•b i):=⟨by rw[jY,jU];exact qj ke (mL _ _)⟩
   infer_instance
  have d0:(az fun _:Fin n=>μ).restrict P0=(∏i,cf i)•az b:=by
   rw[Measure.restrict_pi_pi,show(fun i:Fin n=>μ.restrict (if i∈T then S else Sᶜ))=fun i=>cf i•b i from funext fun i=>by by_cases hi:i∈T<;>simp[cf,b,hi,ch,cl]]
   exact qf fun A _=>by simp[Measure.pi_pi,Finset.prod_mul_distrib]
  have f1:(∏i,cf i)=ofReal (p^T.card*(1-p)^(n-T.card)):=by rw[<-Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈T) cf,show Finset.univ.filter (· ∈T)=T by ext;simp,show Finset.univ.filter (fun i=>i∉T)=Tᶜ by ext;simp,ll rfl fun i hi=>jC hi|>congrArg ofReal,ll rfl fun i hi=>jD (Finset.mem_compl.1 hi)|>congrArg ofReal,o1,o1,e1,<-oP dr, <-oP (aC fc),kE (pow_nonneg dr _)]
  let tc:{i:Fin n//i∈Tᶜ} ≃ {i:Fin n//i∉T}:=⟨fun a=>⟨a.1,Finset.mem_compl.1 a.2⟩,fun a=>⟨a.1,Finset.mem_compl.2 a.2⟩,fun⟨_,_⟩=>rfl,fun⟨_,_⟩=>rfl⟩;let se:Fin T.card ⊕ Fin (n-T.card) ≃ Fin n:=(bb.sumCongr (a2.trans tc)).trans (Equiv.sumCompl (fun i:Fin n=>i∈T));let v:Fin T.card ⊕ Fin (n-T.card)->aj Ev:=fun s=>b (se s);have:∀s,ah (v s):=fun s=>by dsimp[v];infer_instance
  have e0:af (fun(w:Fin n->Ev) s=>w (se s)):=by fun_prop
  have fE:(az b).map sp=(az fun _:Fin T.card=>m).prod (az fun _:Fin (n-T.card)=>f):=by
   have:(az b).map (fun w s=>w (se s))=az v:=(qf fun A hA=>by
     rw[jt e0 (lz hA),show(fun(w:Fin n->Ev) s=>w (se s)) ⁻¹'
      ay A=ay (fun i=>A (se.symm i)) by
      ext w;simp only[jP,pH];exact⟨fun h i=>by simpa using h (se.symm i),fun h s=>by simpa using h (se s)⟩,
      o9];simpa[v] using se.symm.prod_comp fun s=>v s (A s)).symm
   rw[show sp=MeasurableEquiv.sumPiEquivProdPi (fun _=>Ev)∘fun w s=>w (se s) by ext w j<;>rfl, <-jw (MeasurableEquiv.measurable _) e0,this,(measurePreserving_sumPiEquivProdPi v).map_eq,show(fun j=>v (Sum.inl j))=fun _=>m from funext fun j=>by simp[v,b,se,(bb j).2],show(fun j=>v (Sum.inr j))=fun _=>f from funext fun j=>by
     simp[v,b,se,tc,Finset.mem_compl.1 (a2 j).2]]
  rw[f3,<-jt (by fun_prop) (c2.inter (lz fun i=>by
    by_cases hi:i∈T<;>simp[hi,hS,hS.compl])),
   ej,<-jS c2,d0,f1,jY,jU,
   <-jt c1 (cd.prod b4),fE,kc]
 rw[dl];simp_rw[c0]
 rw[<-Finset.sum_fiberwise_of_maps_to (g:=Finset.card) (t:=Finset.range (n+1))
   (fun T _=>aB (lX (by simpa using T.card_le_univ))),mG]
 refine jN rfl fun k hk=> ?_
 have ei:k<=n:=Nat.lt_succ_iff.1 (aA hk)
 rw[jN rfl fun T hT=>by rw[(Finset.mem_filter.1 hT).2],pl,show Finset.univ.filter (fun T:ap (Fin n)=>T.card=k)=Finset.univ.powersetCard k by
   ext;simp[Finset.mem_powersetCard],
  Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,qG]
 have fs:(e:R)=r*p:=by rw[pS,jE p dr]
 have fn:(d:R)=r*(1-p):=by rw[pS,jE _ (aC fc)]
 have fm:(n.choose k:R)*k.factorial*(n-k).factorial=n.factorial:=by exact_mod_cast Nat.choose_mul_factorial_mul_factorial ei
 have f2:X r n*((n.choose k:E)*ofReal (p^k*(1-p)^(n-k)))=X e k*X d (n-k):=by
  dsimp only[X];rw[<-mw,<-kE (jV _), <-kE (by positivity),<-kE (by positivity)];congr 1;have:(n.choose k:R)≠0:=Nat.cast_ne_zero.2 (Nat.choose_pos ei).ne'
  rw[div_mul_div_comm,mul_mul_mul_comm,<-kS,fs,fn,qI,qI,<-fm,show -(r*p)+ -(r*(1-p))= -(r:R) by ring,show(r:R)^k*p^k*((r:R)^(n-k)*(1-p)^(n-k))=(r:R)^n*(p^k*(1-p)^(n-k)) by
    rw[mul_mul_mul_comm,<-o3,n6 ei]]
  field_simp[Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)]
 calc X r n*((n.choose k:E)*(ofReal (p^k*(1-p)^(n-k))*(o k*q (n-k))))
     =X r n*((n.choose k:E)*ofReal (p^k*(1-p)^(n-k)))*(o k*q (n-k)):=by ring
   _=_:=by rw[f2];ring
def bo:aj dp:=bF.prod cx
instance iL:ah bo:=by unfold bo;infer_instance
def cE:aj Ev:=bF.prod bo
instance iT:ah cE:=by unfold cE;infer_instance
def bD (r:K):aj bi:=c5 r cE
instance iM (r:K):ah (bD r):=by unfold bD;infer_instance
lemma i4 {α β:Type*}[aa α][aa β]
  (x:R) (a:aj α) (b:aj β) [ai a] [ai b]:
  (ofReal x•a).prod b=ofReal x•(a.prod b):=by
 have hfin:ai (ofReal x•a):=⟨by simp[Measure.smul_apply,smul_eq_mul,ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top a univ)]⟩
 exact(lH (μ:=ofReal x•a) (ν:=b) (μν:=ofReal x•(a.prod b)) fun A B c d=>by
  rw[jY,kc,jY,jU,jU,lE])
def db (a b:R)(_:a<b):aj R:=ofReal (b-a)⁻¹•volume.restrict (Ioc a b)
lemma bA {a b:R} (c:a<b):ah (db a b c):=⟨by
 rw[db,jY,kT,Real.volume_Ioc,jU, <-kE (aD (sub_pos.2 c).le),qJ (sub_pos.2 c).ne',l7]⟩
lemma i5 {a b:R} (c:a<b):(db a b c).map (fun t=>t-a)=db 0 (b-a) (sub_pos.2 c):=by
 ext A hA;have e:af (fun t:R=>t-a):=measurable_id'.sub_const a;rw[jt e hA,db,db,jY,jY,kv,jS hA,jS (hA.preimage e)];congr 1;have f:MeasurePreserving (fun t:R=>t-a) volume volume:=measurePreserving_sub_right volume a;have d:(fun t:R=>t-a) ⁻¹' A∩Ioc a b=(fun t:R=>t-a) ⁻¹' (A∩Ioc 0 (b-a)):=by ext t;simp only[km,jP,mem_Ioc];exact and_congr_right' ⟨fun⟨h1,h2⟩=>⟨by linarith,by linarith⟩,fun⟨h1,h2⟩=>⟨by linarith,by linarith⟩⟩
 rw[d,f.measure_preimage (hA.inter mm).nullMeasurableSet]
def a5 (a b:R)(c:bi):bl:=b8 {e:Ev | a<e.1∧e.1<=b} c
def bC (a b:R)(c:bi):bl:=dm a (a5 a b c)
lemma a3 (a b:R):af (a5 a b):=dz ((jx aI aK).inter
  (jz aK aI))
lemma cA (a b:R):af (bC a b):=(cW a).comp (a3 a b)
def bQ (a b:R)(s:bl):bl:=bM (cc ((a4 s).filter fun e=> @ite Bool (a<e.1∧e.1<=b) (ao _) true false))
lemma cG (a b:R):af (bQ a b):=fun c k=>MeasurableSpace.measurableSet_iInf.2 fun n=>by
  let d:(Fin n->Ev)->bi:=fun y=>(n,fun i=>if hi:i<n then y ⟨i,hi⟩ else(a,0,false));have j:af d:=measurable_const.prodMk (aN _ fun i=>if hi:i<n then by simp only[dif_pos hi];exact aM (⟨i,hi⟩:Fin n) else by simp only[dif_neg hi];exact aI)
  suffices he:(fun y:Fin n->Ev=>bQ a b ⟨n,y⟩)=a5 a b∘d by change ag ((fun y=>bQ a b ⟨n,y⟩) ⁻¹' c);rw[he];exact((a3 a b).comp j) k
  ext y:1;refine eO.2 (eC (List.Perm.of_eq ?_))
  change((ofFn y).filter _)=_;rw[nK];induction (finRange n) with
  | nil=>rfl
  | cons i tl ih=>
   simp only[kR,j1,li,d,dif_pos i.2];by_cases g:a<(y i).1∧(y i).1<=b
   · have f:(d y).2 i.1∈{e:Ev | a<e.1∧e.1<=b}:=by simpa[d,i.2] using g
     simpa[g,f,d,i.2] using ih
   · have f:(d y).2 i.1∉{e:Ev | a<e.1∧e.1<=b}:=by simpa[d,i.2] using g
     simpa[g,f,d,i.2] using ih
lemma gp {a b:R}{T:Set Ev} (g:∀e:Ev,a<e.1∧e.1<=b->e∈T) (c:bi):bQ a b (b8 T c)=a5 a b c:=by
 classical
 unfold bQ a5 b8;rw[bh];refine eO.2 (eC (((bJ _).filter _).trans (List.Perm.of_eq ?_)))
 induction (finRange c.1) with
 | nil=>rfl
 | cons i tl ih=>
  simp only[li];by_cases f:a<(c.2 i.1).1∧(c.2 i.1).1<=b
  · have d:c.2 i.1∈{e:Ev | a<e.1∧e.1<=b}:=f
    rw[jC (g _ f),j1,jC f,jC d,ih];rfl
  · have d:c.2 i.1∉{e:Ev | a<e.1∧e.1<=b}:=f
    by_cases j:c.2 i.1∈T
    · simp only[jC j,j1,jD f,mH,↓reduceIte,jD d,ih]
    · rw[jD j,jD d,ih]
lemma cR {a b c:R} (g:0<=a) (f:b<=c) (d:bi):bQ a b (a5 0 c d)=a5 a b d:=gp (T:={e | 0<e.1∧e.1<=c}) (fun _ h=>⟨kG g h.1,h.2.trans f⟩) d
lemma d9 {α β:Type}[aa α][aa β](μ:aj α)
  [ah μ] {f:α->β} (a:af f):
  (aT fun _:N=>μ).map (fun x k=>f (x k))=aT fun _:N=>μ.map f:=by
 have:ah (μ.map f):=jr a.aemeasurable;have c:af (fun(x:N->α) k=>f (x k)):=aN _ fun k=>a.comp (aM k)
 exact sc _ fun I t b=>by
  rw[jt c (lx I.countable_toSet fun i _=>b i),show(fun(x:N->α) k=>f (x k)) ⁻¹' (I:Set N).pi t=(I:Set N).pi fun i=>f ⁻¹' t i by ext;simp,j3 _ fun i _=>(b i).preimage a]
  exact ll rfl fun i _=>(jt a (b i)).symm
lemma gE (r:K) {a b:R} (o:0<=a) (j:a<b) (p:b<=1):∃(d:aj Ev) (_:ah d),(c5 r cE).map (fun c=>(a5 a b c,b8 {e:Ev | a<e.1∧e.1<=b}ᶜ c))=((c5 (r*(b-a).toNNReal) ((db a b j).prod bo)).map fj).prod
     ((c5 (r*(1-(b-a)).toNNReal) d).map fj):=by
 have g:0<b-a:=sub_pos.2 j;have l:b-a<=1:=by linarith
 have:=bA j;let S:Set Ev:={e | a<e.1∧e.1<=b};have n:ag S:=(jx aI aK).inter (jz aK aI)
 have m:cE.restrict S=ofReal (b-a)•((db a b j).prod bo):=by
  rw[show S=Ioc a b×ˢuniv by ext ⟨_,_⟩;simp[S],cE,<-sb,pL, <-i4 _,db,smul_smul,<-kE g.le,o7 g.ne',l7,l2];congr 1;rw[bF,mR mm,lk Ioo_ae_eq_Ioc.symm]
  exact lk (ae_eq_set.2
   ⟨la (fun t ⟨⟨⟨f,h2⟩,_⟩,hn⟩=>show t=b from k9 h2 (not_lt.1 fun h=>hn ⟨f,h⟩)) lg,
   la (fun t ⟨⟨f,h2⟩,hn⟩=>hn ⟨⟨f,h2.le⟩,o.trans f.le,h2.trans_le p⟩) nw⟩)
 have k:cE Sᶜ=ofReal (1-(b-a)):=by rw[sl n,<-kT,m,jY,kb,jU,kJ,<-l7,ENNReal.ofReal_sub _ g.le]
 let d:aj Ev:=if b-a<1 then ofReal (1-(b-a))⁻¹•cE.restrict Sᶜ else cE
 have i:ah d:=⟨by
  dsimp[d];split_ifs with f
  · rw[jY,kT,k,jU, <-kE (aD (sub_pos.2 f).le),qJ (sub_pos.2 f).ne',l7]
  · exact kb⟩
 refine⟨d,i,i3 r n g.le l m ?_⟩
 dsimp[d];split_ifs with f
 · rw[smul_smul,<-kE (sub_pos.2 f).le,o7 (sub_pos.2 f).ne',l7,l2]
 · have he:b-a=1:=k9 l (not_lt.1 f)
   simp[he,Measure.restrict_eq_zero.2 (show cE Sᶜ=0 by simp[k,he])]
lemma eo (r:K) {h:R} (b:0<h) (f:h<=1):(bD r).map (a5 0 h)=(c5 (r*toNNReal h) ((db 0 h b).prod bo)).map fj:=by obtain⟨a,_,d⟩:=gE r ka b f;have:=bA b;have:ah ((c5 (r*(1-(h-0)).toNNReal) a).map fj):=jr cT.aemeasurable;have c:=congrArg (Measure.map Prod.fst) d;have g:ag {e:Ev | 0<e.1∧e.1<=h}:=(jx aI aK).inter (jz aK aI);rw[jw aK ((a3 0 h).prodMk (dz g.compl))] at c;rw[lo,kb,l2,kv] at c;exact c
lemma hQ (r:K) {a b:R} (ha:0<=a) (X:a<=b) (hb:b<=1):(bD r).map (fun c=>(a5 0 a c,bC a b c))=((bD r).map (a5 0 a)).prod ((bD r).map (a5 0 (b-a))):=by
 rcases j7 X with rfl | hlt
 · have o:∀x,a5 x x=fun _=>bM []:=fun x=>funext fun c=>eO.2 (by
    exact congrArg cc (List.filterMap_eq_nil_iff.2 fun _ _=>jD fun h:x<_∧_<=x=>ni h.2 h.1))
   have y:bC a a=fun _=>bM []:=funext fun c=>by unfold bC;rw[show a5 a a c=bM [] from congrFun (o a) c];exact p4 rfl (rT (funext fun i:Fin 0=>Fin.elim0 i))
   rw[l0,o 0,y,Measure.map_const,kb,l2];symm;refine lH fun ab t g l=> ?_
   rw[jt ((a3 0 a).prodMk aI) (g.prod l),jt (a3 0 a) g,nF _ l];by_cases hm:bM []∈t<;>simp[hm,preimage]
 · have p:0<b-a:=sub_pos.2 hlt
   have:=bA hlt;have:=bA p;obtain⟨f,_,v⟩:=gE r ha hlt hb;let S:Set Ev:={e | a<e.1∧e.1<=b};have hS:ag S:=(jx aI aK).inter (jz aK aI);have:ah ((c5 (r*(b-a).toNNReal) ((db a b hlt).prod bo)).map fj):=jr cT.aemeasurable;have:ah ((c5 (r*(1-(b-a)).toNNReal) f).map fj):=jr cT.aemeasurable;let w:bl×bl->bl×bl:=fun pq=>(bQ 0 a pq.2,dm a pq.1);have u:af w:=((cG 0 a).comp aL).prodMk ((cW a).comp aK)
   have h1:(bD r).map (fun c=>(a5 0 a c,bC a b c))=(((c5 (r*(1-(b-a)).toNNReal) f).map fj).map (bQ 0 a)).prod
      (((c5 (r*(b-a).toNNReal) ((db a b hlt).prod bo)).map fj).map (dm a)):=by
    rw[bD,show(fun c=>(a5 0 a c,bC a b c))=w∘fun c=>(a5 a b c,b8 Sᶜ c) from
      funext fun c=>n8 (gp (T:=Sᶜ) (fun _ h (hs:a<_∧_)=>h.2.not_gt hs.1) c).symm rfl,
     <-jw u ((a3 a b).prodMk (dz hS.compl)),v,
     show w=Prod.swap∘Prod.map (dm a) (bQ 0 a) from rfl,
     <-jw nW ((cW a).prodMap (cG 0 a)),
     <-jH _ _ (cW a) (cG 0 a),Measure.prod_swap]
   have:ah (((c5 (r*(b-a).toNNReal) ((db a b hlt).prod bo)).map fj).map (dm a)):=jr (cW a).aemeasurable;have z:(((c5 (r*(1-(b-a)).toNNReal) f).map fj).map (bQ 0 a))=(bD r).map (a5 0 a):=by have hf:=congrArg (Measure.map Prod.fst) h1;rw[jw aK ((a3 0 a).prodMk (cA a b)),lo,kb,l2] at hf;exact hf.symm
   rw[h1,z];congr 1;let d:Ev->Ev:=fun e=>(e.1-a,e.2)
   have s:((db a b hlt).prod bo).map d=(db 0 (b-a) p).prod bo:=by
    simpa[d,i5 hlt,Measure.map_id,Prod.map_def] using
     (jH (db a b hlt) bo (measurable_sub_const a) aJ).symm
   let m:bi->bi:=Prod.map id fun x k=>d (x k);have q:af m:=measurable_id.prodMap (aN _ fun k=>(by fun_prop:af d).comp (aM k))
   rw[eo r p (by linarith),jw (cW a) cT,show dm a∘fj=fj∘m from funext fun⟨n,x⟩=>by
     dsimp[fj,m,d,dm,bM];rw[show(ofFn fun i:Fin n=>((x i.1).1-a,(x i.1).2))=(ofFn fun i:Fin n=>x i.1).map d by simp[List.ofFn_eq_map,d],i9 a];exact p4 (pI _).symm (pm (by simp) fun i j h=>rT (by simp[(Fin.heq_ext_iff (List.length_map _).symm).1 h])),
    <-jw cT q,c5,
    show m=Prod.map id (fun x k=>d (x k)) from rfl,<-jH _ _ aJ (show af fun(x:N->Ev) k=>d (x k) from aN _ fun k=>(by fun_prop:af d).comp (aM k)),
    kk,d9 _ (by fun_prop),s];rfl
lemma eH (r:K) {a b:R} (y:0<=a) (x:a<=b) (z:b<=1):(aT fun _:N=>bD r).map
   (fun j=>(fun ch=>a5 0 a (j ch),fun ch=>bC a b (j ch)))=
  ((aT fun _:N=>bD r).map fun j ch=>a5 0 a (j ch)).prod
   ((aT fun _:N=>bD r).map fun j ch=>a5 0 (b-a) (j ch)):=by
 let n:=(bD r).map (a5 0 a);let o:=(bD r).map (a5 0 (b-a));have:ah n:=jr (a3 0 a).aemeasurable;have:ah o:=jr (a3 0 (b-a)).aemeasurable;let u:(N->bl×bl)->(N->bl)×(N->bl):=fun p=>(fun c=>(p c).1,fun c=>(p c).2);have q:af u:=by fun_prop
 rw[show(fun j:N->bi=>(fun c=>a5 0 a (j c),fun c=>bC a b (j c)))=u∘fun j c=>(a5 0 a (j c),bC a b (j c)) from rfl, <-jw q (show af fun(j:N->bi) c=>(a5 0 a (j c),bC a b (j c)) from aN _ fun c=>((a3 0 a).prodMk (cA a b)).comp (aM c)),d9 _ ((a3 0 a).prodMk (cA a b)),hQ r y x z,d9 _ (a3 0 a),d9 _ (a3 0 (b-a))];have t:IsPiSystem (squareCylinders fun _:N=>{A:Set bl | ag A}):=mM (fun _=>lA) fun _=>Set.mem_ofPred.2 jW;have s:(univ:Set (N->bl))∈squareCylinders fun _:N=>{A:Set bl | ag A}:=by rw[lf];exact mem_iUnion.2 ⟨∅,⟨fun _=>univ,fun _ _=>Set.mem_ofPred.2 jW,by simp⟩⟩
 refine(rc (lv (α:=fun _:N=>bl))
  (lv (α:=fun _:N=>bl)) t t
  ⟨fun _=>univ,fun _=>s,fun _=>mL _ _,qK univ⟩
  ⟨fun _=>univ,fun _=>s,fun _=>mL _ _,qK univ⟩ ?_).symm
 rw[lf];rintro _ ⟨_,⟨e,rfl⟩,A,hA,rfl⟩ _ ⟨_,⟨d,rfl⟩,B,hB,rfl⟩
 let f:N->Set bl:=fun i=>if i∈e then A i else univ;let g:N->Set bl:=fun i=>if i∈d then B i else univ;have l:∀i,ag (f i):=fun i=>by dsimp[f];split_ifs;exact hA i (lQ i);exact .univ
 have k:∀i,ag (g i):=fun i=>by dsimp[g];split_ifs;exact hB i (lQ i);exact .univ
 have w:(e:Set N).pi A=((e∪d:ap N):Set N).pi f:=by ext;simp only[Set.mem_pi,mg,qU,f];exact⟨fun h i _=>by split_ifs with m;exact h i m;trivial,fun h i m=>by simpa[m] using h i (inl m)⟩
 have v:(d:Set N).pi B=((e∪d:ap N):Set N).pi g:=by ext;simp only[Set.mem_pi,mg,qU,g];exact⟨fun h i _=>by split_ifs with m;exact h i m;trivial,fun h i m=>by simpa[m] using h i (inr m)⟩
 dsimp only;rw[w,v,jt q ((lx (e∪d).countable_toSet fun i _=>l i).prod
   (lx (e∪d).countable_toSet fun i _=>k i)),
  show u ⁻¹' (((e∪d:ap N):Set N).pi f×ˢ((e∪d:ap N):Set N).pi g)=((e∪d:ap N):Set N).pi fun i=>f i×ˢg i by ext;simp[u,Set.mem_pi,forall_and],
  j3 _ fun i _=>(l i).prod (k i),j3 _ fun i _=>l i,
  j3 _ fun i _=>k i,<-rP]
 exact ll rfl fun i _=>kc _ _
lemma je {a b c:R} (x:a<=b) (y:b<=c) (d:bi):a4 (a5 a c d)=a4 (a5 a b d)++(a4 (bC b c d)).map (fun e=>(e.1+b,e.2)):=by
 classical
 have w:(a4 (bC b c d)).map (fun e=>(e.1+b,e.2))=a4 (a5 b c d):=by
  unfold bC dm a4;rw[nK,my];conv_rhs=>rw[nK]
  congr 1;funext i;ext<;>simp
 rw[w];unfold a5 b8;simp only[bh];let f:Set Ev:={e | a<e.1∧e.1<=c};let k:Set Ev:={e | a<e.1∧e.1<=b};let g:Set Ev:={e | b<e.1∧e.1<=c}
 have s:List.Perm (cc ((finRange d.1).filterMap fun i=>if d.2 i.1∈f then some (d.2 i.1) else none))
   (cc ((finRange d.1).filterMap fun i=>if d.2 i.1∈k then some (d.2 i.1) else none)++cc ((finRange d.1).filterMap fun i=>if d.2 i.1∈g then some (d.2 i.1) else none)):=by
  refine(bJ _).trans (List.Perm.trans ?_
   ((bJ _).symm.append (bJ _).symm))
  induction (finRange d.1) with
  | nil=>simp
  | cons i l ih=>
   simp only[li];by_cases o:d.2 i.1∈k
   · have m:d.2 i.1∈f:=⟨o.1,o.2.trans y⟩
     have n:d.2 i.1∉g:=fun h=>ni o.2 h.1;simp only[jC m,jC o,jD n,List.cons_append];exact ih.cons _
   · by_cases n:d.2 i.1∈g
     · have m:d.2 i.1∈f:=⟨kG x n.1,n.2⟩
       simp only[jC m,jD o,jC n];exact(ih.cons _).trans List.perm_middle.symm
     · have m:d.2 i.1∉f:=fun h=>by
        by_cases u:(d.2 i.1).1<=b
        · exact o ⟨h.1,u⟩
        · exact n ⟨not_le.1 u,h.2⟩
       simp only[jD m,jD o,jD n];exact ih
 have v:cc ((finRange d.1).filterMap fun i=>if d.2 i.1∈f then some (d.2 i.1) else none)=cc ((finRange d.1).filterMap fun i=>if d.2 i.1∈k then some (d.2 i.1) else none)++cc ((finRange d.1).filterMap fun i=>if d.2 i.1∈g then some (d.2 i.1) else none):=by
  refine s.eq_of_pairwise (fun _ _ _ _=>fB) (ct _) ?_
  refine List.pairwise_append.2 ⟨ct _,ct _,fun p z q X=> ?_⟩
  have t:=(bJ _).subset z;have r:=(bJ _).subset X;simp only[List.mem_filterMap,Option.ite_none_right_eq_some] at t r;simp only[Option.some.injEq] at t r;rcases t with⟨i,-,o,rfl⟩;rcases r with⟨j,-,n,rfl⟩;exact inl (kG o.2 n.1)
 convert v
lemma iw (sv:R×R):a8 (a8 sv)=a8 sv:=by
 unfold a8;by_cases h:sv.1<=0
 · simp[h]
 · have c:0<sv.1:=not_le.1 h
   simp only[jD h];ext;· rfl
   set d:=sv.2-2*sv.1*(Int.floor (sv.2/(2*sv.1)):R);have b:=(mc (show(0:R)<2*sv.1 by linarith)).1 (nJ (sv.2/(2*sv.1)));have a:=(kI (show(0:R)<2*sv.1 by linarith)).1 (lU (sv.2/(2*sv.1)))
   have hfl:Int.floor (d/(2*sv.1))=0:=Int.floor_eq_iff.2
    ⟨by push_cast;exact pD (by linarith) (by linarith),
    by push_cast;rw[ns,ov (by linarith)];linarith⟩
   rw[hfl,oy,kW,kv]
lemma g4 {sv:R×R} (l:0<(bG sv).1):ContinuousAt a8 sv:=by
 have j:0<sv.1:=by by_contra h;simp[bG,dw,le_of_not_gt h] at l
 set k:Z:=Int.floor (sv.2/(2*sv.1))
 have a:(k:R)<sv.2/(2*sv.1):=kX (nJ _) fun g=>by
  have e:sv.2=0+2*sv.1*(k:R):=by have:=(eq_div_iff (show 2*sv.1≠0 by linarith)).1 g;linarith
  have m:(bG sv).1=0:=by change dw sv.1 sv.2=0;rw[e,eW,gn ka j.le]
  linarith
 have i:ContinuousAt (fun q:R×R=>q.2/(2*q.1)) sv:=continuousAt_snd.div (continuousAt_const.mul continuousAt_fst) (by linarith)
 refine(Continuous.continuousAt (f:=fun p:R×R=>(p.1,p.2-2*p.1*(k:R)))
  (by fun_prop)).congr ?_
 filter_upwards[continuousAt_fst.eventually (ng j),i.eventually (ng a),i.eventually (nY (lU _))] with p b c d
 unfold a8;rw[jD (not_le.2 b),Int.floor_eq_iff.2 ⟨c.le,d⟩]
def bu (v:R):R:=if 0<=v∧v<1 then v else 0
lemma dc (v:R):0<=bu v∧bu v<1:=by unfold bu;split_ifs with h;exact h;exact⟨ka,ks⟩
lemma ea {v:R} (a:v∈Ico (0:R) 1):bu v=v:=jC a
lemma ca:af bu:=j4 ((jz aI aJ).inter
  (jx aJ aI)) aJ aI
def a7 (ch:ℕ) (m:dp)(sv:R×R):R×R:=
 let a:=bG sv
 match ch with
 | 0=>cm (a.1+bg m.1) a.2 m.2
 | 1=>cm a.1 (a.2+bg m.1) m.2
 | k+2=>
  let u:=((k/2:ℕ):R)+bu m.1
  if k % 2=0 then(if u<a.1 then cm u a.2 m.2 else sv)
  else(if u<a.2 then cm a.1 u m.2 else sv)
lemma bn:af bG:=eX.prodMk (measurable_fst.sub eX)
lemma dX (ch:N):af (fun p:dp×(R×R)=>a7 ch p.1 p.2):=by
 have b:af (fun p:dp×(R×R)=>bG p.2):=bn.comp aL;have d:af (fun p:dp×(R×R)=>p.1.1):=measurable_fst.comp aK;have c:af (fun p:dp×(R×R)=>p.1.2):=measurable_snd.comp aK
 match ch with
 | 0=>exact bL.comp (((measurable_fst.comp b).add
   (bt.comp d)).prodMk ((measurable_snd.comp b).prodMk c))
 | 1=>exact bL.comp ((measurable_fst.comp b).prodMk
   (((measurable_snd.comp b).add (bt.comp d)).prodMk c))
 | k+2=>
  have e:=(aI (a:=((k/2:N):R))).add (ca.comp d);dsimp only[a7];by_cases f:k % 2=0
  · simp only[jC f];exact j4 (jx e (measurable_fst.comp b))
     (bL.comp (e.prodMk ((measurable_snd.comp b).prodMk c))) aL
  · simp only[jD f];exact j4 (jx e (measurable_snd.comp b))
     (bL.comp ((measurable_fst.comp b).prodMk (e.prodMk c))) aL
def fI (ch:ℕ) (m:dp):R:=if ch=0∨ch=1 then bg m.1 else 0
lemma cy {ch:N}{m:dp}{sv:R×R} (a:0<=sv.1):0<=(a7 ch m sv).1∧(a7 ch m sv).1<=sv.1+fI ch m:=by
 have d:=dW a;have b:(bG sv).1+(bG sv).2=sv.1:=by simp[bG]
 have he:=br m.1
 match ch with
 | 0=>simp only[a7,cm,fI,true_or,↓reduceIte];constructor<;>linarith
 | 1=>simp only[a7,cm,fI,or_true,↓reduceIte];constructor<;>linarith
 | k+2=>
  have c:0<=((k/2:N):R)+bu m.1:=kB (jV _) (dc m.1).1;rw[show fI (k+2) m=0 by simp[fI],lb];dsimp only[a7]
  split_ifs<;>refine⟨by first | exact a | (dsimp[cm];linarith),
   by first | exact ka | (dsimp[cm];linarith)⟩
lemma iW {ch a:ℕ}{m:dp}{sv:R×R}
  (d:0<=sv.1) (i:sv.1<(a:R)) (c:2*a+2<=ch):
  a7 ch m sv=sv:=by
 obtain⟨k,rfl⟩:∃k,ch=k+2:=⟨ch-2,by omega⟩;have e:(a:R)<=((k/2:ℕ):R):=by exact_mod_cast (show a<=k/2 by omega)
 have f:=(dc m.1).1;have g:=dW d;have b:(bG sv).1+(bG sv).2=sv.1:=by simp[bG]
 dsimp only[a7];split_ifs<;>first | rfl | linarith
lemma gq (ch:N)(m:dp) {sv:R×R} (b:0<=sv.1):a8 (a7 ch m (a8 sv))=a8 (a7 ch m sv):=by
 have a:=en b
 match ch with
 | 0=>simp[a7,a]
 | 1=>simp[a7,a]
 | k+2=>dsimp only[a7];rw[a];split_ifs<;>simp[iw]
abbrev cF:=R×ℕ×dp
def dY (p q:cF):Prop:=p.1<q.1∨(p.1=q.1∧(p.2.1<q.2.1∨(p.2.1=q.2.1∧(p.2.2.1<q.2.2.1∨(p.2.2.1=q.2.2.1∧(p.2.2.2=false∨q.2.2.2=true))))))
lemma jf (p q:cF):dY p q∨dY q p:=by
 rcases mY p.1 q.1 with h | h | h
 · exact inl (inl h)
 · rcases mY p.2.1 q.2.1 with h1 | h1 | h1
   · exact inl (inr ⟨h,inl h1⟩)
   · rcases mY p.2.2.1 q.2.2.1 with h2 | h2 | h2
     · exact inl (inr ⟨h,inr ⟨h1,inl h2⟩⟩)
     · cases hp:p.2.2.2<;>cases hq:q.2.2.2
       · exact inl (inr ⟨h,inr ⟨h1,inr ⟨h2,inl hp⟩⟩⟩)
       · exact inl (inr ⟨h,inr ⟨h1,inr ⟨h2,inl hp⟩⟩⟩)
       · exact inr (inr ⟨h.symm,inr ⟨h1.symm,inr ⟨h2.symm,inl hq⟩⟩⟩)
       · exact inl (inr ⟨h,inr ⟨h1,inr ⟨h2,inr hq⟩⟩⟩)
     · exact inr (inr ⟨h.symm,inr ⟨h1.symm,inl h2⟩⟩)
   · exact inr (inr ⟨h.symm,inl h1⟩)
 · exact inr (inl h)
lemma jg {a b c:cF} (e:dY a b)(d:dY b c):dY a c:=by
 rcases e with e | ⟨e1,e⟩
 · rcases d with d | ⟨f1,_⟩;exact inl (e.trans d);exact inl (f1▸e)
 · rcases d with d | ⟨f1,d⟩;exact inl (e1.symm▸d)
   refine inr ⟨e1.trans f1,?_⟩
   rcases e with e | ⟨e2,e⟩
   · rcases d with d | ⟨f2,_⟩;exact inl (e.trans d);exact inl (f2▸e)
   · rcases d with d | ⟨f2,d⟩;exact inl (e2.symm▸d)
     refine inr ⟨e2.trans f2,?_⟩
     rcases e with e | ⟨e3,e⟩
     · rcases d with d | ⟨f3,_⟩;exact inl (e.trans d);exact inl (f3▸e)
     · rcases d with d | ⟨f3,d⟩;exact inl (e3.symm▸d)
       refine inr ⟨e3.trans f3,?_⟩
       rcases e with ha | hb;· exact inl ha
       rcases d with hc | hd;· cases hb.symm.trans hc
       exact inr hd
lemma g5 {a b:cF} (d:dY a b)(c:dY b a):a=b:=by
 rcases a with⟨m,k,l,f⟩;rcases b with⟨i,j,g,e⟩;dsimp only[dY] at d c;rcases d with d | ⟨rfl,d⟩
 · rcases c with c | ⟨c,_⟩<;>linarith
 · rcases c with c | ⟨-,c⟩;· linarith
   rcases d with d | ⟨rfl,d⟩
   · rcases c with c | ⟨c,_⟩<;>omega
   · rcases c with c | ⟨-,c⟩;· omega
     rcases d with d | ⟨rfl,d⟩
     · rcases c with c | ⟨c,_⟩<;>linarith
     · rcases c with c | ⟨-,c⟩;· linarith
       cases f<;>cases e<;>simp at d c ⊢
lemma hW:ag {a:cF×cF | dY a.1 a.2}:=by
 have d:af (fun a:cF×cF=>a.1.1):=by fun_prop
 have b:af (fun a:cF×cF=>a.2.1):=by fun_prop
 have f:af (fun a:cF×cF=>a.1.2.1):=by fun_prop
 have c:af (fun a:cF×cF=>a.2.2.1):=by fun_prop
 have e:af (fun a:cF×cF=>a.1.2.2.1):=by fun_prop
 have g:af (fun a:cF×cF=>a.2.2.2.1):=by fun_prop
 have i:af (fun a:cF×cF=>a.1.2.2.2):=by fun_prop
 have j:af (fun a:cF×cF=>a.2.2.2.2):=by fun_prop
 exact(jx d b).union <| (jv d b).inter <|
  (jx f c).union <| (jv f c).inter <|
   (jx e g).union <| (jv e g).inter <|
    (jv i aI).union (jv j aI)
def dd (l:List cF):List cF:= @List.insertionSort cF dY (fun a b=>ao (dY a b)) l
lemma cn (l:List cF):(dd l).Perm l:=by classical exact List.perm_insertionSort dY l
lemma b9 (l:List cF):(dd l).Pairwise dY:=by
 classical
 have:Std.Total dY:=⟨jf⟩;have:IsTrans cF dY:=⟨fun _ _ _=>jg⟩;exact List.pairwise_insertionSort dY l
lemma cB {a b:List cF} (d:a.Perm b) (c:b.Pairwise dY):dd a=b:=((cn a).trans d).eq_of_pairwise (fun _ _ _ _=>g5) (b9 a) c
def bd (C:ℕ) (evs:ℕ->bl):List cF:=dd ((List.range C).flatMap fun a=>(a4 (evs a)).map fun e=>(e.1,a,e.2))
lemma cr {C:N}{evs:N->bl}{e:cF}:e∈bd C evs↔e.2.1<C∧(e.1,e.2.2)∈a4 (evs e.2.1):=by
 unfold bd;rw[(cn _).mem_iff,List.mem_flatMap]
 exact⟨fun⟨ch,hch,hm⟩=>by
   rcases List.mem_map.1 hm with⟨⟨t,m⟩,htm,rfl⟩;exact⟨List.mem_range.1 hch,htm⟩,
  fun⟨hC,hm⟩=>⟨e.2.1,List.mem_range.2 hC,List.mem_map.2 ⟨(e.1,e.2.2),hm,by cases e;rfl⟩⟩⟩
lemma f9 {C₁ a:ℕ} (i:C₁<=a) (evs:ℕ->bl):(bd a evs).filter
   (fun e=> @ite Bool (e.2.1<C₁) (ao _) true false)=
   bd C₁ evs:=by
 let c:cF->Bool:=fun e=> @ite Bool (e.2.1<C₁) (ao _) true false;symm;refine cB ?_ ((b9 _).filter c)
 refine(List.Perm.trans (List.Perm.of_eq ?_) ((cn _).filter c).symm)
 have:∀d:ℕ,(((List.range (C₁+d)).flatMap fun b=>(a4 (evs b)).map fun e=>(e.1,b,e.2)).filter c)=(List.range C₁).flatMap fun b=>(a4 (evs b)).map fun e=>(e.1,b,e.2):=by
  intro d;induction d with
  | zero=>
   simp only[lb];refine List.filter_eq_self.2 fun e he=> ?_
   rcases List.mem_flatMap.1 he with⟨b,f,g⟩;rcases List.mem_map.1 g with⟨_,-,rfl⟩;exact jC (List.mem_range.1 f)
  | succ k ih=>
   rw[<-Nat.add_assoc,lS,k2,nX,ih,kF,List.filter_eq_nil_iff.2 fun e he=>by
     rcases List.mem_map.1 he with⟨_,-,rfl⟩;simp[c,show ¬C₁+k<C₁ by omega],
    List.append_nil]
 rw[show a=C₁+(a-C₁) by omega,this]
lemma bv {a b:R}{c:bi}{e:Ev} (he:e∈a4 (a5 a b c)):a<e.1∧e.1<=b:=by
 unfold a5 b8 at he;rw[bh] at he;rcases List.mem_filterMap.1 ((bJ _).subset he) with⟨i,-,d⟩;by_cases f:a<(c.2 i.1).1∧(c.2 i.1).1<=b
 · have hm':c.2 i.1∈{e:Ev | a<e.1∧e.1<=b}:=f
   rw[jC hm',Option.some.injEq] at d;exact d▸f
 · have hm':c.2 i.1∉{e:Ev | a<e.1∧e.1<=b}:=f;rw[jD hm'] at d;cases d
lemma cI {a b:R}{c:bi}{e:Ev} (he:e∈a4 (bC a b c)):0<e.1∧e.1<=b-a:=by
 rcases List.mem_ofFn.1 he with⟨i,rfl⟩
 have h:=bv (a:=a) (b:=b) (c:=c) (e:=((a5 a b c).2 i))
  (List.mem_ofFn.2 ⟨i,rfl⟩)
 dsimp[bC,dm];exact⟨by linarith,by linarith⟩
lemma fP (C:N) {a b c:R} (k:a<=b) (m:b<=c) (d:N->bi):bd C (fun ch=>a5 a c (d ch))=bd C (fun ch=>a5 a b (d ch))++(bd C (fun ch=>bC b c (d ch))).map (fun e=>(e.1+b,e.2)):=by
 have f:((bd C (fun ch=>bC b c (d ch))).map
   (fun e:cF=>(e.1+b,e.2))).Pairwise dY:=
  List.Pairwise.map _ (fun p q j=>j.elim (fun h=>inl (by dsimp;linarith))
   fun⟨h,hr⟩=>inr ⟨by dsimp;linarith,hr⟩) (b9 _)
 refine cB ?_ (List.pairwise_append.2 ⟨b9 _,f,fun p s q r=>by
  have o:=(bv (cr.1 s).2).2;rcases List.mem_map.1 r with⟨t,g,rfl⟩;have n:=(cI (cr.1 g).2).1
  exact inl (by dsimp;linarith)⟩)
 have i:(bd C (fun ch=>a5 a b (d ch))++(bd C (fun ch=>bC b c (d ch))).map (fun e=>(e.1+b,e.2))).Perm
   (((List.range C).flatMap fun ch=>(a4 (a5 a b (d ch))).map fun e=>(e.1,ch,e.2))++
   ((List.range C).flatMap fun ch=>((a4 (bC b c (d ch))).map fun e=>(e.1+b,e.2)).map fun e=>(e.1,ch,e.2))):=
  (cn _).append (((cn _).map (fun e:cF=>(e.1+b,e.2))).trans
   (List.Perm.of_eq (by
    induction (List.range C) with
    | nil=>simp
    | cons ch l ih=>simp[List.map_append,List.map_map,comp_def,ih])))
 refine List.Perm.trans ?_ i.symm
 induction (List.range C) with
 | nil=>simp
 | cons ch l ih=>
  simp only[qz,je k m (d ch),oH,qA];refine List.Perm.append_left _ ((ih.append_left _).trans ?_)
  rw[<-qA,<-qA];exact List.Perm.append_right _ List.perm_append_comm
lemma gy (a:R)(c:bi):(a5 a a c).1=0:=by
 unfold a5 b8;change(cc _).length=0
 convert (show(cc []).length=0 by simp[cc])
 exact List.filterMap_eq_nil_iff.2 fun i _=>jD fun⟨h1,h2⟩=>ni h2 h1
lemma eY {C:N}{evs:N->bl} (d:∀ch<C,(evs ch).1=0):bd C evs=[]:=by
 have a:((List.range C).flatMap fun ch=>(a4 (evs ch)).map fun e=>(e.1,ch,e.2))=[]:=List.flatMap_eq_nil_iff.2 fun ch b=>by have c:=d ch (List.mem_range.1 b);cases hs:evs ch with | mk n f=>simp[hs] at c;subst c;simp[a4]
 unfold bd;rw[a];simp[dd]
def bp (s:bl):Ev:=if h:s.1=1 then s.2 ⟨0,h▸pJ⟩ else(0,0,false)
lemma fv {C a:ℕ}{evs:ℕ->bl} (b:a<C)
  (i:(evs a).1=1) (l:∀ch<C,ch≠a->(evs ch).1=0):
  bd C evs=[((bp (evs a)).1,a,(bp (evs a)).2)]:=by
 have j:a4 (evs a)=[bp (evs a)]:=by revert i;rcases evs a with⟨n,f⟩;rintro rfl;simp[bp,a4]
 have hfl:∀m,m<=C->((List.range m).flatMap fun ch=>(a4 (evs ch)).map fun e=>(e.1,ch,e.2))=if a<m then [((bp (evs a)).1,a,(bp (evs a)).2)] else []:=fun m=>by
  induction m with
  | zero=>simp
  | succ k ih=>
   intro o;rw[lS,k2,ih (by omega),kF];by_cases d:a=k
   · subst d;simp[j]
   · have g:=l k (by omega) (Ne.symm d)
     have c:a4 (evs k)=[]:=by revert g;rcases evs k with⟨n,f⟩;rintro rfl;simp[a4]
     rw[c];simp[show(a<k+1)↔(a<k) by omega]
 unfold bd;rw[hfl C ka,jC b];simp[dd]
def bq (β:K->R) (h:R):List cF->R->R×R->R×R
 | [],a,sv=>(sv.1,sv.2+(β (toNNReal h)-β (toNNReal a)))
 | (s,ch,m) :: tl,a,sv=>
  bq β h tl s (a7 ch m (sv.1,sv.2+(β (toNNReal s)-β (toNNReal a))))
lemma fC (β:K->R) (h a:R)(d c:List cF):∀(b:R) (sv:R×R),bq β h (d++c) b sv=bq β h c a (bq β a d b sv):=by
 induction d with
 | nil=>
  intro b sv;cases c with
  | nil=>simp[bq];ring
  | cons e tl=>rcases e with⟨s,f,m⟩;simp only[List.nil_append,bq];congr 2;ring
 | cons e tl ih=>intro b sv;rcases e with⟨s,f,m⟩;exact ih s _
lemma ja (β:K->R) {a h:R} (j:0<=a) (k:0<=h) (l:List cF):∀{b:R},0<=b->(∀e∈l,0<=e.1)->∀sv:R×R,bq (fun w=>β (toNNReal a+w)-β (toNNReal a)) h l b sv=bq β (a+h) (l.map fun e=>(e.1+a,e.2)) (b+a) sv:=by
 have d:∀{x:R},0<=x->toNNReal a+toNNReal x=(a+x).toNNReal:=fun g=>by ext;simp[Real.coe_toNNReal _ j,Real.coe_toNNReal _ g,Real.coe_toNNReal _ (add_nonneg j g)]
 induction l with
 | nil=>
  intro b c _ sv;simp only[r2,bq,d k,d c,od b a];congr 1;ring
 | cons e tl ih=>
  intro b c hl sv;rcases e with⟨s,o,m⟩;have i:0<=s:=hl _ kM;simp only[kR,bq,ih i fun n f=>hl n (lF _ f)];congr 3;rw[d i,d c,od s a,od b a];ring
def fh (l:List cF):R:=(l.map fun e=>fI e.2.1 e.2.2).sum
lemma iC (l:List cF):0<=fh l:=mo fun _ a=>by rcases List.mem_map.1 a with⟨e,-,rfl⟩;unfold fI;split_ifs;exact br _;exact ka
lemma dZ (β:K->R) (h:R):∀(l:List cF) (a:R) {sv:R×R},0<=sv.1->0<=(bq β h l a sv).1∧(bq β h l a sv).1<=sv.1+fh l
 | [],_,_,hS=>by simp[bq,fh,hS]
 | (s,ch,m) :: tl,a,sv,hS=>by
  let sh:R×R:=(sv.1,sv.2+(β (toNNReal s)-β (toNNReal a)));obtain⟨g,d⟩:=cy (ch:=ch) (m:=m) (sv:=sh) hS;obtain⟨c,f⟩:=dZ β h tl s g;refine⟨c,?_⟩
  have b:(bq β h tl s (a7 ch m sh)).1<=(a7 ch m sh).1+(tl.map fun e=>fI e.2.1 e.2.2).sum:=f;have i:(a7 ch m sh).1<=sv.1+fI ch m:=d
  change(bq β h tl s (a7 ch m sh)).1<=sv.1+(fI ch m+(tl.map fun e=>fI e.2.1 e.2.2).sum)
  linarith
lemma e6 (β:K->R) (h:R) {a C:ℕ} (c:2*a+2<=C):∀(l:List cF) (b:R) {sv:R×R},0<=sv.1->sv.1+fh l<(a:R)->bq β h l b sv=bq β h (l.filter fun e=> @ite Bool (e.2.1<C) (ao _) true false)
     b sv
 | [],_,_,_,_=>rfl
 | (s,ch,m) :: tl,b,sv,hS,hlt=>by
  have g:0<=fI ch m:=by unfold fI;split_ifs;exact br _;exact ka
  have j:=iC tl;have k:sv.1+(fI ch m+fh tl)<(a:R):=hlt;let sh:R×R:=(sv.1,sv.2+(β (toNNReal s)-β (toNNReal b)));by_cases d:ch<C
  · simp only[j1,jC d,bq]
    obtain⟨o,p⟩:=cy (ch:=ch) (m:=m) (sv:=sh) hS;exact e6 β h c tl s o (by linarith[show sh.1=sv.1 from rfl])
  · simp only[j1,jD d,bq]
    have f:a7 ch m sh=sh:=iW hS (by change sv.1<_;linarith) (by omega)
    change bq β h tl s (a7 ch m sh)=_;rw[f];rw[e6 β h c tl s (show 0<=sh.1 from hS) (by change sv.1+_<_;linarith)]
    simp only[jD (show ¬(false=true) by simp)]
    cases(tl.filter fun e=> @ite Bool (e.2.1<C) (ao _) true false) with
    | nil=>simp only[bq,sh];ext;rfl;dsimp;ring
    | cons e' tl'=>
     rcases e' with⟨i,n,q⟩;simp only[bq];have:(sh.1,sh.2+(β (toNNReal i)-β (toNNReal s)))=(sv.1,sv.2+(β (toNNReal i)-β (toNNReal b))):=by ext;rfl;dsimp[sh];ring
     rw[this]
lemma fl (β:K->R) (h:R):∀(l:List cF) (a:R) {sv:R×R},0<=sv.1->a8 (bq β h l a (a8 sv))=a8 (bq β h l a sv)
 | [],_,sv,_=>gx sv _
 | (s,ch,m) :: tl,a,sv,hS=>by
  simp only[bq];have d:(a8 sv).1=sv.1:=by unfold a8;split_ifs<;>linarith
  let b:R×R:=((a8 sv).1,(a8 sv).2+(β (toNNReal s)-β (toNNReal a)));let c:R×R:=(sv.1,sv.2+(β (toNNReal s)-β (toNNReal a)));have e:0<=(a7 ch m b).1:=(cy (show 0<=b.1 from d▸hS)).1;have f:0<=(a7 ch m c).1:=(cy (show 0<=c.1 from hS)).1;change a8 (bq β h tl s (a7 ch m b))=a8 (bq β h tl s (a7 ch m c));rw[<-fl β h tl s e,<-fl β h tl s f, <-gq ch m (show 0<=b.1 from d▸hS),show a8 b=a8 c from gx sv _,gq ch m (show 0<=c.1 from hS)]
def eb (evs:ℕ->bl):R:=((a4 (evs 0)).map fun e=>bg e.2.1).sum+((a4 (evs 1)).map fun e=>bg e.2.1).sum
lemma ix (evs:N->bl):0<=eb evs:=kB (mo fun _ h=>by rcases List.mem_map.1 h with⟨_,-,rfl⟩;exact br _)
  (mo fun _ h=>by rcases List.mem_map.1 h with⟨_,-,rfl⟩;exact br _)
lemma ex (C:N)(evs:N->bl):fh (bd C evs)<=eb evs:=by
 unfold fh bd;rw[((cn _).map _).sum_eq]
 have b:∀a,(((a4 (evs a)).map fun e=>(e.1,a,e.2)).map
   fun e:cF=>fI e.2.1 e.2.2).sum=
   if a=0∨a=1 then((a4 (evs a)).map fun e=>bg e.2.1).sum else 0:=fun a=>by
  rw[my];by_cases h:a=0∨a=1
  · rw[jC h];congr 1;ext e;simp[fI,h]
  · rw[jD h];exact List.sum_eq_zero fun _ d=>by rcases List.mem_map.1 d with⟨_,-,rfl⟩;simp[fI,h]
 have f:0<=((a4 (evs 0)).map fun e=>bg e.2.1).sum:=mo fun _ h=>by rcases List.mem_map.1 h with⟨_,-,rfl⟩;exact br _
 have c:0<=((a4 (evs 1)).map fun e=>bg e.2.1).sum:=mo fun _ h=>by rcases List.mem_map.1 h with⟨_,-,rfl⟩;exact br _
 induction C with
 | zero=>simp[ix]
 | succ m ih=>
  rw[lS,k2,oH,List.sum_append,kF,b m]
  match m with
  | 0=>simp[eb,c]
  | 1=>rw[List.range_one,kF,b 0];simp[eb]
  | k+2=>simpa using ih
def bO (sv:R×R)(evs:ℕ->bl):ℕ:=2*(floor (max 0 sv.1+eb evs)+1)+2
def dN (C:ℕ) (β:K->R) (h:R)(evs:ℕ->bl) (sv:R×R):R×R:=bq β h (bd C evs) 0 sv
def bR (β:K->R) (h:R)(evs:ℕ->bl) (sv:R×R):R×R:=dN (bO sv evs) β h evs sv
lemma cw {C:N} (β:K->R) (h:R)(evs:N->bl) {sv:R×R}
  (d:0<=sv.1) (c:bO sv evs<=C):
  dN C β h evs sv=bR β h evs sv:=by
 let a:=floor (max 0 sv.1+eb evs)+1;have b:sv.1+fh (bd C evs)<(a:R):=by have e:max 0 sv.1+eb evs<(a:R):=(by simpa[a] using jM (max 0 sv.1+eb evs));linarith[ex C evs,kZ (0:R) sv.1]
 unfold bR dN;rw[e6 β h (show 2*a+2<=bO sv evs from ka) _ 0 d b,f9 c]
lemma cZ (β:K->R) (h:R)(evs:N->bl) {sv:R×R} (c:0<=sv.1):0<=(bR β h evs sv).1∧(bR β h evs sv).1<=sv.1+eb evs:=by
 obtain⟨b,a⟩:=dZ β h (bd (bO sv evs) evs) 0 c
 exact⟨b,a.trans (pu (ex _ _) _|>fun _=>by
  linarith[ex (bO sv evs) evs])⟩
lemma gr (β:K->R) (a:R)(b:N->bi)(sv:R×R):bR β 0 (fun ch=>a5 a a (b ch)) sv=sv:=by unfold bR dN;rw[eY (fun ch _=>gy a (b ch))];simp[bq]
lemma iD (β:K->R) {a b:R} (n:0<=a) (i:a<=b)
  (d:N->bi) {sv:R×R} (k:0<=sv.1):
  bR (fun w=>β (toNNReal a+w)-β (toNNReal a)) (b-a) (fun ch=>bC a b (d ch))
   (bR β a (fun ch=>a5 0 a (d ch)) sv)=
   bR β b (fun ch=>a5 0 b (d ch)) sv:=by
 set c:=bR β a (fun ch=>a5 0 a (d ch)) sv;have f:0<=c.1:=(cZ β a _ k).1
 obtain⟨C,l,j,m⟩:∃C,bO sv (fun ch=>a5 0 b (d ch))<=C∧bO sv (fun ch=>a5 0 a (d ch))<=C∧bO c (fun ch=>bC a b (d ch))<=C:=⟨max (bO sv (fun ch=>a5 0 b (d ch)))
   (max (bO sv (fun ch=>a5 0 a (d ch))) (bO c (fun ch=>bC a b (d ch)))),
   kr _ _,(kr _ _).trans (kZ _ _),
   (kZ _ _).trans (kZ _ _)⟩
 have p:=(cw (fun w=>β (toNNReal a+w)-β (toNNReal a)) (b-a)
  (fun ch=>bC a b (d ch)) f m).symm
 have o:=(cw β b (fun ch=>a5 0 b (d ch)) k l).symm;have q:c=dN C β a (fun ch=>a5 0 a (d ch)) sv:=(cw β a (fun ch=>a5 0 a (d ch)) k j).symm;rw[p,o];dsimp only[dN];rw[fP C n i d,fC β b a];change _=bq β b _ a (dN C β a _ sv);rw[<-q]
 have g:=ja β n (aC i) (bd C (fun ch=>bC a b (d ch))) ka
  (fun e he=>(cI (cr.1 he).2).1.le) c
 rw[ns,oV] at g;exact g
lemma fo (β:K->R) (h:R)(evs:N->bl) {sv:R×R} (b:0<=sv.1):a8 (bR β h evs (a8 sv))=a8 (bR β h evs sv):=by
 have a:bO (a8 sv) evs=bO sv evs:=by unfold bO a8;split_ifs with h0;rw[show sv.1=0 by linarith];rfl
 unfold bR dN;rw[a];exact fl β h _ 0 b
def iE (k n:ℕ):K:=⟨(n:R)/(2^k:R),by positivity⟩
def bS (β:K->R) (t:K):R:=(liminf (fun k:ℕ=>((β (iE k (floor ((t:R)*(2^k:R))))):EReal))
  atTop).toReal
lemma bT {β:K->R} (d:Continuous β):bS β=β:=by
 ext t
 have g:Tendsto (fun k:N=>iE k (floor ((t:R)*(2^k:R)))) atTop (𝓝 t):=by
  rw[sr];intro e c;obtain⟨a,j⟩:=m4 (1/e);refine⟨a,fun k f=> ?_⟩
  have b:(0:R)<(2^k:R):=(by positivity);have m:=kD (show 0<=(t:R)*(2^k:R) by positivity);have l:=jM ((t:R)*(2^k:R));change |(floor ((t:R)*(2^k:R)):R)/(2^k:R)-(t:R)| <e;refine(abs_le.2 (?_: -(1/(2^k:R))<=_∧_<=1/(2^k:R))).trans_lt ?_
  · exact⟨le_sub_iff_add_le.2 (by rw[show -(1/(2^k:R))+(t:R)=((t:R)*(2^k:R)-1)/(2^k:R) by field_simp;ring];exact j6 (by linarith) b.le),sub_le_iff_le_add.2 (by rw[show 1/(2^k:R)+(t:R)=((t:R)*(2^k:R)+1)/(2^k:R) by field_simp;ring];exact j6 (by linarith) b.le)⟩
  rw[kI b];have i:(k:R)<(2^k:R):=(by exact_mod_cast qa (n:=k));nlinarith[(kI c).1 j,show(a:R)<=(k:R) from aF f]
 have he:Tendsto (fun k:N=>((β (iE k (floor ((t:R)*(2^k:R))))):EReal))
   atTop (𝓝 ((β t:R):EReal)):=
  (continuous_coe_real_ereal.continuousAt.tendsto.comp (d.continuousAt.tendsto.comp g))
 unfold bS;rw[he.liminf_eq,EReal.toReal_coe]
lemma hY:af (fun p:(K->R)×K=>bS p.1 p.2):=by
 have c:af EReal.toReal:=by
  refine measurable_of_Ioi fun r=> ?_
  have:EReal.toReal ⁻¹' Ioi r=Ioo (r:EReal) ⊤ ∪(if r<0 then({⊥,⊤}:Set EReal) else ∅):=by ext z;induction z using EReal.rec<;>simp
  rw[this];exact measurableSet_Ioo.union (by split_ifs<;>simp)
 refine c.comp (Measurable.liminf fun k=>continuous_coe_real_ereal.measurable.comp fun a d=> ?_)
 have b:af (fun t:K=>floor ((t:R)*(2^k:R))):=av (NNReal.continuous_coe.measurable.mul_const _);have:(fun p:(K->R)×K=>p.1 (iE k (floor ((p.2:R)*(2^k:R))))) ⁻¹' a=⋃n:N,{p | floor ((p.2:R)*(2^k:R))=n}∩{p | p.1 (iE k n)∈a}:=by ext ⟨_,_⟩;simp
 rw[this];exact jT fun n=>(jv (b.comp aL) aI).inter
   (d.preimage ((aM (iE k n)).comp aK))
abbrev eI:=Σ n:ℕ,Fin n->cF
lemma cK {α β:Type}[aa β]{X:N->Type}
  [∀n,aa (X n)] {g:α->Σ n,X n}[aa α] (r:af g)
  {F:∀n,α->(X n)->β} (t:∀n,af (fun p:α×X n=>F n p.1 p.2)):
  af (fun a=>F (g a).1 a (g a).2):=fun b m=>by
 have i:af (fun s:Σ n,X n=>s.1):=fun A _=>MeasurableSpace.measurableSet_iInf.2 fun n=>by change ag {x:X n | n∈A};by_cases h:n∈A<;>simp[h]
 have:(fun a=>F (g a).1 a (g a).2) ⁻¹' b=⋃n:N,{a | (a,g a)∈{p:α×(Σ k,X k) | ∃h:p.2.1=n,F n p.1 (h▸p.2.2)∈b}}:=by ext a;simp only[jP,mK,kz];exact⟨fun h=>⟨(g a).1,rfl,h⟩,fun⟨_,hn,h⟩=>by subst hn;exact h⟩
 rw[this];refine jT fun n=>MeasurableSet.preimage ?_ (measurable_id.prodMk r)
 by_cases e:Nonempty (X n)
 · obtain⟨j⟩:=e
   let c:(Σ k,X k)->X n:=fun s=>if h:s.1=n then h▸s.2 else j
   have f:af c:=fun A l=>MeasurableSpace.measurableSet_iInf.2 fun k=>by
    by_cases d:k=n
    · subst d;change ag ((fun x:X k=>c ⟨k,x⟩) ⁻¹' A);simpa[c] using l
    · have:(fun x:X k=>c ⟨k,x⟩)=fun _=>j:=by ext;simp[c,d]
      change ag ((fun x:X k=>c ⟨k,x⟩) ⁻¹' A);rw[this];exact aI l
   have o:{p:α×(Σ k,X k) | ∃h:p.2.1=n,F n p.1 (h▸p.2.2)∈b}={p | p.2.1=n}∩(fun p:α×(Σ k,X k)=>(p.1,c p.2)) ⁻¹' ((fun q:α×X n=>F n q.1 q.2) ⁻¹' b):=by ext ⟨a,k,x⟩;simp only[kz,km,jP,c];exact⟨fun⟨d,h⟩=>by subst d;simpa using h,fun⟨d,h⟩=>by subst d;exact⟨rfl,by simpa using h⟩⟩
   rw[o];exact(jv (i.comp aL) aI).inter
    (((t n) m).preimage (ad (f.comp aL)))
 · have:{p:α×(Σ k,X k) | ∃h:p.2.1=n,F n p.1 (h▸p.2.2)∈b}=∅:=by
    ext ⟨_,k,x⟩;simp only[kz,sK,iff_false]
    rintro⟨rfl,_⟩;exact e ⟨x⟩
   simp[this]
lemma ec {β:Type}[aa β]{F:bl->β}
  (b:∀n,af (fun f:Fin n->Ev=>F ⟨n,f⟩)):af F:=
 fun _ a=>MeasurableSpace.measurableSet_iInf.2 fun n=>(b n) a
lemma ce:af (Sigma.fst:bl->N):=ec fun _=>aI
lemma cb:af bp:=ec fun n=>by
  by_cases a:n=1;· subst a;exact aM (0:Fin 1)
  · simp only[bp,dif_neg a];exact aI
def gF (C:ℕ) (evs:ℕ->bl):eI:=⟨(bd C evs).length,(bd C evs).get⟩
lemma d3 (C:ℕ):af (gF C):=by
 classical
 have c1:∀n,af (@Sigma.mk ℕ (fun k=>Fin k->cF) n):=fun n _ hE=>MeasurableSpace.measurableSet_iInf.1 hE n
 have a1:∀n,(fun y:Fin n->cF=>(⟨(ofFn y).length,(ofFn y).get⟩:eI))= @Sigma.mk ℕ (fun k=>Fin k->cF) n:=fun n=>by
  ext y:1;refine p4 List.length_ofFn (pm (by simp) fun i j b1=>rT ?_)
  have u:i.1=j.1:=(oG List.length_ofFn).1 b1;simp[u]
 let v:∀{m:ℕ},cF->(Fin m->cF)->(Fin (m+1)->cF):=fun a t=>Fin.cases a t;have a0:∀{m} (b:cF) (t:Fin m->cF),ofFn (v b t)=b :: ofFn t:=fun _ _=>by rw[lu];rfl
 have dl:∀k,∃X:cF->(Fin k->cF)->(Fin (k+1)->cF),af (uncurry X)∧∀a y,ofFn (X a y)=List.orderedInsert dY a (ofFn y):=fun k=>by
  induction k with
  | zero=>exact⟨fun a _ _=>a,aN _ fun _=>aK,fun _ _=>by simp⟩
  | succ m ih=>
   obtain⟨X,b5,cd⟩:=ih
   have cl:∀{h:cF×(Fin (m+1)->cF)->cF}
     {t:cF×(Fin (m+1)->cF)->Fin (m+1)->cF},
     af h->af t->af (fun z=>v (h z) (t z)):=fun hh ht=>
    aN _ fun i=>Fin.cases hh (fun j=>(aM j).comp ht) i
   have cf:af (fun z:cF×(Fin (m+1)->cF)=>z.2 0):=(aM 0).comp aL;have e0:af (fun z:cF×(Fin (m+1)->cF)=>Fin.tail z.2):=aN _ fun j:Fin m=>(aM j.succ).comp aL
   refine⟨fun a y=>if dY a (y 0) then v a y else v (y 0) (X a (Fin.tail y)),j4 (hW.preimage (ad cf))
     (cl aK aL) (cl cf (b5.comp (ad e0))),
    fun a y=> ?_⟩
   dsimp only;split_ifs with h
   · rw[a0,lu,List.orderedInsert,jC h,<-lu]
   · rw[a0,cd,lu,List.orderedInsert,jD h];rfl
 have b2:∀n,af (fun x:Fin n->cF=>(⟨(dd (ofFn x)).length,(dd (ofFn x)).get⟩:eI)):=by
  have hs:∀n,∃sf:(Fin n->cF)->(Fin n->cF),af sf∧∀x,ofFn (sf x)=dd (ofFn x):=fun n=>by
   induction n with
   | zero=>exact⟨id,aJ,fun _=>by simp[dd]⟩
   | succ m ih=>
    obtain⟨sf,b3,b4⟩:=ih;obtain⟨X,b5,cd⟩:=dl m
    exact⟨fun x=>X (x 0) (sf (Fin.tail x)),show af (uncurry X∘fun x:Fin (m+1)->cF=>(x 0,sf (Fin.tail x))) from
      b5.comp ((aM 0).prodMk
       (b3.comp (aN _ fun j:Fin m=>aM j.succ))),
     fun x=>by rw[cd,b4,lu];rfl⟩
  intro n;obtain⟨sf,b3,b4⟩:=hs n;have h1:af ((fun y:Fin n->cF=>(⟨(ofFn y).length,(ofFn y).get⟩:eI))∘sf):=by rw[a1 n];exact(c1 n).comp b3
  have he:(fun x:Fin n->cF=>(⟨(dd (ofFn x)).length,(dd (ofFn x)).get⟩:eI))=(fun y:Fin n->cF=>⟨(ofFn y).length,(ofFn y).get⟩)∘sf:=by ext x:1;dsimp only[comp_apply];rw[b4 x]
  rwa[he]
 let ab:ℕ->(ℕ->bl)->eI:=fun m g=>
  let l:=(List.range m).flatMap fun w=>(a4 (g w)).map fun e=>(e.1,w,e.2)
  ⟨l.length,l.get⟩
 have c2:∀m,af (ab m):=fun m=>by
  induction m with
  | zero=>change af (fun _:ℕ->bl=>(⟨0,List.get []⟩:eI));exact aI
  | succ k ih=>
   have dr:∀d f,af (fun o:(Fin d->cF)×(Fin f->Ev)=>
     let l:=ofFn o.1++(ofFn o.2).map fun e=>(e.1,k,e.2)
     (⟨l.length,l.get⟩:eI)):=fun d f=>by
    let q:(Fin d->cF)×(Fin f->Ev)->Fin (d+f)->cF:=fun o i=>if h:i.1<d then o.1 ⟨i.1,h⟩
     else let e:=o.2 ⟨i.1-d,by omega⟩;(e.1,k,e.2)
    have ei:af q:=aN _ fun i=>by
     by_cases h:i.1<d
     · simp only[q,dif_pos h];exact(aM _).comp aK
     · simp only[q,dif_neg h]
       have he:af (fun o:(Fin d->cF)×(Fin f->Ev)=>o.2 ⟨i.1-d,by omega⟩):=(aM _).comp aL;exact(measurable_fst.comp he).prodMk (measurable_const.prodMk (measurable_snd.comp he))
    have ej:(fun o:(Fin d->cF)×(Fin f->Ev)=>
      let l:=ofFn o.1++(ofFn o.2).map fun e=>(e.1,k,e.2)
      (⟨l.length,l.get⟩:eI))=(@Sigma.mk ℕ (fun r=>Fin r->cF) (d+f))∘q:=by
     ext o:1;have a2:(ofFn o.1++(ofFn o.2).map fun e=>(e.1,k,e.2)).length=d+f:=(by simp);dsimp only[comp_apply];refine p4 a2 (pm (congrArg Fin a2) fun i j b1=>rT ?_)
     have u:i.1=j.1:=(oG a2).1 b1;have e3:j.1<d+f:=j.2;by_cases h:j.1<d
     · have hi:i.1<(ofFn o.1).length:=by simp[u,h]
       dsimp only[q];rw[dif_pos h,List.get_eq_getElem,List.getElem_append_left hi,List.getElem_ofFn];exact congrArg o.1 (rY u)
     · have hi:(ofFn o.1).length<=i.1:=by simp[u];omega
       dsimp only[q];rw[dif_neg h,List.get_eq_getElem,List.getElem_append_right hi,List.getElem_map,List.getElem_ofFn];have d0:o.2 ⟨i.1-(ofFn o.1).length,by simp;omega⟩=o.2 ⟨j.1-d,by omega⟩:=congrArg o.2 (rY (by simp[u]))
       simp only[d0]
    rw[ej];exact(c1 _).comp ei
   have e2:af (fun g:ℕ->bl=>
     let l:=ofFn (ab k g).2++(ofFn (g k).2).map fun e=>(e.1,k,e.2)
     (⟨l.length,l.get⟩:eI)):=
    cK ih (F:=fun d g cs=>
     let l:=ofFn cs++(ofFn (g k).2).map fun e=>(e.1,k,e.2)
     (⟨l.length,l.get⟩:eI)) fun d=>
     cK (α:=(ℕ->bl)×(Fin d->cF))
      ((aM k).comp aK)
      (F:=fun f (p:(ℕ->bl)×(Fin d->cF)) (c0:Fin f->Ev)=>
       let l:=ofFn p.2++(ofFn c0).map fun e=>(e.1,k,e.2)
       (⟨l.length,l.get⟩:eI)) fun f=>
      (dr d f).comp ((measurable_snd.comp aK).prodMk aL)
   intro c hE;convert e2 hE using 1;ext g;let L1:=(List.range k).flatMap fun w=>(a4 (g w)).map fun e=>(e.1,w,e.2);let L2:=(a4 (g k)).map fun e=>(e.1,k,e.2);have h1:((List.range (k+1)).flatMap fun w=>(a4 (g w)).map fun e=>(e.1,w,e.2))=L1++L2:=(by simp[L1,L2,List.range_succ]);have h2:ofFn (ab k g).2=L1:=oz L1
   have h3:((List.range (k+1)).flatMap fun w=>(ofFn (g w).2).map fun e=>(e.1,w,e.2))=ofFn (ab k g).2++(ofFn (g k).2).map fun e=>(e.1,k,e.2):=by
    change((List.range (k+1)).flatMap fun w=>(a4 (g w)).map fun e=>(e.1,w,e.2))=_
    rw[h1,h2];rfl
   have bs:∀{bb bc:List cF},bb=bc->(⟨bb.length,bb.get⟩:eI)=⟨bc.length,bc.get⟩
    | _,_,rfl=>rfl
   exact Iff.of_eq (congrArg (· ∈c) (bs h3))
 have e1:af (fun s:eI=>(⟨(dd (ofFn s.2)).length,(dd (ofFn s.2)).get⟩:eI)):=fun _ hE=>MeasurableSpace.measurableSet_iInf.2 fun n=>(b2 n) hE;intro c hE;convert (e1.comp (c2 C)) hE using 1;ext g;let L:=(List.range C).flatMap fun w=>(a4 (g w)).map fun e=>(e.1,w,e.2);have he:ofFn (ab C g).2=L:=oz L
 change(⟨(dd L).length,(dd L).get⟩:eI)∈c↔
  (⟨(dd (ofFn (ab C g).2)).length,(dd (ofFn (ab C g).2)).get⟩:eI)∈c
 rw[he]
lemma ey {α:Type}[aa α]
  {B:α->K->R} (hB:af (fun p:α×K=>B p.1 p.2))
  {hFn:α->R} (hh:af hFn)
  {d:α->cF->Bool} (v:af (fun p:α×cF=>d p.1 p.2))
  {C:N}{l:α->N->bl} (X:af l)
  {g:α->R×R} (a1:af g):
  af (fun a=>bq (B a) (hFn a) ((bd C (l a)).filter (d a)) 0 (g a)):=by
 have m:∀{r:Type}[aa r] {fa:r->α}{ft:r->R},af fa->af ft->af (fun z=>B (fa z) (ft z).toNNReal):=fun a0 bs=>hB.comp (a0.prodMk (continuous_real_toNNReal.measurable.comp bs))
 have o:∀{r:Type}[aa r] {x:r->N}{fm:r->dp}{fs:r->R×R},af x->af fm->af fs->af (fun z=>a7 (x z) (fm z) (fs z)):=by
  intro r _ x fm fs hfc hfm hfs b hE;have:(fun z=>a7 (x z) (fm z) (fs z)) ⁻¹' b=⋃c:N,{z | x z=c}∩(fun z=>(fm z,fs z)) ⁻¹' ((fun mp:dp×(R×R)=>a7 c mp.1 mp.2) ⁻¹' b):=by ext;simp
  rw[this];exact jT fun c=>(jv hfc aI).inter (((dX c) hE).preimage (hfm.prodMk hfs))
 have bc:∀n,af (fun q:(α×R×(R×R))×(Fin n->cF)=>bq (B q.1.1) (hFn q.1.1) ((ofFn q.2).filter (d q.1.1)) q.1.2.1 q.1.2.2):=fun n=>by
  induction n with
  | zero=>
   simp only[List.ofFn_zero,List.filter_nil,bq];have s:af (fun q:(α×R×(R×R))×(Fin 0->cF)=>q.1.1):=(by fun_prop);have w:af (fun q:(α×R×(R×R))×(Fin 0->cF)=>q.1.2.1):=(by fun_prop);have bb:af (fun q:(α×R×(R×R))×(Fin 0->cF)=>q.1.2.2.1):=(by fun_prop);have ab:af (fun q:(α×R×(R×R))×(Fin 0->cF)=>q.1.2.2.2):=(by fun_prop);exact bb.prodMk (ab.add ((m s (hh.comp s)).sub (m s w)))
  | succ k ih=>
   have s:af (fun q:(α×R×(R×R))×(Fin (k+1)->cF)=>q.1.1):=(by fun_prop);have w:af (fun q:(α×R×(R×R))×(Fin (k+1)->cF)=>q.1.2.1):=(by fun_prop);have t:af (fun q:(α×R×(R×R))×(Fin (k+1)->cF)=>q.1.2.2):=(by fun_prop);have e:af (fun q:(α×R×(R×R))×(Fin (k+1)->cF)=>q.2 0):=(aM 0).comp aL;have y:af (fun q:(α×R×(R×R))×(Fin (k+1)->cF)=>Fin.tail q.2):=aN _ fun j:Fin k=>(aM j.succ).comp aL
   have a2:=(measurable_fst.comp t).prodMk ((measurable_snd.comp t).add
    ((m s (measurable_fst.comp e)).sub (m s w)))
   have hj:=o (measurable_fst.comp (measurable_snd.comp e))
    (measurable_snd.comp (measurable_snd.comp e)) a2
   have u:ag {q:(α×R×(R×R))×(Fin (k+1)->cF) |
     d q.1.1 (q.2 0)=true}:=jv (v.comp (s.prodMk e)) aI
   have hm:af (fun q:(α×R×(R×R))×(Fin (k+1)->cF)=>if d q.1.1 (q.2 0)=true then
      bq (B q.1.1) (hFn q.1.1) ((ofFn (fun i:Fin k=>q.2 i.succ)).filter (d q.1.1))
       (q.2 0).1 (a7 (q.2 0).2.1 (q.2 0).2.2
        ((q.1.2.2).1,(q.1.2.2).2+(B q.1.1 (q.2 0).1.toNNReal-B q.1.1 q.1.2.1.toNNReal)))
     else bq (B q.1.1) (hFn q.1.1) ((ofFn (fun i:Fin k=>q.2 i.succ)).filter (d q.1.1))
       q.1.2.1 q.1.2.2):=
    j4 u
     (ih.comp ((s.prodMk ((measurable_fst.comp e).prodMk hj)).prodMk y))
     (ih.comp (ad y))
   intro b hE;convert hm hE using 1;ext q;simp only[jP];rw[lu,j1];cases d q.1.1 (q.2 0)<;>simp[bq]
 have hm:=cK ((d3 C).comp X)
  (F:=fun n a f=>bq (B a) (hFn a) ((ofFn f).filter (d a)) 0 (g a)) fun n=>
  (bc n).comp ((ad (measurable_const.prodMk (a1.comp aK))).prodMk
   aL)
 intro b hE;convert hm hE using 1;ext a;simp only[jP,comp_apply,gF,oz]
lemma dt:af (fun s:bl=>((a4 s).map fun e=>bg e.2.1).sum):=ec fun n=>by
  have:(fun f:Fin n->Ev=>((a4 ⟨n,f⟩).map fun e=>bg e.2.1).sum)=fun f=>∑i:Fin n,bg (f i).2.1:=by ext;simp[a4,Fin.sum_univ_def,List.ofFn_eq_map,comp_def]
  rw[this];exact lh _ fun i _=>bt.comp (measurable_fst.comp (measurable_snd.comp (aM i)))
lemma eD:af (fun p:(R×R)×(N->bl)=>bO p.1 p.2):=(((av ((measurable_const.max (measurable_fst.comp aK)).add
  ((dt.comp ((aM 0).comp aL)).add
   (dt.comp ((aM 1).comp aL))))).add_const 1).const_mul 2).add_const 2
lemma bP {α:Type}[aa α]
  {B:α->K->R} (j:af (fun p:α×K=>B p.1 p.2))
  {hFn:α->R} (g:af hFn)
  {c:α->N->bl} (e:af c)
  {d:α->R×R} (f:af d):
  af (fun a=>bR (B a) (hFn a) (c a) (d a)):=fun b i=>by
 have:(fun a=>bR (B a) (hFn a) (c a) (d a)) ⁻¹' b=⋃C:N,{a | bO (d a) (c a)=C}∩(fun a=>bq (B a) (hFn a) ((bd C (c a)).filter fun _=>true) 0 (d a)) ⁻¹' b:=by ext a;simp[bR,dN]
 rw[this];exact jT fun C=>(jv (eD.comp (f.prodMk e)) aI).inter
   ((ey j g aI e f) i)
def aZ:aj (ℕ->bi):=aT fun _:ℕ=>bD 8
instance:ah (bD 8):=by unfold bD c5;infer_instance
instance:ah aZ:=by unfold aZ;infer_instance
instance:ah be:=by have:=jy (r:=1) ks;unfold be;infer_instance
instance:ah ba:=jr (bf.comp bL).aemeasurable
instance:ah bo:=by unfold bo;infer_instance
lemma gb {α β i s:Type}[aa α][aa β][aa i]
  [aa s] (f:aj α) (d:aj β) (e:aj i)
  [ah f] [ah d] [ah e]
  {g:α×β->s} (l:af g):
  (f.prod (d.prod e)).map (fun q=>(g (q.1,q.2.1),q.2.2))=((f.prod d).map g).prod e:=by
 have:ah ((f.prod d).map g):=jr l.aemeasurable
 have j:af (fun q:α×β×i=>(g (q.1,q.2.1),q.2.2)):=(l.comp (ad (measurable_fst.comp aL))).prodMk
   (measurable_snd.comp aL)
 symm;refine lH fun A B k m=> ?_
 rw[jt j (k.prod m),jt l k, <-kp (j (k.prod m)),lR _ (measurable_one.indicator (j (k.prod m))).aemeasurable]
 have p:∀a:α,∫⁻ n:β×i,((fun q:α×β×i=>(g (q.1,q.2.1),q.2.2)) ⁻¹' (A×ˢB)).indicator
    (1:α×β×i->E) (a,n)
   ∂(d.prod e)=d {b | g (a,b)∈A}*e B:=fun a=>by
  have:(fun n:β×i=>((fun q:α×β×i=>(g (q.1,q.2.1),q.2.2)) ⁻¹' (A×ˢB)).indicator
    (1:α×β×i->E) (a,n))=
    ({b:β | g (a,b)∈A}×ˢB).indicator (1:β×i->E):=by
   ext ⟨b,c⟩;by_cases u:g (a,b)∈A<;>by_cases t:c∈B<;>simp[u,t]
  have r:ag {b:β | g (a,b)∈A}:=(l k).preimage ls;rw[this,kp (r.prod m),kc]
 simp_rw[p];have o:af (fun x:α=>d {b:β | g (x,b)∈A}):=kU (l k);rw[oL _ o,kV (l k)];rfl
lemma fQ {h:R} (d:0<=h) (e:h<=1) (k:N):(bD 8) {c | (a5 0 h c).1=k}=ofReal (exp (-8*h)*(8*h)^k/(k.factorial:R)):=by
 have f:ag {s:bl | s.1=k}:=jv ce aI;rcases j7 d with rfl | hlt
 · cases k<;>simp[gy]
 · have:=bA hlt
   change bD 8 (a5 0 h ⁻¹' {s:bl | s.1=k})=_
   rw[<-jt (a3 0 h) f,eo 8 hlt e,ds _ _ f]
   have a:∀j,(az fun _:Fin j=>(db 0 h hlt).prod bo)
     {y:Fin j->Ev | bM (cc (ofFn y))∈{s:bl | s.1=k}}=
     if j=k then 1 else 0:=fun j=>by
    have g:∀y:Fin j->Ev,(bM (cc (ofFn y))).1=j:=fun y=>(bJ _).length_eq.trans List.length_ofFn;by_cases b:j=k
    · rw[jC b,show {y:Fin j->Ev | bM (cc (ofFn y))∈{s:bl | s.1=k}}=univ from eq_univ_of_forall fun y=>(g y).trans b,kb]
    · rw[jD b,show {y:Fin j->Ev | bM (cc (ofFn y))∈{s:bl | s.1=k}}=∅ by ext y;simp[g y,b],nw]
   simp_rw[a,mul_ite,kJ,kW,tsum_ite_eq];have i:((8*toNNReal h:K):R)=8*h:=by rw[pS,jE h hlt.le];norm_num
   rw[i,show -(8*h)= -8*h by ring]
def b0 (M:ℕ) (h:R):Set (ℕ->bi):={cs | ∀ch<M,(a5 0 h (cs ch)).1=0}
def a9 (M a:ℕ) (h:R):Set (ℕ->bi):={cs | (a5 0 h (cs a)).1=1∧∀ch<M,ch≠a->(a5 0 h (cs ch)).1=0}
def ed (M:ℕ) (h:R):Set (ℕ->bi):=(b0 M h∪⋃a∈ac M,a9 M a h)ᶜ
lemma c6 (M:N)(h:R):ag (b0 M h):=by
 have:b0 M h=(Finset.range M:Set N).pi fun _=>{c | (a5 0 h c).1=0}:=by ext;simp[b0]
 rw[this];exact lx (n9 _) fun _ _=>jv (ce.comp (a3 0 h)) aI
lemma cU (M a:N)(h:R)(b:a<M):ag (a9 M a h):=by
 have:a9 M a h=(ac M:Set N).pi fun ch=>if ch=a then {c | (a5 0 h c).1=1} else {c | (a5 0 h c).1=0}:=by ext g;simp only[a9,Set.mem_pi,mg,lw,kz];exact⟨fun⟨h1,h0⟩ ch e=>by split_ifs with he;exact he▸h1;exact h0 ch e he,fun f=>⟨by simpa using f a b,fun ch e d=>by simpa[d] using f ch e⟩⟩
 rw[this];exact lx (n9 _) fun _ _=>by split_ifs<;>exact jv (ce.comp (a3 0 h)) aI
lemma eE {h:R} (a:0<=h) (b:h<=1) (M:N):aZ.real (b0 M h)=exp (-8*(M:R)*h):=by
 have:b0 M h=(Finset.range M:Set N).pi fun _=>{c | (a5 0 h c).1=0}:=by ext;simp[b0]
 have d:ag {c:bi | (a5 0 h c).1=0}:=jv (ce.comp (a3 0 h)) aI;rw[jZ,this,aZ,j3 _ fun _ _=>d];simp_rw[fQ a b 0,oR,Nat.factorial_zero,rW,kJ,rj];rw[o1,n3,<-oP (jA _).le,jQ (by positivity),<-qR];ring_nf
lemma cz {h:R} (d:0<h) (i:h<=1) {M a:ℕ} (b:a<M):(aZ.restrict (a9 M a h)).map (fun g=>bp (a5 0 h (g a)))=ofReal (8*h*exp (-8*(M:R)*h))•((db 0 h d).prod bo):=by
 have:=bA d;have k:af (fun c:bi=>bp (a5 0 h c)):=cb.comp (a3 0 h);ext A hA;have l:af (fun g:ℕ->bi=>bp (a5 0 h (g a))):=k.comp (aM a);rw[jt l hA,jS (l hA),jY,jU]
 have v:(fun g:ℕ->bi=>bp (a5 0 h (g a))) ⁻¹' A∩a9 M a h=(ac M:Set ℕ).pi fun ch=>if ch=a
    then {c | bp (a5 0 h c)∈A∧(a5 0 h c).1=1} else {c | (a5 0 h c).1=0}:=by
  ext g;simp only[km,jP,a9,Set.mem_pi,mg,lw,kz];exact⟨fun⟨hA',r,h0⟩ ch m=>by split_ifs with he;subst he;exact⟨hA',r⟩;exact h0 ch m he,fun t=>⟨(by simpa using t a b:_∧_).1,(by simpa using t a b:_∧_).2,fun ch m q=>by simpa[q] using t ch m⟩⟩
 rw[v,aZ,j3 _ fun ch _=>by
   split_ifs
   · exact(k hA).inter (jv (ce.comp (a3 0 h)) aI)
   · exact jv (ce.comp (a3 0 h)) aI,
  <-nx _ _ (aB b),jC rfl]
 have p:(∏x∈(ac M).erase a,(bD 8)
   (if x=a then {c | bp (a5 0 h c)∈A∧(a5 0 h c).1=1} else {c | (a5 0 h c).1=0}))=
   ofReal (exp (-8*((M-1:ℕ):R)*h)):=by
  rw[ll rfl fun x w=>by rw[jD (mx w)],o1,fQ d.le i 0,Finset.card_erase_of_mem (aB b),n3];simp only[oR,Nat.factorial_zero,rW,kJ,rj];rw[<-oP (jA _).le,<-qR];ring_nf
 have r:(bD 8) {c | bp (a5 0 h c)∈A∧(a5 0 h c).1=1}=ofReal (8*h*exp (-8*h))*((db 0 h d).prod bo) A:=by
  let f:Set bl:=bp ⁻¹' A∩{s | s.1=1}
  have n:ag f:=(cb hA).inter
   (jv ce aI)
  change(bD 8) (a5 0 h ⁻¹' f)=_
  rw[<-jt (a3 0 h) n,eo 8 d i,ds _ _ n]
  have e:∀j,(az fun _:Fin j=>(db 0 h d).prod bo)
    {y:Fin j->Ev | bM (cc (ofFn y))∈f}=
    if j=1 then((db 0 h d).prod bo) A else 0:=fun j=>by
   have z:∀y:Fin j->Ev,(bM (cc (ofFn y))).1=j:=fun y=>(bJ _).length_eq.trans List.length_ofFn;by_cases o:j=1
   · subst o;rw[jC rfl]
     have:{y:Fin 1->Ev | bM (cc (ofFn y))∈f}=(fun y:Fin 1->Ev=>y 0) ⁻¹' A:=by ext y;simp[f,bp,bM,cc]
     rw[this,<-jt (aM 0) hA,(measurePreserving_eval (fun _:Fin 1=>(db 0 h d).prod bo) 0).map_eq]
   · rw[jD o,show {y:Fin j->Ev | bM (cc (ofFn y))∈f}=∅ by ext y;simp[f,z y,o],nw]
  simp_rw[e,mul_ite,kW,tsum_ite_eq];have m:((8*toNNReal h:K):R)=8*h:=by rw[pS,jE h d.le];norm_num
  rw[m];congr 2;simp;ring
 have u:(1:R)+((M-1:ℕ):R)=(M:R):=by exact_mod_cast (show 1+(M-1)=M by omega)
 rw[p,r,mul_right_comm,<-kE (by positivity)];congr 2
 calc 8*h*exp (-8*h)*exp (-8*((M-1:ℕ):R)*h)
     =8*h*(exp (-8*h)*exp (-8*((M-1:ℕ):R)*h)):=by ring
   _=_:=by rw[<-kS];congr 2;linear_combination (-8*h)*u
lemma gG {h:R} (c:0<h) (d:h<=1) {M a:N} (b:a<M):aZ.real (a9 M a h)=8*h*exp (-8*(M:R)*h):=by have:=bA c;have he:=congrArg (fun m=>m univ) (cz c d b);have e:af (fun f:N->bi=>bp (a5 0 h (f a))):=cb.comp ((a3 0 h).comp (aM a));rw[jt e jW,rM,kT,jY,kb,jU,kJ] at he;rw[jZ,he,jQ (by positivity)]
lemma fJ {h:R} (l:0<h) (i:h<=1) (M:ℕ):aZ.real (ed M h)<=32*(M:R)^2*h^2:=by
 have o:=c6 M h;have k:∀c∈ac M,ag (a9 M c h):=fun c m=>cU M c h (aA m);have g:=nr _ k;have f:Disjoint (b0 M h) (⋃c∈ac M,a9 M c h):=Set.disjoint_left.2 fun x a b=>by simp only[mK,lw] at b;rcases b with⟨c,m,r,_⟩;have:=a c m;omega
 have j:PairwiseDisjoint (ac M:Set ℕ) (fun c=>a9 M c h):=fun c1 _ X n p=>Set.disjoint_left.2 fun x a b=>by have r:=a.2 X (aA n) p.symm;have h2:=b.1;omega
 have v:aZ.real (⋃c∈ac M,a9 M c h)=∑c∈ac M,aZ.real (a9 M c h):=by rw[jZ,nj j k,ENNReal.toReal_sum fun _ _=>kK _ _];rfl
 rw[ed,mT (o.union g),qL (h₁:=kK _ _) (h₂:=kK _ _) f g,v,eE l.le i M,jN rfl fun c m=>gG l i (aA m),pl,n3,qG];set u:=8*(M:R)*h;have w:0<=u:=by positivity
 let e:R->R:=fun s=>s^2/2-(1-(1+s)*exp (-s))
 have q:∀s,HasDerivAt e (s*(1-exp (-s))) s:=fun s=>by
  have r:=(((jX s).pow 2).div_const 2).sub ((kH s (1:R)).sub
   (((kH s (1:R)).add (jX s)).mul (jX s).neg.exp))
  exact r.congr_deriv (by dsimp;ring)
 have d:=rv (convex_Ici (0:R))
  (fun s _=>(q s).continuousAt.continuousWithinAt) (fun s _=>(q s).differentiableAt.differentiableWithinAt)
  fun s t=>by rw[interior_Ici] at t;rw[(q s).deriv];exact jG t.le (aC (aE (by linarith[mem_Ioi.1 t])))
 have ab:e 0<=e u:=d (mem_Ici.2 ka) (mem_Ici.2 w) w;have z:e 0=0:=by simp[e]
 have y:e u=32*(M:R)^2*h^2-(1-(exp (-8*(M:R)*h)+(M:R)*(8*h*exp (-8*(M:R)*h)))):=by dsimp[e,u];rw[show -(8*(M:R)*h)= -8*(M:R)*h by ring];ring
 linarith
def gz (ch:ℕ) (v x:R):R:=
 match ch with
 | 0=>x+bg v
 | k+1=>let u:=(k:R)+bu v;if u<x then u else x
def er (l:List cF)(x:R):R:=l.foldl (fun y e=>gz e.2.1 e.2.2.1 y) x
def ib (evs:ℕ->bl) (x:R):ℕ:=floor (max 0 x+((a4 (evs 0)).map fun e=>bg e.2.1).sum)+2
def bH (M:ℕ) (evs:ℕ->bl) (x:R):R:=er (bd M evs) x
def es (evs:ℕ->bl) (x:R):R:=bH (ib evs x) evs x
lemma fZ:∀(l:List cF) {x:R},0<=x->0<=er l x
 | [],_,hx=>hx
 | (_,0,v,_) :: tl,x,hx=>fZ tl (kB hx (br v))
 | (_,k+1,v,_) :: tl,x,hx=>fZ tl (by
   dsimp only[gz];split_ifs
   · exact kB (jV _) (dc v).1
   · exact hx)
lemma dO {M:ℕ} (evs:ℕ->bl) {x:R} (t:0<=x)
  (m:ib evs x<=M):bH M evs x=es evs x:=by
 let a:=floor (max 0 x+((a4 (evs 0)).map fun e=>bg e.2.1).sum)+1
 have u:∀(l:List cF) {y:R},0<=y->y+(l.map fun e=>if e.2.1=0 then bg e.2.2.1 else 0).sum<(a:R)->er l y=er (l.filter fun e=> @ite Bool (e.2.1<a+1) (ao _) true false) y:=fun l=>by
  induction l with
  | nil=>intro _ _ _;rfl
  | cons e tl ih=>
   rcases e with⟨s,g,v,b⟩;intro y hy c;simp only[kR,rG] at c;have o:0<=(tl.map fun n:cF=>if n.2.1=0 then bg n.2.2.1 else 0).sum:=mo fun _ z=>by rcases List.mem_map.1 z with⟨_,-,rfl⟩;split_ifs;exact br _;exact ka
   by_cases p:g<a+1
   · simp only[j1,jC p,er,mq]
     cases g with
     | zero=>
      have d:(y+bg v)+(tl.map fun e=>if e.2.1=0 then bg e.2.2.1 else 0).sum<(a:R):=by simp only[↓reduceIte] at c;linarith
      exact ih (kB hy (br v)) d
     | succ k=>
      have d:y+(tl.map fun e=>if e.2.1=0 then bg e.2.2.1 else 0).sum<(a:R):=(by simpa using c);change er tl (if(k:R)+bu v<y then(k:R)+bu v else y)=er (tl.filter _) (if(k:R)+bu v<y then(k:R)+bu v else y);split_ifs with X
      · exact ih (kB (jV _) (dc v).1) (by linarith)
      · exact ih hy d
   · simp only[j1,jD p,er,mq]
     obtain⟨k,rfl,q⟩:∃k,g=k+1∧a<=k:=⟨g-1,by omega,by omega⟩;simp only[Nat.add_one_ne_zero,↓reduceIte,ns] at c;have w:(a:R)<=(k:R):=aF q;have i:gz (k+1) v y=y:=jD (not_lt.2 (by linarith[(dc v).1]));rw[i];exact ih hy c
 have f:((bd M evs).map fun e=>if e.2.1=0 then bg e.2.2.1 else 0).sum=if 0<M then((a4 (evs 0)).map fun e=>bg e.2.1).sum else 0:=by
  unfold bd;rw[((cn _).map _).sum_eq];clear m;induction M with
  | zero=>simp
  | succ r ih=>
   rw[lS,k2,oH,List.sum_append,ih,kF,my];cases r with
   | zero=>simp[comp_def]
   | succ j=>
    have:((a4 (evs (j+1))).map ((fun e:cF=>if e.2.1=0 then bg e.2.2.1 else 0)∘fun e:Ev=>(e.1,j+1,e.2))).sum=0:=(by simp[comp_def]);rw[this,lb];rcases j with _ | j<;>simp
 have c:x+((bd M evs).map fun e=>if e.2.1=0 then bg e.2.2.1 else 0).sum<(a:R):=by
  rw[f,jC (show 0<M by dsimp[ib] at m;omega)]
  have:max 0 x+((a4 (evs 0)).map fun e=>bg e.2.1).sum<(a:R):=(by simpa[a] using jM (max 0 x+((a4 (evs 0)).map fun e=>bg e.2.1).sum));linarith[kZ (0:R) x]
 unfold es bH;rw[u _ t c];exact congrArg (fun L=>er L x) (f9 (C₁:=ib evs x) m evs)
lemma cM (M:N):af (fun p:(N->bl)×R=>bH M p.1 p.2):=by
 have d:∀n,af (fun a:R×(Fin n->cF)=>er (ofFn a.2) a.1):=fun n=>by
  induction n with
  | zero=>exact aK
  | succ k ih=>
   have g:af (fun a:R×(Fin (k+1)->cF)=>gz (a.2 0).2.1 (a.2 0).2.2.1 a.1):=fun A l=>by
    have i:∀c,af (fun b:R×R=>gz c b.1 b.2):=fun c=>by
     cases c with
     | zero=>exact measurable_snd.add (bt.comp aK)
     | succ j=>
      have e:af (fun p:R×R=>(j:R)+bu p.1):=measurable_const.add (ca.comp aK);exact j4 (jx e aL) e aL
    rw[show(fun a:R×(Fin (k+1)->cF)=>gz (a.2 0).2.1 (a.2 0).2.2.1 a.1) ⁻¹' A=⋃c,{a | (a.2 0).2.1=c}∩(fun a=>((a.2 0).2.2.1,a.1)) ⁻¹' ((fun b:R×R=>gz c b.1 b.2) ⁻¹' A) by ext;simp]
    exact jT fun c=>(jv (by fun_prop) aI).inter
     (((i c) l).preimage ((by fun_prop:af _).prodMk aK))
   simpa only[lu,er,mq,comp_def] using
    ih.comp (g.prodMk (aN _ fun j:Fin k=>(aM j.succ).comp aL))
 convert cK ((d3 M).comp aK)
  (F:=fun n (p:(N->bl)×R) f=>er (ofFn f) p.2)
  (fun n=>(d n).comp ((measurable_snd.comp aK).prodMk aL)) using 1
 ext p;simp[bH,gF]
lemma fS:af (fun p:(N->bl)×R=>es p.1 p.2):=fun a b=>by
 have c:af (fun p:(N->bl)×R=>ib p.1 p.2):=(av ((measurable_const.max aL).add
   (dt.comp ((aM 0).comp aK)))).add_const 2
 rw[show(fun p:(N->bl)×R=>es p.1 p.2) ⁻¹' a=⋃M,{p | ib p.1 p.2=M}∩(fun p:(N->bl)×R=>bH M p.1 p.2) ⁻¹' a by ext;simp[es]];exact jT fun M=>(jv c aI).inter ((cM M) b)
lemma eJ {z:R} (a:0<=z):(expMeasure 1).real (Ioi z)=exp (-z):=by have:=jy (r:=1) ks;have h:=cdf_expMeasure_eq (r:=1) ks z;rw[jC a,lL,cdf_eq_real] at h;rw[<-compl_Iic,mT lO,h];ring
lemma bV:∀ᵐ x:R∂expMeasure 1,0<=x:=by
 have a:ag {x:R | ¬0<=x}:=measurableSet_Ici.compl;rw[ae_iff,expMeasure,gammaMeasure,mX _ a];refine(l5 (nb 1).ennreal_ofReal).2 ?_
 filter_upwards[k5 a] with x b
 change exponentialPDF 1 x=0;simp[exponentialPDF_eq,show ¬0<=x from b]
lemma eT (w:R):(expMeasure 1).real (Ioi w)=exp (-max 0 w):=by
 have:=jy (r:=1) ks;by_cases a:0<=w
 · rw[kA a,eJ a]
 · rw[l3 (nO a),oh,lP,qM (show(Ioi w:Set R) =ᵐ[expMeasure 1] univ from ae_eq_univ.2 (bV.mono fun x b=>show w<x by linarith)),nv]
lemma iP (c:ℕ) (μ:aj R) [ah μ](fs:∀ᵐ x∂μ,0<=x)
  {ε d:R} (bb:0<=ε) (k:0<d) (s:d<=1)
  (a0:∀y∈Ico (0:R) c,|μ.real (Ioi y)-exp (-y)| <=ε) {z:R} (hz:z∈Ico (0:R) c):
  |(((μ.prod aZ).map (fun p=>bH (c+1) (fun ch=>a5 0 d (p.2 ch)) p.1)).real (Ioi z)) -
   exp (-z)| <=ε+96*((c+1:ℕ):R)^2*d^2:=by
 set C:=c+1;set f:=μ.prod aZ
 have hF:af (fun p:R×(ℕ->bi)=>bH C (fun ch=>a5 0 d (p.2 ch)) p.1):=(cM C).comp
   (((aN _ fun ch=>(a3 0 d).comp (aM ch)).comp aL).prodMk aK)
 set S:Set (R×(ℕ->bi)):={p | z<bH C (fun ch=>a5 0 d (p.2 ch)) p.1};have f1:ag S:=measurableSet_Ioi.preimage hF;have fn:=c6 C d;have ej:∀ch∈ac C,ag (a9 C ch d):=fun ch m=>cU C ch d (aA m);have dl:=nr _ ej;have hp:∀B:Set (ℕ->bi),ag B->ag (S∩univ×ˢB):=fun B hB=>f1.inter (MeasurableSet.univ.prod hB)
 have bc:f.real S=f.real (S∩univ×ˢb0 C d)+(∑ch∈ac C,f.real (S∩univ×ˢa9 C ch d))+f.real (S∩univ×ˢed C d):=by
  have c0:Disjoint (b0 C d) (⋃ch∈ac C,a9 C ch d):=disjoint_left.2 fun i a b=>by simp only[mK,lw] at b;rcases b with⟨ch,m,o,_⟩;have:=a ch m;omega
  have b3:PairwiseDisjoint (ac C:Set ℕ) (fun ch=>a9 C ch d):=fun _ _ c2 ga a2=>disjoint_left.2 fun _ a b=>by have:=a.2 c2 (aA ga) a2.symm;have:=b.1;omega
  have o:S=(S∩univ×ˢ(b0 C d∪⋃ch∈ac C,a9 C ch d))∪(S∩univ×ˢed C d):=by ext p;simp only[ed,km,nM,oW,lQ,rz,nU];tauto
  have n:S∩univ×ˢ(b0 C d∪⋃ch∈ac C,a9 C ch d)=(S∩univ×ˢb0 C d)∪(S∩univ×ˢ⋃ch∈ac C,a9 C ch d):=by ext p;simp only[km,nM,oW,lQ,rz];tauto
  conv_lhs=>rw[o]
  have ft:Disjoint (S∩univ×ˢ(b0 C d∪⋃ch∈ac C,a9 C ch d)) (S∩univ×ˢed C d):=disjoint_left.2 fun _ a b=>b.2.2 a.2.2;have gd:Disjoint (S∩univ×ˢb0 C d) (S∩univ×ˢ⋃ch∈ac C,a9 C ch d):=disjoint_left.2 fun _ a b=>disjoint_left.1 c0 a.2.2 b.2.2
  rw[qL (h₁:=kK _ _) (h₂:=kK _ _) ft (hp _ (fn.union dl).compl),n,qL (h₁:=kK _ _) (h₂:=kK _ _) gd (hp _ dl),show f.real (S∩univ×ˢ⋃ch∈ac C,a9 C ch d)=∑ch∈ac C,f.real (S∩univ×ˢa9 C ch d) by
    rw[show(S∩univ×ˢ⋃ch∈Finset.range C,a9 C ch d)=⋃ch∈Finset.range C,(S∩univ×ˢa9 C ch d) by ext p;simp,jZ,nj (fun c1 o c2 n a2=>disjoint_left.2 fun _ a b=>disjoint_left.1 (b3 o n a2) a.2.2 b.2.2) (fun ch m=>hp _ (ej ch m)),ENNReal.toReal_sum fun _ _=>kK _ _];rfl]
 set e:=exp (-8*(C:R)*d);have cl:0<=e:=(jA _).le
 have fE:f.real (S∩univ×ˢb0 C d)=e*μ.real (Ioi z):=by
  rw[show S∩univ×ˢb0 C d=Ioi z×ˢb0 C d by
    ext ⟨x,i⟩;exact⟨fun⟨hs,_,h0⟩=>⟨by simpa[S,bH,eY h0,er] using hs,h0⟩,fun⟨hx,h0⟩=>⟨by simp[S,bH,eY h0,er,mem_Ioi.1 hx],trivial,h0⟩⟩,
   jZ,kc,nf,<-jZ,
   <-jZ,eE k.le s C,k7]
 have a1:∀ch,af (fun i:ℕ->bi=>(bp (a5 0 d (i ch))).2.1):=fun ch=>measurable_fst.comp (measurable_snd.comp (cb.comp ((a3 0 d).comp (aM ch))))
 have t:∀{ch} (m:ch<C),(aZ.restrict (a9 C ch d)).map
   (fun i=>(bp (a5 0 d (i ch))).2.1)=ofReal (8*d*e)•bF:=fun {ch} m=>by
  have:=bA k;have ab:af (fun i:ℕ->bi=>bp (a5 0 d (i ch))):=cb.comp ((a3 0 d).comp (aM ch))
  change(aZ.restrict (a9 C ch d)).map ((Prod.fst∘Prod.snd)∘fun i=>bp (a5 0 d (i ch)))=_
  rw[<-jw (measurable_fst.comp aL) ab,cz k s m,Measure.map_smul];congr 1
  change((db 0 d k).prod (bF.prod cx)).map (Prod.fst∘Prod.snd)=bF
  rw[<-jw aK aL,mV,kb,l2,lo,kb,l2]
 have g1: |f.real (S∩univ×ˢa9 C 0 d)-8*d*e*((1+z)*exp (-z))| <=8*d*e*ε:=by
  have:=jy (r:=1) ks;have q:Monotone (fun u:R=>μ.real (Ioi (z-u))):=fun a b hd=>m8 fun x hx=>show z-b<x by linarith[mem_Ioi.1 hx]
  have gm:f (S∩univ×ˢa9 C 0 d)=ofReal (8*d*e)*∫⁻ u,μ (Ioi (z-u))∂expMeasure 1:=by
   rw[rN (hp _ (cU C 0 d (pn c)))]
   have e3:∀i,μ ((fun x=>(x,i)) ⁻¹' (S∩univ×ˢa9 C 0 d))=(a9 C 0 d).indicator (fun i=>μ (Ioi (z-bg (bp (a5 0 d (i 0))).2.1))) i:=fun i=>by
    by_cases m:i∈a9 C 0 d
    · rw[jF m];congr 1;ext x
      have hm:=fv (evs:=fun ch=>a5 0 d (i ch)) (pn c) m.1 m.2;have fa:bH C (fun ch=>a5 0 d (i ch)) x=x+bg (bp (a5 0 d (i 0))).2.1:=by rw[bH,show C=c+1 from rfl,hm];rfl
      simp only[jP,km,oW,lQ,m,and_true,S,mF,fa,qC];constructor<;>intro hx<;>linarith
    · rw[jB m,show(fun x=>(x,i)) ⁻¹' (S∩univ×ˢa9 C 0 d)=∅ by ext x;simp[m],nw]
   simp_rw[e3];rw[kP (cU C 0 d (pn c))];have ab:af (fun u:R=>μ (Ioi (z-u))):=by convert q.measurable.ennreal_ofReal using 1;ext u;exact(jR (kK _ _)).symm
   have e0:=qi (μ:=aZ.restrict (a9 C 0 d)) (ab.comp bt) (a1 0);dsimp only[comp_def] at e0;rw[<-e0,t (pn c),pF,<-qi ab bt,eM.map_eq,jU]
  have f2:f.real (S∩univ×ˢa9 C 0 d)=8*d*e*∫u,μ.real (Ioi (z-u))∂expMeasure 1:=by
   rw[jZ,gm,nf,jQ (by positivity),integral_eq_lintegral_of_nonneg_ae (aq fun _=>ma)
     q.measurable.aestronglyMeasurable]
   congr 2;exact lI fun _=>(jR (kK _ _)).symm
  have fm:∫u,exp (-max 0 (z-u))∂expMeasure 1=(1+z)*exp (-z):=by
   rw[N1.d8]
   have fk:IntegrableOn (fun u=>exp (-max 0 (z-u))*exp (-u)) (Ioc 0 z):=(integrableOn_const (hs:=measure_Ioc_lt_top.ne) (C:=exp (-z))).congr_fun
     (fun u X=>show exp (-z)=_ by rw[kA (aC X.2),<-kS];exact congrArg exp (by ring)) mm
   have fc:IntegrableOn (fun u=>exp (-max 0 (z-u))*exp (-u)) (Ioi z):=(n2 (g:=fun u=> -exp (-u)) (fun u _=>((jX u).neg.exp.neg).congr_deriv (by simp)) (fun _ _=>(jA _).le) (by simpa[comp_def] using(Real.tendsto_exp_atBot.comp rU).neg)).congr_fun
     (fun u X=>show exp (-u)=_ by rw[l3 (by linarith[mem_Ioi.1 X]),oh,lP,lL]) jK
   rw[<-Ioc_union_Ioi_eq_Ioi hz.1,o8 Ioc_disjoint_Ioi_same jK fk fc,kg mm (fun u X=>show exp (-max 0 (z-u))*exp (-u)=exp (-z) by rw[kA (aC X.2),<-kS];exact congrArg exp (by ring)),kg jK (fun u X=>show exp (-max 0 (z-u))*exp (-u)=exp (-u) by rw[l3 (by linarith[mem_Ioi.1 X]),oh,lP,lL]),lD,Real.volume_real_Ioc_of_le hz.1,kv,jU,show∫u in Ioi z,exp (-u)=exp (-z) by have hi:=nL (g:=fun u=> -exp (-u)) (g':=fun u=>exp (-u)) (a:=z) (l:=0) (fun u _=>((jX u).neg.exp.neg).congr_deriv (by simp)) (fun _ _=>(jA _).le) (by simpa[comp_def] using(Real.tendsto_exp_atBot.comp rU).neg);linarith];ring
  have b5:Integrable (fun u=>μ.real (Ioi (z-u))) (expMeasure 1):=jO q.measurable.aestronglyMeasurable 1
    (aq fun _=>by rw[kd ma];exact((m8 (sy _)).trans probReal_univ.le))
  have cd:Integrable (fun u=>exp (-max 0 (z-u))) (expMeasure 1):=jO (by fun_prop) 1 (aq fun u=>by
    rw[kd (jA _).le];exact aE (by linarith[kr 0 (z-u)]))
  rw[f2,<-fm,<-mul_sub,<-k8 b5 cd,lC,jL (by positivity)];refine ju ((rh).trans ?_) (by positivity)
  refine(nN (b5.sub cd).abs (aQ ε) ?_).trans (by simp)
  filter_upwards[bV] with u X
  dsimp only[Pi.sub_apply];by_cases b4:u<=z
  · rw[kA (aC b4)];exact a0 (z-u) ⟨aC b4,by linarith[hz.2]⟩
  · rw[l3 (by linarith),oh,lP,qM (show(Ioi (z-u):Set R) =ᵐ[μ] univ from ae_eq_univ.2 (fs.mono fun x hx=>show z-u<x by linarith)),nv,l0,nT];exact bb
 have f3:∀j<c,f.real (S∩univ×ˢa9 C (j+1) d)=8*d*e*μ.real (Ioi z)*(max 0 (((j+1:ℕ):R)-z)-max 0 ((j:R)-z)):=fun j hj=>by
  have cf:j+1<C:=Nat.succ_lt_succ hj;let Aj:Set R:={v | z<(j:R)+bu v};have bs:ag Aj:=jx aI (measurable_const.add ca);let Bj:Set (ℕ->bi):=(fun i=>(bp (a5 0 d (i (j+1)))).2.1) ⁻¹' Aj
  have e2:S∩univ×ˢa9 C (j+1) d=Ioi z×ˢ(Bj∩a9 C (j+1) d):=by
   ext ⟨x,i⟩;by_cases m:i∈a9 C (j+1) d
   · have hm:=fv (evs:=fun ch=>a5 0 d (i ch)) cf m.1 m.2
     simp only[S,Bj,Aj,km,oW,lQ,qC,jP,mF,m,and_true,bH,hm,er,List.foldl,gz];split_ifs with b2
     · exact⟨fun h=>⟨lt_trans h b2,h⟩,fun h=>h.2⟩
     · exact⟨fun h=>⟨h,oo h (not_lt.1 b2)⟩,fun h=>h.1⟩
   · simp[m]
  have hb:aZ (Bj∩a9 C (j+1) d)=ofReal (8*d*e)*bF Aj:=by rw[<-jS (bs.preimage (a1 (j+1))), <-jt (a1 (j+1)) bs,t cf,jY,jU]
  have X:bF.real Aj=max 0 (((j+1:ℕ):R)-z)-max 0 ((j:R)-z):=by
   have hI:Aj∩Ico (0:R) 1=Ioo (max 0 (z-j)) 1∪(if z<j then {(0:R)} else ∅):=by
    ext v;simp only[Aj,km,qE,nM,mem_Ioo,max_lt_iff,mF];constructor
    · rintro⟨o,h0,n⟩;rw[ea ⟨h0,n⟩] at o
      rcases j7 h0 with rfl | hp
      · exact inr (by rw[jC (by linarith)];rfl)
      · exact inl ⟨⟨hp,by linarith⟩,n⟩
    · rintro(⟨⟨hp,o⟩,n⟩ | hs)
      · exact⟨by rw[ea ⟨hp.le,n⟩];linarith,hp.le,n⟩
      · by_cases w:z<j
        · rw[jC w,om] at hs;subst hs;exact⟨by rw[ea ⟨ka,oa⟩];linarith,ka,oa⟩
        · rw[jD w] at hs;cases hs
   have e1:volume.real (Aj∩Ico (0:R) 1)=volume.real (Ioo (max 0 (z-(j:R))) 1):=by
    rw[hI];by_cases w:z<j
    · rw[jC w,jZ,oC (disjoint_singleton_right.2 fun h=>(kG (kr _ _) h.1).ne' rfl) (kq _),lg,lb,<-jZ]
    · simp[if_neg w]
   rw[bF,rA bs,e1,pa];by_cases o:z<=j
   · rw[l3 (by linarith),rs lM,kA (by linarith),kA (by linarith)];ring
   · by_cases n:(j:R)+1<=z
     · rw[kA (by linarith),Ioo_eq_empty (by linarith),measureReal_empty,l3 (by linarith),l3 (by linarith),l0]
     · rw[kA (by linarith),rs (by linarith),kA (by linarith),l3 (by linarith)];ring
  rw[e2,jZ,kc,hb,nf,nf,jQ (by positivity),<-jZ,<-jZ,X];ring
 have b1:∑ch∈ac C,f.real (S∩univ×ˢa9 C ch d)=f.real (S∩univ×ˢa9 C 0 d)+8*d*e*μ.real (Ioi z)*((c:R)-z):=by rw[Finset.sum_range_succ' _ c,od,jN rfl fun j hj=>f3 j (aA hj), <-mG,sn (fun j:ℕ=>max 0 ((j:R)-z)) c,Nat.cast_zero,kA (by linarith[hz.2]),l3 (by linarith[hz.1]),kv]
 have d0:0<=f.real (S∩univ×ˢed C d)∧f.real (S∩univ×ˢed C d)<=32*(C:R)^2*d^2:=⟨ma,(m8 inter_subset_right).trans <| by
   rw[jZ,kc,kb,lL,<-jZ]
   exact fJ k s C⟩
 set u:=8*(C:R)*d
 have dr:(1+u)*e<=1:=by
  rw[show e=(exp u)⁻¹ by rw[<-pw];exact congrArg exp (by dsimp[u];ring), <-pV,l9 (jA u)]
  linarith[kO u]
 have g3:1-(1+u)*e<=u^2:=by
  have o:1-u<=e:=by have:=kO (-u);rwa[show -u+1=1-u by ring,show exp (-u)=e from congrArg exp (by dsimp[u];ring)] at this
  nlinarith[show 0<=u by positivity]
 set q0:=f.real (S∩univ×ˢb0 C d);set q1:=∑ch∈ac C,f.real (S∩univ×ˢa9 C ch d);set q2:=f.real (S∩univ×ˢed C d)
 have gu: |q0+q1-(1+u)*e*exp (-z)| <=ε:=by
  have fg:q0+q1-(1+u)*e*exp (-z)=(e+8*d*e*((c:R)-z))*(μ.real (Ioi z)-exp (-z))+(f.real (S∩univ×ˢa9 C 0 d)-8*d*e*((1+z)*exp (-z))):=by rw[fE,b1];dsimp[u,C];push_cast;ring
  have ei:0<=e+8*d*e*((c:R)-z):=(by nlinarith[hz.2,jG k.le cl]);have gT: |(e+8*d*e*((c:R)-z))*(μ.real (Ioi z)-exp (-z))| <=(e+8*d*e*((c:R)-z))*ε:=by rw[lC,jL ei];exact ju (a0 z hz) ei
  have hf:(1+u)*e-(e+8*d*e*((c:R)-z)+8*d*e)=8*d*e*z:=by dsimp[u,C];push_cast;ring
  rw[fg];exact(lZ _ _).trans (by nlinarith[hz.1,jG (jG k.le cl) bb,j5 dr bb])
 have g2: |(1+u)*e*exp (-z)-exp (-z)| <=64*(C:R)^2*d^2:=by
  rw[show(1+u)*e*exp (-z)-exp (-z)= -((1-(1+u)*e)*exp (-z)) by ring,p6,jL (jG (by linarith) (jA _).le)];have ha:u^2=64*(C:R)^2*d^2:=by dsimp[u];ring
  nlinarith[aE (show -z<=0 by linarith[hz.1]),jA (-z)]
 rw[mO hF jK];change |f.real S-exp (-z)| <=_;rw[bc];have o:=lZ (q0+q1-exp (-z)) q2;have n:=lZ (q0+q1-(1+u)*e*exp (-z)) ((1+u)*e*exp (-z)-exp (-z));rw[jL d0.1,show q0+q1-exp (-z)+q2=q0+q1+q2-exp (-z) by ring] at o;rw[show q0+q1-(1+u)*e*exp (-z)+((1+u)*e*exp (-z)-exp (-z))=q0+q1-exp (-z) by ring] at n;linarith[d0.2]
lemma iX (C:N) {a i:R} (ha:0<=a) (bb:0<=i) (hb:a+i<=1):(((expMeasure 1).prod aZ).map (fun p=>bH C (fun ch=>a5 0 (a+i) (p.2 ch)) p.1))=(((((expMeasure 1).prod aZ).map (fun p=>bH C (fun ch=>a5 0 a (p.2 ch)) p.1)).prod aZ).map
    (fun p=>bH C (fun ch=>a5 0 i (p.2 ch)) p.1)):=by
 have:=jy (r:=1) ks;set j:=(expMeasure 1).prod aZ;have g:∀s t,af (fun(d:N->bi) ch=>a5 s t (d ch)):=fun s t=>aN _ fun ch=>(a3 s t).comp (aM ch);have m:af (fun(d:N->bi) ch=>bC a (a+i) (d ch)):=aN _ fun ch=>(cA a (a+i)).comp (aM ch);have k:∀t,af (fun p:R×(N->bi)=>bH C (fun ch=>a5 0 t (p.2 ch)) p.1):=fun t=>(cM C).comp (((g 0 t).comp aL).prodMk aK);have w:∀(l:List cF) (x:R),er (l.map fun e=>(e.1+a,e.2)) x=er l x:=by intro l;induction l with | nil=>intro _;rfl | cons _ _ ih=>intro _;exact ih _
 have y:a<=a+i:=mz bb;have a0:aZ.map (fun d=>(fun ch=>a5 0 a (d ch),fun ch=>bC a (a+i) (d ch)))=(aZ.map fun d ch=>a5 0 a (d ch)).prod (aZ.map fun d ch=>a5 0 i (d ch)):=by have h0:aZ.map (fun d=>(fun ch=>a5 0 a (d ch),fun ch=>bC a (a+i) (d ch)))=(aZ.map fun d ch=>a5 0 a (d ch)).prod (aZ.map fun d ch=>a5 0 (a+i-a) (d ch)):=eH 8 ha y hb;rwa[mv] at h0
 have z:∀{u v X:Type}[aa u] [aa v] [aa X]
   (b:aj u) (c:aj v) [ah b] [ah c]
   {f:v->X} (n:af f),b.prod (c.map f)=(b.prod c).map (Prod.map id f):=fun b c _ _ _ n=>by
  have:=jr (μ:=c) n.aemeasurable;conv_lhs=>rw[<-kk (μ:=b)];exact jH b c aJ n
 have ab:∀{u v X:Type}[aa u] [aa v] [aa X]
   (b:aj u) (c:aj v) [ah b] [ah c]
   {f:u->X} (n:af f),(b.map f).prod c=(b.prod c).map (Prod.map f id):=fun b c _ _ _ n=>by
  have:=jr (μ:=b) n.aemeasurable;conv_lhs=>rw[<-kk (μ:=c)];exact jH b c n aJ
 let G:R×((N->bl)×(N->bl))->R:=fun q=>bH C q.2.2 (bH C q.2.1 q.1)
 have o:af G:=(cM C).comp ((measurable_snd.comp aL).prodMk
  ((cM C).comp ((measurable_fst.comp aL).prodMk aK)))
 have h1:j.map (fun p=>bH C (fun ch=>a5 0 (a+i) (p.2 ch)) p.1)=((expMeasure 1).prod (aZ.map (fun d=>(fun ch=>a5 0 a (d ch),fun ch=>bC a (a+i) (d ch))))).map G:=by
  rw[z _ _ ((g 0 a).prodMk m),jw o (measurable_id.prodMap ((g 0 a).prodMk m))];refine congrArg (Measure.map · j) (funext fun⟨x,d⟩=> ?_)
  change bH C (fun ch=>a5 0 (a+i) (d ch)) x=bH C (fun ch=>bC a (a+i) (d ch)) (bH C (fun ch=>a5 0 a (d ch)) x);simp only[bH,fP C ha y d,er,List.foldl_append];exact w _ _
 have:=jr (μ:=aZ) (g 0 a).aemeasurable;have:=jr (μ:=aZ) (g 0 i).aemeasurable;have:=jr (μ:=j) (k a).aemeasurable;let H:(R×(N->bl))×(N->bl)->R:=G∘MeasurableEquiv.prodAssoc;have a2:af H:=o.comp MeasurableEquiv.prodAssoc.measurable;have mA:af (Prod.map (id:R->R) fun(d:N->bi) ch=>a5 0 a (d ch)):=measurable_id.prodMap (g 0 a);have:=jr (μ:=j) mA.aemeasurable;have a1:((expMeasure 1).prod ((aZ.map fun d ch=>a5 0 a (d ch)).prod (aZ.map fun d ch=>a5 0 i (d ch)))).map G=(((expMeasure 1).prod (aZ.map fun d ch=>a5 0 a (d ch))).prod (aZ.map fun d ch=>a5 0 i (d ch))).map H:=by rw[<-(measurePreserving_prodAssoc (μa:=expMeasure 1) (μb:=aZ.map fun d ch=>a5 0 a (d ch)) (μc:=aZ.map fun d ch=>a5 0 i (d ch))).map_eq,jw o MeasurableEquiv.prodAssoc.measurable]
 have h2:(((expMeasure 1).prod (aZ.map fun d ch=>a5 0 a (d ch))).prod (aZ.map fun d ch=>a5 0 i (d ch))).map H=(j.prod aZ).map (fun q=>bH C (fun ch=>a5 0 i (q.2 ch)) (bH C (fun ch=>a5 0 a (q.1.2 ch)) q.1.1)):=by rw[z (expMeasure 1) aZ (g 0 a),jH j aZ mA (g 0 i),jw a2 (mA.prodMap (g 0 i))];exact congrArg (Measure.map · (j.prod aZ)) (funext fun⟨⟨_,_⟩,_⟩=>rfl)
 have h3:((j.map (fun p=>bH C (fun ch=>a5 0 a (p.2 ch)) p.1)).prod aZ).map
   (fun p=>bH C (fun ch=>a5 0 i (p.2 ch)) p.1)=
   (j.prod aZ).map (fun q=>bH C (fun ch=>a5 0 i (q.2 ch)) (bH C (fun ch=>a5 0 a (q.1.2 ch)) q.1.1)):=by
  rw[ab j aZ (k a),jw (k i) ((k a).prodMap aJ)];exact congrArg (Measure.map · (j.prod aZ)) (funext fun⟨⟨_,_⟩,_⟩=>rfl)
 rw[h1,a0,a1,h2,h3]
lemma iY (a:N) {h z:R} (q:0<=h) (l:h<=1) (X:z∈Ico (0:R) a):(((expMeasure 1).prod aZ).map (fun p=>bH (a+1) (fun ch=>a5 0 h (p.2 ch)) p.1)).real (Ioi z)=exp (-z):=by
 have:=jy (r:=1) ks;set n:=(expMeasure 1).prod aZ;have f:∀t,af (fun p:R×(N->bi)=>bH (a+1) (fun ch=>a5 0 t (p.2 ch)) p.1):=fun t=>(cM (a+1)).comp (((aN _ fun ch=>(a3 0 t).comp (aM ch)).comp aL).prodMk aK)
 have j:∀{y:R},0<=y->(n.map (fun p=>bH (a+1) (fun ch=>a5 0 0 (p.2 ch)) p.1)).real (Ioi y)=exp (-y):=fun {y} hy=>by
  rw[mO (f 0) jK,show(fun p:R×(N->bi)=>bH (a+1) (fun ch=>a5 0 0 (p.2 ch)) p.1) ⁻¹' Ioi y=Ioi y×ˢuniv by
    ext ⟨x,cs⟩;simp[bH,eY (fun ch _=>gy 0 (cs ch)),er],
   jZ,kc,kb,kJ,<-jZ,eJ hy]
 rcases j7 q with rfl | hhpos;· exact j X.1
 refine sE fun η v=> ?_
 obtain⟨s,w⟩:=m4 (96*((a+1:N):R)^2*h^2/η);set M:=s+1;have e:(0:R)<M:=by positivity
 set c:=h/M;have d:0<c:=r7 hhpos e;have o:c<=1:=(div_le_self q (by exact_mod_cast Nat.succ_pos s)).trans l;let b:N->aj R:=fun m=>n.map (fun p=>bH (a+1) (fun ch=>a5 0 ((m:R)*c) (p.2 ch)) p.1)
 have i:∀m≤M,∀y∈Ico (0:R) a,
   |(b m).real (Ioi y)-exp (-y)| <=(m:R)*(96*((a+1:N):R)^2*c^2):=by
  intro m;induction m with
  | zero=>intro _ y hy;simp[b,j hy.1]
  | succ m ih=>
   intro hm y hy;have:ah (b m):=jr (f _).aemeasurable
   have u:∀ᵐ x∂b m,0<=x:=(qn (f _).aemeasurable lY).2
    ((aw jI bV).mono fun _ hp=>fZ _ hp)
   have k:((m+1:N):R)*c=(m:R)*c+c:=by push_cast;ring
   have hb:(m:R)*c+c<=1:=by rw[<-k];exact(j5 (by exact_mod_cast hm:((m+1:N):R)<=M) d.le).trans (by rw[nC _ e.ne'];exact l)
   have hr:b (m+1)=((b m).prod aZ).map (fun p=>bH (a+1) (fun ch=>a5 0 c (p.2 ch)) p.1):=(by simpa only[b,k] using iX (a+1) (by positivity) d.le hb);rw[hr,pa,add_mul,lL];exact iP a (b m) u (by positivity) d o (ih (mU hm)) hy
 have g:=i M ka z X;dsimp only[b] at g;rw[show(M:R)*c=h from nC h e.ne',show(M:R)*(96*((a+1:N):R)^2*c^2)=96*((a+1:N):R)^2*h^2/M by dsimp[c];field_simp] at g;refine g.trans ((lm e).2 ?_)
 have:=(kI v).1 (lt_trans w (show(s:R)<M by exact_mod_cast qT s));nlinarith
lemma iZ {h:R} (a0:0<=h) (y:h<=1):((expMeasure 1).prod aZ).map
   (fun p:R×(N->bi)=>es (fun ch=>a5 0 h (p.2 ch)) p.1)=expMeasure 1:=by
 have:=jy (r:=1) ks;set e:=(expMeasure 1).prod aZ;have j:∀a b,af (fun(cs:N->bi) ch=>a5 a b (cs ch)):=fun a b=>aN _ fun ch=>(a3 a b).comp (aM ch);have u:∀C t,af (fun p:R×(N->bi)=>bH C (fun ch=>a5 0 t (p.2 ch)) p.1):=fun C t=>(cM C).comp (((j 0 t).comp aL).prodMk aK);have k:af (fun p:R×(N->bi)=>es (fun ch=>a5 0 h (p.2 ch)) p.1):=fS.comp (((j 0 h).comp aL).prodMk aK);have:=jr (μ:=e) k.aemeasurable
 have o:∀z:R,(e.map (fun p=>es (fun ch=>a5 0 h (p.2 ch)) p.1)).real (Ioi z)=(expMeasure 1).real (Ioi z):=fun z=>by
  have m:∀ᵐ p:R×(N->bi)∂e,0<=p.1:=aw jI bV;by_cases q:0<=z
  · rw[eJ q]
    let A:N->Set (R×(N->bi)):=fun c=>{p | ib (fun ch=>a5 0 h (p.2 ch)) p.1<=c+1}
    have v:∀c,ag (A c):=fun c=>jz
     ((av ((measurable_const.max aK).add
      (dt.comp ((a3 0 h).comp ((aM 0).comp aL))))).add_const 2)
     aI
    have hu:Tendsto (fun c=>e (A c)) atTop (nhds 1):=by
     rw[<-kb (μ:=e),show(univ:Set (R×(N->bi)))=⋃c,A c by
      ext p;exact⟨fun _=>mem_iUnion.2 ⟨_,Nat.le_succ _⟩,fun _=>trivial⟩]
     exact tendsto_measure_iUnion_atTop fun _ _ X _ i=>qF i (Nat.succ_le_succ X)
    have ht:Tendsto (fun c=>e.real (A c)ᶜ) atTop (nhds 0):=(by simpa[probReal_compl_eq_one_sub (v _),measureReal_def] using(kx (x:=(1:R))).sub ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hu));refine sE fun η w=> ?_
    rcases Metric.tendsto_atTop.1 ht η w with⟨d,hN⟩;obtain⟨c,hK⟩:=m4 (max z d);have ab:e.real (A c)ᶜ<η:=(by simpa[Real.dist_eq,abs_of_nonneg measureReal_nonneg] using hN c (Nat.le_of_lt (by exact_mod_cast kG (kZ _ _) hK)));rw[<-iY c a0 y ⟨q,kG (kr _ _) hK⟩,mO k jK,mO (u (c+1) h) jK];have n:∀(f g:R×(N->bi)->R),(∀p∈A c,0<=p.1->f p=g p)->e.real {p | z<f p}-e.real {p | z<g p}<=e.real (A c)ᶜ:=fun f g s=>by have hm:e.real {p | z<f p}<=e.real ({p | z<g p}∪(A c)ᶜ):=k1 (kK _ _) (measure_mono_ae (m.mono fun p i (hx:z<f p)=>if l:p∈A c then inl (show z<g p by rwa[<-s p l i]) else inr l));linarith[hm.trans (pX {p | z<g p} (A c)ᶜ)]
    exact(abs_le.2 ⟨by linarith[n _ _ fun p l i=>dO _ i l],n _ _ fun p l i=>(dO _ i l).symm⟩).trans ab.le
  · rw[eT,l3 (nO q),oh,lP,mO k jK,qM (show(_ ⁻¹' Ioi z) =ᵐ[e] univ from ae_eq_univ.2 (m.mono fun p i=>show z<es _ p.1 from oo (qD q) (fZ _ i))),nv]
 exact nm (Set.range (Ioi:R->Set R))
  (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi R))
  (by rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _;exact⟨max a b,by ext;simp⟩)
  (by rintro _ ⟨z,rfl⟩;rw[<-jR (kK _ (Ioi z)),<-jR (kK (expMeasure 1) (Ioi z))];exact congrArg ofReal (o z)) (by simp)
lemma ep:∀ᵐ l:N->bi∂aZ,∀ch i j,i≠j->((l ch).2 i).1≠((l ch).2 j).1:=by
 rw[mD];intro ch;rw[mD];intro i;rw[mD];intro j;by_cases d:i=j;· exact aH _ fun _ h=>absurd d h
 have g:∀ᵐ c:bi∂bD 8,(c.2 i).1≠(c.2 j).1:=by
  let I:ap N:={i,j}
  have e:(bD 8).map (fun c:bi=>((c.2 i).1,(c.2 j).1))=bF.prod bF:=by
   have s:(bD 8).map (fun c:bi=>I.restrict c.2)=az fun _:I=>cE:=by rw[show(fun c:bi=>I.restrict c.2)=(I.restrict:(N->Ev)->I->Ev)∘Prod.snd from rfl, <-jw (by fun_prop) aL,bD,c5,mV,kb,l2];exact @Measure.infinitePi_map_restrict N (fun _=>Ev) _ (fun _=>cE) _ I
   let q:(I->Ev)->R×R:=fun w=>((w ⟨i,by simp[I]⟩).1,(w ⟨j,by simp[I]⟩).1);rw[show(fun c:bi=>((c.2 i).1,(c.2 j).1))=q∘fun c=>I.restrict c.2 from rfl, <-jw (by fun_prop) (by fun_prop),s];symm;refine lH fun A B t u=> ?_
   rw[jt (by fun_prop) (t.prod u),show q ⁻¹' (A×ˢB)=ay fun a:I=>if a.1=i then A×ˢuniv else B×ˢuniv by
     ext w;simp only[q,jP,oW,pH];exact⟨fun⟨a,b⟩ ⟨k,hk⟩=>by rcases(by simpa[I] using hk:k=i∨k=j) with rfl | rfl;simpa;simpa[Ne.symm d],fun r=>⟨by simpa using r ⟨i,by simp[I]⟩,by simpa[Ne.symm d] using r ⟨j,by simp[I]⟩⟩⟩,
    o9,show(Finset.univ:ap I)={⟨i,by simp[I]⟩,⟨j,by simp[I]⟩} by ext ⟨k,hk⟩;simp only[pG,qB,Finset.mem_singleton,Subtype.mk.injEq,true_iff];simpa[I] using hk,
    Finset.prod_pair (fun h=>d (congrArg Subtype.val h))]
   simp[Ne.symm d,cE,Measure.prod_prod]
  have n:ag {p:R×R | p.1=p.2}:=jv aK aL;rw[ae_iff];simp only[not_not]
  change(bD 8) ((fun c:bi=>((c.2 i).1,(c.2 j).1)) ⁻¹' {p | p.1=p.2})=0
  rw[<-jt (by fun_prop) n,e,kV n];refine(l5 (kU n)).2 (aH _ fun x=> ?_)
  change bF (Prod.mk x ⁻¹' {p:R×R | p.1=p.2})=0;rw[show Prod.mk x ⁻¹' {p:R×R | p.1=p.2}={x} by ext;simp[eq_comm],bF,jS (kq x)];exact la ok lg
 have m:aZ.map (fun l=>l ch)=bD 8:= @Measure.infinitePi_map_eval N (fun _=>bi) _ (fun _=>bD 8) _ ch
 have o:ag {c:bi | (c.2 i).1≠(c.2 j).1}:=(jv (measurable_fst.comp ((aM i).comp aL))
   (measurable_fst.comp ((aM j).comp aL))).compl
 exact((qn (f:=fun l:N->bi=>l ch) (aM ch).aemeasurable o).1
  (m.symm▸g)).mono fun _ h _=>h
lemma eF (C:N)(r:R) {c:N->bi}
  (g:∀ch i j,i≠j->((c ch).2 i).1≠((c ch).2 j).1):
  (bd C (fun ch=>a5 0 r (c ch))).Pairwise
   (fun a b:cF=>a.1<b.1∨(a.1=b.1∧a.2.1<b.2.1)):=by
 have o:((bd C (fun ch=>a5 0 r (c ch))).map fun e:cF=>(e.1,e.2.1)).Nodup:=by
  refine((cn _).map _).nodup_iff.2 ?_
  rw[qV,List.nodup_flatMap];refine⟨fun ch _=> ?_,?_⟩
  · rw[my];unfold a5 b8;rw[bh]
    refine((bJ _).map _).nodup_iff.2 ?_
    have:∀M:List (Fin (c ch).1),M.Nodup->((M.filterMap fun i=>if(c ch).2 i.1∈{e:Ev | 0<e.1∧e.1<=r}
       then some ((c ch).2 i.1) else none).map fun e:Ev=>(e.1,ch)).Nodup:=fun M v=>by
     induction M with
     | nil=>simp
     | cons i tl ih=>
      obtain⟨n,k⟩:=List.nodup_cons.1 v;simp only[li];split_ifs
      · rw[kR,List.nodup_cons];refine⟨fun u=> ?_,ih k⟩
        rcases List.mem_map.1 u with⟨e,he,m⟩;rcases List.mem_filterMap.1 he with⟨j,s,d⟩;split_ifs at d;simp only[Option.some.injEq] at d;exact g ch i.1 j.1 (fun t=>n (rY t▸s)) (congrArg Prod.fst d▸(congrArg Prod.fst m).symm)
      · exact ih k
    have l:=this _ (oK _)
    convert l<;>rfl
  · exact List.nodup_range.imp fun f=>List.disjoint_left.2 fun _ q p=>by simp only[r0] at q p;rcases q with⟨_,⟨_,-,rfl⟩,rfl⟩;rcases p with⟨_,⟨_,-,rfl⟩,he⟩;exact f (congrArg Prod.snd he).symm
 exact((b9 _).and (List.pairwise_map.1 o)).imp fun⟨hle,f⟩=>by
  rcases hle with ht | ⟨ht,hc | ⟨hc,_⟩⟩;exact inl ht;exact inr ⟨ht,hc⟩
  exact False.elim (f (n8 ht hc))
lemma ic {α β f g:Type}[aa α][aa β]
  [aa f] [aa g] (μa:aj α) (μb:aj β)
  (μc:aj f) (e:aj g) [ah μa] [ah μb]
  [ah μc] [ah e]:
  ((μa.prod μb).prod (μc.prod e)).map (fun q=>((q.1.1,q.2.1),(q.1.2,q.2.2)))=(μa.prod μc).prod (μb.prod e):=by
 have w:af (fun q:(α×β)×(f×g)=>((q.1.1,q.2.1),(q.1.2,q.2.2))):=by fun_prop
 symm;refine lH fun U V k j=> ?_
 have v:af (fun q:(α×β)×(f×g)=>U.indicator (1:α×f->E) (q.1.1,q.2.1)*V.indicator 1 (q.1.2,q.2.2)):=((measurable_const.indicator k).comp (by fun_prop)).mul
  ((measurable_const.indicator j).comp (by fun_prop))
 rw[jt w (k.prod j),<-kp (w (k.prod j)),show((fun q:(α×β)×(f×g)=>((q.1.1,q.2.1),(q.1.2,q.2.2))) ⁻¹' (U×ˢV)).indicator (1:(α×β)×(f×g)->E)=fun q=>U.indicator (1:α×f->E) (q.1.1,q.2.1)*V.indicator (1:β×g->E) (q.1.2,q.2.2) from funext fun q=>by
    by_cases r:(q.1.1,q.2.1)∈U<;>by_cases x:(q.1.2,q.2.2)∈V<;>simp[mem_prod,r,x],
  lR _ v.aemeasurable]
 have r:∀i:α×β,∫⁻ n,U.indicator 1 (i.1,n.1)*V.indicator 1 (i.2,n.2)∂(μc.prod e)=(∫⁻ c,U.indicator 1 (i.1,c)∂μc)*(∫⁻ d,V.indicator 1 (i.2,d)∂e):=fun i=>by have s:af (fun n:f×g=>U.indicator (1:α×f->E) (i.1,n.1)*V.indicator (1:β×g->E) (i.2,n.2)):=v.comp ls;rw[lR _ s.aemeasurable];have u:af (fun d:g=>V.indicator (1:β×g->E) (i.2,d)):=(measurable_const.indicator j).comp ls;have p:af (fun c:f=>U.indicator (1:α×f->E) (i.1,c)):=(measurable_const.indicator k).comp ls;simp_rw[lj _ u];exact oL _ p
 simp_rw[r];have o:af (fun a=>∫⁻ c,U.indicator 1 (a,c)∂μc):=(measurable_const.indicator k).lintegral_prod_right';have l:af (fun b=>∫⁻ d,V.indicator 1 (b,d)∂e):=(measurable_const.indicator j).lintegral_prod_right';have m:af (fun i:α×β=>(∫⁻ c,U.indicator 1 (i.1,c)∂μc)*∫⁻ d,V.indicator 1 (i.2,d)∂e):=(o.comp aK).mul (l.comp aL);rw[lR _ m.aemeasurable];simp_rw[lj _ l];rw[oL _ o,show(∫⁻ a,(∫⁻ c,U.indicator (1:α×f->E) (a,c)∂μc)∂μa)=(μa.prod μc) U by have t:=lR (μ:=μa) (ν:=μc) (U.indicator 1) (measurable_const.indicator k).aemeasurable;rw[<-t,kp k],show(∫⁻ b,(∫⁻ d,V.indicator (1:β×g->E) (b,d)∂e)∂μb)=(μb.prod e) V by have t:=lR (μ:=μb) (ν:=e) (V.indicator 1) (measurable_const.indicator j).aemeasurable;rw[<-t,kp j]]
lemma g6 {h:R} (ho:0<=h) (hG:h<=1):(ba.prod aZ).map
   (fun q:(R×R)×(ℕ->bi)=>a8 (bR 0 h (fun ch=>a5 0 h (q.2 ch)) q.1))=ba:=by
 have:=jy (r:=1) ks;let ab:R×R×Bool->R×R:=fun p=>cm p.1 p.2.1 p.2.2
 let g:cF->R×R×Bool->R×R×Bool:=fun e p=>
  match e.2.1 with
  | 0=>(p.1+bg e.2.2.1,p.2.1,e.2.2.2)
  | 1=>(p.1,p.2.1+bg e.2.2.1,e.2.2.2)
  | k+2=>
   let u:=((k/2:ℕ):R)+bu e.2.2.1
   if k % 2=0 then(if u<p.1 then(u,p.2.1,e.2.2.2) else p)
   else(if u<p.2.1 then(p.1,u,e.2.2.2) else p)
 have f2:∀(L:List cF) (e3:R) {p:R×R×Bool},0<=p.1->0<=p.2.1->bq 0 h L e3 (ab p)=ab (L.foldl (fun q e=>g e q) p):=fun L=>by
  induction L with
  | nil=>intro _ _ _ _;simp[bq]
  | cons e tl ih=>
   rcases e with⟨s,ch,m⟩;intro e3 p z h2;have fs:=cv z h2 p.2.2;have he:=br m.1
   have c2:a7 ch m (ab p)=ab (g (s,ch,m) p)∧0<=(g (s,ch,m) p).1∧0<=(g (s,ch,m) p).2.1:=by
    match ch with
    | 0=>exact⟨by simp[a7,fs,g,ab],by linarith,h2⟩
    | 1=>exact⟨by simp[a7,fs,g,ab],z,by linarith⟩
    | k+2=>
     have hu:0<=((k/2:ℕ):R)+bu m.1:=kB (jV _) (dc m.1).1;dsimp only[a7,g];rw[fs];split_ifs<;>exact⟨rfl,by assumption,by assumption⟩
   simp only[bq,Pi.zero_apply,l0,lb,Prod.mk.eta,c2.1,mq];exact ih s c2.2.1 c2.2.2
 have fc:∀(b4:Fin 2) (C:ℕ) (y:ℕ->bl),((bd (2*C) y).filterMap fun e=>if e.2.1 % 2=b4.1 then some (e.1,e.2.1/2,e.2.2) else none)=bd C (fun j=>y (2*j+b4.1)):=fun b4 C y=>by
  have hK:b4.1<2:=b4.2
  symm;refine cB (List.Perm.trans (List.Perm.of_eq ?_)
   ((cn _).filterMap _).symm)
   (List.pairwise_filterMap.2 ((b9 _).imp fun hC a' f1 b' fE=>by
    split_ifs at f1 with z;simp only[Option.some.injEq] at f1;split_ifs at fE with h2;simp only[Option.some.injEq] at fE;rw[<-f1,<-fE];rcases hC with ht | ⟨ht,hc | ⟨hc,hr⟩⟩
    · exact inl ht
    · exact inr ⟨ht,inl (by dsimp;omega)⟩
    · exact inr ⟨ht,inr ⟨by dsimp;omega,hr⟩⟩))
  induction C with
  | zero=>simp
  | succ m ih=>
   have hw:2*(m+1)=(2*m+1)+1:=(by omega);rw[hw,lS (n:=2*m+1),lS (n:=2*m),k2,k2,sd,sd, <-ih,lS (n:=m),k2,kF,kF,kF,List.filterMap_map,List.filterMap_map]
   fin_cases b4<;>simp[show(2*m+1) % 2=1 by omega,show(2*m+1)/2=m by omega]
 let a1:(R×R×Bool)×(ℕ->bl)->ℕ:=fun⟨p,y⟩=>bO (ab p) y+ib (fun j=>y (2*j)) p.1+ib (fun j=>y (2*j+1)) p.2.1
 let l:(R×R×Bool)×(ℕ->bi)->R×R×Bool:=fun⟨p,o⟩=>
  let y:=fun ch=>a5 0 h (o ch)
  (bd (2*a1 (p,y)) y).foldl (fun q e=>g e q) p
 have a0:∀(p:R×R×Bool) (o:ℕ->bi),0<=p.1->0<=p.2.1->bR 0 h (fun ch=>a5 0 h (o ch)) (ab p)=ab (l (p,o))∧(l (p,o)).1=es (fun j=>a5 0 h (o (2*j))) p.1∧(l (p,o)).2.1=es (fun j=>a5 0 h (o (2*j+1))) p.2.1:=fun p o z h2=>by
  let y:=fun ch=>a5 0 h (o ch);let C:=a1 (p,y)
  have hL:∀(L:List cF) (q:R×R×Bool),(L.foldl (fun w e=>g e w) q).1=er (L.filterMap fun e=>if e.2.1 % 2=0 then some (e.1,e.2.1/2,e.2.2) else none) q.1∧(L.foldl (fun w e=>g e w) q).2.1=er (L.filterMap fun e=>if e.2.1 % 2=1 then some (e.1,e.2.1/2,e.2.2) else none) q.2.1:=by
   intro L;induction L with
   | nil=>intro _;exact⟨rfl,rfl⟩
   | cons e tl ih=>
    rcases e with⟨s,ch,m⟩;intro q;obtain⟨i1,i2⟩:=ih (g (s,ch,m) q);simp only[mq,i1,i2,li]
    match ch with
    | 0=>exact⟨rfl,rfl⟩
    | 1=>exact⟨rfl,rfl⟩
    | k+2=>
     rw[Nat.add_mod_right,Nat.add_div_right _ zero_lt_two];by_cases hk:k % 2=0
     · simp only[hk,↓reduceIte,show ¬(0=1) by omega,er,mq,g,gz]
       split_ifs<;>exact⟨rfl,rfl⟩
     · simp only[show k % 2=1 by omega,↓reduceIte,show ¬(1=0) by omega,er,mq,g,gz];split_ifs<;>exact⟨rfl,rfl⟩
  obtain⟨a,b⟩:=hL (bd (2*C) y) p
  exact⟨(cw (C:=2*C) 0 h y (kB z h2) (by dsimp[C,a1];omega)).symm.trans
    (f2 _ 0 z h2),
   a.trans ((congrArg (er · p.1) (fc 0 C y)).trans (dO _ z (by dsimp[C,a1];omega))),
   b.trans ((congrArg (er · p.2.1) (fc 1 C y)).trans (dO _ h2 (by dsimp[C,a1];omega)))⟩
 have t:af l:=by
  have hs:∀n,af (fun pq:(R×R×Bool)×(Fin n->cF)=>(ofFn pq.2).foldl (fun w e=>g e w) pq.1):=fun n=>by
   induction n with
   | zero=>exact aK
   | succ k ih=>
    have z:af (fun pq:(R×R×Bool)×(Fin (k+1)->cF)=>g (pq.2 0) pq.1):=fun d hE=>by
      have c2:∀c,af (fun mp:dp×(R×R×Bool)=>g (0,c,mp.1) mp.2):=fun c=>by
       match c with
       | 0=>exact((by fun_prop:af _).add (bt.comp (by fun_prop))).prodMk (by fun_prop)
       | 1=>exact(by fun_prop:af _).prodMk (((by fun_prop:af _).add
         (bt.comp (by fun_prop))).prodMk (by fun_prop))
       | j+2=>
        have hu:af (fun p:dp×(R×R×Bool)=>((j/2:ℕ):R)+bu p.1.1):=measurable_const.add (ca.comp (measurable_fst.comp aK));have gT:af (fun p:dp×(R×R×Bool)=>p.2.1):=measurable_fst.comp aL;have hh:af (fun p:dp×(R×R×Bool)=>p.2.2.1):=measurable_fst.comp (measurable_snd.comp aL);have gm:af (fun p:dp×(R×R×Bool)=>p.1.2):=measurable_snd.comp aK;dsimp only[g];by_cases hj:j % 2=0
        · simp only[jC hj];exact j4 (jx hu gT)
           (hu.prodMk (hh.prodMk gm)) aL
        · simp only[jD hj];exact j4 (jx hu hh)
           (gT.prodMk (hu.prodMk gm)) aL
      have:(fun pq:(R×R×Bool)×(Fin (k+1)->cF)=>g (pq.2 0) pq.1) ⁻¹' d=⋃c,{pq | (pq.2 0).2.1=c}∩(fun pq=>((pq.2 0).2.2,pq.1)) ⁻¹'
         ((fun mp:dp×(R×R×Bool)=>g (0,c,mp.1) mp.2) ⁻¹' d):=by
       ext pq;rcases e0:pq.2 0 with⟨s0,c0,m0⟩;simp[e0,g]
      rw[this];exact jT fun c=>(jv (by fun_prop) aI).inter
        (((c2 c) hE).preimage ((by fun_prop:af _).prodMk aK))
    simpa only[lu,mq,comp_def] using
     ih.comp (z.prodMk (aN _ fun j:Fin k=>(aM j.succ).comp aL))
  have b3:af (fun q:(R×R×Bool)×(ℕ->bi)=>fun ch=>a5 0 h (q.2 ch)):=aN _ fun ch=>(a3 0 h).comp ((aM ch).comp aL)
  have hy:af (fun q:(R×R×Bool)×(ℕ->bi)=>a1 (q.1,fun ch=>a5 0 h (q.2 ch))):=((eD.comp ((bL.comp aK).prodMk b3)).add
    ((av ((measurable_const.max (by fun_prop)).add
     (dt.comp ((aM 0).comp b3)))).add_const 2)).add
    ((av ((measurable_const.max (by fun_prop)).add
     (dt.comp ((aM 1).comp b3)))).add_const 2)
  intro d hE
  have ga:∀C,af (fun q:(R×R×Bool)×(ℕ->bi)=>(bd (2*C) (fun ch=>a5 0 h (q.2 ch))).foldl (fun w e=>g e w) q.1):=fun C=>by
   have hm:=cK ((d3 (2*C)).comp b3)
    (F:=fun n q f=>(ofFn f).foldl (fun w e=>g e w) q.1)
    (fun n=>(hs n).comp ((measurable_fst.comp aK).prodMk aL))
   intro E' hE';convert hm hE' using 1;ext q;simp only[jP,comp_apply,gF,oz]
  have:l ⁻¹' d=⋃C,{q | a1 (q.1,fun ch=>a5 0 h (q.2 ch))=C}∩(fun q:(R×R×Bool)×(ℕ->bi)=>(bd (2*C) (fun ch=>a5 0 h (q.2 ch))).foldl (fun w e=>g e w) q.1) ⁻¹' d:=by ext ⟨_,_⟩;simp[l]
  rw[this];exact jT fun C=>(jv hy aI).inter ((ga C) hE)
 let bb:bi->bi:=fun c=>(c.1,fun k=>((c.2 k).1,(c.2 k).2.1,!(c.2 k).2.2));let bc:(R×R×Bool)×(ℕ->bi)->(R×R×Bool)×(ℕ->bi):=fun⟨p,o⟩=>((p.1,p.2.1,!p.2.2),fun ch=>bb (o ch));have cf:cx.map Bool.not=cx:=by ext A hA;rw[cx,jt (j8 _) hA];simp only[Measure.add_apply,jY,nF _ hA,nF _ (hA.preimage (j8 _)),jU];by_cases ht:true∈A<;>by_cases hf:false∈A<;>simp[ht,hf,add_comm]
 have dl:MeasurePreserving bc (be.prod aZ) (be.prod aZ):=by
  have e2:MeasurePreserving bb (bD 8) (bD 8):=by
   let b5:Ev->Ev:=fun e=>(e.1,e.2.1,!e.2.2)
   have hq:cE.map b5=cE:=by
    have hm:bo.map (fun m:dp=>(m.1,!m.2))=bo:=by
     simpa[bo,Measure.map_id,cf,Prod.map_def] using
      (jH bF cx aJ (j8 Bool.not)).symm
    simpa[cE,Measure.map_id,hm,Prod.map_def] using
     (jH bF bo aJ
      (ad ((j8 Bool.not).comp aL))).symm
   have hJ:(aT fun _:ℕ=>cE).map (fun x k=>b5 (x k))=aT fun _:ℕ=>cE:=(by simpa[hq] using d9 cE (f:=b5) (by fun_prop));refine⟨by fun_prop,?_⟩
   have z:=(jH (poissonMeasure 8) (aT fun _:ℕ=>cE)
    aJ (aN _ fun k=>(by fun_prop:af b5).comp (aM k))).symm
   rw[kk,show(fun(x:ℕ->Ev) k=>(b5∘fun f:ℕ->Ev=>f k) x)=fun x k=>b5 (x k) from rfl,hJ] at z;exact z
  have z:MeasurePreserving (fun p:R×R×Bool=>(p.1,p.2.1,!p.2.2)) be be:=⟨by fun_prop,by
    have h2:((expMeasure 1).prod cx).map (fun q:R×Bool=>(q.1,!q.2))=(expMeasure 1).prod cx:=by
     simpa[Measure.map_id,cf,Prod.map_def] using
      (jH (expMeasure 1) cx aJ (j8 Bool.not)).symm
    simpa[be,Measure.map_id,h2,Prod.map_def] using
     (jH (expMeasure 1) ((expMeasure 1).prod cx) aJ
      (ad ((j8 Bool.not).comp aL))).symm⟩
  have h2:MeasurePreserving (fun(o:ℕ->bi) ch=>bb (o ch)) aZ aZ:=⟨by fun_prop,by simpa[aZ,e2.map_eq] using d9 (bD 8) e2.measurable⟩;exact z.prod h2
 have cl:∀(p:R×R×Bool) {o:ℕ->bi},(∀ch i j,i≠j->((o ch).2 i).1≠((o ch).2 j).1)->l (bc (p,o))=((l (p,o)).1,(l (p,o)).2.1,!(l (p,o)).2.2):=by
  intro p o hdist
  have fg:∀c,(a4 (a5 0 h (bb c))).Perm
    ((a4 (a5 0 h c)).map fun e=>(e.1,e.2.1,!e.2.2)):=fun c=>by
   unfold a5 b8;rw[bh,bh];refine(bJ _).trans (List.Perm.trans (List.Perm.of_eq ?_) ((bJ _).map _).symm)
   induction (finRange c.1) with
   | nil=>rfl
   | cons i tl ih=>
    simp only[li];by_cases hm:0<(c.2 i.1).1∧(c.2 i.1).1<=h
    · have z:(bb c).2 i.1∈{e:Ev | 0<e.1∧e.1<=h}:=hm
      have h2:c.2 i.1∈{e:Ev | 0<e.1∧e.1<=h}:=hm;rw[jC z,jC h2,kR,ih]
    · have z:(bb c).2 i.1∉{e:Ev | 0<e.1∧e.1<=h}:=hm
      have h2:c.2 i.1∉{e:Ev | 0<e.1∧e.1<=h}:=hm;rw[jD z,jD h2,ih]
  have gd:∀c,((a4 (a5 0 h (bb c))).map fun e=>bg e.2.1).sum=((a4 (a5 0 h c)).map fun e=>bg e.2.1).sum:=fun c=>by rw[((fg c).map _).sum_eq,my];rfl
  have hc:a1 ((p.1,p.2.1,!p.2.2),fun ch=>a5 0 h (bb (o ch)))=a1 (p,fun ch=>a5 0 h (o ch)):=by simp only[a1,bO,eb,ib,gd];rfl
  have hv:∀C,bd C (fun ch=>a5 0 h (bb (o ch)))=(bd C (fun ch=>a5 0 h (o ch))).map fun e=>(e.1,e.2.1,e.2.2.1,!e.2.2.2):=fun C=>cB (List.Perm.trans (by
     induction (List.range C) with
     | nil=>simp
     | cons ch tl ih=>
      simp only[qz,oH]
      exact(((fg (o ch)).map _).trans (by simp[List.map_map,comp_def])).append ih)
    ((cn _).map _).symm)
    (List.Pairwise.map _ (fun _ _ hr=>hr.elim inl fun⟨a,b⟩=>inr ⟨a,inl b⟩)
     (eF C h hdist))
  have hz:∀(L:List cF) (q:R×R×Bool),(L.map fun e=>(e.1,e.2.1,e.2.2.1,!e.2.2.2)).foldl (fun w e=>g e w) (q.1,q.2.1,!q.2.2)=
    let r:=L.foldl (fun w e=>g e w) q;(r.1,r.2.1,!r.2.2):=fun L=>by
   induction L with
   | nil=>intro _;rfl
   | cons e tl ih=>
    rcases e with⟨s,ch,v,b⟩;intro q;simp only[kR,mq]
    have:g (s,ch,v,!b) (q.1,q.2.1,!q.2.2)=((g (s,ch,v,b) q).1,(g (s,ch,v,b) q).2.1,!(g (s,ch,v,b) q).2.2):=by
     match ch with | 0=>rfl | 1=>rfl | k+2=>dsimp only[g];split_ifs<;>rfl
    rw[this];exact ih _
  dsimp only[l,bc];rw[hc,hv,hz]
 have hI:aZ.map (fun o:ℕ->bi=>(fun j=>o (2*j),fun j=>o (2*j+1)))=aZ.prod aZ:=by
  have ei:IsPiSystem (squareCylinders fun _:ℕ=>{A:Set bi | ag A}):=mM (fun _=>lA)
    fun _=>Set.mem_ofPred.2 jW
  have hg:(univ:Set (ℕ->bi))∈squareCylinders fun _:ℕ=>{A:Set bi | ag A}:=by rw[lf];exact mem_iUnion.2 ⟨∅,⟨fun _=>univ,fun _ _=>Set.mem_ofPred.2 jW,by simp⟩⟩
  refine(rc (lv (ι:=ℕ) (α:=fun _=>bi))
   (lv (ι:=ℕ) (α:=fun _=>bi)) ei ei
   ⟨fun _=>univ,fun _=>hg,fun _=>mL _ _,qK univ⟩
   ⟨fun _=>univ,fun _=>hg,fun _=>mL _ _,qK univ⟩ ?_).symm
  rw[lf]
  rintro _ ⟨_,⟨b1,rfl⟩,A,hA,rfl⟩ _ ⟨_,⟨b2,rfl⟩,B,hB,rfl⟩;dsimp only;let e0:ℕ ↪ ℕ:=⟨(2* ·),fun _ _ h=>by dsimp at h;omega⟩
  let e1:ℕ ↪ ℕ:=⟨(2* · +1),fun _ _ h=>by dsimp at h;omega⟩
  have hd:Disjoint (b1.map e0) (b2.map e1):=Finset.disjoint_left.2 fun n z h2=>by rcases Finset.mem_map.1 z with⟨a,-,rfl⟩;rcases Finset.mem_map.1 h2 with⟨b,-,he⟩;have:2*b+1=2*a:=he;omega
  have hi:∀i,ag (A i):=fun i=>hA i (lQ i);have g2:∀i,ag (B i):=fun i=>hB i (lQ i)
  rw[jt (by fun_prop) ((lx b1.countable_toSet fun i _=>hi i).prod
   (lx b2.countable_toSet fun i _=>g2 i))]
  have:(fun o:ℕ->bi=>(fun j=>o (2*j),fun j=>o (2*j+1))) ⁻¹'
    ((b1:Set ℕ).pi A×ˢ(b2:Set ℕ).pi B)=
    (((b1.map e0)∪(b2.map e1):ap ℕ):Set ℕ).pi fun n=>if n % 2=0 then A (n/2) else B (n/2):=by
   ext o;simp only[jP,oW,Set.mem_pi,mg,qU,Finset.mem_map,e0,e1];constructor
   · rintro⟨z,h2⟩ n (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
     · show o (2*j)∈if(2*j) % 2=0 then A (2*j/2) else B (2*j/2)
       rw[jC (Nat.mul_mod_right 2 j),Nat.mul_div_cancel_left _ oB];exact z j hj
     · show o (2*j+1)∈if(2*j+1) % 2=0 then A ((2*j+1)/2) else B ((2*j+1)/2)
       rw[jD (by omega),show(2*j+1)/2=j by omega];exact h2 j hj
   · exact fun ha=>⟨fun j hj=>by simpa using ha (2*j) (inl ⟨j,hj,rfl⟩),fun j hj=>by simpa[Nat.add_mod,show(2*j+1)/2=j by omega] using ha (2*j+1) (inr ⟨j,hj,rfl⟩)⟩
  rw[this,aZ,j3 _ fun n _=>by
    split_ifs;exact hA _ (lQ _);exact hB _ (lQ _),
   Finset.prod_union hd,Finset.prod_map,Finset.prod_map,
   j3 _ fun i _=>hi i,
   j3 _ fun i _=>g2 i]
  congr 1
  · exact ll rfl fun j _=>by show(bD 8) (if(2*j) % 2=0 then A (2*j/2) else B (2*j/2))=(bD 8) (A j);simp
  · exact ll rfl fun j _=>by
     show(bD 8) (if(2*j+1) % 2=0 then A ((2*j+1)/2) else B ((2*j+1)/2))=(bD 8) (B j)
     rw[jD (by omega),show(2*j+1)/2=j by omega]
 let X:=be.prod aZ
 have a2:∀ᵐ p:R×R×Bool∂be,0<=p.1∧0<=p.2.1:=(aw jI bV).and
   (aw (Measure.quasiMeasurePreserving_fst.comp
    lq) bV)
 have bs:X.map l=be:=by
  have hF:(X.map l).map (fun p:R×R×Bool=>(p.1,p.2.1))=(expMeasure 1).prod (expMeasure 1):=by
   let F1:R×(ℕ->bi)->R:=fun r=>es (fun j=>a5 0 h (r.2 j)) r.1;have dr:af F1:=fS.comp ((aN _ fun j=>(a3 0 h).comp ((aM j).comp aL)).prodMk aK);let cd:(R×R×Bool)×(ℕ->bi)->(R×(ℕ->bi))×(R×(ℕ->bi)):=fun q=>((q.1.1,fun j=>q.2 (2*j)),(q.1.2.1,fun j=>q.2 (2*j+1)))
   have hD:X.map cd=((expMeasure 1).prod aZ).prod ((expMeasure 1).prod aZ):=by
    have f3:be.map (fun p:R×R×Bool=>(p.1,p.2.1))=(expMeasure 1).prod (expMeasure 1):=by
     symm;refine lH fun A B hA hB=> ?_
     rw[jt (by fun_prop) (hA.prod hB),show(fun p:R×R×Bool=>(p.1,p.2.1)) ⁻¹' (A×ˢB)=A×ˢ(B×ˢuniv) by ext ⟨_,_,_⟩;simp,be,kc,kc,kb,kJ]
    let g1:(R×R)×((ℕ->bi)×(ℕ->bi))->(R×(ℕ->bi))×(R×(ℕ->bi)):=fun q=>((q.1.1,q.2.1),(q.1.2,q.2.2));have fm:af g1:=(by fun_prop);have gu:=ic (expMeasure 1) (expMeasure 1) aZ aZ;have d0:af (fun p:R×R×Bool=>(p.1,p.2.1)):=ad (measurable_fst.comp aL)
    have fa:af (fun o:ℕ->bi=>(fun j=>o (2*j),fun j=>o (2*j+1))):=(aN _ fun j=>aM (2*j)).prodMk
      (aN _ fun j=>aM (2*j+1))
    rw[show cd=g1∘Prod.map (fun p:R×R×Bool=>(p.1,p.2.1))
       (fun o:ℕ->bi=>(fun j=>o (2*j),fun j=>o (2*j+1))) from rfl,
     <-jw fm (d0.prodMap fa),
     <-jH _ _ d0 fa,f3,hI,gu]
   rw[jw (by fun_prop) t,show X.map ((fun p:R×R×Bool=>(p.1,p.2.1))∘l)=X.map (Prod.map F1 F1∘cd) from nA
     ((aw jI a2).mono
      fun⟨p,o⟩ ⟨z,h2⟩=>n8 (a0 p o z h2).2.1 (a0 p o z h2).2.2),
    <-jw (dr.prodMap dr) (by fun_prop),hD,<-jH _ _ dr dr,
    iZ ho hG]
  have fk:∀A B:Set R,ag A->ag B->(X.map l) (A×ˢ(B×ˢ{true}))=(X.map l) (A×ˢ(B×ˢ{false})):=fun A B hA hB=>by
   rw[jt t (hA.prod (hB.prod (kq true))),jt t (hA.prod (hB.prod (kq false))), <-dl.measure_preimage (t (hA.prod (hB.prod (kq false)))).nullMeasurableSet]
   exact pg ((aw lq
    ep).mono fun⟨p,o⟩ hd=>propext (by
     show l (p,o)∈A×ˢ(B×ˢ{true})↔l (bc (p,o))∈A×ˢ(B×ˢ{false})
     rw[cl p hd];rcases l (p,o) with⟨x1,x2,_ | _⟩<;>simp))
  have c1:∀A B:Set R,ag A->ag B->∀b:Bool,(X.map l) (A×ˢ(B×ˢ{b}))=(expMeasure 1) A*((expMeasure 1) B*cx {b}):=by
   intro A B hA hB b
   have ej:(X.map l) (A×ˢ(B×ˢ{true}))+(X.map l) (A×ˢ(B×ˢ{false}))=(expMeasure 1) A*(expMeasure 1) B:=by
    rw[<-oC (Set.disjoint_left.2 fun _ a c=>by simp at a c;cases a.2.2.symm.trans c.2.2)
      (hA.prod (hB.prod (kq false))),
     show A×ˢ(B×ˢ({true}:Set Bool))∪A×ˢ(B×ˢ{false})=(fun p:R×R×Bool=>(p.1,p.2.1)) ⁻¹' (A×ˢB) by ext ⟨_,_,c⟩;cases c<;>simp,
     <-jt (by fun_prop) (hA.prod hB),hF,kc]
   rw[<-fk A B hA hB,<-two_mul] at ej;have ht:(X.map l) (A×ˢ(B×ˢ{true}))=(1/2:E)*((expMeasure 1) A*(expMeasure 1) B):=(by rw[<-ej,<-lE,rk,rZ (by norm_num) (by norm_num),lL]);cases b<;>[rw[<-fk A B hA hB,ht];rw[ht]]<;>(simp[cx];ring)
  have:ah (X.map l):=jr t.aemeasurable;unfold be;symm;refine lH fun A BC hA g3=> ?_
  have hl:BC=((Prod.mk · true) ⁻¹' BC)×ˢ{true}∪((Prod.mk · false) ⁻¹' BC)×ˢ{false}:=by ext ⟨_,c⟩;cases c<;>simp
  have hn:ag ((Prod.mk · true) ⁻¹' BC):=g3.preimage rV;have fn:ag ((Prod.mk · false) ⁻¹' BC):=g3.preimage rV
  have hx:Disjoint (A×ˢ(((Prod.mk · true) ⁻¹' BC)×ˢ({true}:Set Bool)))
    (A×ˢ(((Prod.mk · false) ⁻¹' BC)×ˢ({false}:Set Bool))):=
   Set.disjoint_left.2 fun _ a c=>Bool.noConfusion ((mem_singleton_iff.1 a.2.2).symm.trans (mem_singleton_iff.1 c.2.2))
  have hp:Disjoint (((Prod.mk · true) ⁻¹' BC)×ˢ({true}:Set Bool))
    (((Prod.mk · false) ⁻¹' BC)×ˢ({false}:Set Bool)):=
   Set.disjoint_left.2 fun _ a c=>Bool.noConfusion ((mem_singleton_iff.1 a.2).symm.trans (mem_singleton_iff.1 c.2))
  rw[hl,prod_union,oC hx (hA.prod (fn.prod (kq false))),oC hp (fn.prod (kq false)),c1 A _ hA hn true,c1 A _ hA fn false,kc,kc,mul_add]
 have ft:af (fun q:(R×R)×(ℕ->bi)=>a8 (bR 0 h (fun ch=>a5 0 h (q.2 ch)) q.1)):=bf.comp (bP aI aI
   (aN _ fun ch=>(a3 0 h).comp ((aM ch).comp aL))
   aK)
 have hb:ba.prod aZ=X.map (Prod.map (a8∘ab) id):=by
  have z:=(jH be aZ
   (bf.comp bL) aJ).symm
  rw[kk] at z;exact z.symm
 rw[hb,jw ft ((bf.comp bL).prodMap aJ),show X.map (_∘Prod.map (a8∘ab) id)=X.map ((a8∘ab)∘l) from
   nA ((aw jI a2).mono
    fun⟨p,o⟩ ⟨z,h2⟩=>by
     simp only[comp_apply,Prod.map,id]
     rw[fo 0 h _ (kB z h2),(a0 p o z h2).1]),
  <-jw (bf.comp bL) t,bs];rfl
lemma fK {f:Type}[aa f]{P:aj f}[ah P]
  {μ:aj (R×R)}[ah μ] {X:N->f->R×R}{Y:f->R×R}
  (d:∀k,af (X k)) (c:af Y) (e:∀k,P.map (X k)=μ)
  (a:∀ᵐ g∂P,Tendsto (fun k=>X k g) atTop (𝓝 (Y g))):P.map Y=μ:=by
 have:ah (P.map Y):=jr c.aemeasurable;refine Measure.ext_of_charFunDual (funext fun L=> ?_)
 rw[charFunDual_apply,kQ c.aemeasurable (by fun_prop)];have b:Continuous (fun p:R×R=>Complex.exp ((L p:ℂ)*Complex.I)):=by fun_prop
 refine nR (ko (fun _=>(1:R))
  (fun k=>(b.measurable.comp (d k)).aestronglyMeasurable)
  (aQ 1) (fun k=>aH _ fun g=>by
   change ‖Complex.exp ((L (X k g):ℂ)*Complex.I)‖<=1;rw[q5])
  (a.mono fun _ h=>b.continuousAt.tendsto.comp h))
  (tendsto_const_nhds.congr fun k=>by
   rw[<-e k,charFunDual_apply,kQ (d k).aemeasurable b.aestronglyMeasurable];rfl)
lemma iF (r g:N):MeasurePreserving (fun u:R×(N->bi)=>fun ch=>if ch=r then
   ((u.2 ch).1,fun j=>if j=g then(((u.2 ch).2 j).1,u.1,((u.2 ch).2 j).2.2) else(u.2 ch).2 j)
   else u.2 ch) (bF.prod aZ) aZ:=by
 let l:R×Ev->Ev:=fun ve=>(ve.2.1,ve.1,ve.2.2.2)
 have bc:(bF.prod cE).map l=cE:=by
  symm;refine lH fun A p hA m=> ?_
  rw[jt (by fun_prop) (hA.prod m)];rw[kV ((by fun_prop:af l) (hA.prod m))];have ab:∀v,cE {e | e.1∈A∧(v,e.2.2)∈p}=bF A*cx {b | (v,b)∈p}:=fun v=>by rw[show {e:Ev | e.1∈A∧(v,e.2.2)∈p}=A×ˢ(univ×ˢ{b | (v,b)∈p}) by ext ⟨_,_,_⟩;simp,cE,bo,kc,kc,kb,lL]
  have cf:(fun v:R=>cE (Prod.mk v ⁻¹' (l ⁻¹' (A×ˢp))))=fun v=>bF A*cx {b | (v,b)∈p}:=funext ab;have b4:af (fun v:R=>cx {b | (v,b)∈p}):=kU m;rw[cf,lj _ b4,show∫⁻ v,cx {b | (v,b)∈p}∂bF=bo p from(kV m).symm]
 let y:R×bi->bi:=fun u=>(u.2.1,fun j=>if j=g then((u.2.2 j).1,u.1,(u.2.2 j).2.2) else u.2.2 j)
 have w:af y:=(measurable_fst.comp aL).prodMk
  (aN _ fun j=>by
   have he:af (fun u:R×bi=>u.2.2 j):=(aM j).comp (measurable_snd.comp aL);by_cases hj:j=g
   · subst hj;simp only[↓reduceIte];exact(measurable_fst.comp he).prodMk
      (ad (measurable_snd.comp (measurable_snd.comp he)))
   · simpa only[jD hj] using he)
 have q:∀{α:Type}[aa α] (o:aj α) [ah o]
   (d:N) (f:R×α->α) (z:af f) (b1:(bF.prod o).map f=o),
   (bF.prod (aT fun _:N=>o)).map
    (fun s:R×(N->α)=>fun k=>if k=d then f (s.1,s.2 k) else s.2 k)=
   aT fun _:N=>o:=by
   intro α _ o _ d f z b1;refine sc _ fun I t ht=> ?_
   have b2:af (fun s:R×(N->α)=>fun k=>if k=d then f (s.1,s.2 k) else s.2 k):=aN _ fun k=>by
     by_cases hk:k=d
     · subst hk;simp only[↓reduceIte];exact z.comp (ad ((aM k).comp aL))
     · simp only[jD hk];exact(aM k).comp aL
   rw[jt b2 (lx I.countable_toSet fun i _=>ht i),kV (b2 (lx I.countable_toSet fun i _=>ht i))]
   have a1:∀v,(aT fun _:N=>o)
     {x | ∀i∈I,(if i=d then f (v,x i) else x i)∈t i}=
     ∏i∈I,o {a | (if i=d then f (v,a) else a)∈t i}:=fun v=>by
    rw[show {x:N->α | ∀i∈I,(if i=d then f (v,x i) else x i)∈t i}=(I:Set N).pi fun i=>{a | (if i=d then f (v,a) else a)∈t i} by ext;simp,j3 _ fun i _=>by
      by_cases hi:i=d
      · simp only[jC hi];exact(ht i).preimage (z.comp ls)
      · simp only[jD hi];exact ht i]
   have X:∀v,(aT fun _:N=>o)
     (Prod.mk v ⁻¹' ((fun s:R×(N->α)=>fun k=>if k=d then f (s.1,s.2 k) else s.2 k) ⁻¹'
      (I:Set N).pi t))=
     ∏i∈I,o {a | (if i=d then f (v,a) else a)∈t i}:=fun v=>a1 v
   simp_rw[X];by_cases a2:d∈I
   · have b5:∀v,(∏i∈I,o {a | (if i=d then f (v,a) else a)∈t i})=o {a | f (v,a)∈t d}*∏i∈I.erase d,o (t i):=fun v=>by
      rw[<-nx I _ a2];congr 1
      · congr 1;ext a;simp
      · exact ll rfl fun i hi=>by congr 1;ext a;simp[Finset.ne_of_mem_erase hi]
     have bb:af (fun v:R=>o {a | f (v,a)∈t d}):=kU (z (ht d))
     simp_rw[b5];rw[oL _ bb,show(∫⁻ v,o {a | f (v,a)∈t d}∂bF)=(bF.prod o) (f ⁻¹' t d) from
       (kV (z (ht d))).symm,
      <-jt z (ht d),b1,nx I (fun i=>o (t i)) a2]
   · have b3:∀v,(∏i∈I,o {a | (if i=d then f (v,a) else a)∈t i})=∏i∈I,o (t i):=fun _=>ll rfl fun i hi=>by
      congr 1;ext a;simp[show i≠d from fun e=>a2 (e▸hi)]
     simp_rw[b3];simp
 have bs:(bF.prod (bD 8)).map y=bD 8:=by
  let sw:R×bi->N×(R×(N->Ev)):=fun⟨v,n,x⟩=>(n,v,x)
  have cd:(bF.prod (bD 8)).map sw=(poissonMeasure 8).prod (bF.prod (aT fun _:N=>cE)):=by
   symm;refine lH fun A p hA m=> ?_
   have a0:af sw:=(measurable_fst.comp aL).prodMk
    (ad (measurable_snd.comp aL))
   rw[jt a0 (hA.prod m),kV (a0 (hA.prod m))];have a1:∀v:R,(bD 8) {c | c.1∈A∧(v,c.2)∈p}=(poissonMeasure 8) A*(aT fun _:N=>cE) {x | (v,x)∈p}:=fun v=>by have:{c:bi | c.1∈A∧(v,c.2)∈p}=A×ˢ{x | (v,x)∈p}:=rfl;rw[this,bD,c5,kc]
   have X:∀v,(bD 8) (Prod.mk v ⁻¹' (sw ⁻¹' (A×ˢp)))=_:=a1;rw[lI X];have bb:af (fun v:R=>(aT fun _:N=>cE) {x | (v,x)∈p}):=kU m;rw[lj _ bb,show(∫⁻ a,(aT fun _:N=>cE) {x | (a,x)∈p}∂bF)=(bF.prod (aT fun _:N=>cE)) p from(kV m).symm]
  rw[show y=(Prod.map id fun s:R×(N->Ev)=>fun j=>if j=g then l (s.1,s.2 j) else s.2 j)∘sw from rfl, <-jw (measurable_id.prodMap (aN _ fun j=>by
    by_cases hj:j=g
    · subst hj;simp only[↓reduceIte];exact(by fun_prop:af l).comp (ad ((aM j).comp aL))
    · simp only[jD hj];exact(aM j).comp aL)) (by fun_prop),
   cd,<-jH _ _ aJ (aN _ fun j=>by
    by_cases hj:j=g
    · subst hj;simp only[↓reduceIte];exact(by fun_prop:af l).comp (ad ((aM j).comp aL))
    · simp only[jD hj];exact(aM j).comp aL),
   kk,q cE g l (by fun_prop) bc];rfl
 exact⟨aN _ fun ch=>by
  by_cases hc:ch=r
  · simp only[jC hc];exact w.comp (ad ((aM ch).comp aL))
  · simp only[jD hc];exact(aM ch).comp aL,
  q (bD 8) r y w bs⟩
def cg (k:ℕ) (r:R)(s:K):K:=(((Nat.ceil ((s:R)*(2^k:R)/r)-1:ℕ):R)*r/(2^k:R)).toNNReal
lemma fT {k j:N}{r s:R} (f:0<r)
  (b:(j:R)*r/(2^k:R)<s) (d:s<=((j+1:N):R)*r/(2^k:R)):
  cg k r (toNNReal s)=((j:R)*r/(2^k:R)).toNNReal:=by
 have c:(0:R)<(2^k:R):=by positivity
 have e:0<s:=kG (by positivity) b
 have a:Nat.ceil (s*(2^k:R)/r)=j+1:=k9 (Nat.ceil_le.2 ((lm f).2 (by linarith[(mc c).1 d])))
   (Nat.add_one_le_iff.2 (Nat.lt_ceil.2 ((ph f).2 (by linarith[(kI c).1 b]))))
 unfold cg;rw[jE s e.le,a,Nat.add_sub_cancel]
lemma ee {r:R} (j:0<r) (s:K):Tendsto (fun k=>cg k r s) atTop (𝓝 s):=by
 rw[sr];intro l d;obtain⟨a,t⟩:=m4 (r/l);refine⟨a,fun k m=> ?_⟩
 rcases j7 (show(0:R)<=(s:R) from s.2) with i | hsp
 · rw[show s=0 from Subtype.ext i.symm];simp[cg,d]
 have b:(0:R)<(2^k:R):=by positivity
 set c:=Nat.ceil ((s:R)*(2^k:R)/r);have f:1<=c:=Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne';have q:=(lm j).1 (so ((s:R)*(2^k:R)/r));have o:=(ph j).1 (Nat.lt_ceil.1 (show c-1<c by omega));have e:((c-1:ℕ):R)=(c:R)-1:=by simpa using qx (R:=R) f
 change |((cg k r s:K):R)-(s:R)| <l;unfold cg;rw[jE _ (by positivity)];refine(abs_le.2 (?_: -(r/(2^k:R))<=_∧_<=r/(2^k:R))).trans_lt ((kI b).2 ?_)
 · have u:(s:R)*(2^k:R)<=(c:R)*r:=q
   have p:((c-1:ℕ):R)*r<(s:R)*(2^k:R):=o;have g:(s:R)*(2^k:R)-r<=((c-1:ℕ):R)*r:=by rw[e];linarith
   exact⟨le_sub_iff_add_le.2 (by rw[show -(r/(2^k:R))+(s:R)=((s:R)*(2^k:R)-r)/(2^k:R) by field_simp;ring];exact j6 g b.le),sub_le_iff_le_add.2 (by rw[show r/(2^k:R)+(s:R)=((s:R)*(2^k:R)+r)/(2^k:R) by field_simp;ring];exact j6 (by linarith) b.le)⟩
 have v:(k:R)<(2^k:R):=by exact_mod_cast qa (n:=k)
 nlinarith[(kI d).1 t,show(a:R)<=(k:R) from aF m]
lemma gU {r:R} (e1:0<r) (hh:r<=1)
  (β:K->R)
  (hae_S:∀ᵐ sv:R×R∂ba,0<=sv.1∧a8 sv=sv) (k:N):
  (ba.prod aZ).map (a8∘fun q:(R×R)×(N->bi)=>
   let w:=bR (fun s=>β (cg k r s)) r (fun b=>a5 0 r (q.2 b)) q.1
   (w.1,w.2+(β (toNNReal r)-β (cg k r (toNNReal r)))))=ba:=by
 have:=jy (r:=1) ks;let μ:=ba.prod aZ;have d:∀c:R,af (fun i:N->bi=>fun b=>a5 0 c (i b)):=fun c=>aN _ fun b=>(a3 0 c).comp (aM b);have y:∀c1 c2:R,af (fun i:N->bi=>fun b=>bC c1 c2 (i b)):=fun c1 c2=>aN _ fun b=>(cA c1 c2).comp (aM b);let a:N->R:=fun j=>(j:R)*r/(2^k:R)
 have l:∀{j},j<=2^k->0<=a j∧a j<=1:=fun hj=>⟨by dsimp[a];positivity,(l9 (by positivity)).2
   (by have g2:((_:N):R)<=((2^k:N):R):=aF hj;push_cast at g2;nlinarith)⟩
 have a0:∀j,a j<=a (j+1):=fun j=>j6 (by push_cast;linarith) (by positivity)
 let it:N->(R×R)×(N->bi)->R×R:=fun j=>Nat.rec
  (fun q=>a8 q.1)
  (fun j fg q=>
   let w:=a8 (bR 0 (r/(2^k:R)) (fun b=>bC (a j) (a (j+1)) (q.2 b)) (fg q))
   a8 (w.1,w.2+(β (a (j+1)).toNNReal-β (a j).toNNReal))) j
 have bs:∀j≤2^k,∀(sv:R×R) (i:N->bi),0<=sv.1->it j (sv,i)=a8 (
    let w:=bR (fun s=>β (cg k r s)) (a j) (fun b=>a5 0 (a j) (i b)) sv
    (w.1,w.2+(β (a j).toNNReal-β (cg k r (a j).toNNReal)))):=fun j=>by
  induction j with
  | zero=>intro _ sv _ _;simp[it,a,gr,cg]
  | succ m ih=>
   intro hm sv i hS;have n:=mU hm;set w:=bR (fun s=>β (cg k r s)) (a m) (fun b=>a5 0 (a m) (i b)) sv;have d0:0<=w.1:=(cZ _ _ _ hS).1;let w':R×R:=(w.1,w.2+(β (a m).toNNReal-β (cg k r (a m).toNNReal)));let t:=fun b=>bC (a m) (a (m+1)) (i b)
   let C:=max (bO sv (fun b=>a5 0 (a (m+1)) (i b)))
    (max (bO sv (fun b=>a5 0 (a m) (i b))) (bO w' t))
   change a8 (let u:=a8 (bR 0 (r/(2^k:R)) t (it m (sv,i)));(u.1,u.2+(β (a (m+1)).toNNReal-β (a m).toNNReal)))=_
   rw[ih n sv i hS,fo 0 _ _ (show 0<=w'.1 from d0),gx]
   have fc:∀L:List cF,(∀e∈L,a m<e.1∧e.1<=a (m+1))->∀o u,cg k r (toNNReal o)=(a m).toNNReal->bq (fun s=>β (cg k r s)) (a (m+1)) L o u=
      let z:=bq 0 0 L o u
      (z.1,z.2+(β (cg k r (a (m+1)).toNNReal)-β (a m).toNNReal)):=fun L=>by
    induction L with
    | nil=>intro _ o u ht;simp[bq,ht]
    | cons e tl ihL=>
     rcases e with⟨s,b,mk⟩;intro hL o u ht;have e2:=fT e1 (hL _ kM).1 (hL _ kM).2;have cl:(0:K->R) (toNNReal s)-(0:K->R) (toNNReal o)=0:=l0 0;have f3:β (cg k r (toNNReal s))-β (cg k r (toNNReal o))=0:=(by rw[e2,ht,l0]);simp only[bq,f3,cl,lb];exact ihL (fun e' dl=>hL e' (lF _ dl)) s _ e2
   have hc:∀(L:List cF) b5 b4 u,bq 0 0 (L.map fun e=>(e.1+a m,e.2)) b5 u=bq 0 (r/(2^k:R)) L b4 u:=fun L=>by
    induction L with
    | nil=>intro _ _ _;simp[bq]
    | cons e tl ihL=>
     rcases e with⟨s,b,mk⟩;intro b5 b4 u;simp only[kR,bq];simpa using ihL (s+a m) s (a7 b mk u)
   have gm:bR (fun s=>β (cg k r s)) (a (m+1)) (fun b=>a5 0 (a (m+1)) (i b)) sv=
     let z:=bR 0 (r/(2^k:R)) t w'
     (z.1,z.2+(β (cg k r (a (m+1)).toNNReal)-β (a m).toNNReal)):=by
    have hf:bO sv (fun b=>a5 0 (a (m+1)) (i b))<=C:=kr _ _
    have f1:bO w' t<=C:=(kZ _ _).trans (kZ _ _);have ha:=(cw (fun s=>β (cg k r s)) (a (m+1)) (fun b=>a5 0 (a (m+1)) (i b)) hS hf).symm;have gu:=(cw 0 (r/(2^k:R)) t (show 0<=w'.1 from d0) f1).symm;dsimp only;rw[ha,gu];have hwe:w=dN C (fun s=>β (cg k r s)) (a m) (fun b=>a5 0 (a m) (i b)) sv:=(cw _ _ _ hS ((kr _ _).trans (kZ _ _))).symm;unfold dN at hwe ⊢;rw[fP C (l n).1 (a0 m) i,fC _ (a (m+1)) (a m),<-hwe];cases hL:bd C t with
    | nil=>simp only[r2,bq,w'];ext;rfl;dsimp;ring
    | cons e0 tl=>
     rcases e0 with⟨s0,f2,m0⟩;have bb:∀e∈(s0,f2,m0) :: tl,a m<e.1+a m∧e.1+a m<=a (m+1):=fun e he=>by have hb:=cI (cr.1 (hL▸he)).2;exact⟨by linarith,by dsimp[a] at*;linarith⟩
     have b2:=fT e1 (bb _ kM).1 (bb _ kM).2;have fE:(w.1,w.2+(β (cg k r (s0+a m).toNNReal)-β (cg k r (a m).toNNReal)))=w':=by rw[b2]
     simp only[kR,bq];rw[fE,fc _ (fun e he=>by rcases List.mem_map.1 he with⟨e',dl,rfl⟩;exact bb e' (lF _ dl))
       _ _ b2,hc tl _ s0]
     have cl:(0:K->R) (toNNReal s0)-(0:K->R) (0:R).toNNReal=0:=l0 0;rw[cl,lb]
   rw[gm];congr 1;ext;rfl;dsimp;ring
 have a2:∀j≤2^k,∃g:(R×R)×(N->bl)->R×R,af g∧(∀q,it j q=g (q.1,fun b=>a5 0 (a j) (q.2 b)))∧μ.map (it j)=ba:=fun j=>by
  induction j with
  | zero=>exact fun _=>⟨a8∘Prod.fst,bf.comp aK,fun _=>rfl,by
    exact(nA ((aw jI hae_S).mono fun _ h=>h.2)).trans
     (by rw[lo,kb,l2])⟩
  | succ m ih=>
   intro hm;have n:=mU hm;obtain⟨g,bc,b1,gT⟩:=ih n;set δ:=r/(2^k:R);have fn:a (m+1)-a m=δ:=by dsimp[a,δ];push_cast;ring
   have c0:af (fun p:(R×R)×(N->bl)=>
     let w:=a8 (bR 0 δ p.2 p.1)
     a8 (w.1,w.2+(β (a (m+1)).toNNReal-β (a m).toNNReal))):=by
    have hw:=bf.comp (bP (α:=(R×R)×(N->bl)) (B:=fun _ _=>(0:R)) (hFn:=fun _=>δ)
     aI aI aL aK)
    exact bf.comp ((measurable_fst.comp hw).prodMk ((measurable_snd.comp hw).add_const _))
   let g':(R×R)×(N->bl)->R×R:=fun p=>
    let pr:=g (p.1,fun b=>bQ 0 (a m) (p.2 b));let w:=a8 (bR 0 δ (fun b=>dm (a m) (bQ (a m) (a (m+1)) (p.2 b))) pr)
    a8 (w.1,w.2+(β (a (m+1)).toNNReal-β (a m).toNNReal))
   have g1:af (fun p:(R×R)×(N->bl)=>g (p.1,fun b=>bQ 0 (a m) (p.2 b))):=bc.comp (ad (aN _ fun b=>(cG 0 (a m)).comp ((aM b).comp aL)))
   have hg:af (fun p:(R×R)×(N->bl)=>fun b=>dm (a m) (bQ (a m) (a (m+1)) (p.2 b))):=aN _ fun b=>(cW (a m)).comp
     ((cG (a m) (a (m+1))).comp ((aM b).comp aL))
   have e3:af g':=by
    change af ((fun p:(R×R)×(N->bl)=>
      let w:=a8 (bR 0 δ p.2 p.1)
      a8 (w.1,w.2+(β (a (m+1)).toNNReal-β (a m).toNNReal)))∘
     fun p:(R×R)×(N->bl)=>(g (p.1,fun b=>bQ 0 (a m) (p.2 b)),fun b=>dm (a m) (bQ (a m) (a (m+1)) (p.2 b))))
    exact Measurable.comp c0 (Measurable.prodMk g1 hg)
   have ej:∀q,it (m+1) q=g' (q.1,fun b=>a5 0 (a (m+1)) (q.2 b)):=fun q=>by simp only[it,g',b1 q,cR ka (a0 m),cR (l n).1 ka];rfl
   refine⟨g',e3,ej,?_⟩
   let X:=aZ.map fun i b=>a5 0 (a m) (i b);let v:=aZ.map fun i b=>a5 0 δ (i b);have:ah X:=jr (d (a m)).aemeasurable;have:ah v:=jr (d δ).aemeasurable;have gd:aZ.map (fun i=>(fun b=>a5 0 (a m) (i b),fun b=>bC (a m) (a (m+1)) (i b)))=X.prod v:=by have h0:=eH 8 (l n).1 (a0 m) (l hm).2;rwa[fn] at h0
   have ft:(ba.prod X).map g=ba:=by
    have dr:ba.prod X=μ.map (Prod.map id fun i b=>a5 0 (a m) (i b)):=by
     calc ba.prod X=(ba.map id).prod X:=by rw[kk]
       _=μ.map (Prod.map id fun i b=>a5 0 (a m) (i b)):=
           jH ba aZ aJ (d (a m))
    rw[dr,jw bc (measurable_id.prodMap (d (a m))),<-gT];exact congrArg (fun f=>μ.map f) (funext fun q=>(b1 q).symm)
   have cd:μ.map (fun q=>(it m q,fun b=>bC (a m) (a (m+1)) (q.2 b)))=ba.prod v:=by
    have h1:μ.map (fun q:(R×R)×(N->bi)=>(q.1,(fun b=>a5 0 (a m) (q.2 b),fun b=>bC (a m) (a (m+1)) (q.2 b))))=ba.prod (X.prod v):=by
     have fs:=(jH ba aZ aJ
      ((d (a m)).prodMk (y (a m) (a (m+1))))).symm
     rw[kk,gd] at fs;exact fs
    let F1:(R×R)×(N->bl)×(N->bl)->(R×R)×(N->bl):=fun x=>(g (x.1,x.2.1),x.2.2);let F2:(R×R)×(N->bi)->(R×R)×(N->bl)×(N->bl):=fun q=>(q.1,(fun b=>a5 0 (a m) (q.2 b),fun b=>bC (a m) (a (m+1)) (q.2 b)))
    have hd:af F1:=(bc.comp (ad (measurable_fst.comp aL))).prodMk
     (measurable_snd.comp aL)
    have ga:af F2:=ad (((d (a m)).comp aL).prodMk
     ((y (a m) (a (m+1))).comp aL))
    rw[show(fun q=>(it m q,fun b=>bC (a m) (a (m+1)) (q.2 b)))=F1∘F2 by
      ext q:1;simp[F1,F2,b1 q],
     <-jw hd ga,h1,gb ba X v bc,ft]
   have ei:af (it m):=by rw[show it m=g∘fun q:(R×R)×(N->bi)=>(q.1,fun b=>a5 0 (a m) (q.2 b)) from funext b1];exact bc.comp (ad ((d (a m)).comp aL))
   let cf:(R×R)×(N->bl)->R×R:=fun p=>a8 (bR 0 δ p.2 p.1)
   have ab:af cf:=bf.comp
    (bP (B:=fun _ _=>(0:R)) (hFn:=fun _=>δ)
     aI aI aL aK)
   have fa:(ba.prod v).map cf=ba:=by
    have fk:ba.prod v=μ.map (Prod.map id fun i b=>a5 0 δ (i b)):=by
     calc ba.prod v=(ba.map id).prod v:=by rw[kk]
       _=μ.map (Prod.map id fun i b=>a5 0 δ (i b)):=
           jH ba aZ aJ (d δ)
    rw[fk,jw ab (measurable_id.prodMap (d δ))];exact g6 (by positivity) (by linarith[(l hm).2,(l n).1])
   let b3:R×R->R×R:=fun sv=>a8 (sv.1,sv.2+(β (a (m+1)).toNNReal-β (a m).toNNReal));have a1:af b3:=bf.comp (ad (measurable_snd.add_const _));let P1:(R×R)×(N->bi)->(R×R)×(N->bl):=fun q=>(it m q,fun b=>bC (a m) (a (m+1)) (q.2 b));have g3:af P1:=ei.prodMk ((y (a m) (a (m+1))).comp aL);rw[show it (m+1)=(b3∘cf)∘P1 from rfl, <-jw (a1.comp ab) g3,cd, <-jw a1 ab,fa,hP]
 rcases a2 (2^k) ka with⟨_,_,_,hfl⟩;have fm:∀ᵐ q:(R×R)×(N->bi)∂μ,0<=q.1.1∧a8 q.1=q.1:=aw jI hae_S;refine(nA (fm.mono fun q hq=> ?_)).trans hfl
 have he:=bs (2^k) ka q.1 q.2 hq.1;rw[show a (2^k)=r by dsimp[a];push_cast;field_simp] at he;exact he.symm
def iy (β:K->R) (L:List cF):R->R×R->Prop:=List.rec (fun _ _=>True)
  (fun e _ b c d=>
   let a:=(d.1,d.2+(β e.1.toNNReal-β (toNNReal c)))
   (∀k0,e.2.1=k0+2->((k0/2:ℕ):R)+bu e.2.2.1≠(bG a).1∧((k0/2:ℕ):R)+bu e.2.2.1≠(bG a).2)∧b e.1 (a7 e.2.1 e.2.2 a)) L
lemma h6 {r:R} (i:0<r) {β:K->R} (j:Continuous β):∀(L:List cF) a {sv:R×R},0<=sv.1->iy β L a sv->∀svs:N->R×R,(∀k,0<=(svs k).1)->Tendsto svs atTop (𝓝 sv)->Tendsto (fun k=>bq (fun s=>β (cg k r s)) r L a (svs k)) atTop (𝓝 (bq β r L a sv)):=by
 intro L;induction L with
 | nil=>
  intro a sv _ _ svs _ hsv;simp only[bq]
  exact(ar hsv).prodMk_nhds
   ((au hsv).add
    ((j.continuousAt.tendsto.comp (ee i _)).sub
     (j.continuousAt.tendsto.comp (ee i _))))
 | cons e tl ih=>
  rcases e with⟨s,n,m⟩;intro a sv hS hno svs hSk hsv;obtain⟨v,u⟩:(∀k0,n=k0+2->((k0/2:N):R)+bu m.1≠(bG (sv.1,sv.2+(β (toNNReal s)-β (toNNReal a)))).1∧((k0/2:N):R)+bu m.1≠(bG (sv.1,sv.2+(β (toNNReal s)-β (toNNReal a)))).2)∧iy β tl s (a7 n m (sv.1,sv.2+(β (toNNReal s)-β (toNNReal a)))):=hno;simp only[bq];let sh:N->R×R:=fun k=>((svs k).1,(svs k).2+(β (cg k r (toNNReal s))-β (cg k r (toNNReal a))));let c:R×R:=(sv.1,sv.2+(β (toNNReal s)-β (toNNReal a)))
  have d:Tendsto sh atTop (𝓝 c):=(ar hsv).prodMk_nhds
   ((au hsv).add
    ((j.continuousAt.tendsto.comp (ee i _)).sub
     (j.continuousAt.tendsto.comp (ee i _))))
  have o:Tendsto (fun k=>dw (sh k).1 (sh k).2) atTop (𝓝 (dw c.1 c.2)):=(fO c hS).tendsto.comp (tendsto_inf.2 ⟨d,tendsto_principal.2 (aq hSk)⟩);have b:Tendsto (fun k=>bG (sh k)) atTop (𝓝 (bG c)):=o.prodMk_nhds ((ar d).sub o)
  have f:Continuous (fun g:R×R=>cm g.1 g.2 m.2):=by
   cases m.2
   · change Continuous fun g:R×R=>(g.1+g.2,g.1+2*g.2);fun_prop
   · change Continuous fun g:R×R=>(g.1+g.2,g.1);fun_prop
  have q:Tendsto (fun k=>a7 n m (sh k)) atTop (𝓝 (a7 n m c)):=by
   match n with
   | 0=>exact f.continuousAt.tendsto.comp (((ar b).add
     kx).prodMk_nhds (au b))
   | 1=>exact f.continuousAt.tendsto.comp ((ar b).prodMk_nhds
     ((au b).add kx))
   | k0+2=>
    obtain⟨w,t⟩:=v k0 rfl;dsimp only[a7];by_cases p:k0 % 2=0
    · simp only[jC p];rcases ol w with h | h
      · rw[jC h];exact(f.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds
         (au b))).congr'
         (((ar b).eventually (ng h)).mono
          fun _ l=>(jC l).symm)
      · rw[jD h.not_gt];exact d.congr'
         (((ar b).eventually (nY h)).mono
          fun _ l=>(jD l.not_gt).symm)
    · simp only[jD p];rcases ol t with h | h
      · rw[jC h];exact(f.continuousAt.tendsto.comp
         ((ar b).prodMk_nhds kx)).congr'
         (((au b).eventually (ng h)).mono
          fun _ l=>(jC l).symm)
      · rw[jD h.not_gt];exact d.congr'
         (((au b).eventually (nY h)).mono
          fun _ l=>(jD l.not_gt).symm)
  exact ih s (sv:=a7 n m c) (cy (sv:=c) hS).1 u
   (fun k=>a7 n m (sh k)) (fun k=>(cy (sv:=sh k) (hSk k)).1) q
lemma jh (r:R) {β:K->R} (e2:Continuous β) (C:N):∀ᵐ q:(R×R)×(N->bi)∂(ba.prod aZ),iy β (bd C (fun ch=>a5 0 r (q.2 ch))) 0 q.1:=by
 have:=jy (r:=1) ks;let μ:=ba.prod aZ
 let k:N->N->(N->bi)->N->bi:=fun c0 o w ch=>if ch=c0 then((w ch).1,fun j=>if j=o then(((w ch).2 j).1,0,((w ch).2 j).2.2) else(w ch).2 j)
  else w ch
 let n:R->N->cF->Bool:=fun t0 c0 x=> @ite Bool (x.1<t0∨(x.1=t0∧x.2.1<c0)) (ao _) true false
 have fs:∀g o:N,∀ᵐ q:(R×R)×(N->bi)∂μ,
   let t0:=((q.2 (g+2)).2 o).1
   let lr:=bG (bq β t0 ((bd C (fun ch=>a5 0 r (k (g+2) o q.2 ch))).filter
    (n t0 (g+2))) 0 q.1)
   ((g/2:N):R)+bu ((q.2 (g+2)).2 o).2.1≠lr.1∧
   ((g/2:N):R)+bu ((q.2 (g+2)).2 o).2.1≠lr.2:=fun g o=>by
  let z:(R×R)×(N->bi)->R×R:=fun p=>
   let t0:=((p.2 (g+2)).2 o).1
   bG (bq β t0 ((bd C (fun ch=>a5 0 r (p.2 ch))).filter (n t0 (g+2))) 0 p.1)
  have a2:af (fun p:(R×R)×(N->bi)=>((p.2 (g+2)).2 o).1):=by fun_prop
  have bc:af z:=bn.comp (ey
   (e2.measurable.comp aL) a2
   (j4 ((jx (measurable_fst.comp aL) (a2.comp aK)).union
    ((jv (measurable_fst.comp aL) (a2.comp aK)).inter
     (jx (measurable_fst.comp (measurable_snd.comp aL)) aI))) aI aI)
   (aN _ fun ch=>(a3 0 r).comp ((aM ch).comp aL))
   aK)
  have c2:af (k (g+2) o):=aN _ fun ch=>by
   by_cases hc:ch=g+2
   · simp only[k,jC hc];exact(measurable_fst.comp (aM ch)).prodMk
      (aN _ fun j=>by
       by_cases hj:j=o
       · simp only[jC hj];exact(by fun_prop:af _).prodMk (measurable_const.prodMk (by fun_prop))
       · simp only[jD hj];exact(aM j).comp (measurable_snd.comp (aM ch)))
   · simp only[k,jD hc];exact aM ch
  let bb:Set ((R×R)×(N->bi)):={q |
   ((g/2:N):R)+bu ((q.2 (g+2)).2 o).2.1=(z (q.1,k (g+2) o q.2)).1∨
   ((g/2:N):R)+bu ((q.2 (g+2)).2 o).2.1=(z (q.1,k (g+2) o q.2)).2}
  have bs:ag bb:=(jv (measurable_const.add (ca.comp (by fun_prop)))
    (measurable_fst.comp (bc.comp (ad (c2.comp aL))))).union
   (jv (measurable_const.add (ca.comp (by fun_prop)))
    (measurable_snd.comp (bc.comp (ad (c2.comp aL)))))
  have b2:=(MeasurePreserving.id ba).prod (iF (g+2) o)
  have h0:μ bb=0:=by
   rw[<-b2.measure_preimage bs.nullMeasurableSet,kV (b2.measurable bs)]
   refine(l5 (kU (b2.measurable bs))).2
    (aH _ fun sv=> ?_)
   set S1:Set (R×(N->bi)):=Prod.mk sv ⁻¹' (Prod.map id (fun vc:R×(N->bi)=>fun ch=>if ch=g+2 then((vc.2 ch).1,fun j=>if j=o then(((vc.2 ch).2 j).1,vc.1,((vc.2 ch).2 j).2.2) else(vc.2 ch).2 j)
    else vc.2 ch) ⁻¹' bb)
   have a1:ag S1:=(b2.measurable bs).preimage (ls (x:=sv));have fa:(bF.prod aZ) S1=∫⁻ w,bF (Prod.mk w ⁻¹' (Prod.swap ⁻¹' S1))∂aZ:=by rw[<-Measure.prod_swap,jt nW a1,kV (a1.preimage nW)]
   change(bF.prod aZ) S1=0
   rw[fa];refine(l5 (kU
    (a1.preimage nW))).2 (aH _ fun w=> ?_)
   have f2:∀v:R,k (g+2) o (fun ch=>if ch=g+2 then
     ((w ch).1,fun j=>if j=o then(((w ch).2 j).1,v,((w ch).2 j).2.2) else(w ch).2 j)
     else w ch)=k (g+2) o w:=fun v=>by
    ext ch:1;by_cases hc:ch=g+2
    · subst hc;simp only[k,↓reduceIte];congr 1;funext j;by_cases hj:j=o<;>simp[hj]
    · simp[k,hc]
   set c:=z (sv,k (g+2) o w)
   have h1:∀y:R,bF {v | ((g/2:N):R)+bu v=y}=0:=fun y=>(jS (μ:=volume) (s:=Ico 0 1) (t:={v | ((g/2:N):R)+bu v=y})
     (jv (measurable_const.add ca) aI)).trans
     (la (fun v hv=>show v=y-((g/2:N):R) by
      have f1:((g/2:N):R)+bu v=y:=hv.1
      rw[ea hv.2] at f1;linarith) lg)
   refine la (fun v hv=> ?_) (measure_union_null (h1 c.1) (h1 c.2))
   simpa[S1,bb,Prod.map,f2 v,c] using hv
  have fm:μ {q | ¬q∉bb}=0:=by convert h0 using 2;ext q;exact Classical.not_not
  filter_upwards[ae_iff.2 fm] with q hq
  have e3:((k (g+2) o q.2 (g+2)).2 o).1=((q.2 (g+2)).2 o).1:=(by simp[k]);have: ¬(((g/2:N):R)+bu ((q.2 (g+2)).2 o).2.1=(z (q.1,k (g+2) o q.2)).1∨((g/2:N):R)+bu ((q.2 (g+2)).2 o).2.1=(z (q.1,k (g+2) o q.2)).2):=hq;rw[not_or] at this;simpa[z,e3] using this
 filter_upwards[aw lq ep,eventually_countable_forall.2 fun g=>eventually_countable_forall.2 fun o=>fs g o]
  with⟨sv,w⟩ hdist hall
 by_contra dl
 let L:=bd C (fun ch=>a5 0 r (w ch))
 have fc:∀(l X:List cF) ab u,bq β ab l 0 sv=u-> ¬iy β X ab u->∃a0 s g m cl,l++X=a0++(s,g+2,m) :: cl∧(((g/2:N):R)+bu m.1=(bG (bq β s a0 0 sv)).1∨((g/2:N):R)+bu m.1=(bG (bq β s a0 0 sv)).2):=fun l X=>by
  induction X generalizing l with
  | nil=>intro _ _ _ h;exact False.elim (h trivial)
  | cons e tl ih=>
   rcases e with⟨s,ch,m⟩;intro ab u hu h;have c1:bq β s l 0 sv=(u.1,u.2+(β (toNNReal s)-β (toNNReal ab))):=by rw[<-hu];have:=fC β s ab l [] 0 sv;simpa[bq] using this
   by_cases h1:∀g,ch=g+2->((g/2:N):R)+bu m.1≠(bG (bq β s l 0 sv)).1∧((g/2:N):R)+bu m.1≠(bG (bq β s l 0 sv)).2
   · obtain⟨a,b,c,d,f,he,hh⟩:=ih (l++[(s,ch,m)]) s _
      (by rw[fC β s s,c1];simp[bq]) fun hg=>h ⟨c1▸h1,hg⟩
     exact⟨a,b,c,d,f,by simpa using he,hh⟩
   · push Not at h1;rcases h1 with⟨g,rfl,h1⟩
     exact⟨l,s,g,m,tl,rfl,by
      by_cases ha:((g/2:N):R)+bu m.1=(bG (bq β s l 0 sv)).1
      · exact inl ha
      · exact inr (h1 ha)⟩
 obtain⟨l,s,g,m,X,b1,d0⟩:=fc [] L 0 sv (by simp[bq]) dl;rw[List.nil_append] at b1;have b5:(s,g+2,m)∈L:=by rw[b1];exact List.mem_append_right _ kM
 obtain⟨_,hmin⟩:=cr.1 b5;have hj:∃o,(w (g+2)).2 o=(s,m):=by unfold a5 b8 at hmin;rw[bh] at hmin;rcases List.mem_filterMap.1 ((bJ _).subset hmin) with⟨⟨o,_⟩,-,hj⟩;split_ifs at hj;simp only[Option.some.injEq] at hj;exact⟨o,hj⟩
 obtain⟨o,cd⟩:=hj;have dr:(l++(s,g+2,m) :: X).Pairwise (fun a b:cF=>a.1<b.1∨(a.1=b.1∧a.2.1<b.2.1)):=by rw[<-b1];exact eF C r hdist
 have ft:L.filter (n s (g+2))=l:=by
  have fg:n s (g+2) (s,g+2,m)=false:=(by simp[n]);have ei:l.filter (n s (g+2))=l:=List.filter_eq_self.2 fun x hx=>jC ((List.pairwise_append.1 dr).2.2 x hx _ kM);rw[b1,nX,j1];simp only[fg,mH,↓reduceIte]
  rw[ei,List.filter_eq_nil_iff.2 fun y hy=>by
    have fn:=(List.pairwise_cons.1 (List.pairwise_append.1 dr).2.1).1 y hy;intro hc;dsimp only[n] at hc;split_ifs at hc with ej
    rcases fn with a | ⟨a,b⟩<;>rcases ej with c | ⟨c,d⟩<;>linarith,
   List.append_nil]
 have e1:L.filter (n s (g+2))=(bd C (fun ch=>a5 0 r (k (g+2) o w ch))).filter (n s (g+2)):=by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _=>g5)
   ((b9 _).filter _) ((b9 _).filter _)
   (((cn _).filter _).trans (List.Perm.trans ?_ ((cn _).filter _).symm))
  induction (List.range C) with
  | nil=>simp
  | cons ch tl ih=>
   simp only[qz,nX];refine List.Perm.append ?_ ih
   by_cases hc:ch=g+2
   · subst hc;unfold a5 b8;rw[bh,bh]
     refine(((bJ _).map _).filter _).trans (List.Perm.trans (List.Perm.of_eq ?_)
      (((bJ _).map _).filter _).symm)
     let g2:N->Ev:=fun j=>if j=o then(((w (g+2)).2 j).1,0,((w (g+2)).2 j).2.2) else(w (g+2)).2 j;have e0:k (g+2) o w (g+2)=((w (g+2)).1,g2):=(by simp[k,g2]);rw[e0];dsimp only;induction (finRange (w (g+2)).1) with
     | nil=>rfl
     | cons i tl' ih'=>
      simp only[li];by_cases b4:i.1=o
      · have cf:((w (g+2)).2 i.1).1=s:=by simp[b4,cd]
        have b3:(g2 i.1).1=s:=(by simp[g2,b4,cd]);have fk:n s (g+2) (((w (g+2)).2 i.1).1,g+2,((w (g+2)).2 i.1).2)=false:=(by simp[n,cf]);have fE:n s (g+2) ((g2 i.1).1,g+2,(g2 i.1).2)=false:=(by simp[n,b3]);by_cases hm:0<s∧s<=r
        · have m1:(w (g+2)).2 i.1∈{e:Ev | 0<e.1∧e.1<=r}:=by simpa[cf] using hm
          have m2:g2 i.1∈{e:Ev | 0<e.1∧e.1<=r}:=(by simpa[b3] using hm);rw[jC m1,jC m2,kR,kR,j1,j1,fk,fE];exact ih'
        · have m1:(w (g+2)).2 i.1∉{e:Ev | 0<e.1∧e.1<=r}:=by simpa[cf] using hm
          have m2:g2 i.1∉{e:Ev | 0<e.1∧e.1<=r}:=(by simpa[b3] using hm);rw[jD m1,jD m2];exact ih'
      · have he:g2 i.1=(w (g+2)).2 i.1:=by simp[g2,b4]
        by_cases m1:(w (g+2)).2 i.1∈{e:Ev | 0<e.1∧e.1<=r}
        · have m2:g2 i.1∈{e:Ev | 0<e.1∧e.1<=r}:=he.symm▸m1
          rw[jC m1,jC m2,he,kR,kR,j1,j1];cases n s (g+2) _
          · exact ih'
          · exact congrArg (_ :: ·) ih'
        · have m2:g2 i.1∉{e:Ev | 0<e.1∧e.1<=r}:=he.symm▸m1
          rw[jD m1,jD m2];exact ih'
   · simp[k,hc]
 have ha:=hall g o;dsimp only at ha;rw[cd,<-e1,ft] at ha;exact d0.elim ha.1 ha.2
lemma eU {r:R} (z:0<=r) (a0:r<=1)
  {β:K->R} (i:Continuous β):
  (ba.prod aZ).map
   (fun q:(R×R)×(N->bi)=>a8 (bR β r (fun ch=>a5 0 r (q.2 ch)) q.1))=ba:=by
 have:=jy (r:=1) ks;let n:=ba.prod aZ
 have d:∀ᵐ j:R×R∂ba,0<=j.1∧a8 j=j:=by
  unfold ba
  have X:ag {j:R×R | 0<=j.1∧a8 j=j}:=(jz aI aK).inter
    (jv bf aJ)
  have y:af (fun p:R×R×Bool=>a8 (cm p.1 p.2.1 p.2.2)):=bf.comp bL;refine(qn y.aemeasurable X).2 ?_
  filter_upwards[aw jI bV,aw (Measure.quasiMeasurePreserving_fst.comp lq)
    bV] with p (hl:0<=p.1) (hr:0<=p.2.1)
  have o:0<=(cm p.1 p.2.1 p.2.2).1:=by change 0<=p.1+p.2.1;linarith
  exact⟨by unfold a8;split_ifs<;>linarith,iw _⟩
 rcases j7 z with rfl | hrp
 · rw[show n.map _=n.map Prod.fst from nA
    ((aw jI d).mono
     fun⟨_,_⟩ h=>by simp[gr,h.2]),lo,kb,l2]
 let e:N->(R×R)×(N->bi)->R×R:=fun k q=>
  let w:=bR (fun s=>β (cg k r s)) r (fun ch=>a5 0 r (q.2 ch)) q.1
  (w.1,w.2+(β (toNNReal r)-β (cg k r (toNNReal r))))
 have m:∀k,af (cg k r):=fun k=>continuous_real_toNNReal.measurable.comp ((((j8 (Nat.cast:N->R)).comp
    ((Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.mul_const _).div_const r)).sub
     aI)).mul_const r).div_const _)
 have a:∀k,af (e k):=fun k=>by
  have hw:=bP (α:=(R×R)×(N->bi)) (B:=fun _ s=>β (cg k r s))
   (hFn:=fun _=>r) (i.measurable.comp ((m k).comp aL)) aI (aN _ fun ch=>(a3 0 r).comp
    ((aM ch).comp aL)) aK
  exact(measurable_fst.comp hw).prodMk ((measurable_snd.comp hw).add_const _)
 have b:∀k,n.map (a8∘e k)=ba:=gU hrp a0 β d
 have c:∀ᵐ q:(R×R)×(N->bi)∂n,Tendsto (fun k=>e k q) atTop (𝓝 (bR β r (fun ch=>a5 0 r (q.2 ch)) q.1)):=by
  filter_upwards[aw jI d,eventually_countable_forall.2 (jh r i)] with⟨j,cs⟩ ⟨o,_⟩ hnh
  have u:=h6 hrp i _ 0 o (hnh (bO j (fun ch=>a5 0 r (cs ch))))
   (fun _=>j) (fun _=>o) kx
  have ab:Tendsto (fun k=>β (toNNReal r)-β (cg k r (toNNReal r))) atTop (𝓝 0):=by simpa using(kx (x:=β (toNNReal r))).sub (i.continuousAt.tendsto.comp (ee hrp (toNNReal r)))
  simpa[e,bR,dN] using(ar u).prodMk_nhds
   ((au u).add ab)
 have f:af (fun q:(R×R)×(N->bi)=>bR β r (fun ch=>a5 0 r (q.2 ch)) q.1):=bP (i.measurable.comp aL) aI
   (aN _ fun ch=>(a3 0 r).comp ((aM ch).comp aL))
   aK
 have g:n.map (fun q=>bG (bR β r (fun ch=>a5 0 r (q.2 ch)) q.1))=(expMeasure 1).prod (expMeasure 1):=fK (fun k=>bn.comp (bf.comp (a k)))
   (bn.comp f)
   (fun k=>by rw[<-jw bn (bf.comp (a k)),b k,f8])
   (by
     filter_upwards[aw jI d,c] with q ⟨o,_⟩ v
     have t:∀k,0<=(e k q).1:=fun _=>(cZ _ _ _ o).1
     have hf:=(fO _ (cZ _ _ _ o).1).tendsto.comp
      (tendsto_inf.2 ⟨v,tendsto_principal.2 (aq t)⟩)
     exact(hf.prodMk_nhds ((ar v).sub hf)).congr
      fun k=>(en (t k)).symm)
 have l:∀ᵐ q∂n,0<(bG (bR β r (fun ch=>a5 0 r (q.2 ch)) q.1)).1:=by
  have h0:(expMeasure 1) {0}=0:=by rw[expMeasure,gammaMeasure,mX _ (kq 0),Measure.restrict_singleton,lg,zero_smul,lintegral_zero_measure]
  have hp:∀ᵐ lr:R×R∂((expMeasure 1).prod (expMeasure 1)),0<lr.1:=aw jI
    (by
       filter_upwards[bV,ae_iff.2 (show(expMeasure 1) {x | ¬x≠0}=0 by convert h0;ext;simp)]
       with x h1 h2 using kX h1 (Ne.symm h2))
  exact(qn (bn.comp f).aemeasurable
   (jx aI aK)).1 (g.symm▸hp)
 exact fK (fun k=>bf.comp (a k))
  (bf.comp f) b
  (by filter_upwards[c,l] with q v hp using(g4 hp).tendsto.comp v)
open OMA.S_mo_366208 N1 N2 N3
lemma gc {d e:Type}[aa d][aa e]
  {b:aj d}{c:aj e}[ah b] [ah c]
  {B₁:K->d->R}{B₂:K->e->R} (u:IsPreBrownianReal B₁ b)
  (r:IsPreBrownianReal B₂ c) (o:∀t,af (B₁ t)) (p:∀t,af (B₂ t)):
  b.map (fun f t=>B₁ t f)=c.map (fun f t=>B₂ t f):=by
 have j:af (fun f t=>B₁ t f):=aN _ o;have k:af (fun f t=>B₂ t f):=aN _ p;have:ah (b.map fun f t=>B₁ t f):=jr j.aemeasurable;have:ah (c.map fun f t=>B₂ t f):=jr k.aemeasurable
 refine nm (squareCylinders fun _:K=>{s:Set R | ag s})
  (by simpa using(lv (α:=fun _:K=>R)).symm)
  (mM (fun _=>lA)
   (fun _=>Set.mem_ofPred.2 jW))
  (fun a q=> ?_) (measure_univ.trans measure_univ.symm)
 rw[lf] at q;obtain⟨I,S,v,rfl⟩:=mem_iUnion.1 q;have g:ag (ay fun i:I=>S i.1):=lz fun i=>v i.1 (lQ _);have l:af (I.restrict:(K->R)->(∀i:I,R)):=aN _ fun i=>aM i.1;have n:(I:Set K).pi S=I.restrict ⁻¹' ay (fun i:I=>S i.1):=by ext;simp
 change(b.map _) ((I:Set K).pi S)=(c.map _) ((I:Set K).pi S)
 rw[n,<-jt l g,<-jt l g,jw l j,jw l k];exact congrArg (fun m:aj (∀_:I,R)=>m (ay fun i:I=>S i.1)) ((u.hasLaw I).map_eq.trans (r.hasLaw I).map_eq.symm)
lemma fU {α:Type}[aa α]{μ:aj α}[ah μ]
  {f:α->α} (e:af f) (c:μ.map f=μ):
  (aT fun _:N=>μ).map (fun x j=>f (x j))=aT fun _:N=>μ:=by
 have k:af (fun(x:N->α) j=>f (x j)):=aN _ fun j=>e.comp (aM j);have:ah ((aT fun _:N=>μ).map fun x j=>f (x j)):=jr k.aemeasurable
 refine nm (squareCylinders fun _:N=>{s:Set α | ag s})
  (by simpa using(lv (α:=fun _:N=>α)).symm)
  (mM (fun _=>lA)
   (fun _=>Set.mem_ofPred.2 jW))
  (fun a g=> ?_) (measure_univ.trans measure_univ.symm)
 rw[lf] at g;obtain⟨I,S,l,rfl⟩:=mem_iUnion.1 g;have b:∀i∈I,ag (S i):=fun i _=>l i (lQ _)
 change((aT fun _:N=>μ).map _) ((I:Set N).pi S)=_
 rw[jt k (lx I.countable_toSet b),show(fun(x:N->α) j=>f (x j)) ⁻¹' (I:Set N).pi S=(I:Set N).pi (fun i=>f ⁻¹' S i) by ext;simp,j3 _ (fun i d=>e (b i d)),j3 _ b]
 exact ll rfl fun i d=>by rw[<-jt e (b i d),c]
lemma fy {a:R} (i:0<=a):(aR).real (Ici a)<=exp (-a^2/2):=by
 have b:∫x:R,exp (a*x)∂aR=exp (a^2/2):=by simpa[mgf] using mgf_gaussianReal (kk (μ:=aR)) a
 have f:Integrable (fun x:R=>exp (-a^2/2)*exp (a*x)) (aR):=q8 (by rw[kj,b,<-kS];ring_nf;exact lP)
 have c:Integrable (fun x:R=>exp (a*x)) (aR):=(f.const_mul (exp (a^2/2))).congr (aH _ fun x=>by
   dsimp only;rw[<-lE,<-kS];ring_nf;simp)
 have g:=qo (aH _ fun _=>mn _) c (exp (a^2));have d:Ici a⊆{x:R | exp (a^2)<=exp (a*x)}:=fun x (j:a<=x)=>Real.exp_le_exp.2 (by rw[sq];exact ju j i)
 have e:exp (a^2)*(aR).real (Ici a)<=exp (a^2)*exp (-a^2/2):=((ju (m8 d) (mn _)).trans (g.trans b.le)).trans_eq
   (by rw[<-kS];ring_nf)
 exact sj e (jA _)
lemma jb {S:R} (f:0<=S) (v:R):dw S (2*S-v)=dw S v:=by
 rcases j7 f with rfl | hp
 · simp[dw]
 · set k:=Int.floor (v/(2*S))
   set r:=v-2*S*(k:R);have a:0<=r:=by have:=(mc (show(0:R)<2*S by linarith)).1 (nJ (v/(2*S)));dsimp[r];linarith
   have c:r<2*S:=by have:=(kI (show(0:R)<2*S by linarith)).1 (lU (v/(2*S)));dsimp[r];linarith
   have e:v=r+2*S*(k:R):=by dsimp[r];ring
   have d:2*S-v=(2*S-r)+2*S*((-k:Z):R):=by push_cast;dsimp[r];ring
   rw[d,eW,e,eW];by_cases b:r<=S
   · rw[gn a b,fi (by linarith) (by linarith)];ring
   · rw[fi (by linarith) c.le,gn (by linarith) (by linarith)]
lemma et:∀{M:List Ev},M.Pairwise eN->cc M=M
 | [],_=>rfl
 | x :: tl,hM=>by
  let:DecidableRel eN:=fun _ _=>ao _
  obtain⟨b,a⟩:=List.pairwise_cons.1 hM;change List.orderedInsert eN x (cc tl)=x :: tl;rw[et a];cases tl with | nil=>rfl | cons y ys=>simp[List.orderedInsert,if_pos (b y List.mem_cons_self)]
lemma gf {b a:List cF} (c:b.Perm a):dd b=dd a:=cB (c.trans (cn a).symm) (b9 a)
lemma gH {a b c:R} (ha:0<=a) (_:0<=b) (a0:b<=c) (d:bi):bQ 0 b (bC a (a+c) d)=bC a (a+b) d:=by
 have v:a4 (dm a (a5 a (a+c) d))=(a4 (a5 a (a+c) d)).map fun e=>(e.1-a,e.2):=by ext i:1;simp[a4,dm]
 have t:a4 (dm a (a5 a (a+b) d))=(a4 (a5 a (a+b) d)).map fun e=>(e.1-a,e.2):=by ext i:1;simp[a4,dm]
 have r:∀j g:bl,a4 j=a4 g->j=g:=by
  rintro⟨q,X⟩ ⟨s,ab⟩ h
  have hn:q=s:=(by simpa[a4] using congrArg List.length h);subst hn;congr 1;funext i;simpa[a4,i.2] using congrArg (fun l=>l[i.1]?) h
 refine r _ _ ?_
 unfold bQ bC;rw[bh,v,t,List.filter_map];have m:=cR ha (show a+b<=a+c by linarith) d;have n:=cR (a:=a) (b:=a+c) ha ka d;have u:(((a4 (a5 a (a+c) d)).filter fun e=> @ite Bool (a<e.1∧e.1<=a+b) (ao _) true false)).Pairwise eN:=((by unfold a5 b8;rw[bh];exact ct _):(a4 (a5 a (a+c) d)).Pairwise eN).filter _
 have p:((((a4 (a5 a (a+c) d)).filter fun e=> @ite Bool (a<e.1∧e.1<=a+b) (ao _) true false)).map fun e:Ev=>(e.1-a,e.2)).Pairwise eN:=List.pairwise_map.2 (u.imp fun {x y} hxy=>by rcases hxy with h | ⟨f,o⟩;exact inl (sub_lt_sub_right h a);exact inr ⟨congrArg (· - a) f,o⟩)
 have w:List.filter ((fun e:Ev=> @ite Bool (0<e.1∧e.1<=b) (ao _) true false)∘fun e:Ev=>(e.1-a,e.2))
   (a4 (a5 a (a+c) d))=
   List.filter (fun e:Ev=> @ite Bool (a<e.1∧e.1<=a+b) (ao _) true false)
   (a4 (a5 a (a+c) d)):=nB fun e _=>by
  dsimp[comp_def];by_cases f:0<e.1-a∧e.1-a<=b
  · rw[jC f,jC ⟨by linarith,by linarith⟩]
  · rw[jD f,jD fun o=>f ⟨by linarith,by linarith⟩]
 have z:List.filter (fun e:Ev=> @ite Bool (a<e.1∧e.1<=a+b) (ao _) true false) (a4 (a5 a (a+c) d))=a4 (a5 a (a+b) d):=by
  rw[<-n,<-m];unfold bQ;have k:(a4 (a5 0 (a+c) d)).Pairwise eN:=by unfold a5 b8;rw[bh];exact ct _
  rw[bh,bh,et (k.filter _),et (k.filter _),List.filter_filter]
  exact nB fun e _=>by
   by_cases f:a<e.1∧e.1<=a+b
   · have o:a<e.1∧e.1<=a+c:=⟨f.1,by linarith⟩;simp[f,o]
   · by_cases o:a<e.1∧e.1<=a+c<;>simp[f,o]
 rw[w,et p,z]
abbrev WO:Type:=(R×R×Bool)×dT×(ℕ->ℕ->bi)
def bI:aj (ℕ->ℕ->bi):=aT fun _:ℕ=>aZ
instance:ah bI:=by unfold bI;infer_instance
def fz:aj ((R×R×Bool)×(ℕ->ℕ->bi)):=be.prod bI
instance:ah fz:=by have:=jy (r:=1) ks;unfold fz;infer_instance
def WP:aj WO:=be.prod (c3.prod bI)
instance:ah WP:=by have:=jy (r:=1) ks;have:=bj;unfold WP;infer_instance
def eK (p:R×R×Bool):R×R:=cm (max 0 p.1) (max 0 p.2.1) p.2.2
lemma fp (p:R×R×Bool):0<=(eK p).1:=kB (kr _ _) (kr _ _)
lemma du:af eK:=bL.comp ((measurable_const.max aK).prodMk
  ((measurable_const.max (measurable_fst.comp aL)).prodMk
   (measurable_snd.comp aL)))
def a6 (u:R)(b:dT)(w:K):R:=bm (u+(w:R)) b-bm u b
lemma bk (u:R)(b:dT):Continuous (a6 u b):=((dF b).comp (continuous_const.add mN)).sub aO
lemma e7 (b:dT)(w:K):a6 0 b w=bm (w:R) b:=by simp[a6,dC le_rfl]
lemma ji {u a:R} (b:dT)(c:0<=a) (w:K):a6 u b (toNNReal a+w)-a6 u b (toNNReal a)=a6 (u+a) b w:=by simp only[a6,NNReal.coe_add,jE a c];ring
lemma bw (u:R):af (a6 u):=aN _ fun _=>(co _).sub (co _)
lemma i0 (u:K):c3.map (a6 (u:R))=c3.map (a6 0):=by
 have:=bj;have c:c3.map (a6 (u:R))=c3.map (fun b w=>bm ((u+w:K):R) b-bm (u:R) b):=rfl;have a:c3.map (a6 0)=c3.map (fun b (w:K)=>bm (w:R) b):=by congr 1;ext b w;exact e7 b w
 rw[c,a]
 exact gc (dG.toIsPreBrownianReal.shift u)
  dG.toIsPreBrownianReal
  (fun w=>(co _).sub (co _)) (fun w=>co _)
lemma iQ:c3.map (fun b (w:K)=> -a6 0 b w)=c3.map (a6 0):=by
 have:=bj;have c:(fun b (w:K)=> -a6 0 b w)=(fun b (w:K)=> -bm (w:R) b):=by ext b w;simp[e7]
 have a:a6 0=(fun b (w:K)=>bm (w:R) b):=by ext b w;simp[e7]
 rw[c,a]
 exact gc (B₁:=fun w b=> -bm (w:R) b) (B₂:=fun w b=>bm (w:R) b)
  dG.toIsPreBrownianReal.neg dG.toIsPreBrownianReal
  (fun w=>(co (w:R)).neg) (fun w=>co (w:R))
def b7:ℕ->WO->R×R
 | 0,a=>eK a.1
 | n+1,a=>bR (a6 (n:R) a.2.1) 1 (fun ch=>a5 0 1 (a.2.2 n ch)) (b7 n a)
def bU (t:R)(a:WO):R×R:=if t<=0 then eK a.1
 else let n:=floor t
  bR (a6 (n:R) a.2.1) (t-(n:R))
   (fun b=>a5 0 (t-(n:R)) (a.2.2 n b)) (b7 n a)
def WL (t:R)(a:WO):R:=(bG (bU t a)).1
def WR (t:R)(a:WO):R:=(bG (bU t a)).2
lemma bY:∀(n:N)(a:WO),0<=(b7 n a).1
 | 0,a=>fp a.1
 | n+1,a=>(cZ _ _ _ (bY n a)).1
lemma cN (t:R)(a:WO):0<=(bU t a).1:=by
 unfold bU;split_ifs
 · exact fp a.1
 · exact(cZ _ _ _ (bY _ a)).1
lemma dU (t:R)(a:WO):0<=WL t a:=(dW (cN t a)).1
lemma dV (t:R)(a:WO):0<=WR t a:=(dW (cN t a)).2.1
lemma gs (n:N)(a:WO):bU (n:R) a=b7 n a:=by
 unfold bU;cases n with
 | zero=>simp[b7]
 | succ k=>
  rw[jD (by push_cast;linarith)]
  simp only[qw,l0,gr]
lemma cH {n:N}{t:R} (c:(n:R)<=t) (d:t<=(n:R)+1) (a:WO):bU t a=bR (a6 (n:R) a.2.1) (t-(n:R))
   (fun ch=>a5 0 (t-(n:R)) (a.2.2 n ch)) (b7 n a):=by
 rcases j7 c with rfl | h0'
 · simp[gs,gr]
 · rcases j7 d with rfl | h1'
   · rw[show((n:R)+1)=((n+1:N):R) by push_cast;ring,gs,show((n+1:N):R)-(n:R)=1 by push_cast;ring];rfl
   · have b: ¬(t<=0):=by linarith[jV (α:=R) n]
     unfold bU;rw[jD b,show floor t=n from(qS (by linarith)).2 ⟨c,h1'⟩]
lemma iz {u h:R} (g:0<=u) (j:0<=h)
  (d:u+h<=(floor u:R)+1) (c:WO):
  bU (u+h) c=bR (a6 u c.2.1) h
   (fun ch=>bC (u-(floor u:R)) (u+h-(floor u:R))
    (c.2.2 (floor u) ch)) (bU u c):=by
 set n:=floor u;have e:(n:R)<=u:=kD g
 have f:=iD (a6 (n:R) c.2.1) (a:=u-(n:R)) (b:=u+h-(n:R))
  (aC e) (by linarith) (c.2.2 n) (bY n c)
 rw[cH e (by linarith) c,cH (by linarith) d c,<-f]
 have i:(fun w=>a6 (n:R) c.2.1 ((u-(n:R)).toNNReal+w) -
   a6 (n:R) c.2.1 (u-(n:R)).toNNReal)=a6 u c.2.1:=by
  ext w;rw[ji _ (aC e),oV]
 rw[i,show u+h-(n:R)-(u-(n:R))=h by ring]
lemma fV:Continuous (fun p:R×R=>dw p.1 p.2):=by
 refine continuous_iff_continuousAt.2 fun p=> ?_
 by_cases c:0<p.1
 · exact fO.continuousAt (mem_of_superset ((isOpen_lt (f:=fun _:R×R=>(0:R)) aO continuous_fst).mem_nhds c) fun q (h:0<q.1)=>show 0<=q.1 from h.le)
 · rw[Metric.continuousAt_iff];intro e a;refine⟨e,a,fun q g=> ?_⟩
   rw[lB,show dw p.1 p.2=0 by unfold dw;exact jC (not_lt.1 c),kv]
   have d: |q.1-p.1| <e:=(kr _ _).trans_lt g;by_cases b:0<=q.1
   · have i:=g0 b q.2;rw[jL i.1];linarith[(abs_lt.1 d).2,not_lt.1 c]
   · unfold dw;rw[jC (not_le.1 b).le,nT];exact a
lemma bZ:Continuous bG:=fV.prodMk (continuous_fst.sub fV)
lemma ef (β:K->R) (r b:R):∀(L:List cF) (a:R) (sv:R×R),bq β r L a sv=((bq β b L a sv).1,(bq β b L a sv).2+(β (toNNReal r)-β (toNNReal b)))
 | [],_,_=>by simp only[bq];ext;rfl;dsimp;ring
 | (_,_,_) :: tl,_,_=>ef β r b tl _ _
lemma eZ {f d:K->R}{h:R} (i:0<=h)
  (c:∀w:K,(w:R)<=h->f w=d w):
  ∀(L:List cF) {a:R},a<=h->(∀e∈L,e.1<=h)->∀sv:R×R,bq f h L a sv=bq d h L a sv
 | [],a,b,_,sv=>by simp only[bq];rw[c _ (by rw[jE h i]),c _ (by by_cases g:0<=a;rw[jE a g];exact b;simp[Real.toNNReal_of_nonpos (le_of_not_ge g),i])]
 | (s,ch,m) :: tl,a,b,hL,sv=>by have hs:s<=h:=hL _ kM;simp only[bq];rw[c _ (by by_cases g:0<=s;rw[jE s g];exact hs;simp[Real.toNNReal_of_nonpos (le_of_not_ge g),i]),c _ (by by_cases g:0<=a;rw[jE a g];exact b;simp[Real.toNNReal_of_nonpos (le_of_not_ge g),i])];exact eZ i c tl hs (fun e he=>hL e (lF _ he)) _
lemma gN {a b:R} (f:a<=b) (d:N->bi):eb (fun ch=>a5 0 a (d ch))<=eb (fun ch=>a5 0 b (d ch)):=by
 have g:∀c:bi,((a4 (a5 0 a c)).map fun e=>bg e.2.1).sum<=((a4 (a5 0 b c)).map fun e=>bg e.2.1).sum:=fun c=>by
  rw[<-cR ka f c];unfold bQ;rw[bh,((bJ _).map _).sum_eq];induction a4 (a5 0 b c) with
  | nil=>simp
  | cons e tl ih=>
   rw[j1];split_ifs
   all_goals (simp only[kR,rG];linarith[br e.2.1])
 exact lK (g (d 0)) (g (d 1))
lemma cO (f:WO):(∀t:R,0<=t->al (fun s=>bU s f) (Ici t) t)∧(∀t:R,0<t->∃a:R×R,Tendsto (fun s=>bU s f) (𝓝[<] t) (𝓝 a)):=by
 refine⟨fun t ht=> ?_,fun t ht=> ?_⟩
 · set n:=floor t
   have hn:(n:R)<=t:=kD ht;have fa:t<(n:R)+1:=jM t;set r:=t-(n:R);set sv:=bU t f;let C:=bO sv (fun d=>bC r 1 (f.2.2 n d));have e3:2<=C:=by unfold C bO;omega
   let L:=bd C (fun d=>bC r 1 (f.2.2 n d))
   have d0:∃w>0,r+w<=1∧∀e∈L,w<e.1:=by
    have hp:∀e∈L,0<e.1:=fun e he=>(cI (cr.1 he).2).1
    suffices∀M:List cF,(∀e∈M,0<e.1)->∃w>0,r+w<=1∧∀e∈M,w<e.1 from this L hp
    intro M;induction M with
    | nil=>exact fun _=>⟨1-r,by linarith,by linarith,by simp⟩
    | cons e tl ih=>
     intro hM;obtain⟨w,a1,b3,q⟩:=ih (fun x l=>hM x (lF _ l));have z:0<e.1:=hM e kM;refine⟨min w (e.1/2),nl a1 (half_pos z),by linarith[kt w (e.1/2)],?_⟩
     intro x l;rcases List.mem_cons.1 l with rfl | l
     · exact(j9 _ _).trans_lt (half_lt_self z)
     · exact(kt _ _).trans_lt (q x l)
   obtain⟨w,a1,b3,b1⟩:=d0;have bb:al (fun s:R=>(sv.1,sv.2+(bm s f.2.1-bm t f.2.1))) (Ici t) t:=by have:Continuous (fun s:R=>(sv.1,sv.2+(bm s f.2.1-bm t f.2.1))):=continuous_const.prodMk (continuous_const.add ((dF f.2.1).sub aO));simpa using this.continuousWithinAt
   refine bb.congr_of_eventuallyEq ?_ (by simp[sv])
   filter_upwards[Ico_mem_nhdsGE (show t<t+w by linarith)] with s ⟨hts,ei⟩
   set h:=s-t;have bs:0<=h:=aC hts;have u:∀d<C,a4 (bC r (r+h) (f.2.2 n d))=[]:=fun d p=>List.eq_nil_iff_forall_not_mem.2 fun e he=>by have fc:=(cI he).2;have g:=gH (a:=r) (b:=h) (c:=1-r) (aC hn) bs (by linarith) (f.2.2 n d);rw[show r+(1-r)=1 by ring] at g;rw[<-g] at he;unfold bQ at he;rw[bh] at he;have c0:=(List.mem_filter.1 ((bJ _).subset he)).1;linarith[b1 (e.1,d,e.2) (cr.2 ⟨p,c0⟩)]
   have cd:eb (fun d=>bC r (r+h) (f.2.2 n d))=0:=by simp[eb,u 0 (by omega),u 1 (by omega)]
   have bc:bO sv (fun d=>bC r (r+h) (f.2.2 n d))<=C:=by
    unfold C bO;rw[cd,lb]
    have e2:0<=eb (fun d=>bC r 1 (f.2.2 n d)):=kB (mo fun _ hm=>by rcases List.mem_map.1 hm with⟨_,_,rfl⟩;exact br _)
      (mo fun _ hm=>by rcases List.mem_map.1 hm with⟨_,_,rfl⟩;exact br _)
    exact lp (nQ 2 (lp
     (nG (by linarith)) 1)) 2
   have ab:=iz ht bs (by linarith) f;rw[show t+h=s by dsimp only[h];ring] at ab;rw[show s-(n:R)=r+h by dsimp only[r,h];ring] at ab
   rw[ab,<-cw _ _ _ (cN t f) bc];unfold dN;have cs:bd C (fun d=>bC r (r+h) (f.2.2 n d))=[]:=List.eq_nil_iff_forall_not_mem.2 fun e he=>by obtain⟨hc,hm⟩:=cr.1 he;rw[u e.2.1 hc] at hm;cases hm
   rw[cs];simp[bq,a6,Real.coe_toNNReal h bs,h,sv]
 · set c:=Nat.ceil t
   have dr:1<=c:=Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ht).ne';set n:=c-1;have g:(n:R)=(c:R)-1:=(by simpa[n] using qx (R:=R) dr);have dl:(n:R)<t:=by rw[g];linarith[Nat.lt_ceil.1 (show c-1<c by omega)]
   have ej:t<=(n:R)+1:=by rw[g];linarith[so t]
   set b:=t-(n:R);have c2:0<b:=sub_pos.2 dl;set i:=b7 n f;let C:=bO i (fun d=>a5 0 b (f.2.2 n d))
   let j:=(bd C (fun d=>a5 0 b (f.2.2 n d))).filter
    fun e=> @ite Bool (e.1<b) (ao _) true false
   have ha:∃a:R,0<=a∧a<b∧∀e∈j,e.1<=a:=by
    suffices∀M:List cF,(∀e∈M,e.1<b)->∃a,0<=a∧a<b∧∀e∈M,e.1<=a from
     this j fun e he=>by have:=(List.mem_filter.1 he).2;split_ifs at this;assumption
    intro M;induction M with
    | nil=>exact fun _=>⟨0,ka,c2,by simp⟩
    | cons e tl ih=>
     intro hM;obtain⟨a,b5,b4,q⟩:=ih (fun x l=>hM x (lF _ l));refine⟨max a e.1,le_max_of_le_left b5,max_lt b4 (hM e kM),fun x l=> ?_⟩
     rcases List.mem_cons.1 l with rfl | l
     · exact kZ _ _
     · exact(q x l).trans (kr _ _)
   obtain⟨a,b5,b4,b2⟩:=ha;set v:=bq (a6 (n:R) f.2.1) b j 0 i;refine⟨v,?_⟩
   have cl:Tendsto (fun s:R=>(v.1,v.2+(a6 (n:R) f.2.1 (s-(n:R)).toNNReal -
     a6 (n:R) f.2.1 (toNNReal b)))) (𝓝[<] t) (𝓝 v):=by
    have h1:Continuous (fun s:R=>(v.1,v.2+(a6 (n:R) f.2.1 (s-(n:R)).toNNReal -
      a6 (n:R) f.2.1 (toNNReal b)))):=
     continuous_const.prodMk (continuous_const.add
      (((bk _ _).comp (continuous_real_toNNReal.comp
       (continuous_id.sub aO))).sub aO))
    simpa[b,sub_self,add_zero] using(h1.continuousAt (x:=t)).tendsto.mono_left n1
   refine cl.congr' ?_
   filter_upwards[Ioo_mem_nhdsLT (show(n:R)+a<t by linarith)] with s ⟨has,ab⟩
   set r:=s-(n:R);have e1:0<r:=(by linarith);have a2:r<b:=by linarith
   have bc:bO i (fun d=>a5 0 r (f.2.2 n d))<=C:=lp (nQ 2 (lp
     (nG (pu (gN a2.le _) _)) 1)) 2
   rw[cH (by linarith) (by linarith) f, <-cw _ _ _ (bY n f) bc];unfold dN
   have cf:bd C (fun d=>a5 0 r (f.2.2 n d))=j:=by
    have p:∀d<C,a4 (a5 0 r (f.2.2 n d))=(a4 (a5 0 b (f.2.2 n d))).filter
       fun e=> @ite Bool (e.1<b) (ao _) true false:=fun d p=>by
     rw[<-cR ka a2.le (f.2.2 n d)];unfold bQ;rw[bh];refine(eC (List.Perm.of_eq ?_)).trans (et ((by unfold a5 b8;rw[bh];exact ct _:(a4 (a5 0 b (f.2.2 n d))).Pairwise eN).filter _))
     refine nB fun e he=> ?_
     have z:0<e.1:=(bv he).1;by_cases X:e.1<b
     · have a0:(e.1,d,e.2)∈j:=List.mem_filter.2 ⟨cr.2 ⟨p,he⟩,jC X⟩
       have e0:e.1<=r:=(b2 _ a0).trans (by dsimp[r];linarith)
       rw[jC ⟨z,by linarith[b2 _ a0]⟩,jC X]
     · rw[jD (fun h=>X (kG h.2 a2)),jD X]
    have c1:j.Pairwise dY:=(b9 _).filter _
    have o:∀M:List cF,M.Pairwise dY->dd M=M:=fun M hM=>by
     induction M with
     | nil=>rfl
     | cons x tl ih=>
      obtain⟨l,q⟩:=List.pairwise_cons.1 hM
      let:DecidableRel dY:=fun _ _=>ao _
      change List.orderedInsert dY x (dd tl)=x :: tl;rw[ih q];cases tl with
      | nil=>rfl
      | cons y ys=>simp[List.orderedInsert,if_pos (l y List.mem_cons_self)]
    rw[<-o j c1];unfold bd;refine gf (List.Perm.trans ?_ ((cn _).filter _).symm)
    suffices∀m≤C,((List.range m).flatMap fun d=>(a4 (a5 0 r (f.2.2 n d))).map fun e=>(e.1,d,e.2))=((List.range m).flatMap fun d=>(a4 (a5 0 b (f.2.2 n d))).map fun e=>(e.1,d,e.2)).filter
       (fun e=> @ite Bool (e.1<b) (ao _) true false) from
     List.Perm.of_eq (this C ka)
    intro m;induction m with
    | zero=>intro _;rfl
    | succ k ih=>
     intro hk;rw[lS,k2,k2,nX,ih (mU hk),kF,kF,p k hk,List.filter_map];rfl
   rw[cf,ef]
lemma jn:IsCadlagOnNonneg WL:=fun c=>⟨fun t b=>(continuous_fst.comp bZ).continuousAt.comp_continuousWithinAt
   ((cO c).1 t b),
 fun t b=>let ⟨a,ha⟩:=(cO c).2 t b
   ⟨(bG a).1,(continuous_fst.comp bZ).continuousAt.tendsto.comp ha⟩⟩
lemma jo:IsCadlagOnNonneg WR:=fun c=>⟨fun t b=>(continuous_snd.comp bZ).continuousAt.comp_continuousWithinAt
   ((cO c).1 t b),
 fun t b=>let ⟨a,ha⟩:=(cO c).2 t b
   ⟨(bG a).2,(continuous_snd.comp bZ).continuousAt.tendsto.comp ha⟩⟩
lemma eu {α:Type}[aa α]{f:α->K->R} (a:af f):af (fun p:α×K=>bS (f p.1) p.2):=fun _ c=>Measurable.prodMk (f:=fun p:α×K=>f p.1) (g:=fun p:α×K=>p.2)
  (fun _ b=>aK (a b)) aL (hY c)
lemma fW:∀n:N,af (b7 n)
 | 0=>du.comp aK
 | n+1=>by
  have c:b7 (n+1)=fun b=>bR (bS (a6 (n:R) b.2.1)) 1
    (fun ch=>a5 0 1 (b.2.2 n ch)) (b7 n b):=
   funext fun b=>by dsimp only[b7];rw[bT (bk _ _)]
  rw[c];exact bP
   (eu ((bw (n:R)).comp (measurable_fst.comp aL)))
   aI (aN _ fun ch=>(a3 0 1).comp
    ((aM (a:=ch)).comp ((aM (a:=n)).comp
     (measurable_snd.comp aL)))) (fW n)
lemma cC (t:R):af (bU t):=by
 by_cases d:t<=0
 · have:bU t=fun b=>eK b.1:=funext fun _=>jC d
   rw[this];exact du.comp aK
 · have:bU t=fun b=>bR (bS (a6 (floor t:R) b.2.1))
     (t-(floor t:R)) (fun c=>a5 0 (t-(floor t:R)) (b.2.2 (floor t) c))
     (b7 (floor t) b):=funext fun b=>by
    rw[show bU t b=_ from jD d,show bS (a6 (floor t:R) b.2.1)=a6 (floor t:R) b.2.1 from
      bT (bk _ _)]
   rw[this];exact bP
    (eu ((bw _).comp (measurable_fst.comp aL)))
    aI (aN _ fun c=>(a3 0 _).comp
     ((aM (a:=c)).comp ((aM (a:=floor t)).comp
      (measurable_snd.comp aL)))) (fW _)
lemma gO (n:N) {g:(R×R×Bool)×(Fin n->N->bi)->R×R}
  (hg:af g):
  fz.map (fun d=>(g (d.1,fun i=>d.2 i.1),d.2 n))=(fz.map fun d=>g (d.1,fun i=>d.2 i.1)).prod aZ:=by
 have:=jy (r:=1) ks;have e:af (fun c:N->N->bi=>fun i:Fin n=>c i.1):=aN _ fun i=>aM i.1
 have X:bI.map (fun c=>(fun i:Fin n=>c i.1,c n))=(bI.map fun c (i:Fin n)=>c i.1).prod aZ:=by
  have:ah (bI.map fun c (i:Fin n)=>c i.1):=jr e.aemeasurable;symm;refine lH fun A B hA hB=> ?_
  have l:∀t:Fin n->Set (N->bi),(∀i,ag (t i))->(bI.map fun c=>(fun i:Fin n=>c i.1,c n)) ((ay t)×ˢB)=(bI.map fun c (i:Fin n)=>c i.1) (ay t)*aZ B:=fun t v=>by
   let s:N->Set (N->bi):=fun k=>if o:k<n then t ⟨k,o⟩ else B;have hs:∀k,ag (s k):=fun k=>by dsimp[s];split_ifs with o;exact v ⟨k,o⟩;exact hB
   have p:n∉Finset.range n:=by simp
   rw[jt (e.prodMk (aM n)) ((lz v).prod hB),jt e (lz v),show(fun c:N->N->bi=>(fun i:Fin n=>c i.1,c n)) ⁻¹' ((ay t)×ˢB)=((insert n (ac n):ap N):Set N).pi s by
     ext c;simp only[jP,oW,Set.mem_pi]
     exact⟨fun⟨y,w⟩ k o=>by
       rcases Finset.mem_insert.1 (Finset.mem_coe.1 o) with rfl | hk'
       · simp[s,w]
       · have j:=aA hk';simp[s,j,y ⟨k,j⟩],
      fun ha=>⟨fun i=>by simpa[s,i.2] using ha i.1 (Finset.mem_coe.2 (Finset.mem_insert_of_mem (aB i.2))),
       by simpa[s] using ha n (Finset.mem_coe.2 (pA _ _))⟩⟩,
    show(fun c:N->N->bi=>fun i:Fin n=>c i.1) ⁻¹' (ay t)=(ac n:Set N).pi s by ext c;simp only[jP,Set.mem_pi];exact⟨fun h k o=>by have j:=aA (Finset.mem_coe.1 o);simp[s,j,h ⟨k,j⟩],fun h i=>by simpa[s,i.2] using h i.1 (Finset.mem_coe.2 (aB i.2))⟩,
    bI,j3 (fun _:N=>aZ) (s:=insert n (ac n)) (fun k _=>hs k),
    Finset.prod_insert p,
    j3 (fun _:N=>aZ) (s:=ac n) (fun k _=>hs k),k7]
   simp[s]
  have z:=e.prodMk (aM n);have:ah (bI.map fun c=>(fun i:Fin n=>c i.1,c n)):=jr z.aemeasurable
  have x:((bI.map fun c=>(fun i:Fin n=>c i.1,c n)).restrict (univ×ˢB)).map Prod.fst=(aZ B)•(bI.map fun c (i:Fin n)=>c i.1):=nm (Set.pi univ '' Set.pi univ fun _:Fin n=>{b:Set (N->bi) | ag b})
    generateFrom_pi.symm isPiSystem_pi
    (by
      rintro _ ⟨t,v,rfl⟩
      have u:∀i,ag (t i):=fun i=>v i (lQ i)
      rw[jt aK (lz u),jS (aK (lz u)),show Prod.fst ⁻¹' ay t∩(univ:Set (Fin n->N->bi))×ˢB=ay t×ˢB by ext;simp,l t u,jY,jU,k7])
    (by rw[jt aK jW,rM,kT,show(univ:Set (Fin n->N->bi))×ˢB=ay (fun _=>univ)×ˢB by ext;simp,l _ (fun _=>jW),jY,jU,show ay (fun _:Fin n=>(univ:Set (N->bi)))=univ by ext;simp];simp)
  simpa only[jt aK hA,jS (aK hA),show Prod.fst ⁻¹' A∩(univ:Set (Fin n->N->bi))×ˢB=A×ˢB by ext;simp,jY,jU,k7] using congrArg (fun m=>m A) x
 have:=jr (μ:=bI) e.aemeasurable;have y:fz.map (fun d=>(d.1,(fun i:Fin n=>d.2 i.1,d.2 n)))=be.prod ((bI.map fun c (i:Fin n)=>c i.1).prod aZ):=by have:=(jH be bI aJ (e.prodMk (aM n))).symm;rwa[kk,X] at this
 have w:=gb be (bI.map fun c (i:Fin n)=>c i.1) aZ hg
 rw[show(fun d:(R×R×Bool)×(N->N->bi)=>(g (d.1,fun i=>d.2 i.1),d.2 n))=(fun q:(R×R×Bool)×((Fin n->N->bi)×(N->bi))=>(g (q.1,q.2.1),q.2.2))∘fun d=>(d.1,(fun i:Fin n=>d.2 i.1,d.2 n)) from rfl, <-jw (f:=fun d:(R×R×Bool)×(N->N->bi)=>(d.1,(fun i:Fin n=>d.2 i.1,d.2 n)))
    (g:=fun q:(R×R×Bool)×((Fin n->N->bi)×(N->bi))=>(g (q.1,q.2.1),q.2.2))
    ((hg.comp (ad (measurable_fst.comp aL))).prodMk (measurable_snd.comp aL))
    (ad ((e.prodMk (aM (a:=n))).comp aL)),
  y,w]
 congr 1;have h3:=(jH be bI aJ e).symm;rw[kk] at h3;rw[<-h3,jw hg (measurable_id.prodMap e)];rfl
lemma il:aX WP WL WR:=by
 have:=jy (r:=1) ks;have:=bj
 have a1:∀(b:dT) (n:N),∃g:(R×R×Bool)×(Fin n->N->bi)->R×R,af g∧(∀d:(R×R×Bool)×(N->N->bi),b7 n (d.1,b,d.2)=g (d.1,fun i=>d.2 i.1))∧fz.map (fun d=>a8 (b7 n (d.1,b,d.2)))=ba:=fun b n=>by
  induction n with
  | zero=>
   refine⟨fun q=>eK q.1,du.comp aK,fun _=>rfl,?_⟩
   have h1:fz.map (fun d=>a8 (eK d.1))=be.map (fun p=>a8 (eK p)):=by rw[show(fun d:(R×R×Bool)×(N->N->bi)=>a8 (eK d.1))=(a8∘eK)∘Prod.fst from rfl, <-jw (bf.comp du) aK,fz,lo,kb,l2];rfl
   change fz.map (fun d=>a8 (eK d.1))=_;rw[h1];unfold ba eK;refine nA ?_
   have cs:∀ᵐ p:R×R×Bool∂be,0<=p.1:=Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually bV;have b1:∀ᵐ p:R×R×Bool∂be,0<=p.2.1:=(Measure.quasiMeasurePreserving_fst.comp lq).tendsto_ae.eventually bV;have X:∀ᵐ p:R×R×Bool∂be,0<p.1:=Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (by rw[ae_iff,show {x:R | ¬0<x}=(Ioi 0)ᶜ by ext;simp];exact(prob_compl_eq_zero_iff jK).2 ((ENNReal.toReal_eq_one_iff _).1 (by simpa[measureReal_def] using eT 0)))
   filter_upwards[X,b1] with p h1' h2';rw[kA h1'.le,kA h2',fx h1'.le h2' p.2.2,jD (by linarith)]
  | succ k ih=>
   obtain⟨g,o,j,z⟩:=ih
   let g':(R×R×Bool)×(Fin (k+1)->N->bi)->R×R:=fun q=>bR (a6 (k:R) b) 1 (fun e=>a5 0 1 (q.2 (Fin.last k) e))
     (g (q.1,fun i:Fin k=>q.2 i.castSucc))
   have bb:af g':=bP ((bk (k:R) b).measurable.comp aL) aI
     (aN _ fun e=>(a3 0 1).comp
      ((aM e).comp ((aM (a:=Fin.last k)).comp aL)))
     (o.comp (ad (aN _ fun i=>(aM (a:=i.castSucc)).comp aL)))
   refine⟨g',bb,fun d=>by simp[g',b7,j],?_⟩
   let F:(R×R)×(N->bi)->R×R:=fun q=>a8 (bR (a6 (k:R) b) 1 (fun e=>a5 0 1 (q.2 e)) q.1)
   have y:af F:=bf.comp
    (bP ((bk _ b).measurable.comp aL) aI
     (aN _ fun e=>(a3 0 1).comp ((aM e).comp aL))
     aK)
   have ab:(fun d:(R×R×Bool)×(N->N->bi)=>a8 (b7 (k+1) (d.1,b,d.2)))=F∘fun d=>(a8 (g (d.1,fun i=>d.2 i.1)),d.2 k):=by
    ext d:1;have u:=bY k (d.1,b,d.2);rw[j d] at u;have a2:b7 (k+1) (d.1,b,d.2)=bR (a6 (k:R) b) 1 (fun e=>a5 0 1 (d.2 k e)) (g (d.1,fun i=>d.2 i.1)):=by change bR (a6 (k:R) b) 1 (fun e=>a5 0 1 (d.2 k e)) (b7 k (d.1,b,d.2))=_;rw[j d]
    dsimp only[F,comp_apply];rw[a2];exact(fo (a6 (k:R) b) 1 (fun e=>a5 0 1 (d.2 k e)) u).symm
   have s:fz.map (fun d=>a8 (g (d.1,fun i=>d.2 i.1)))=ba:=by simpa only[<-j] using z
   rw[ab,<-jw y (f:=fun d:(R×R×Bool)×(N->N->bi)=>(a8 (g (d.1,fun i=>d.2 i.1)),d.2 k))
     ((bf.comp (o.comp (ad
      (aN _ fun i:Fin k=>(aM (a:=i.1)).comp aL)))).prodMk
      ((aM (a:=k)).comp aL)),
    gO k (g:=fun q=>a8 (g q)) (bf.comp o),s,
    eU lM ka (bk _ b)]
 intro t ht
 have a0:∀b:dT,fz.map (fun d=>a8 (bU t (d.1,b,d.2)))=ba:=fun b=>by
  set n:=floor t;set r:=t-(n:R);have b3:0<=r:=aC (kD ht);have cf:r<=1:=(by linarith[jM t]);obtain⟨g,o,j,z⟩:=a1 b n;let F:(R×R)×(N->bi)->R×R:=fun q=>a8 (bR (a6 (n:R) b) r (fun e=>a5 0 r (q.2 e)) q.1)
  have y:af F:=bf.comp
   (bP ((bk _ b).measurable.comp aL) aI
    (aN _ fun e=>(a3 0 r).comp ((aM e).comp aL))
    aK)
  have ab:(fun d:(R×R×Bool)×(N->N->bi)=>a8 (bU t (d.1,b,d.2)))=F∘fun d=>(a8 (g (d.1,fun i=>d.2 i.1)),d.2 n):=by ext d:1;dsimp only[F,comp_apply];have u:=bY n (d.1,b,d.2);rw[j d] at u;change a8 (bU t (d.1,b,d.2))=F (a8 (g (d.1,fun i=>d.2 i.1)),d.2 n);dsimp only[F];rw[cH (kD ht) (jM t).le,j d];exact(fo (a6 (n:R) b) r (fun e=>a5 0 r (d.2 n e)) (sv:=g (d.1,fun i=>d.2 i.1)) u).symm
  have s:fz.map (fun d=>a8 (g (d.1,fun i=>d.2 i.1)))=ba:=by simpa only[<-j] using z
  rw[ab,<-jw y (f:=fun d:(R×R×Bool)×(N->N->bi)=>(a8 (g (d.1,fun i=>d.2 i.1)),d.2 n))
    ((bf.comp (o.comp (ad
     (aN _ fun i:Fin n=>(aM (a:=i.1)).comp aL)))).prodMk
     ((aM (a:=n)).comp aL)),
   gO n (g:=fun q=>a8 (g q)) (bf.comp o),s,
   eU b3 cf (bk _ b)]
 have v:af (fun l:WO=>a8 (bU t l)):=bf.comp (cC t)
 have cl:WP.map (fun l=>a8 (bU t l))=ba:=by
  ext c hE;rw[jt v hE]
  have cd:WP ((fun l=>a8 (bU t l)) ⁻¹' c)=∫⁻ _:dT,ba c∂c3:=by
   let S:Set WO:=(fun l=>a8 (bU t l)) ⁻¹' c;have w:ag S:=v hE;have h1:WP S=∫⁻ x:R×R×Bool,(c3.prod bI) (Prod.mk x ⁻¹' S)∂be:=kV w;have h2:∀x,(c3.prod bI) (Prod.mk x ⁻¹' S)=∫⁻ b:dT,bI {bs | (x,b,bs)∈S}∂c3:=fun x=>kV (w.preimage (measurable_const.prodMk aJ));simp_rw[h2] at h1
   rw[h1,rK ((kU (w.preimage
    ((measurable_fst.comp aK).prodMk ((measurable_snd.comp aK).prodMk aL)))).aemeasurable)]
   refine lI fun b=> ?_
   have b5:∫⁻ x,bI {bs | (x,b,bs)∈S}∂be=fz {d | (d.1,b,d.2)∈S}:=(kV (w.preimage (ad (measurable_const.prodMk aL)))).symm;have bc:=congrArg (fun m=>m c) (a0 b);rw[jt (f:=fun d:(R×R×Bool)×(N->N->bi)=>a8 (bU t (d.1,b,d.2))) (v.comp (ad (measurable_const.prodMk aL))) hE] at bc;exact b5.trans bc
  rw[cd,rg,kb,kJ]
 have b2:af (fun l:WO=>(WL t l,WR t l)):=bn.comp (cC t);refine⟨b2.aemeasurable,?_⟩
 have b4:(fun l:WO=>(WL t l,WR t l))=bG∘fun l=>a8 (bU t l):=funext fun l=>(en (cN t l)).symm;rw[b4,<-jw bn v,cl,f8]
abbrev gA (t:K):Type:=(R×R×Bool)×(Iic t->R)×((ℕ×ℕ)->bl)
def d4 (t:K)(n:ℕ):R:=min 1 (max 0 ((t:R)-(n:R)))
def bB (t:K)(a:WO):gA t:=(a.1,(fun s:Iic t=>bm (s.1:R) a.2.1),fun b=>a5 0 (d4 t b.1) (a.2.2 b.1 b.2))
lemma dA (t:K):af (bB t):=ad
  ((aN _ fun s:Iic t=>(co (s.1:R)).comp (measurable_fst.comp aL)).prodMk
   (aN _ fun b:N×N=>(a3 0 (d4 t b.1)).comp
    ((aM (a:=b.2)).comp ((aM (a:=b.1)).comp
     (measurable_snd.comp aL)))))
def WF:Filtration K (inferInstance:aa WO) where
 seq t:=MeasurableSpace.comap (bB t) inferInstance
 mono' s t hst:=by
  rintro _ ⟨A,hA,rfl⟩
  let c:gA t->gA s:=fun v=>(v.1,(fun a:Iic s=>v.2.1 ⟨a.1,a.2.trans hst⟩),fun b=>bQ 0 (d4 s b.1) (v.2.2 b))
  have e:af c:=ad
   ((aN _ fun a=>(aM (a:=(⟨a.1,a.2.trans hst⟩:Iic t))).comp
     (measurable_fst.comp aL)).prodMk
    (aN _ fun b=>(cG 0 _).comp
     ((aM b).comp (measurable_snd.comp aL))))
  refine⟨c ⁻¹' A,e hA,?_⟩
  ext d;dsimp only[jP,c,bB]
  have f:(fun b:ℕ×ℕ=>bQ 0 (d4 s b.1)
    (a5 0 (d4 t b.1) (d.2.2 b.1 b.2)))=
    fun b=>a5 0 (d4 s b.1) (d.2.2 b.1 b.2):=funext fun b=>
   cR ka (min_le_min_left 1 (max_le_max_left 0 (by linarith[show(s:R)<=(t:R) from hst]))) _
  change(d.1,(fun a:Iic s=>bm (a.1:R) d.2.1),fun b=>bQ 0 (d4 s b.1) (a5 0 (d4 t b.1) (d.2.2 b.1 b.2)))∈A↔_;simp_rw[f];rfl
 le' t:=fun _ ⟨A,hA,hE⟩=>hE▸dA t hA
def cP (t:K)(u:R)(f:Iic t->R)(w:K):R:=f ⟨min t (u+(w:R)).toNNReal,kt t _⟩-f ⟨min t (toNNReal u),kt t _⟩
lemma ez (t:K)(u:R):af (cP t u):=aN _ fun w=>(aM (a:=(⟨min t (u+(w:R)).toNNReal,kt t _⟩:Iic t))).sub (aM (a:=(⟨min t (toNNReal u),kt t _⟩:Iic t)))
lemma dP (t:K)(u:R)(b:dT):Continuous (cP t u (fun a:Iic t=>bm (a.1:R) b)):=((dF b).comp (NNReal.continuous_coe.comp (continuous_const.min
  (continuous_real_toNNReal.comp (continuous_const.add mN))))).sub aO
lemma e8 {s:R}{t:K} (x:s<=(t:R)):∃g:gA t->R×R,af g∧∀b,bU s b=g (bB t b):=by
 have m:∀n:N,(n:R)<=(t:R)->∃g:gA t->R×R,af g∧∀b,b7 n b=g (bB t b):=fun n=>by
  induction n with
  | zero=>exact fun _=>⟨fun v=>eK v.1,du.comp aK,fun _=>rfl⟩
  | succ k ih=>
   intro z;push_cast at z;obtain⟨g,j,i⟩:=ih (by linarith)
   refine⟨fun v=>bR (bS (cP t (k:R) v.2.1)) 1
     (fun c=>v.2.2 (k,c)) (g v),
    bP (eu ((ez t (k:R)).comp (measurable_fst.comp aL)))
     aI (aN _ fun c=>(aM (a:=(k,c))).comp
      (measurable_snd.comp aL)) j,fun b=> ?_⟩
   have y:d4 t k=1:=kC (oX (by linarith));have f:(fun c=>a5 0 (d4 t k) (b.2.2 k c))=fun c=>a5 0 1 (b.2.2 k c):=by simp only[y]
   dsimp only[bB,b7];rw[f,i b,show bS (cP t (k:R) fun a:Iic t=>bm (a.1:R) b.2.1)=cP t (k:R) (fun a=>bm (a.1:R) b.2.1) from
    bT (dP t _ _)]
   unfold bR dN
   refine eZ lM (fun w X=> ?_) _ lM
    (fun e he=>(bv (cr.1 he).2).2) _
   dsimp only[a6,cP];have u:min t ((k:R)+(w:R)).toNNReal=((k:R)+(w:R)).toNNReal:=j2 (by exact_mod_cast (by rw[jE _ (by positivity)];linarith:(((k:R)+(w:R)).toNNReal:R)<=(t:R)))
   have q:min t (k:R).toNNReal=(k:R).toNNReal:=j2 (by exact_mod_cast (by rw[jE _ (jV k)];linarith:((k:R).toNNReal:R)<=(t:R)))
   rw[u,q,jE _ (by positivity),jE _ (jV k)]
 by_cases l:s<=0
 · exact⟨fun v=>eK v.1,du.comp aK,fun _=>jC l⟩
 · push Not at l
   set n:=floor s;have d:(n:R)<=s:=kD l.le;have p:s<(n:R)+1:=jM s;set r:=s-(n:R);obtain⟨g,j,i⟩:=m n (d.trans x)
   refine⟨fun v=>bR (bS (cP t (n:R) v.2.1)) r
     (fun c=>bQ 0 r (v.2.2 (n,c))) (g v),
    bP (eu ((ez t (n:R)).comp (measurable_fst.comp aL)))
     aI (aN _ fun c=>(cG 0 _).comp
      ((aM (a:=(n,c))).comp (measurable_snd.comp aL))) j,
    fun b=> ?_⟩
   have o:r<=d4 t n:=r9 (by linarith) (oX (by linarith));rw[cH d p.le b,i b];dsimp only[bB];simp_rw[cR ka o]
   rw[show bS (cP t (n:R) fun a:Iic t=>bm (a.1:R) b.2.1)=cP t (n:R) (fun a=>bm (a.1:R) b.2.1) from
    bT (dP t _ _)]
   unfold bR dN
   refine eZ (aC d) (fun w X=> ?_) _ (aC d)
    (fun e he=>(bv (cr.1 he).2).2) _
   dsimp only[a6,cP];have u:min t ((n:R)+(w:R)).toNNReal=((n:R)+(w:R)).toNNReal:=j2 (by exact_mod_cast (by rw[jE _ (by positivity)];linarith:(((n:R)+(w:R)).toNNReal:R)<=(t:R)))
   have q:min t (n:R).toNNReal=(n:R).toNNReal:=j2 (by exact_mod_cast (by rw[jE _ (jV n)];linarith:((n:R).toNNReal:R)<=(t:R)))
   rw[u,q,jE _ (by positivity),jE _ (jV n)]
lemma cu {s:R}{t:K} (c:s<=(t:R)):Measurable[WF t] (bU s):=by obtain⟨g,d,b⟩:=e8 c;exact fun a e=>⟨g ⁻¹' a,d e,by ext f;simp[b f]⟩
lemma jl:Adapted WF (fun t:K=>WL (t:R)):=fun t _ a=>cu (t:=t) ka (bn (aK a))
lemma jm:Adapted WF (fun t:K=>WR (t:R)):=fun t _ a=>cu (t:=t) ka (bn (aL a))
def cD (u:K)(h:R)(a:WO):(K->R)×(ℕ->bl):=(a6 (u:R) a.2.1,fun b=>bC ((u:R)-(floor (u:R):R))
   ((u:R)+h-(floor (u:R):R)) (a.2.2 (floor (u:R)) b))
def fD (h:R):aj ((K->R)×(ℕ->bl)):=(c3.map (a6 0)).prod (aZ.map fun a b=>a5 0 h (a b))
instance (h:R):ah (fD h):=by have:=bj;have:ah (c3.map (a6 0)):=jr (bw 0).aemeasurable;have:ah (aZ.map fun b a=>a5 0 h (b a)):=jr (aN _ fun a=>(a3 0 h).comp (aM a)).aemeasurable;unfold fD;infer_instance
lemma iR (u:K) {h:R} (hh:0<=h)
  (fn:(u:R)+h<=(floor (u:R):R)+1):
  WP.map (fun ω=>(bB u ω,cD u h ω))=(WP.map (bB u)).prod (fD h):=by
 have:=jy (r:=1) ks;have:=bj;let k:dT->(Iic u->R):=fun b s=>bm (s.1:R) b;have z:af k:=aN _ fun s=>co _
 have a0:c3.map (fun b=>(k b,a6 (u:R) b))=(c3.map k).prod (c3.map (a6 0)):=by have hi:=(dG.toIsPreBrownianReal.indepFun_shift u).symm;have cd:af (fun b (w:K)=>bm ((u+w:K):R) b-bm (u:R) b):=bw (u:R);rw[indepFun_iff_map_prod_eq_prod_map_map z.aemeasurable cd.aemeasurable] at hi;exact hi.trans (by rw[<-i0 u];rfl)
 set e:=floor (u:R);set a:=(u:R)-(e:R);have ei:0<=a:=aC (kD u.2);have e2:a+h<=1:=by linarith
 let f:(N->N->bi)->((N×N)->bl):=fun v X=>a5 0 (d4 u X.1) (v X.1 X.2);let o:(N->N->bi)->(N->bl):=fun v l=>bC a (a+h) (v e l);let e0:(N->bi)->(N->bl):=fun y l=>a5 0 h (y l);have j:af f:=aN _ fun X=>(a3 0 _).comp ((aM X.2).comp (aM X.1));have ab:af o:=aN _ fun l=>(cA _ _).comp ((aM l).comp (aM e));have dl:af e0:=aN _ fun l=>(a3 0 h).comp (aM l)
 have a1:bI.map (fun v=>(f v,o v))=(bI.map f).prod (aZ.map e0):=by
  have:ah (bI.map f):=jr j.aemeasurable;have:ah (aZ.map e0):=jr dl.aemeasurable;have:ah (bI.map fun v=>(f v,o v)):=jr (j.prodMk ab).aemeasurable;have cf:=eH 8 ei (by linarith:a<=a+h) e2;have d0:d4 u e=a:=by unfold d4;rw[kA ei];exact j2 (by linarith)
  symm;refine lH fun U V hU hV=> ?_
  have b4:∀(J:ap (N×N)) (t:N×N->Set bl),(∀p,ag (t p))->(bI.map fun v=>(f v,o v)) ((J:Set (N×N)).pi t×ˢV)=(bI.map f) ((J:Set (N×N)).pi t)*(aZ.map e0) V:=fun J t ht=>by
   let I:ap N:=insert e (J.image Prod.fst);let S:N->Set (N->bi):=fun n=>{y | ∀c,(n,c)∈J->a5 0 (d4 u n) (y c)∈t (n,c)}
   have bc:∀n,ag (S n):=fun n=>by
    have:S n=⋂X∈(J.filter (fun X=>X.1=n):Set (N×N)),{y:N->bi | a5 0 (d4 u n) (y X.2)∈t (n,X.2)}:=by ext y;simp only[S,kz,oU,mg,Finset.mem_filter];exact⟨fun h ⟨a,b⟩ ⟨c0,he⟩=>by subst he;exact h b c0,fun h b c0=>h (n,b) ⟨c0,rfl⟩⟩
    rw[this];exact sg (n9 _) fun X _=>(ht _).preimage ((a3 0 _).comp (aM X.2))
   have h1:(fun v=>(f v,o v)) ⁻¹' ((J:Set (N×N)).pi t×ˢV)=(I:Set N).pi fun n=>if n=e then S e∩(fun y l=>bC a (a+h) (y l)) ⁻¹' V else S n:=by
    ext v;simp only[jP,oW,Set.mem_pi,mg,I,qB,Finset.mem_image,S,f,o];constructor
    · rintro⟨hJ,hV⟩ n hn;split_ifs with h0
      · subst h0;exact⟨fun c hc=>hJ (e,c) hc,hV⟩
      · exact fun c hc=>hJ (n,c) hc
    · intro ha;have c1:=ha e (inl rfl);rw[jC rfl] at c1;refine⟨fun⟨n,c⟩ hc=> ?_,c1.2⟩
      have:=ha n (inr ⟨(n,c),hc,rfl⟩);split_ifs at this with h0
      · subst h0;exact this.1 c hc
      · exact this c hc
   have h2:f ⁻¹' (J:Set (N×N)).pi t=(I:Set N).pi S:=by ext v;simp only[jP,Set.mem_pi,mg,I,qB,Finset.mem_image,S,kz,f];exact⟨fun hJ n _ c hc=>hJ (n,c) hc,fun ha ⟨n,c⟩ hc=>ha n (inr ⟨(n,c),hc,rfl⟩) c hc⟩
   have b1:aZ (S e∩(fun y l=>bC a (a+h) (y l)) ⁻¹' V)=aZ (S e)*(aZ.map e0) V:=by
    let T0:Set (N->bl):={b3 | ∀c,(e,c)∈J->b3 c∈t (e,c)}
    have ej:ag T0:=by
     have:T0=⋂X∈J.filter (fun X=>X.1=e),{b3:N->bl | b3 X.2∈t (e,X.2)}:=by ext b3;simp only[T0,kz,oU,Finset.mem_filter];exact⟨fun h ⟨x,c⟩ ⟨hc,hx⟩=>by subst hx;exact h c hc,fun h c hc=>h (e,c) ⟨hc,rfl⟩⟩
     rw[this];exact sg (n9 _) fun X _=>(ht _).preimage (aM X.2)
    have fc:S e=(fun y l=>a5 0 a (y l)) ⁻¹' T0:=by ext y;simp[S,T0,d0]
    have e1:af (fun y:N->bi=>fun l=>a5 0 a (y l)):=aN _ fun l=>(a3 0 a).comp (aM l);have cl:af (fun y:N->bi=>fun l=>bC a (a+h) (y l)):=aN _ fun l=>(cA a (a+h)).comp (aM l);have:=congrArg (fun m=>m (T0×ˢV)) cf;rw[jt (e1.prodMk cl) (ej.prod hV),kc,jt e1 ej] at this;have dr:e0=fun y l=>a5 0 (a+h-a) (y l):=funext fun y=>funext fun l=>by dsimp only[e0];rw[mv]
    rw[fc,dr];exact this
   have a2:ag ((J:Set (N×N)).pi t):=lx J.countable_toSet fun i _=>ht i;have cl:af (fun y:N->bi=>fun l=>bC a (a+h) (y l)):=aN _ fun l=>(cA a (a+h)).comp (aM l);rw[jt (j.prodMk ab) (a2.prod hV),jt j a2,h1,h2,bI,j3 _ fun n _=>by split_ifs;exact(bc e).inter (cl hV);exact bc n,j3 _ fun n _=>bc n, <-nx I _ (pA e _), <-nx I (fun n=>aZ (S n)) (pA e _),jC rfl,b1]
   have b2:(∏x∈I.erase e,aZ (if x=e then S e∩(fun y l=>bC a (a+h) (y l)) ⁻¹' V else S x))=∏x∈I.erase e,aZ (S x):=ll rfl fun x hx=>by rw[jD (mx hx)]
   rw[b2];simp only[mul_left_comm,k7]
  have fg:(((bI.map fun v=>(f v,o v)).restrict (univ×ˢV)).map Prod.fst)=((aZ.map e0) V)•(bI.map f):=nm (squareCylinders fun _:N×N=>{d:Set bl | ag d})
    (by simpa using(lv (α:=fun _:N×N=>bl)).symm)
    (mM (fun _=>lA) (fun _=>Set.mem_ofPred.2 jW))
    (fun d hE=>by
     rw[lf] at hE;obtain⟨J,t,ht,rfl⟩:=mem_iUnion.1 hE;have e3:∀i,ag (t i):=fun i=>ht i (lQ i);have a2:ag ((J:Set (N×N)).pi t):=lx J.countable_toSet fun i _=>e3 i
     change(((bI.map fun v=>(f v,o v)).restrict (univ×ˢV)).map Prod.fst) ((J:Set (N×N)).pi t)=_
     rw[jt aK a2,jS (aK a2),show Prod.fst ⁻¹' (J:Set (N×N)).pi t∩(univ:Set (N×N->bl))×ˢV=(J:Set (N×N)).pi t×ˢV by ext;simp,b4 J t e3,jY,jU,k7])
    (by rw[jt aK jW,rM,kT,show(univ:Set (N×N->bl))×ˢV=((∅:ap (N×N)):Set (N×N)).pi (fun _=>univ)×ˢV by ext;simp,b4 ∅ _ (fun _=>jW),jY,jU,show((∅:ap (N×N)):Set (N×N)).pi (fun _=>(univ:Set bl))=univ by ext;simp,kb,lL,kJ])
  simpa only[jt aK hU,jS (aK hU),show Prod.fst ⁻¹' U∩(univ:Set (N×N->bl))×ˢV=U×ˢV by ext;simp,jY,jU,k7] using congrArg (fun m=>m U) fg
 have:ah (c3.map k):=jr z.aemeasurable;have:ah (c3.map (a6 0)):=jr (bw 0).aemeasurable;have:ah (bI.map f):=jr j.aemeasurable;have:ah (aZ.map e0):=jr dl.aemeasurable;have fm:(c3.prod bI).map (fun bb=>((k bb.1,f bb.2),(a6 (u:R) bb.1,o bb.2)))=((c3.map k).prod (bI.map f)).prod (fD h):=by rw[show(fun bb:dT×(N->N->bi)=>((k bb.1,f bb.2),(a6 (u:R) bb.1,o bb.2)))=(fun q:((Iic u->R)×(K->R))×(((N×N)->bl)×(N->bl))=>((q.1.1,q.2.1),(q.1.2,q.2.2)))∘Prod.map (fun b=>(k b,a6 (u:R) b)) (fun v=>(f v,o v)) from rfl, <-jw (by fun_prop) ((z.prodMk (bw _)).prodMap (j.prodMk ab)), <-jH _ _ (z.prodMk (bw _)) (j.prodMk ab),a0,a1,ic];rfl
 have c2:WP.map (fun ω=>(bB u ω,cD u h ω))=(be.prod ((c3.map k).prod (bI.map f))).prod (fD h):=by
  have fk:(fun ω:WO=>(bB u ω,cD u h ω))=(fun q:(R×R×Bool)×(((Iic u->R)×((N×N)->bl))×((K->R)×(N->bl)))=>((q.1,q.2.1),q.2.2))∘Prod.map id (fun bb:dT×(N->N->bi)=>((k bb.1,f bb.2),(a6 (u:R) bb.1,o bb.2))):=by ext ω:1;simp[bB,cD,k,f,o,a,e,add_sub_right_comm]
  have b5:af (fun bb:dT×(N->N->bi)=>((k bb.1,f bb.2),(a6 (u:R) bb.1,o bb.2))):=((z.comp aK).prodMk (j.comp aL)).prodMk
    (((bw _).comp aK).prodMk (ab.comp aL))
  rw[fk,<-jw (by fun_prop) (measurable_id.prodMap b5),WP,<-jH _ _ aJ b5,kk,fm];simpa[Measure.map_id] using gb be ((c3.map k).prod (bI.map f)) (fD h) (g:=id) aJ
 rw[c2];congr 1;have fa:WP.map (bB u)=be.prod ((c3.map k).prod (bI.map f)):=by rw[show bB u=Prod.map id (Prod.map k f) from rfl,WP, <-jH _ _ aJ (z.prodMap j), <-jH _ _ z j,kk]
 exact fa.symm
lemma gP {p:R->R} (c:Continuous p)(j:∀s,0<=p s) (a b:R):(∃s∈Ico a b,p s=0)↔∃m:N,a<b-1/((m:R)+1)∧∀d:N,∃q:ℚ,a<=(q:R)∧(q:R)<=b-1/((m:R)+1)∧p (q:R)<1/((d:R)+1):=by
 constructor
 · rintro⟨s,⟨l,k⟩,hs0⟩
   obtain⟨m,hm⟩:=m4 (1/(b-s));have g:(0:R)<(m:R)+1:=by positivity
   have e:s<b-1/((m:R)+1):=by
    have:1/((m:R)+1)<b-s:=(kI g).2 (by have:=(kI (sub_pos.2 k)).1 hm;nlinarith[sub_pos.2 k])
    linarith
   refine⟨m,kG l e,fun d=> ?_⟩
   obtain⟨y,v,t⟩:=Metric.continuousAt_iff.1 c.continuousAt (1/((d:R)+1)) (by positivity)
   obtain⟨q,f,n⟩:=exists_rat_btwn (show s<min (b-1/((m:R)+1)) (s+y) from
    nl e (by linarith))
   refine⟨q,l.trans f.le,n.le.trans (kt _ _),?_⟩
   have o:=t (show dist (q:R) s<y by
    rw[lB,ld (sub_pos.2 f)];linarith[n.trans_le (j9 _ _)])
   rw[lB,hs0,kv,jL (j _)] at o;exact o
 · rintro⟨m,X,o⟩
   set b':=b-1/((m:R)+1);have u:b'<b:=by have g:(0:R)<1/((m:R)+1):=one_div_pos.2 (by positivity);linarith
   choose q hqa hqb hqv using o
   obtain⟨s,w,z,r,i⟩:=isCompact_Icc.tendsto_subseq (x:=fun d=>(q d:R))
    fun d=>⟨hqa d,hqb d⟩
   refine⟨s,⟨w.1,w.2.trans_lt u⟩,k9 ?_ (j s)⟩
   have h0:Tendsto (fun d:N=>1/(((z d:N):R)+1)) atTop (𝓝 0):=(mb (𝕜:=R)).comp r.tendsto_atTop;exact rC (c.continuousAt.tendsto.comp i) h0 fun d=>(hqv (z d)).le
def f0 (β:K->R) (a:R)(sv:R×R)(s:R):R:=
 let p:=bG (sv.1,sv.2+(β (toNNReal s)-β (toNNReal a)))
 p.1*p.2
def io (β:K->R) (r:R):List cF->R->R×R->Prop
 | [],a,sv=>∃s∈Ico a r,f0 β a sv s=0
 | (u,ch,m) :: tl,a,sv=>
  (∃s∈Ico a u,f0 β a sv s=0)∨io β r tl u (a7 ch m (sv.1,sv.2+(β (toNNReal u)-β (toNNReal a))))
lemma ip (β:K->R) (r:R):∀(L:List cF) (a:R),a<=r->L.Pairwise dY->(∀e∈L,a<=e.1∧e.1<=r)->∀sv:R×R,io β r L a sv↔
    ∃s∈Ico a r,
     let p:=bG (bq β s (L.filter fun e=> @ite Bool (e.1<=s) (ao _) true false) a sv)
     p.1*p.2=0
 | [],a,_,_,_,sv=>by simp[io,bq,f0]
 | (u,ch,m) :: tl,a,htr,hpw,hL,sv=>by
  obtain⟨d,i⟩:=List.pairwise_cons.1 hpw;obtain⟨g,f⟩:=hL _ kM;have b:∀e∈tl,u<=e.1∧e.1<=r:=fun e he=>⟨by rcases d e he with h | ⟨h,_⟩<;>linarith,(hL e (lF _ he)).2⟩
  simp only[io,ip β r tl u f i b];constructor
  · rintro(⟨s,hs,h0⟩ | ⟨s,hs,h0⟩)
    · refine⟨s,⟨hs.1,hs.2.trans_le f⟩,?_⟩
      rw[j1,jD (not_le.2 hs.2),List.filter_eq_nil_iff.2 fun e he=>(by simp[not_le.2 (hs.2.trans_le (b e he).1)])];exact h0
    · refine⟨s,⟨g.trans hs.1,hs.2⟩,?_⟩
      rw[j1,jC hs.1];exact h0
  · rintro⟨s,⟨j,k⟩,h0⟩
    by_cases c:s<u
    · left;refine⟨s,⟨j,c⟩,?_⟩
      rw[j1,jD (not_le.2 c),List.filter_eq_nil_iff.2 fun e he=>(by simp[not_le.2 (c.trans_le (b e he).1)])] at h0;exact h0
    · right;refine⟨s,⟨not_lt.1 c,k⟩,?_⟩
      rw[j1,jC (not_lt.1 c)] at h0;exact h0
def jp (β:K->R) (a b:R)(sv:R×R):Prop:=∃m:ℕ,a<b-1/((m:R)+1)∧∀d:ℕ,∃q:ℚ,a<=(q:R)∧(q:R)<=b-1/((m:R)+1)∧f0 β a sv (q:R)<1/((d:R)+1)
def eG (β:K->R) (r:R):List cF->R->R×R->Bool
 | [],a,sv=> @ite Bool (jp β a r sv) (ao _) true false
 | (u,ch,m) :: tl,a,sv=>
  (@ite Bool (jp β a u sv) (ao _) true false) ||
   eG β r tl u (a7 ch m (sv.1,sv.2+(β (toNNReal u)-β (toNNReal a))))
lemma g7 {β:K->R} (c:Continuous β) (r:R):∀(L:List cF) (a:R) {sv:R×R},0<=sv.1->(eG β r L a sv=true↔io β r L a sv)
 | [],a,sv,hS=>by
  have e:Continuous (f0 β a sv):=by
   have d:Continuous (fun s:R=>bG (sv.1,sv.2+(β (toNNReal s)-β (toNNReal a)))):=bZ.comp (continuous_const.prodMk (continuous_const.add
     ((c.comp m3).sub aO)))
   exact(continuous_fst.comp d).mul (continuous_snd.comp d)
  have b:∀s,0<=f0 β a sv s:=fun s=>jG (dW (sv:=(sv.1,sv.2+(β (toNNReal s)-β (toNNReal a)))) hS).1 (dW (sv:=(sv.1,sv.2+(β (toNNReal s)-β (toNNReal a)))) hS).2.1;simp only[eG,io,ri,mH,imp_false,Classical.not_not];exact(gP e b a r).symm
 | (u,ch,m) :: tl,a,sv,hS=>by
  have e:Continuous (f0 β a sv):=by
   have d:Continuous (fun s:R=>bG (sv.1,sv.2+(β (toNNReal s)-β (toNNReal a)))):=bZ.comp (continuous_const.prodMk (continuous_const.add
     ((c.comp m3).sub aO)))
   exact(continuous_fst.comp d).mul (continuous_snd.comp d)
  have b:∀s,0<=f0 β a sv s:=fun s=>jG (dW (sv:=(sv.1,sv.2+(β (toNNReal s)-β (toNNReal a)))) hS).1 (dW (sv:=(sv.1,sv.2+(β (toNNReal s)-β (toNNReal a)))) hS).2.1;simp only[eG,io,Bool.or_eq_true,g7 c r tl u (cy (sv:=(sv.1,sv.2+_)) hS).1,ri,mH,imp_false,Classical.not_not];exact or_congr (gP e b a u).symm Iff.rfl
lemma fq {α:Type}[aa α]{B:α->K->R}
  (hB:af fun p:α×K=>B p.1 p.2) {r:R}
  {g:α->cF->Bool} (ab:af fun p:α×cF=>g p.1 p.2)
  {c:α->N->bl} (X:af c)
  {l:α->R×R} (bc:af l):
  af (fun a=>eG (B a) r
   ((bd (bO (l a) (c a)) (c a)).filter (g a)) 0 (l a)):=by
 have a2:∀{γ:Type}[aa γ] {fa:γ->α} (a0:af fa)
   {e o:γ->R} (s:af e) (u:af o)
   {t:γ->R×R} (w:af t),
   af (fun z=> @ite Bool (jp (B (fa z)) (e z) (o z) (t z))
    (ao _) true false):=by
  intro γ _ fa a0 e o s u t w;refine j4 ?_ aI aI
  have bs:{z:γ | jp (B (fa z)) (e z) (o z) (t z)}=⋃m:N,{z | e z<o z-1/((m:R)+1)}∩⋂d:N,⋃q:ℚ,{z | e z<=(q:R)}∩({z | (q:R)<=o z-1/((m:R)+1)}∩{z | f0 (B (fa z)) (e z) (t z) (q:R)<1/((d:R)+1)}):=by ext z;simp[jp,mem_iUnion,mem_iInter,mem_inter_iff]
  rw[bs];refine jT fun m:N=>(jx s (u.sub aI)).inter
   (lT fun d:N=>jT fun q:ℚ=>(jz s aI).inter ((jz aI (u.sub aI)).inter
     (jx ?_ aI)))
  have hp:af (fun z=>bG ((t z).1,(t z).2+(B (fa z) (q:R).toNNReal-B (fa z) (e z).toNNReal))):=bn.comp ((measurable_fst.comp w).prodMk ((measurable_snd.comp w).add
    ((hB.comp (a0.prodMk aI)).sub
     (hB.comp (a0.prodMk (continuous_real_toNNReal.measurable.comp s))))))
  exact(measurable_fst.comp hp).mul (measurable_snd.comp hp)
 have b1:∀C:N,af (fun a=>eG (B a) r
   ((bd C (c a)).filter (g a)) 0 (l a)):=fun C=>by
  have b5:∀k:N,af (fun q:(α×R×(R×R))×(Fin k->cF)=>eG (B q.1.1) r ((ofFn q.2).filter (g q.1.1)) q.1.2.1 q.1.2.2):=fun k=>by
   induction k with
   | zero=>
    exact a2 (measurable_fst.comp aK)
     (measurable_fst.comp (measurable_snd.comp aK)) aI
     (measurable_snd.comp (measurable_snd.comp aK))
   | succ j ih=>
    have ha:af (fun q:(α×R×(R×R))×(Fin (j+1)->cF)=>q.1.1):=measurable_fst.comp aK;have x:af (fun q:(α×R×(R×R))×(Fin (j+1)->cF)=>q.1.2.1):=measurable_fst.comp (measurable_snd.comp aK);have hs:af (fun q:(α×R×(R×R))×(Fin (j+1)->cF)=>q.1.2.2):=measurable_snd.comp (measurable_snd.comp aK);have v:af (fun q:(α×R×(R×R))×(Fin (j+1)->cF)=>q.2 0):=(aM 0).comp aL;have bb:af (fun q:(α×R×(R×R))×(Fin (j+1)->cF)=>fun i:Fin j=>q.2 i.succ):=aN _ fun i=>(aM i.succ).comp aL
    have b4:af (fun q:(α×R×(R×R))×(Fin (j+1)->cF)=>(q.1.2.2.1,q.1.2.2.2+(B q.1.1 (q.2 0).1.toNNReal-B q.1.1 q.1.2.1.toNNReal))):=(measurable_fst.comp hs).prodMk ((measurable_snd.comp hs).add
      ((hB.comp (ha.prodMk (continuous_real_toNNReal.measurable.comp (measurable_fst.comp v)))).sub
       (hB.comp (ha.prodMk (continuous_real_toNNReal.measurable.comp x)))))
    have hj:af (fun q:(α×R×(R×R))×(Fin (j+1)->cF)=>a7 (q.2 0).2.1 (q.2 0).2.2
       (q.1.2.2.1,q.1.2.2.2+(B q.1.1 (q.2 0).1.toNNReal-B q.1.1 q.1.2.1.toNNReal))):=
     fun b y=>by
      have:(fun q:(α×R×(R×R))×(Fin (j+1)->cF)=>a7 (q.2 0).2.1 (q.2 0).2.2
         (q.1.2.2.1,q.1.2.2.2+(B q.1.1 (q.2 0).1.toNNReal-B q.1.1 q.1.2.1.toNNReal))) ⁻¹' b=
        ⋃ch:N,{q | (q.2 0).2.1=ch}∩(fun q=>((q.2 0).2.2,(q.1.2.2.1,q.1.2.2.2+(B q.1.1 (q.2 0).1.toNNReal-B q.1.1 q.1.2.1.toNNReal)))) ⁻¹'
         ((fun mp:dp×(R×R)=>a7 ch mp.1 mp.2) ⁻¹' b):=by ext;simp
      rw[this];exact jT fun ch=>(jv (measurable_fst.comp (measurable_snd.comp v)) aI).inter
        ((dX ch y).preimage ((measurable_snd.comp (measurable_snd.comp v)).prodMk b4))
    have b3:af (fun q:(α×R×(R×R))×(Fin (j+1)->cF)=>(@ite Bool (jp (B q.1.1) q.1.2.1 (q.2 0).1 q.1.2.2) (ao _) true false) ||
       eG (B q.1.1) r ((ofFn (fun i:Fin j=>q.2 i.succ)).filter (g q.1.1))
        (q.2 0).1 (a7 (q.2 0).2.1 (q.2 0).2.2
         (q.1.2.2.1,q.1.2.2.2+(B q.1.1 (q.2 0).1.toNNReal-B q.1.1 q.1.2.1.toNNReal)))):=
     (j8 (fun p:Bool×Bool=>p.1 || p.2)).comp
      ((a2 ha x (measurable_fst.comp v) hs).prodMk
       (ih.comp ((ha.prodMk ((measurable_fst.comp v).prodMk hj)).prodMk bb)))
    have b2:ag {q:(α×R×(R×R))×(Fin (j+1)->cF) | g q.1.1 (q.2 0)=true}:=(ab.comp (ha.prodMk v)) (kq true);have a1:=ih.comp (ad bb);intro b y;convert (b2.inter (b3 y)).union (b2.compl.inter (a1 y)) using 1
    ext q;simp only[jP,nM,km,nU,kz];rw[lu,j1];cases g q.1.1 (q.2 0)<;>simp[eG]
  have hm:=cK ((d3 C).comp X)
   (F:=fun n a f=>eG (B a) r ((ofFn f).filter (g a)) 0 (l a)) fun n=>
   (b5 n).comp ((ad (measurable_const.prodMk (bc.comp aK))).prodMk aL)
  intro b y;convert hm y using 1;ext a;simp only[jP,comp_apply,gF,oz]
 intro b y
 have:(fun a=>eG (B a) r
   ((bd (bO (l a) (c a)) (c a)).filter (g a)) 0 (l a)) ⁻¹' b=
   ⋃C:N,{a | bO (l a) (c a)=C}∩(fun a=>eG (B a) r ((bd C (c a)).filter (g a)) 0 (l a)) ⁻¹' b:=by
  ext;simp
 rw[this];exact jT fun C=>(jv (eD.comp (bc.prodMk X)) aI).inter (b1 C y)
lemma h7 (C:N) {a r:R} (_:0<=a) (_:a<=r) (evs:N->bl)
  (d:∀ch,∀e∈a4 (evs ch),0<e.1∧e.1<=r):
  bd C (fun ch=>bQ 0 a (evs ch))=(bd C evs).filter fun e=> @ite Bool (e.1<=a) (ao _) true false:=by
 have f:∀ch,(a4 (bQ 0 a (evs ch))).Perm
   ((a4 (evs ch)).filter fun e=> @ite Bool (e.1<=a) (ao _) true false):=fun ch=>by
  unfold bQ;rw[bh];exact(bJ _).trans (List.Perm.of_eq (nB fun e he=>by simp[(d ch e he).1]))
 have c:∀M:List cF,M.Pairwise dY->dd M=M:=fun M g=>cB (List.Perm.refl M) g;have b:((bd C evs).filter fun e=> @ite Bool (e.1<=a) (ao _) true false).Pairwise dY:=(b9 _).filter _
 rw[<-c _ b];unfold bd;refine gf (List.Perm.trans ?_ ((cn _).filter _).symm)
 clear b;induction C with
 | zero=>exact List.Perm.refl _
 | succ k ih=>
  rw[lS,k2,k2,nX,kF,kF,List.filter_map];exact ih.append ((f k).map fun e:Ev=>(e.1,k,e.2))
lemma jc {a:R} (evs:N->bl):eb (fun ch=>bQ 0 a (evs ch))<=eb evs:=by
 have b:∀s:bl,((a4 (bQ 0 a s)).map fun e=>bg e.2.1).sum<=((a4 s).map fun e=>bg e.2.1).sum:=fun s=>by
  unfold bQ;rw[bh,((bJ _).map _).sum_eq];induction a4 s with
  | nil=>simp
  | cons e tl ih=>
   rw[j1];split_ifs<;>(simp only[kR,rG];linarith[br e.2.1])
 exact lK (b (evs 0)) (b (evs 1))
lemma d5 (β:K->R) {s r:R} (c:0<=s) (d:s<=r)
  (evs:N->bl) (a:∀ch,∀e∈a4 (evs ch),0<e.1∧e.1<=r)
  {sv:R×R} (f:0<=sv.1):
  bR β s (fun ch=>bQ 0 s (evs ch)) sv=bq β s ((bd (bO sv evs) evs).filter
    fun e=> @ite Bool (e.1<=s) (ao _) true false) 0 sv:=by
 have b:bO sv (fun ch=>bQ 0 s (evs ch))<=bO sv evs:=lp (nQ 2 (lp
   (nG (pu (jc evs) _)) 1)) 2
 rw[<-cw _ _ _ f b];unfold dN;rw[h7 _ c d evs a]
lemma fX {c:R}{t:K} (b5:0<=c) (X:c<=(t:R)):MeasurableSet[WF t] {b:WO | ∃s∈Icc 0 c,WL s b*WR s b=0}:=by
 have z:∀(n:N) (r:R),0<=r->r<=1->(n:R)+r<=(t:R)->MeasurableSet[WF t] {b:WO | ∃s∈Ico (n:R) ((n:R)+r),WL s b*WR s b=0}:=by
  intro n r hr0 hr1 hnrt;obtain⟨g,bs,bb⟩:=e8 (s:=(n:R)) (t:=t) (by linarith);let f:gA t->N->bl:=fun v d=>bQ 0 r (v.2.2 (n,d));have q:af f:=aN _ fun d=>(cG 0 r).comp ((aM (n,d)).comp (measurable_snd.comp aL))
  let fn:gA t->Bool:=fun v=>eG (bS (cP t (n:R) v.2.1)) r
    ((bd (bO (g v) (f v)) (f v)).filter fun _=>true) 0 (g v)
  have b4:af fn:=fq
   (eu ((ez t (n:R)).comp (measurable_fst.comp aL)))
   aI q bs
  refine⟨fn ⁻¹' {true},b4 (kq true),?_⟩
  ext b;simp only[jP,om,kz,fn,List.filter_true];have a0:r<=d4 t n:=r9 hr1 (oX (by linarith));have p:f (bB t b)=fun d=>a5 0 r (b.2.2 n d):=funext fun d=>cR ka a0 _
  have b3:g (bB t b)=b7 n b:=(bb b).symm.trans (gs n b);have bc:bS (cP t (n:R) (bB t b).2.1)=cP t (n:R) (bB t b).2.1:=bT (dP t _ _);have k:Continuous (cP t (n:R) (bB t b).2.1):=dP t (n:R) b.2.1
  have h1:=(g7 k r (bd (bO (b7 n b) fun d=>a5 0 r (b.2.2 n d)) fun d=>a5 0 r (b.2.2 n d)) 0 (bY n b)).trans
   (ip _ r _ 0 hr0 (b9 _) (fun e he=>by obtain⟨ha,hb⟩:=bv (cr.1 he).2;exact⟨ha.le,hb⟩) _)
  rw[p,b3,bc];refine h1.trans ?_
  have o:∀w:K,(w:R)<=r->cP t (n:R) (bB t b).2.1 w=a6 (n:R) b.2.1 w:=fun w hw=>by
   dsimp only[cP,bB,a6];have h1:min t ((n:R)+(w:R)).toNNReal=((n:R)+(w:R)).toNNReal:=j2 (by exact_mod_cast (by rw[jE _ (by positivity)];linarith:(((n:R)+(w:R)).toNNReal:R)<=(t:R)))
   have h2:min t (n:R).toNNReal=(n:R).toNNReal:=j2 (by exact_mod_cast (by rw[jE _ (jV n)];linarith:((n:R).toNNReal:R)<=(t:R)))
   rw[h1,h2,jE _ (by positivity),jE _ (jV n)]
  have m:∀u∈Ico (0:R) r,bG (bq (cP t (n:R) (bB t b).2.1) u
     ((bd (bO (b7 n b) (fun d=>a5 0 r (b.2.2 n d)))
      (fun d=>a5 0 r (b.2.2 n d))).filter
      fun e=> @ite Bool (e.1<=u) (ao _) true false) 0 (b7 n b))=
    (WL ((n:R)+u) b,WR ((n:R)+u) b):=fun u i=>by
   rw[eZ i.1 (fun w hw=>o w (hw.trans i.2.le)) _ i.1
     (fun e he=>by have:=(List.mem_filter.1 he).2;split_ifs at this;assumption),
    <-d5 _ i.1 i.2.le _ (fun d e he=>⟨(bv he).1,(bv he).2⟩) (bY n b)]
   simp_rw[cR ka i.2.le];have ab:=cH (n:=n) (t:=(n:R)+u) (by linarith[i.1]) (by linarith[i.2]) b;rw[mv] at ab;simp[WL,WR,ab]
  constructor
  · rintro⟨u,i,l⟩;refine⟨(n:R)+u,⟨by linarith[i.1],by linarith[i.2]⟩,?_⟩
    exact(congrArg₂ (· * ·) (congrArg Prod.fst (m u i)) (congrArg Prod.snd (m u i))).symm.trans l
  · rintro⟨s,y,l⟩;refine⟨s-(n:R),⟨by linarith[y.1],by linarith[y.2]⟩,?_⟩
    have hp:=congrArg₂ (· * ·) (congrArg Prod.fst (m (s-(n:R)) ⟨by linarith[y.1],by linarith[y.2]⟩)) (congrArg Prod.snd (m (s-(n:R)) ⟨by linarith[y.1],by linarith[y.2]⟩));rw[oV] at hp;exact hp.trans l
 have j:MeasurableSet[WF t] {b:WO | WL c b*WR c b=0}:=jv (((measurable_fst.comp bn).comp (cu X)).mul
   ((measurable_snd.comp bn).comp (cu X))) aI
 set a:=floor c
 have a1:{b:WO | ∃s∈Icc 0 c,WL s b*WR s b=0}={b | WL c b*WR c b=0}∪⋃n∈ac (a+1),{b | ∃s∈Ico (n:R) ((n:R)+min 1 (max 0 (c-(n:R)))),WL s b*WR s b=0}:=by
  ext b;simp only[kz,nM,mK,lw];constructor
  · rintro⟨s,⟨a2,k⟩,l⟩
    rcases j7 k with rfl | hlt
    · exact inl l
    · right;refine⟨floor s,lX (nG k),s,⟨kD a2,?_⟩,l⟩
      have h1:=jM s;have h2:(floor s:R)<=c:=(kD a2).trans k;rw[kA (aC h2)];rw[add_min];exact nl (by linarith) (by linarith)
  · rintro(l | ⟨n,hn,s,⟨hs1,hs2⟩,l⟩)
    · exact⟨c,⟨b5,ka⟩,l⟩
    · have x:(n:R)<=c:=by
       by_contra h;push Not at h;rw[l3 (by linarith),j2 lM,lb] at hs2;linarith
      exact⟨s,⟨(jV n).trans hs1,hs2.le.trans (by
       have:min 1 (max 0 (c-(n:R)))<=c-(n:R):=(j9 _ _).trans (by rw[kA (aC x)])
       linarith)⟩,l⟩
 rw[a1];refine j.union (nr _ fun n _=> ?_)
 set rn:=min 1 (max 0 (c-(n:R)));by_cases x:(n:R)<=c
 · refine z n rn (r9 lM (kr _ _)) (kt _ _) ?_
   have:rn<=c-(n:R):=(j9 _ _).trans (by rw[kA (aC x)]);linarith
 · have b1:max (0:R) (c-(n:R))=0:=l3 (by linarith)
   have b2:rn=0:=by dsimp[rn];rw[b1];exact j2 lM
   convert nP using 1;ext b;simp[b2]
lemma dS {c:R}{t:K} (a:0<c) (i:c<=(t:R)):MeasurableSet[WF t] {b:WO | exitTime WL WR b<ofReal c}:=by
 have:{b:WO | exitTime WL WR b<ofReal c}=⋃m:N,{b | ∃s∈Icc 0 (max 0 (c-1/((m:R)+1))),WL s b*WR s b=0}:=by
  ext b;simp only[kz,mK,exitTime,sInf_lt_iff];constructor
  · rintro⟨_,⟨s,d,rfl,j⟩,hlt⟩
    have f:s<c:=(kw a).1 hlt;obtain⟨m,k⟩:=m4 (1/(c-s))
    have e:s<=c-1/((m:R)+1):=by
     have g:(0:R)<(m:R)+1:=(by positivity);have:1/((m:R)+1)<c-s:=(kI g).2 (by have:=(kI (sub_pos.2 f)).1 k;nlinarith[sub_pos.2 f])
     linarith
    exact⟨m,s,⟨d,oX e⟩,j⟩
  · rintro⟨m,s,⟨d,e⟩,j⟩
    refine⟨ofReal s,⟨s,d,rfl,j⟩,(kw a).2 ?_⟩
    have:(0:R)<1/((m:R)+1):=(by positivity);exact e.trans_lt (max_lt a (by linarith))
 rw[this];exact jT fun m=>fX (kr _ _)
  (max_le (a.le.trans i) (by have g:(0:R)<1/((m:R)+1):=one_div_pos.2 (by positivity);linarith))
lemma dD:af (exitTime WL WR):=by
 refine qN fun a=> ?_
 by_cases e:a=0
 · subst e;simp
 · by_cases b:a= ⊤
   · subst b
     have:exitTime WL WR ⁻¹' Iio ⊤ =⋃k:N,{c | exitTime WL WR c<ofReal ((k:R)+1)}:=by
      ext c;simp only[jP,rp,mK,kz];constructor
      · intro h;obtain⟨k,f⟩:=m4 (exitTime WL WR c).toReal
        refine⟨k,?_⟩
        rw[<-jR h.ne];exact(kw (by positivity)).2 (by linarith)
      · exact fun⟨_,h⟩=>h.trans_le le_top
     rw[this];exact jT fun k=>WF.le ⟨(k:R)+1,by positivity⟩ _ (dS (by linarith[jV (α:=R) k]) ka)
   · have d:0<a.toReal:=ENNReal.toReal_pos e b
     have:exitTime WL WR ⁻¹' Iio a={c | exitTime WL WR c<ofReal a.toReal}:=by ext c;simp[ENNReal.ofReal_toReal b]
     rw[this];exact WF.le ⟨a.toReal,d.le⟩ _ (dS d ka)
lemma eg (t:K):Measurable[WF t] (fun d=>(min (exitTime WL WR d) (t:E)).toReal):=by
 refine qN fun c=> ?_
 by_cases a:c<=0
 · convert nP;ext d;simp;exact a.trans kf
 · push Not at a
   by_cases b:c<=(t:R)
   · convert dS (t:=t) a b using 1
     ext d;simp only[jP,rp,kz];have e:min (exitTime WL WR d) (t:E)≠ ⊤ :=((j9 _ _).trans_lt qk).ne;rw[<-kw a,jR e,min_lt_iff];exact⟨fun h=>h.resolve_right (not_lt.2 (by simpa[ENNReal.ofReal_coe_nnreal] using jJ b)),inl⟩
   · convert jW;ext d;simp only[jP,rp,lQ,iff_true]
     exact(k1 nd (j9 _ _)).trans_lt (by simpa using not_le.1 b)
def c7 (T:R)(k:ℕ) (u:R):R:=if T<=u then T else min T (((floor (u*(2^k:R)):R)+1)/(2^k:R))
lemma fA {T u:R} (e:0<=u) (d:u<=T):(∀k,u<=c7 T k u∧c7 T k u<=T)∧Tendsto (fun k=>c7 T k u) atTop (𝓝[≥] u):=by
 have c:∀k,u<=c7 T k u∧c7 T k u<=T:=fun k=>by
  unfold c7;split_ifs with h
  · exact⟨d,ka⟩
  · have b:(0:R)<(2^k:R):=by positivity
    exact⟨r9 d ((mc b).2 (jM _).le),kt _ _⟩
 refine⟨c,tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_atTop.2 fun j f=> ?_,aq fun k=>(c k).1⟩⟩
 obtain⟨a,m⟩:=m4 (1/j);refine⟨a,fun k i=> ?_⟩
 rw[lB,jL (aC (c k).1)];have b:(0:R)<(2^k:R):=by positivity
 have g:c7 T k u-u<=1/(2^k:R):=by
  unfold c7;split_ifs with h
  · rw[show T=u by linarith,l0];positivity
  · have:=(j9 T (((floor (u*(2^k:R)):R)+1)/(2^k:R)))
    have hfl:=kD (jG e b.le);refine(sub_le_sub_right this u).trans ?_
    rw[sub_le_iff_le_add,show 1/(2^k:R)+u=(u*(2^k:R)+1)/(2^k:R) by field_simp;ring]
    exact j6 (by linarith) b.le
 refine g.trans_lt ((kI b).2 ?_)
 have l:(k:R)<(2^k:R):=by exact_mod_cast qa (n:=k)
 nlinarith[(kI f).1 m,show(a:R)<=(k:R) from aF i,e.trans d]
lemma dE {α:Type}{mα:aa α}{T:R} (i:0<=T)
  {X:R->α->R×R} (f:∀s∈Icc 0 T,Measurable[mα] (X s))
  (g:∀a,∀s∈Icc 0 T,al (fun v=>X v a) (Ici s) s)
  {τ:α->R} (d:Measurable[mα] τ) (c:∀a,τ a∈Icc 0 T):
  Measurable[mα] (fun a=>X (τ a) a):=by
 have e:∀k:N,Measurable[mα] (fun a=>X (c7 T k (τ a)) a):=fun k=>by
  intro b hE
  have:(fun a=>X (c7 T k (τ a)) a) ⁻¹' b=({a | T<=τ a}∩X T ⁻¹' b)∪⋃j:N,({a | τ a<T}∩{a | floor (τ a*(2^k:R))=j})∩X (min T (((j:R)+1)/(2^k:R))) ⁻¹' b:=by
   ext a;simp only[jP,c7,nM,km,kz,mK];by_cases h:T<=τ a
   · simp[h,not_lt.2 h]
   · simp[h,not_le.1 h]
  rw[this]
  let:=mα
  refine((jz aI d).inter (f T ⟨i,ka⟩ hE)).union (jT fun j=> ?_)
  have l:min T (((j:R)+1)/(2^k:R))∈Icc 0 T:=⟨r9 i (by positivity),kt _ _⟩
  exact((jx d aI).inter
   (jv (av (d.mul_const _)) aI)).inter (f _ l hE)
 exact(stronglyMeasurable_of_tendsto atTop (fun k=>(e k).stronglyMeasurable)
  (tendsto_pi_nhds.2 fun a=>(g a (τ a) (c a)).tendsto.comp
   (fA (c a).1 (c a).2).2)).measurable
lemma dn (t:K):Measurable[WF t] (fun a=>
   let u:=(min (exitTime WL WR a) (t:E)).toReal
   (WL u a,WR u a)):=
 dE (mα:=WF t) t.2
  (fun s b=>bn.comp (cu b.2))
  (fun a s b=>bZ.continuousAt.comp_continuousWithinAt ((cO a).1 s b.1))
  (eg t)
  (fun a=>⟨kf,by simpa using k1 nd (j9 _ _)⟩)
lemma gB (t:K): @Measurable (R×WO) (R×R) (@Prod.instMeasurableSpace R WO inferInstance (WF t)) inferInstance
   (fun q=>(WL (max 0 (min (t:R) q.1)) q.2,WR (max 0 (min (t:R) q.1)) q.2)):=
 dE (mα:= @Prod.instMeasurableSpace R WO inferInstance (WF t)) t.2
  (fun _ a=>(bn.comp (cu a.2)).comp
   (@measurable_snd R WO inferInstance (WF t)))
  (fun q s a=>bZ.continuousAt.comp_continuousWithinAt ((cO q.2).1 s a.1))
  ((continuous_const.max (continuous_const.min aP)).measurable.comp
   (@measurable_fst R WO inferInstance (WF t)))
  (fun _=>⟨kr _ _,max_le t.2 (kt _ _)⟩)
lemma dR {f:R×R->R} (hf:aV f):StronglyAdapted WF (stoppedMartingaleProcess 8 WL WR f):=fun t=>by
 have h1:Measurable[WF t] (fun c=>
   let u:=(min (exitTime WL WR c) (t:E)).toReal
   f (WL u c,WR u c)):=hf.1.continuous.measurable.comp (dn t)
 have h0:Measurable[WF t] (fun c=>f (WL 0 c,WR 0 c)):=hf.1.continuous.measurable.comp (bn.comp (cu t.2));let w:aa (WO×R):= @Prod.instMeasurableSpace WO R (WF t) inferInstance
 have bb: @Measurable (WO×R) (R×WO) w (@Prod.instMeasurableSpace R WO inferInstance (WF t))
   Prod.swap:=(@measurable_snd WO R (WF t) inferInstance).prodMk (@measurable_fst WO R (WF t) inferInstance)
 have r: @Measurable (WO×R) R w inferInstance (fun q=>if 0<=q.2∧q.2<(min (exitTime WL WR q.1) (t:E)).toReal then
    aU 8 f (WL (max 0 (min (t:R) q.2)) q.1,WR (max 0 (min (t:R) q.2)) q.1) else 0):=by
  have v:∀{p:Type}[aa p] {a b g:p->R},af a->af b->af g->af (fun q=>if 0<=a q∧a q<b q then g q else 0):=fun ha hb hg=>j4 ((jz aI ha).inter (jx ha hb)) hg aI;have h1:Measurable[w,WF t] (Prod.fst:WO×R->WO):= @measurable_fst WO R (WF t) inferInstance;have h2:Measurable[w] (Prod.snd:WO×R->R):= @measurable_snd WO R (WF t) inferInstance
  exact @v (WO×R) w _ _ _ h2 (fun _ y=>h1 (eg t y))
   (fun _ y=>bb (gB t ((bK 8 hf).measurable y)))
 have i:StronglyMeasurable[WF t] (fun c=>∫s in Icc (0:R) (t:R)∩beforeExit WL WR c,aU 8 f (WL s c,WR s c)):=by
  have a2:StronglyMeasurable[WF t] (fun c=>∫s:R,if 0<=s∧s<(min (exitTime WL WR c) (t:E)).toReal then aU 8 f (WL (max 0 (min (t:R) s)) c,WR (max 0 (min (t:R) s)) c) else 0):=by have X:∀{p:Type}[aa p] {g:p×R->R},af g->StronglyMeasurable (fun x=>∫s:R,g (x,s)):=fun hg=>hg.stronglyMeasurable.integral_prod_right';exact @X WO (WF t) _ r
  suffices hfeq:(fun c=>∫s:R,if 0<=s∧s<(min (exitTime WL WR c) (t:E)).toReal then aU 8 f (WL (max 0 (min (t:R) s)) c,WR (max 0 (min (t:R) s)) c) else 0)=(fun c=>∫s in Icc (0:R) (t:R)∩beforeExit WL WR c,aU 8 f (WL s c,WR s c)) from hfeq▸a2
  ext c
  have z:ag (Icc (0:R) (t:R)∩beforeExit WL WR c):=measurableSet_Icc.inter ((jz aI aJ).inter
    (jx measurable_id.ennreal_ofReal aI))
  rw[<-ki z];refine ky ?_
  filter_upwards[compl_mem_ae_iff.2 (lg (a:=(t:R)))] with s (o:s≠(t:R))
  have e:(min (exitTime WL WR c) (t:E)).toReal<=(t:R):=(by simpa using k1 nd (j9 _ _));have m:min (exitTime WL WR c) (t:E)≠ ⊤ :=((j9 _ _).trans_lt qk).ne
  have j:(0<=s∧s<(min (exitTime WL WR c) (t:E)).toReal)↔
    s∈Icc (0:R) (t:R)∩beforeExit WL WR c:=by
   simp only[km,ro,beforeExit,kz];constructor
   · rintro⟨d,l⟩
     refine⟨⟨d,l.le.trans e⟩,d,?_⟩
     have:=(kw (kG d l)).2 l;rw[jR m] at this;exact this.trans_le (kt _ _)
   · rintro⟨⟨d,a1⟩,_,hlt⟩
     refine⟨d,?_⟩
     have k:s<(t:R):=kX a1 o;have a0:ofReal s<min (exitTime WL WR c) (t:E):=nl hlt (by rw[<-lJ];exact(kw (kG d k)).2 k)
     have ab:0<(min (exitTime WL WR c) (t:E)).toReal:=ENNReal.toReal_pos (kG pZ a0).ne' m;rwa[<-kw ab,jR m]
  by_cases n:0<=s∧s<(min (exitTime WL WR c) (t:E)).toReal
  · rw[jC n,jF (j.1 n),j2 (n.2.le.trans e),kA n.1]
  · rw[jD n,jB (mt j.2 n)]
 exact(h1.sub h0).stronglyMeasurable.sub i
def cQ (β:K->R) (evs:ℕ->bl) (sv:R×R)(s:R):R×R:=bG (bq β s ((bd (bO sv evs) evs).filter
  fun e=> @ite Bool (e.1<=s) (ao _) true false) 0 sv)
def fR (h:R) (β:K->R) (evs:ℕ->bl) (sv:R×R):R:=sInf (insert h {s:R | 0<=s∧s<=h∧(cQ β evs sv s).1*(cQ β evs sv s).2=0})
def bx (h:R) (β:K->R) (evs:ℕ->bl) (sv:R×R):R×R:=cQ β evs sv (fR h β evs sv)
lemma d7 {h:R} (a:0<=h) (β:K->R) (evs:N->bl)(sv:R×R):0<=fR h β evs sv∧fR h β evs sv<=h:=⟨nI ⟨h,k3 h _⟩ (by rintro s (rfl | hs);exact a;exact hs.1),mu ⟨0,by rintro s (rfl | hs);exact a;exact hs.1⟩ (k3 h _)⟩
lemma iG {β:K->R} (j:Continuous β) (evs:N->bl)(sv:R×R)
  {s:R} (_:0<=s):al (cQ β evs sv) (Ici s) s:=by
 let L:=bd (bO sv evs) evs;let l:=L.filter fun e=> @ite Bool (e.1<=s) (ao _) true false;let n:=L.filter fun e=> @ite Bool (s<e.1) (ao _) true false
 have c:∃a>0,∀e∈n,s+a<e.1:=by
  suffices∀M:List cF,(∀e∈M,s<e.1)->∃a>0,∀e∈M,s+a<e.1 from
   this n fun e he=>by have:=(List.mem_filter.1 he).2;split_ifs at this;assumption
  intro M;induction M with
  | nil=>exact fun _=>⟨1,ks,by simp⟩
  | cons e tl ih=>
   intro o;obtain⟨a,c,i⟩:=ih (fun x d=>o x (lF _ d));have he:=o e kM;refine⟨min a ((e.1-s)/2),nl c (by linarith),fun x d=> ?_⟩
   rcases List.mem_cons.1 d with rfl | d
   · linarith[j9 a ((x.1-s)/2)]
   · linarith[kt a ((e.1-s)/2),i x d]
 obtain⟨a,c,f⟩:=c;set v:=bq β s l 0 sv
 have g:al (fun u:R=>bG (v.1,v.2+(β (toNNReal u)-β (toNNReal s)))) (Ici s) s:=(bZ.comp (continuous_const.prodMk (continuous_const.add
   ((j.comp m3).sub aO)))).continuousWithinAt
 refine g.congr_of_eventuallyEq ?_ (by simp[cQ,L,l,v])
 filter_upwards[Ico_mem_nhdsGE (show s<s+a by linarith)] with u ⟨hsu,m⟩
 have k:(L.filter fun e=> @ite Bool (e.1<=u) (ao _) true false)=l:=nB fun e he=>by
   by_cases b:e.1<=s
   · rw[jC (b.trans hsu),jC b]
   · have:s+a<e.1:=f e (List.mem_filter.2 ⟨he,jC (not_le.1 b)⟩)
     rw[jD (by linarith),jD b]
 simp only[cQ];change bG (bq β u (L.filter _) 0 sv)=_
 rw[k,ef]
lemma gV {u h:R} (hu:0<=u) (hh:0<=h)
  (b2:u+h<=(floor u:R)+1) {d:WO} (a1:ofReal u<exitTime WL WR d):
  let v:=(min (exitTime WL WR d) (ofReal (u+h))).toReal
  (WL v d,WR v d)=bx h (cD (toNNReal u) h d).1
   (cD (toNNReal u) h d).2 (bU u d):=by
 have g:(toNNReal u:R)=u:=jE u hu;set j:=(cD (toNNReal u) h d).1;set f:=(cD (toNNReal u) h d).2;set l:=bU u d
 have i:∀s∈Icc (0:R) h,cQ j f l s=(WL (u+s) d,WR (u+s) d):=fun s o=>by
  have bc:=iz hu o.1 (by linarith[o.2]) d
  have ab:(fun k=>bQ 0 s (f k))=fun k=>bC (u-(floor u:R)) (u+s-(floor u:R)) (d.2.2 (floor u) k):=funext fun k=>by
   have z:f k=bC (u-(floor u:R)) (u-(floor u:R)+h) (d.2.2 (floor u) k):=by
    have n:∀x:R,bC (x-(floor x:R)) (x+h-(floor x:R)) (d.2.2 (floor x) k)=bC (x-(floor x:R)) (x-(floor x:R)+h) (d.2.2 (floor x) k):=fun x=>by rw[show x+h-(floor x:R)=x-(floor x:R)+h by ring]
    exact(n (toNNReal u:R)).trans (by rw[g])
   have n:=gH (a:=u-(floor u:R)) (b:=s) (c:=h) (aC (kD hu)) o.1 o.2 (d.2.2 (floor u) k);rw[show u-(floor u:R)+s=u+s-(floor u:R) by ring] at n;exact(congrArg (bQ 0 s) z).trans n
  have q:=d5 j o.1 o.2 f (fun k e he=>by
   dsimp only[f,cD] at he;rw[g] at he;obtain⟨n,h2⟩:=cI he
   exact⟨n,by linarith⟩) (cN u d)
  have y:j=a6 u d.2.1:=by change a6 (toNNReal u:R) d.2.1=_;rw[g]
  rw[ab,y] at q;dsimp only[WL,WR,cQ];rw[bc,y,<-q]
 have hmin:(min (exitTime WL WR d) (ofReal (u+h))).toReal=u+fR h j f l:=by
  let S:Set R:=insert h {s:R | 0<=s∧s<=h∧(cQ j f l s).1*(cQ j f l s).2=0};have a2:∀t∈Icc (0:R) u,WL t d*WR t d≠0:=fun t ht m=>nk a1 ((sa (show ofReal t∈{x:E | ∃r:R,0<=r∧x=ofReal r∧WL r d*WR r d=0} from⟨t,ht.1,rfl,m⟩)).trans (jJ ht.2));refine k9 ?_ ?_
  · rw[<-sub_le_iff_le_add'];refine nI ⟨h,k3 h _⟩ ?_
    rintro s (heq_s | ⟨hs0,hsh,m⟩)
    · rw[heq_s];have:=k1 kY (j9 (exitTime WL WR d) (ofReal (u+h)))
      rw[jQ (by linarith)] at this;linarith
    · rw[i s ⟨hs0,hsh⟩] at m
      have bb:min (exitTime WL WR d) (ofReal (u+h))<=ofReal (u+s):=(kt _ _).trans (mu (OrderBot.bddBelow _) ⟨u+s,by linarith,rfl,m⟩);have:=k1 kY bb;rw[jQ (by linarith)] at this;linarith
  · have bs:min (exitTime WL WR d) (ofReal (u+h))≠ ⊤ :=((j9 _ _).trans_lt ke).ne
    rw[<-ra kf,jR bs];refine r9 ?_ (jJ (by linarith[(d7 hh j f l).2]))
    by_cases w:({x:E | ∃t:R,0<=t∧x=ofReal t∧WL t d*WR t d=0}).Nonempty
    · refine nI w ?_;rintro _ ⟨t,ht0,rfl,m⟩
      by_cases a0:t<=u
      · exact absurd m (a2 t ⟨ht0,a0⟩)
      · by_cases b1:t<=u+h
        · have p:t-u∈insert h {s:R | 0<=s∧s<=h∧(cQ j f l s).1*(cQ j f l s).2=0}:=inr ⟨by linarith,by linarith,by rw[i (t-u) ⟨by linarith,by linarith⟩,oV];exact m⟩
          have X:fR h j f l<=t-u:=mu ⟨0,by rintro x (hx | hx);rw[hx];exact hh;exact hx.1⟩ p
          exact jJ (by linarith)
        · exact jJ (by linarith[(d7 hh j f l).2])
    · unfold exitTime;rw[Set.not_nonempty_iff_eq_empty.1 w,_root_.sInf_empty];exact le_top
 dsimp only;rw[hmin,<-i _ (d7 hh j f l)];rfl
lemma dQ {h:R} (hh:0<=h):∃F:(K->R)×(N->bl)×(R×R)->R×R,af F∧∀q:(K->R)×(N->bl)×(R×R),Continuous (bS q.1)->0<=q.2.2.1->(∀ch,∀e∈a4 (q.2.1 ch),0<=e.1)->F q=bx h (bS q.1) q.2.1 q.2.2:=by
 let Q:=(K->R)×(N->bl)×(R×R);have b3:af (fun p:Q×K=>bS p.1.1 p.2):=eu aK;have z:af (fun q:Q=>q.2.1):=measurable_fst.comp aL;have bc:af (fun q:Q=>q.2.2):=measurable_snd.comp aL
 have a2:∀s:R,af (fun q:Q=>cQ (bS q.1) q.2.1 q.2.2 s):=fun s=>bn.comp (by
   intro d hE
   have:(fun q:Q=>bq (bS q.1) s
     ((bd (bO q.2.2 q.2.1) q.2.1).filter
      fun e=> @ite Bool (e.1<=s) (ao _) true false) 0 q.2.2) ⁻¹' d=
     ⋃C:N,{q | bO q.2.2 q.2.1=C}∩(fun q:Q=>bq (bS q.1) s ((bd C q.2.1).filter
       fun e=> @ite Bool (e.1<=s) (ao _) true false) 0 q.2.2) ⁻¹' d:=by
    ext;simp
   rw[this];exact jT fun C=>(jv (eD.comp (bc.prodMk z)) aI).inter
     ((ey (C:=C) b3 (hFn:=fun _=>s) aI
      (j4 (jz (measurable_fst.comp aL) aI)
       aI aI) z bc) hE))
 let m:R->Q->Prop:=fun a q=>(cQ (bS q.1) q.2.1 q.2.2 a).1*(cQ (bS q.1) q.2.1 q.2.2 a).2=0∨eG (bS q.1) a ((bd (bO q.2.2 q.2.1) q.2.1).filter
    fun e=> @ite Bool (e.1<=a) (ao _) true false) 0 q.2.2=true
 have ab:∀a:R,ag {q:Q | m a q}:=fun a=>(jv ((measurable_fst.comp (a2 a)).mul (measurable_snd.comp (a2 a)))
   aI).union
  (jv (fq (r:=a) b3
   (j4 (jz (measurable_fst.comp aL) aI)
    aI aI) z bc) aI)
 let g:Q->R:=fun q=>sInf (insert h {c:R | ∃a:ℚ,0<=(a:R)∧(a:R)<=h∧c=(a:R)∧m (a:R) q});have l:∀q,0<=g q∧g q<=h:=fun q=>⟨nI ⟨h,k3 h _⟩ (by rintro c (rfl | ⟨a,i,_,rfl,_⟩);exact hh;exact i),mu ⟨0,by rintro c (rfl | ⟨a,i,_,rfl,_⟩);exact hh;exact i⟩ (k3 h _)⟩
 have o:∀q:Q,Continuous (bS q.1)->0<=q.2.2.1->(∀ch,∀e∈a4 (q.2.1 ch),0<=e.1)->g q=fR h (bS q.1) q.2.1 q.2.2:=by
  intro q v a0 a1
  have b2:∀a∈Icc (0:R) h,m a q↔
    ∃s∈Icc 0 a,(cQ (bS q.1) q.2.1 q.2.2 s).1*(cQ (bS q.1) q.2.1 q.2.2 s).2=0:=fun a ha=>by
   have cd:((bd (bO q.2.2 q.2.1) q.2.1).filter
     fun e=> @ite Bool (e.1<=a) (ao _) true false).Pairwise dY:=
    (b9 _).filter _
   have hb:∀e∈(bd (bO q.2.2 q.2.1) q.2.1).filter
     (fun e=> @ite Bool (e.1<=a) (ao _) true false),0<=e.1∧e.1<=a:=
    fun e he=>by
     obtain⟨h1,h2⟩:=List.mem_filter.1 he;split_ifs at h2
     exact⟨a1 e.2.1 _ (cr.1 h1).2,by assumption⟩
   simp only[m,g7 v a _ 0 a0,ip _ a _ 0 ha.1 cd hb]
   have b4:∀s≤a,∀L:List cF,((L.filter fun e=> @ite Bool (e.1<=a) (ao _) true false).filter
      fun e=> @ite Bool (e.1<=s) (ao _) true false)=
     L.filter fun e=> @ite Bool (e.1<=s) (ao _) true false:=fun s n L=>by
    rw[List.filter_filter];exact nB fun e _=>by by_cases h1:e.1<=s<;>simp[h1,show e.1<=s->e.1<=a from fun h2=>h2.trans n]
   constructor
   · rintro(h0 | ⟨s,hs,h0⟩)
     · exact⟨a,⟨ha.1,ka⟩,h0⟩
     · exact⟨s,⟨hs.1,hs.2.le⟩,by simpa only[cQ,b4 s hs.2.le] using h0⟩
   · rintro⟨s,⟨t,n⟩,h0⟩
     rcases j7 n with rfl | hlt
     · exact inl h0
     · exact inr ⟨s,⟨t,hlt⟩,by simpa only[cQ,b4 s hlt.le] using h0⟩
  refine k9 (nI ⟨h,k3 h _⟩ ?_) (nI ⟨h,k3 h _⟩ ?_)
  · rintro s (hse | ⟨t,hsh,h0⟩)
    · rw[hse];exact(l q).2
    · rcases j7 hsh with hse | hlt
      · rw[hse];exact(l q).2
      · refine le_of_forall_pos_le_add fun ε cf=> ?_
        obtain⟨a,n,bs⟩:=exists_rat_btwn (nl hlt (lt_add_of_pos_right s cf));have i:0<=(a:R):=t.trans n.le;have X:(a:R)<=h:=bs.le.trans (kt _ _)
        have h1:g q<=(a:R):=mu ⟨0,by rintro x (hx | ⟨b,hb,_,rfl,_⟩);rw[hx];exact hh;exact hb⟩
         (inr ⟨a,i,X,rfl,(b2 (a:R) ⟨i,X⟩).2 ⟨s,⟨t,n.le⟩,h0⟩⟩)
        exact h1.trans (bs.le.trans (j9 _ _))
  · rintro c (hc | ⟨a,i,X,rfl,ha⟩)
    · rw[hc];exact(d7 hh _ _ _).2
    · obtain⟨s,⟨t,n⟩,h0⟩:=(b2 (a:R) ⟨i,X⟩).1 ha
      have h1:fR h (bS q.1) q.2.1 q.2.2<=s:=mu ⟨0,by rintro x (hx | hx);rw[hx];exact hh;exact hx.1⟩
       (inr ⟨t,n.trans X,h0⟩)
      exact h1.trans n
 have y:af g:=qN fun c=>by
  by_cases b1:c<=h
  · have:g ⁻¹' Iio c=⋃(a:ℚ) (_:0<=(a:R)∧(a:R)<c),{q | m (a:R) q}:=by
     ext q;simp only[jP,rp,mK,exists_prop]
     have u:=csInf_lt_iff (a:=c) (s:=insert h {x:R | ∃a:ℚ,0<=(a:R)∧(a:R)<=h∧x=(a:R)∧m (a:R) q})
      ⟨0,by rintro x (hx | ⟨b,hb,_,rfl,_⟩);rw[hx];exact hh;exact hb⟩ ⟨h,k3 h _⟩
     change g q<c↔_;rw[u];constructor
     · rintro⟨x,hx | ⟨a,i,_,rfl,ha⟩,hxc⟩
       · linarith[show x=h from hx]
       · exact⟨a,⟨i,hxc⟩,ha⟩
     · exact fun⟨a,⟨i,hac⟩,ha⟩=>⟨(a:R),inr ⟨a,i,hac.le.trans b1,rfl,ha⟩,hac⟩
    rw[this];exact jT fun a=>jT fun _=>ab (a:R)
  · convert jW;ext q
    simp only[jP,rp,lQ,iff_true];exact(l q).2.trans_lt (not_le.1 b1)
 let f:N->Q->R×R:=fun k q=>cQ (bS q.1) q.2.1 q.2.2 (c7 h k (g q))
 have w:∀k,af (f k):=fun k=>by
  intro d hE;have:f k ⁻¹' d=({q | h<=g q}∩(fun q=>cQ (bS q.1) q.2.1 q.2.2 h) ⁻¹' d)∪⋃j:N,({q | g q<h}∩{q | floor (g q*(2^k:R))=j})∩(fun q=>cQ (bS q.1) q.2.1 q.2.2 (min h (((j:R)+1)/(2^k:R)))) ⁻¹' d:=by ext q;simp only[jP,f,c7,nM,km,mK,kz];by_cases hc:h<=g q<;>simp[hc,not_lt.2,not_le.1]
  rw[this];exact((jz aI y).inter (a2 h hE)).union
   (jT fun j=>((jx y aI).inter
    (jv (av (y.mul_const _)) aI)).inter (a2 _ hE))
 have bb:af (EReal.toReal:EReal->R):=measurable_of_Ioi fun r=>by
  by_cases hr:0<=r
  · convert kL (a:=(r:EReal)) (b:= ⊤);ext x;cases x<;>simp[hr]
  · have:EReal.toReal ⁻¹' Ioi r=Ioo (r:EReal) ⊤ ∪{⊥,⊤}:=by
     ext x;cases x<;>simp[show r<0 from not_le.1 hr]
    rw[this];exact measurableSet_Ioo.union ((kq _).union (kq _))
 refine⟨fun q=>((Filter.limsup (fun k=>((f k q).1:EReal)) atTop).toReal,(Filter.limsup (fun k=>((f k q).2:EReal)) atTop).toReal),(bb.comp (Measurable.limsup fun k=>measurable_coe_real_ereal.comp (measurable_fst.comp (w k)))).prodMk
   (bb.comp (Measurable.limsup fun k=>measurable_coe_real_ereal.comp (measurable_snd.comp (w k)))),
  fun q v a0 a1=> ?_⟩
 have b5:=fA (l q).1 (l q).2;rw[o q v a0 a1] at b5;have ht:Tendsto (fun k=>f k q) atTop (𝓝 (bx h (bS q.1) q.2.1 q.2.2)):=(iG v q.2.1 q.2.2 (d7 hh (bS q.1) q.2.1 q.2.2).1).tendsto.comp (by simpa only[o q v a0 a1] using(fA (l q).1 (l q).2).2);have h1:=(continuous_coe_real_ereal.continuousAt.tendsto.comp (ar ht)).limsup_eq;have h2:=(continuous_coe_real_ereal.continuousAt.tendsto.comp (au ht)).limsup_eq
 change((Filter.limsup (fun k=>((f k q).1:EReal)) atTop).toReal,(Filter.limsup (fun k=>((f k q).2:EReal)) atTop).toReal)=_
 dsimp only[comp_def] at h1 h2;rw[h1,h2];simp
def dK (f:R×R->R)(h l r:R):R:=∫q:dT×(ℕ->bi),(f (bx h (a6 0 q.1) (fun a=>a5 0 h (q.2 a)) (l+r,l))-f (l,r))
  ∂(c3.prod aZ)
lemma fr {h:R} (g:0<=h) {l r:R} (i:0<=l+r):ak (fun q:dT×(N->bi)=>bx h (a6 0 q.1) (fun ch=>a5 0 h (q.2 ch)) (l+r,l))
   (c3.prod aZ):=by
 obtain⟨F,f,d⟩:=dQ g
 refine(f.comp (((bw 0).comp aK).prodMk
  ((aN _ fun ch=>(a3 0 h).comp
   ((aM (a:=ch)).comp aL)).prodMk (aI (a:=(l+r,l)))))).aemeasurable.congr
  (aH _ fun q=> ?_)
 have b:bS (a6 0 q.1)=a6 0 q.1:=bT (bk 0 q.1)
 have c:=d (a6 0 q.1,(fun ch=>a5 0 h (q.2 ch),(l+r,l)))
  (b.symm▸bk 0 q.1) i
  (fun ch e he=>(bv he).1.le)
 rw[b] at c;exact c
lemma eV {f:R×R->R} (m:Continuous f) {h:R} (n:0<=h):af (fun a:R×R=>if 0<=a.1+a.2 then dK f h a.1 a.2 else 0):=by
 have:=bj;obtain⟨F,k,l⟩:=dQ n
 let g:(R×R)×(dT×(N->bi))->R:=fun x=>if 0<=x.1.1+x.1.2 then
   f (F (a6 0 x.2.1,(fun b=>a5 0 h (x.2.2 b),(x.1.1+x.1.2,x.1.1))))-f x.1
  else 0
 have i:af g:=j4
  (jz aI ((measurable_fst.comp aK).add (measurable_snd.comp aK)))
  ((m.measurable.comp (k.comp (((bw 0).comp (measurable_fst.comp aL)).prodMk
   ((aN _ fun b=>(a3 0 h).comp ((aM b).comp (measurable_snd.comp aL))).prodMk
    (((measurable_fst.comp aK).add (measurable_snd.comp aK)).prodMk (measurable_fst.comp aK)))))).sub
   (m.measurable.comp aK)) aI
 have d:StronglyMeasurable (fun a:R×R=>∫q,g (a,q)∂c3.prod aZ):=i.stronglyMeasurable.integral_prod_right'
 suffices(fun a:R×R=>if 0<=a.1+a.2 then dK f h a.1 a.2 else 0)=fun a=>∫q,g (a,q)∂c3.prod aZ from this▸d.measurable
 symm;ext a;by_cases j:0<=a.1+a.2
 · rw[jC j];exact ky (aH _ fun q=>by
    have c:bS (a6 0 q.1)=a6 0 q.1:=bT (bk 0 q.1)
    have:=l (a6 0 q.1,(fun b=>a5 0 h (q.2 b),(a.1+a.2,a.1)))
     (c.symm▸bk 0 q.1) j (fun b e he=>(bv he).1.le)
    simp only[g,jC j];rw[this,c])
 · simp[g,j]
lemma g8 {f:R×R->R} (hf:aV f) {h:R} (_:0<=h)
  (F:(K->R)×(N->bl)×(R×R)->R×R) (hg:af F)
  (hk:∀q:(K->R)×(N->bl)×(R×R),Continuous (bS q.1)->0<=q.2.2.1->(∀ch,∀e∈a4 (q.2.1 ch),0<=e.1)->F q=bx h (bS q.1) q.2.1 q.2.2)
  {sv:R×R} (hS:0<=sv.1) (hl:0<(bG sv).1) (hr:0<(bG sv).2):
  ∫fg,(f (F (fg.1,(fg.2,sv)))-f (bG sv))∂(fD h)=dK f h (bG sv).1 (bG sv).2:=by
 have:=bj;set l:=(bG sv).1;set r:=(bG sv).2;have fa:sv.1=l+r:=by dsimp[l,r,bG];ring
 have bc:∀z d s,cQ z d (a8 sv) s=cQ z d sv s:=fun z d s=>by
  have b4:bO (a8 sv) d=bO sv d:=by simp only[bO,show(a8 sv).1=sv.1 by unfold a8;split_ifs with h;linarith;rfl]
  dsimp only[cQ];have hC:0<=(a8 sv).1:=by unfold a8;split_ifs<;>linarith
  rw[b4,<-en (dZ _ _ _ _ hC).1,fl _ _ _ _ hS,en (dZ _ _ _ _ hS).1]
 have e3:∀z d,bx h z d (a8 sv)=bx h z d sv:=fun z d=>by simp only[bx,fR,bc]
 let w:R×R->R×R:=fun p=>(p.1,2*p.1-p.2);let t:Ev->Ev:=fun e=>(e.1,(e.2.1,!e.2.2));let o:bl->bl:=fun s=>⟨s.1,fun i=>t (s.2 i)⟩;let n:bi->bi:=fun c=>(c.1,fun j=>t (c.2 j));have b1:∀{S:R},0<=S->∀v,dw S (2*S-v)=dw S v:=fun e1 v=>jb e1 v;have ab:∀{p:R×R},0<=p.1->bG (w p)=bG p:=fun {p} hp=>by ext<;>dsimp[bG,w]<;>rw[b1 hp]
 have a1:∀a b c,cm a b (!c)=w (cm a b c):=fun a b c=>by cases c<;>exact n8 rfl (by dsimp[cm,w];ring)
 have dl:∀ch (m:dp) {p:R×R},0<=p.1->a7 ch (m.1,!m.2) (w p)=w (a7 ch m p):=fun ch m {p} hp=>by
  rcases ch with _ | _ | k
  · simp only[a7,ab hp,a1]
  · simp only[a7,ab hp,a1]
  · simp only[a7,ab hp];split_ifs<;>simp only[a1]
 have cd:∀z s (L:List cF) a0 {p:R×R},0<=p.1->bq (-z) s (L.map fun e=>(e.1,e.2.1,(e.2.2.1,!e.2.2.2))) a0 (w p)=w (bq z s L a0 p):=fun z s L=>by
  induction L with
  | nil=>intro a0 p _;exact n8 (by simp[bq,w]) (by simp[bq,w];ring)
  | cons e tl ih=>
   rcases e with⟨u,ch,m⟩;intro a0 p hp;simp only[kR,bq];have hG:((w p).1,(w p).2+((-z) (toNNReal u)-(-z) (toNNReal a0)))=w (p.1,p.2+(z (toNNReal u)-z (toNNReal a0))):=by exact n8 rfl (by dsimp[w];ring)
   have hw:0<=(p.1,p.2+(z (toNNReal u)-z (toNNReal a0))).1:=hp;rw[hG,dl ch m hw];exact ih u (cy hw).1
 have c0:∀C d,(∀ch,((a4 (d ch)).map Prod.fst).Nodup)->bd C (fun ch=>o (d ch))=(bd C d).map fun e=>(e.1,e.2.1,(e.2.2.1,!e.2.2.2)):=fun C d f2=>by
  have hz:∀s,a4 (o s)=(a4 s).map t:=fun s=>List.ext_getElem (by simp[a4,o]) (fun i _ _=>by simp[a4,o]);let b3:cF->cF:=fun e=>(e.1,e.2.1,(e.2.2.1,!e.2.2.2))
  have hN:((bd C d).map b3).Pairwise dY:=by
   refine List.pairwise_map.2 ?_
   have h0:=b9 ((List.range C).flatMap fun ch=>(a4 (d ch)).map fun e=>(e.1,ch,e.2))
   have e2:(((List.range C).flatMap fun ch=>(a4 (d ch)).map fun e=>(e.1,ch,e.2)).map fun e:cF=>(e.1,e.2.1)).Nodup:=by
    rw[qV,List.nodup_flatMap];refine⟨fun ch _=>by simpa[List.map_map,comp_def] using(f2 ch).map (fun x y (h:(x,ch)=(y,ch))=>(Prod.mk.inj h).1),?_⟩
    refine List.nodup_range.imp fun {c1 c2} hne=>List.disjoint_left.2 fun p X h2=> ?_
    simp only[my,comp_def,r0] at X h2;rcases X with⟨_,_,rfl⟩;rcases h2 with⟨_,_,he⟩;exact hne (Prod.mk.inj he).2.symm
   have hx:((bd C d).map fun e:cF=>(e.1,e.2.1)).Nodup:=((cn _).map _).nodup_iff.2 e2;clear e2;have cf:(bd C d).Pairwise (fun a b:cF=>(a.1,a.2.1)≠(b.1,b.2.1)):=List.pairwise_map.1 hx
   exact(h0.and cf).imp fun {a b} ⟨hab,hne⟩=>by
    rcases hab with X | ⟨X,h2 | ⟨h2,_⟩⟩
    · exact inl X
    · exact inr ⟨X,inl h2⟩
    · exact absurd (show(a.1,a.2.1)=(b.1,b.2.1) from n8 X h2) hne
  have f3:((List.range C).flatMap fun ch=>(a4 (o (d ch))).map fun e=>(e.1,ch,e.2)).Perm
    ((bd C d).map b3):=by
   have gd:((List.range C).flatMap fun ch=>(a4 (o (d ch))).map fun e=>(e.1,ch,e.2))=((List.range C).flatMap fun ch=>(a4 (d ch)).map fun e=>(e.1,ch,e.2)).map b3:=by
    rw[qV];refine List.flatMap_congr fun ch=> ?_
    simp[hz,List.map_map,comp_def,t,b3]
   rw[gd];exact((cn _).map b3).symm
  exact cB f3 hN
 have b2:∀z d,(∀ch,((a4 (d ch)).map Prod.fst).Nodup)->bx h (-z) (fun ch=>o (d ch)) (l+r,2*(l+r)-l)=bx h z d (l+r,l):=fun z d f2=>by
  have e1:0<=l+r:=by linarith
  have b4:bO (w (l+r,l)) (fun ch=>o (d ch))=bO (l+r,l) d:=by
   have hD:eb (fun ch=>o (d ch))=eb d:=by
    have X:∀s,a4 (o s)=(a4 s).map t:=fun s=>by ext i:1;simp[a4,o]
    simp[eb,X,List.map_map,comp_def,t]
   simp[bO,w,hD]
  have hp:∀s,cQ (-z) (fun ch=>o (d ch)) (w (l+r,l)) s=cQ z d (l+r,l) s:=fun s=>by
   dsimp only[cQ];rw[b4,c0 _ _ f2]
   have f1:∀L:List cF,((L.map fun e=>(e.1,e.2.1,(e.2.2.1,!e.2.2.2))).filter
     fun e=> @ite Bool (e.1<=s) (ao _) true false)=
     (L.filter fun e=> @ite Bool (e.1<=s) (ao _) true false).map
      fun e=>(e.1,e.2.1,(e.2.2.1,!e.2.2.2)):=fun L=>by
    induction L with
    | nil=>rfl
    | cons a tl ih=>
     by_cases X:a.1<=s
     · rw[kR,j1,j1,jC (jC X),jC (jC X),kR,ih]
     · rw[kR,j1,j1,jD (by simp[if_neg X]),jD (by simp[if_neg X]),ih]
   rw[f1,cd z s _ 0 e1,ab (dZ _ _ _ _ e1).1]
  change bx h (-z) _ (w (l+r,l))=_;simp only[bx,fR,hp]
 have hB:af (fun q:dT×(N->bi)=>(a6 0 q.1,fun ch=>a5 0 h (q.2 ch))):=((bw 0).comp aK).prodMk
   (aN _ fun ch=>(a3 0 h).comp ((aM ch).comp aL))
 have ho:fD h=(c3.prod aZ).map
   (fun q:dT×(N->bi)=>(a6 0 q.1,fun ch=>a5 0 h (q.2 ch))):=
  jH c3 aZ (bw 0)
   (aN _ fun ch=>(a3 0 h).comp (aM ch))
 have bb:∀(p:R×R),0<=p.1->(∀z d,bx h z d p=bx h z d sv)->∫fg,(f (F (fg.1,(fg.2,sv)))-f (l,r))∂(fD h)=∫q:dT×(N->bi),(f (bx h (a6 0 q.1) (fun ch=>a5 0 h (q.2 ch)) p)-f (l,r))
    ∂(c3.prod aZ):=fun p _ hI=>by
  let G:(K->R)×(N->bl)->R:=fun fg=>f (F (fg.1,(fg.2,sv)))-f (l,r)
  have hK:af G:=(hf.1.continuous.measurable.comp
   (hg.comp (ad (measurable_snd.prodMk aI)))).sub aI
  rw[ho,kQ hB.aemeasurable hK.aestronglyMeasurable];refine ky (aH _ fun q=> ?_)
  have cl:bS (a6 0 q.1)=a6 0 q.1:=bT (bk 0 q.1)
  have:=hk (a6 0 q.1,(fun ch=>a5 0 h (q.2 ch),sv))
   (cl.symm▸bk 0 q.1) hS (fun ch e he=>(bv he).1.le)
  dsimp only[G,comp_apply];rw[this,cl,hI]
 have ft:0<sv.1:=by linarith
 have ej:a8 sv=(l+r,l)∨a8 sv=(l+r,2*(l+r)-l):=by
  have ga:(a8 sv).1=sv.1:=(by simp[a8,not_le.2 ft]);set y:=(a8 sv).2
  have hy:0<=y∧y<2*sv.1:=by
   have gu:0<2*sv.1:=(by linarith);dsimp[y,a8];rw[jD (not_le.2 ft)];dsimp
   exact⟨by nlinarith[nJ (sv.2/(2*sv.1)),div_mul_cancel₀ sv.2 gu.ne'],
      by nlinarith[lU (sv.2/(2*sv.1)),div_mul_cancel₀ sv.2 gu.ne']⟩
  have hfl:dw sv.1 y=l:=by have:=congrArg Prod.fst (en hS);dsimp[bG] at this;rwa[ga] at this
  unfold dw at hfl;rw[jD (not_le.2 ft)] at hfl;have hT:Int.floor (y/(2*sv.1))=0:=Int.floor_eq_iff.2 ⟨by simpa using pD hy.1 (by linarith:0<=2*sv.1),by simpa using(ov (by linarith:0<2*sv.1)).2 hy.2⟩;simp only[hT,oy,kW,kv] at hfl;by_cases hh:y<=sv.1
  · rw[jC hh] at hfl;left;exact n8 (ga.trans fa) hfl
  · rw[jD hh] at hfl;right;exact n8 (ga.trans fa) (by linarith)
 rcases ej with he | he
 · exact bb (l+r,l) (by linarith) fun z d=>he▸e3 z d
 · rw[bb (l+r,2*(l+r)-l) (by linarith) fun z d=>he▸e3 z d]
   have ei:aZ.map (fun cs ch=>n (cs ch))=aZ:=by
    have fn:cx.map Bool.not=cx:=by ext A _;simp only[jt (j8 _) (rB),cx,jY,Measure.add_apply,nF _ (rB)];by_cases ht:true∈A<;>by_cases hA:false∈A<;>simp[ht,hA,add_comm]
    have hF:bo.map (fun m:dp=>(m.1,!m.2))=bo:=by have X:=(jH bF cx aJ (j8 Bool.not)).symm;rw[kk,fn] at X;exact X
    have b5:af (fun m:dp=>(m.1,!m.2)):=ad ((j8 Bool.not).comp aL);have hE:cE.map t=cE:=by have X:=(jH bF bo aJ b5).symm;rw[kk,hF] at X;exact X
    have a2:af t:=ad (b5.comp aL);have hX:(aT fun _:N=>cE).map (fun x j=>t (x j))=aT fun _:N=>cE:=fU a2 hE
    have hU:(bD 8).map n=bD 8:=by
     have X:=(jH (poissonMeasure 8) (aT fun _:N=>cE)
      (f:=id) (g:=fun x j=>t (x j))
      aJ (aN _ fun j=>a2.comp (aM j))).symm
     rw[kk,hX] at X;exact X
    have d0:af n:=ad
     (aN _ fun j=>a2.comp ((aM j).comp aL))
    exact fU d0 hU
   have dr:=ep
   have bs:∀(c:bi),(∀i j,i≠j->(c.2 i).1≠(c.2 j).1)->((a4 (a5 0 h c)).map Prod.fst).Nodup:=fun c fE=>by
    unfold a5 b8;rw[bh];refine(((bJ _).map Prod.fst).nodup_iff.2 ?_)
    have hZ:∀M:List (Fin c.1),M.Nodup->((M.filterMap fun i=> @ite (Option Ev) (c.2 i.1∈{e:Ev | 0<e.1∧e.1<=h}) (ao _) (some (c.2 i.1)) none).map Prod.fst).Nodup:=fun M=>by
     induction M with
     | nil=>simp
     | cons a tl ih=>
      intro hM;obtain⟨ha,hi⟩:=List.nodup_cons.1 hM;by_cases hm:c.2 a.1∈{e:Ev | 0<e.1∧e.1<=h}
      · simp only[li,jC hm,kR,List.nodup_cons]
        refine⟨fun hu=> ?_,ih hi⟩
        rcases List.mem_map.1 hu with⟨e,he,gd⟩;rcases List.mem_filterMap.1 he with⟨b,hb,fs⟩;split_ifs at fs;simp only[Option.some.injEq] at fs;exact fE b.1 a.1 (fun h=>ha (rY h▸hb)) (by rw[fs,gd])
      · simp only[li,jD hm];exact ih hi
    exact hZ _ (oK c.1)
   have e0:∀c,(∀i j,i≠j->(c.2 i).1≠(c.2 j).1)->a5 0 h (n c)=o (a5 0 h c):=fun c fE=>by
    have hs:∀L:List Ev,(L.map Prod.fst).Nodup->cc (L.map t)=(cc L).map t:=fun L hL=>by
     have cf:(cc L).Pairwise (fun a b:Ev=>a.1≠b.1):=List.pairwise_map.1 (((bJ L).map Prod.fst).nodup_iff.2 hL);have hv:((cc L).map t).Pairwise eN:=List.pairwise_map.2 (((ct L).and cf).imp fun {a b} ⟨hab,hne⟩=>inl (hab.elim id fun h=>absurd h.1 hne))
     exact((bJ (L.map t)).trans ((bJ L).map t).symm).eq_of_pairwise
      (fun {x y} _ _ hxy hyx=>by
       rcases hxy with X | ⟨X,h2 | ⟨h2,h3⟩⟩<;>rcases hyx with g1 | ⟨g1,g2 | ⟨g2,g3⟩⟩<;>try linarith
       have hb:x.2.2=y.2.2:=by revert h3 g3;cases x.2.2<;>cases y.2.2<;>simp
       exact n8 X (n8 h2 hb))
      (ct _) hv
    have f1:∀M:List (Fin c.1),(M.filterMap fun i=> @ite (Option Ev) (t (c.2 i.1)∈{e:Ev | 0<e.1∧e.1<=h}) (ao _)
       (some (t (c.2 i.1))) none)=
      (M.filterMap fun i=> @ite (Option Ev) (c.2 i.1∈{e:Ev | 0<e.1∧e.1<=h})
       (ao _) (some (c.2 i.1)) none).map t:=fun M=>by
     induction M with
     | nil=>rfl
     | cons i tl ih=>
      have fk:t (c.2 i.1)∈{e:Ev | 0<e.1∧e.1<=h}↔c.2 i.1∈{e:Ev | 0<e.1∧e.1<=h}:=Iff.rfl;by_cases hm:c.2 i.1∈{e:Ev | 0<e.1∧e.1<=h}
      · simp only[li,jC (fk.2 hm),jC hm,kR,ih]
      · simp only[li,jD (mt fk.1 hm),jD hm,ih]
    have hR:∀L:List Ev,bM (L.map t)=o (bM L):=fun L=>by dsimp only[bM,o];exact p4 (pI _) ((Fin.heq_fun_iff (pI _)).2 fun i=>by simp)
    have hd:(((finRange c.1).filterMap fun i=> @ite (Option Ev) (c.2 i.1∈{e:Ev | 0<e.1∧e.1<=h}) (ao _) (some (c.2 i.1)) none).map Prod.fst).Nodup:=by have:=bs c fE;unfold a5 b8 at this;rw[bh] at this;exact((bJ _).map Prod.fst).nodup_iff.1 this
    unfold a5 b8;dsimp only[n];rw[f1,hs _ hd,hR]
   let H:(K->R)×(N->bi)->R:=fun p=>f (F (p.1,(fun ch=>a5 0 h (p.2 ch),(l+r,2*(l+r)-l))))-f (l,r)
   have hn:af H:=(hf.1.continuous.measurable.comp (hg.comp
    (ad ((aN _ fun ch=>(a3 0 h).comp
     ((aM ch).comp aL)).prodMk aI)))).sub aI
   have fc:∀(z:K->R),Continuous z->∀cs:N->bi,H (z,cs)=f (bx h z (fun ch=>a5 0 h (cs ch)) (l+r,2*(l+r)-l))-f (l,r):=fun z gT cs=>by
     have cl:bS z=z:=bT gT
     have:=hk (z,(fun ch=>a5 0 h (cs ch),(l+r,2*(l+r)-l)))
      (cl.symm▸gT) (by linarith) (fun ch e he=>(bv he).1.le)
     simp only[H];rw[this,cl]
   have hV:(c3.map (fun b=> -a6 0 b)).prod (aZ.map (fun cs ch=>n (cs ch)))=(c3.map (a6 0)).prod aZ:=congrArg₂ Measure.prod iQ ei;have hO:af (fun q:dT×(N->bi)=>(a6 0 q.1,q.2)):=((bw 0).comp aK).prodMk aL
   have hJ:af (fun q:dT×(N->bi)=>(-a6 0 q.1,fun ch=>n (q.2 ch))):=((aN _ fun s=>((aM s).comp (bw 0)).neg).comp
     aK).prodMk
    (aN _ fun ch=>by
     have hc:af (fun q:dT×(N->bi)=>q.2 ch):=(aM ch).comp aL
     exact(measurable_fst.comp hc).prodMk (aN _ fun j=>by
      have hj:af (fun q:dT×(N->bi)=>(q.2 ch).2 j):=(aM j).comp (measurable_snd.comp hc)
      exact(measurable_fst.comp hj).prodMk (((measurable_fst.comp aL).comp hj).prodMk
       ((j8 Bool.not).comp ((measurable_snd.comp aL).comp hj)))))
   calc ∫q:dT×(N->bi),(f (bx h (a6 0 q.1) (fun ch=>a5 0 h (q.2 ch))
           (l+r,2*(l+r)-l))-f (l,r))∂(c3.prod aZ)
       =∫q,H (a6 0 q.1,q.2)∂(c3.prod aZ):=ky (aH _ fun q=>(fc _ (bk 0 q.1) q.2).symm)
     _=∫p,H p∂((c3.map (a6 0)).prod aZ):=by
           have gm:(c3.map (a6 0)).prod aZ=(c3.prod aZ).map (fun q=>(a6 0 q.1,q.2)):=by have h0:=jH c3 aZ (f:=a6 0) (g:=id) (bw 0) aJ;rw[kk] at h0;exact h0
           rw[gm,kQ hO.aemeasurable hn.aestronglyMeasurable]
     _=∫p,H p∂((c3.map (fun b=> -a6 0 b)).prod (aZ.map fun cs ch=>n (cs ch))):=by rw[hV]
     _=∫q,H (-a6 0 q.1,fun ch=>n (q.2 ch))∂(c3.prod aZ):=by
           have fm:af (fun cs:N->bi=>fun ch=>n (cs ch)):=aN _ fun ch=>by
               have hc:af (fun cs:N->bi=>cs ch):=aM ch
               exact(measurable_fst.comp hc).prodMk (aN _ fun j=>by
                 have hj:af (fun cs:N->bi=>(cs ch).2 j):=(aM j).comp (measurable_snd.comp hc)
                 exact(measurable_fst.comp hj).prodMk (((measurable_fst.comp aL).comp hj).prodMk
                   ((j8 Bool.not).comp ((measurable_snd.comp aL).comp hj))))
           have gm:(c3.map (fun b=> -a6 0 b)).prod (aZ.map fun cs ch=>n (cs ch))=(c3.prod aZ).map (fun q=>(-a6 0 q.1,fun ch=>n (q.2 ch))):=(jH c3 aZ (f:=fun b=> -a6 0 b) (g:=fun cs ch=>n (cs ch))
               (aN _ fun s=>((aM s).comp (bw 0)).neg) fm)
           rw[gm,kQ hJ.aemeasurable hn.aestronglyMeasurable]
     _=dK f h l r:=ky ((Measure.quasiMeasurePreserving_snd.ae dr).mono fun q hq=>by
           dsimp only;rw[fc (-a6 0 q.1) (bk 0 q.1).neg (fun ch=>n (q.2 ch)),show(fun ch=>a5 0 h (n (q.2 ch)))=fun ch=>o (a5 0 h (q.2 ch)) from funext fun ch=>e0 _ (hq ch),b2 _ _ fun ch=>bs _ (hq ch)])
lemma ie {f:R×R->R} (s:ContDiff R 2 f) {b:R}
  (h2:∀p,‖fderiv R (fderiv R f) p‖<=b) (l r:R):
  let g:R->R:=fun z=>f (l+z,r-z)
  ContDiff R 2 g∧(∀z,|deriv (deriv g) z| <=b)∧deriv (deriv g) 0=deriv (fun x=>deriv (fun q=>f (q,r)) x) l -
    2*deriv (fun x=>deriv (fun y=>f (x,y)) r) l+
    deriv (fun y=>deriv (fun k=>f (l,k)) y) r:=by
 intro g;have o:ContDiff R 2 (fun z:R=>(l+z,r-z)):=by fun_prop
 have hg:ContDiff R 2 g:=s.comp o;have i:am f:=s.differentiable (by norm_num);have d:am (fderiv R f):=(contDiff_succ_iff_fderiv.1 s).2.2.differentiable mW;let v:R×R:=(1,-1);let c:R×R:=(1,0);let a:R×R:=(0,1);have t:deriv g=fun z=>fderiv R f (l+z,r-z) v:=funext fun z=>by have hp:HasDerivAt (fun u:R=>(l+u,r-u)) v z:=(by simpa[v] using((jX z).const_add l).prodMk ((kH z r).sub (jX z)));exact((i (l+z,r-z)).hasFDerivAt.comp_hasDerivAt z hp).deriv
 have e:∀z,deriv (deriv g) z=fderiv R (fderiv R f) (l+z,r-z) v v:=fun z=>by rw[t];have hp:HasDerivAt (fun u:R=>(l+u,r-u)) v z:=(by simpa[v] using((jX z).const_add l).prodMk ((kH z r).sub (jX z)));exact(((ax v).hasFDerivAt.comp _ (d (l+z,r-z)).hasFDerivAt).comp_hasDerivAt z hp).deriv
 have a0:‖v‖=1:=by simp[v,Prod.norm_def]
 refine⟨hg,fun z=> ?_,?_⟩
 · rw[e z,<-js]
   calc ‖fderiv R (fderiv R f) (l+z,r-z) v v‖
       <=‖fderiv R (fderiv R f) (l+z,r-z) v‖*‖v‖:=na _ _
     _<=‖fderiv R (fderiv R f) (l+z,r-z)‖*‖v‖*‖v‖:=
         j5 (na _ _) (lG _)
     _<=b:=by rw[a0,kJ,kJ];exact h2 _
 · rw[e 0,lb,kv]
   have a2:∀x,deriv (fun q=>f (q,r)) x=fderiv R f (x,r) c:=fun x=>by exact((i (x,r)).hasFDerivAt.comp_hasDerivAt x ((jX x).prodMk (kH x r))).deriv
   have j:∀x y,deriv (fun k=>f (x,k)) y=fderiv R f (x,y) a:=fun x y=>by exact((i (x,y)).hasFDerivAt.comp_hasDerivAt y ((kH y x).prodMk (jX y))).deriv
   have X:deriv (fun x=>deriv (fun q=>f (q,r)) x) l=fderiv R (fderiv R f) (l,r) c c:=by
    simp_rw[a2]
    exact(((ax c).hasFDerivAt.comp _ (d (l,r)).hasFDerivAt).comp_hasDerivAt l
     ((jX l).prodMk (kH l r))).deriv
   have ab:deriv (fun x=>deriv (fun y=>f (x,y)) r) l=fderiv R (fderiv R f) (l,r) c a:=by
    simp_rw[j _ r]
    exact(((ax a).hasFDerivAt.comp _ (d (l,r)).hasFDerivAt).comp_hasDerivAt l
     ((jX l).prodMk (kH l r))).deriv
   have w:deriv (fun y=>deriv (fun k=>f (l,k)) y) r=fderiv R (fderiv R f) (l,r) a a:=by
    simp_rw[j l]
    exact(((ax a).hasFDerivAt.comp _ (d (l,r)).hasFDerivAt).comp_hasDerivAt r
     ((kH r l).prodMk (jX r))).deriv
   have m:fderiv R (fderiv R f) (l,r) a c=fderiv R (fderiv R f) (l,r) c a:=(s.contDiffAt.isSymmSndFDerivAt (n:=2) (by simp)).eq a c;have a1:v=c-a:=by ext<;>simp[v,c,a]
   rw[X,ab,w,a1];simp only[map_sub,sub_apply,m];ring
lemma dx {l r z:R} (e: -l<=z) (d:z<=r):bG (l+r,l+z)=(l+z,r-z):=by
 have b:0<=l+r:=by linarith
 have c:dw (l+r) (l+z)=l+z:=by
  rcases j7 b with he | hp
  · have:l+z=0:=by linarith
    simp[dw,<-he,this]
  · unfold dw;rw[jD (not_le.2 hp)]
    have a:Int.floor ((l+z)/(2*(l+r)))=0:=Int.floor_eq_iff.2 ⟨by exact_mod_cast pD (show 0<=l+z by linarith) (show 0<=2*(l+r) by linarith),
      by simpa using(ov (show 0<2*(l+r) by linarith)).2 (show l+z<2*(l+r) by linarith)⟩
    simp[a,show l+z<=l+r by linarith]
 ext<;>dsimp[bG]<;>linarith
lemma dv {s:bl} (h:s.1=0):a4 s=[]:=by rcases s with⟨n,g⟩;dsimp at h;subst h;rfl
lemma fL {h l r:R} (v:0<=h) (hl:0<l) (hr:0<r)
  {z:ℕ->bi} (j:z∈b0 (2*(floor (l+r)+1)+2) h)
  {β:K->R} (a0:Continuous β) (g:β 0=0):
  bx h β (fun ch=>a5 0 h (z ch)) (l+r,l)=(l+β (cp (toNNReal h) l r β),r-β (cp (toNNReal h) l r β)):=by
 set C:=2*(floor (l+r)+1)+2;let a:ℕ->bl:=fun ch=>a5 0 h (z ch);have y:eb a=0:=by have w:a4 (a 0)=[]:=dv (j 0 (by omega));have k:a4 (a 1)=[]:=dv (j 1 (by omega));simp[eb,w,k]
 have t:bO (l+r,l) a=C:=by simp[bO,y,max_eq_right (show 0<=l+r by linarith),C]
 have p:bd C a=[]:=by
  unfold bd;have:((List.range C).flatMap fun ch=>(a4 (a ch)).map fun e=>(e.1,ch,e.2))=[]:=List.flatMap_eq_nil_iff.2 fun ch X=>by rw[dv (j ch (List.mem_range.1 X)),r2]
  rw[this];rfl
 have hp:∀s:R,cQ β a (l+r,l) s=bG (l+r,l+β (toNNReal s)):=fun s=>by simp[cQ,t,p,bq,g]
 obtain⟨c,d,f,q,o⟩:=gw (h:=toNNReal h) hl hr a0 g;set m:=cp (toNNReal h) l r β;have n:0<=(m:R):=m.2;have b:(m:R)<=h:=by simpa[Real.coe_toNNReal h v] using(Subtype.coe_le_coe.2 c)
 have u:fR h β a (l+r,l)=(m:R):=by
  refine k9 ?_ (nI ⟨h,k3 h _⟩ ?_)
  · rcases j7 c with he | i
    · rw[he,jE h v];exact(d7 v β a _).2
    · refine mu ⟨0,by rintro x (rfl | hx);exact v;exact hx.1⟩ (inr ⟨n,b,?_⟩)
      rw[hp,mi,dx d f];rcases o i with k | k<;>simp[k]
  · rintro s (hs | ⟨hs0,_,w⟩)
    · rw[hs];exact b
    · by_contra i;push Not at i
      have ab:toNNReal s<m:=by change(toNNReal s:R)<(m:R);rwa[jE s hs0]
      obtain⟨k,h2⟩:=q (toNNReal s) ab;rw[hp,dx k.le h2.le] at w;dsimp at w;nlinarith
 unfold bx;rw[u,hp,mi,dx d f]
lemma gM (b:dT):a6 0 b=fun t:K=>bm (t:R) b:=by ext t;simp[a6,dC le_rfl]
lemma iH {f:R×R->R} (hf:ContDiff R 2 f) {a d:R}
  (s:0<=a) (e:∀p,|f p| <=a) (o:0<=d)
  (a2:∀p,‖fderiv R (fderiv R f) p‖<=d)
  {h l r:R} (j:0<h) (a1:h<=1) (hl:0<l) (hr:0<r):
  |dK f h l r| <=(d+32*a*(l+r+3))*h:=by
 have:=bj;set C:=2*(floor (l+r)+1)+2;let i:dT×(N->bi)->R:=fun q=>f (bx h (a6 0 q.1) (fun ch=>a5 0 h (q.2 ch)) (l+r,l))-f (l,r)
 have k:Integrable i (c3.prod aZ):=jO ((hf.continuous.measurable.comp_aemeasurable
    (fr j.le (by linarith))).aestronglyMeasurable.sub oY)
   (2*a) (aH _ fun q=>by
    rw[js];exact(mB _ _).trans (by linarith[e (bx h (a6 0 q.1) (fun ch=>a5 0 h (q.2 ch)) (l+r,l)),e (l,r)]))
 have y:=c6 C h;have v:Integrable (fun c=>∫b,i (b,c)∂c3) aZ:=((l8 (μ:=aZ) (ν:=c3)).integrable_comp_of_integrable (g:=i) k).integral_prod_left;rw[dK,nZ _ k,<-integral_add_compl y v];obtain⟨w,ab,_⟩:=ie hf a2 l r
 have m:=(gl dG (fun b=>(dF b).comp mN)
  (fun b=>dC ka b) (fun t=>co (t:R)) (fun _ ha=>fy ha)
  w s (fun z=>e (l+z,r-z)) o ab hl hr).1 (toNNReal h)
 rw[jE h j.le] at m
 have h1: |∫c in b0 C h,(∫b,i (b,c)∂c3)∂aZ| <=d*h:=by
  have a0:∫c in b0 C h,(∫b,i (b,c)∂c3)∂aZ=aZ.real (b0 C h)*∫b,(f (l+bm (cp (toNNReal h) l r (fun t=>bm (t:R) b)) b,r-bm (cp (toNNReal h) l r (fun t=>bm (t:R) b)) b)-f (l,r))∂c3:=by
   have u:∀c∈b0 C h,(∫b,i (b,c)∂c3)=∫b,(f (l+bm (cp (toNNReal h) l r (fun t=>bm (t:R) b)) b,r-bm (cp (toNNReal h) l r (fun t=>bm (t:R) b)) b)-f (l,r))∂c3:=fun c x=>ky (aH _ fun b=>by
     dsimp only[i];rw[fL j.le hl hr x (bk 0 b) (by simp[a6]:a6 0 b 0=0)]
     simp only[gM])
   rw[kg y u,lD,jU]
  rw[a0,lC,jL ma];have n:aZ.real (b0 C h)<=1:=measureReal_le_one;exact(j5 n (kh _)).trans (by simpa[one_mul,add_zero,sub_zero] using m)
 have h2: |∫c in (b0 C h)ᶜ,(∫b,i (b,c)∂c3)∂aZ| <=32*a*(l+r+3)*h:=by
  have X:∀c,‖∫b,i (b,c)∂c3‖<=2*a:=fun c=>(qq (C:=2*a) (aH _ fun b=>by
    rw[js];exact(mB _ _).trans ((lK (e _) (e _)).trans_eq (by ring)))).trans_eq (by rw[nv,kJ])
  have n:aZ.real (b0 C h)ᶜ<=8*(C:R)*h:=by rw[mT y,eE j.le a1 C];linarith[kO (-8*(C:R)*h)]
  have bb:(C:R)<=2*(l+r+3):=by have:(floor (l+r):R)<=l+r:=kD (by linarith);dsimp[C];push_cast;linarith
  calc |∫c in (b0 C h)ᶜ,(∫b,i (b,c)∂c3)∂aZ|
      <=(2*a)*aZ.real (b0 C h)ᶜ:=by rw[<-js];exact qe (mL _ _) fun c _=>X c
    _<=(2*a)*(8*(2*(l+r+3))*h):=
          ju (n.trans (by nlinarith)) (by linarith)
    _=32*a*(l+r+3)*h:=by ring
 exact(lZ _ _).trans (by linarith)
lemma iI (f:R×R->R) {i:R} (_:0<=i) (hf:Continuous f)
  (X:∀p,|f p| <=i) {l r:R} (hl:0<l) (hr:0<r):
  let b:=floor (l+r)+1;let C:=2*b+2
  ∑ch∈ac C,∫m:dp,(f (bG (a7 ch m (l+r,l)))-f (l,r))∂bo=barrierJumpOp (fun x=>f (x,r)) l+barrierJumpOp (fun y=>f (l,y)) r:=by
 have:=jy (r:=1) ks;intro b C;have e:bG (l+r,l)=(l,r):=by simpa using dx (z:=0) (by linarith) (by linarith)
 have s:∀g:R->R,af g->∫m:dp,g m.1∂bo=∫v,g v∂bF:=fun g hg=>by
  have w:=(kQ (μ:=bo) measurable_fst.aemeasurable (f:=g)
   (by rw[bo,lo,kb,l2];exact hg.aestronglyMeasurable)).symm
  rwa[bo,lo,kb,l2] at w
 have t:∀(g:R->R),Continuous g->∀a:R,∫m:dp,(g (a+bg m.1)-g a)∂bo=∫u in Ioi (0:R),(g (a+u)-g a)*exp (-u):=fun g n a=>by
  have ab:af (fun u=>g (a+u)-g a):=(n.comp (by fun_prop)).measurable.sub aI
  rw[s (fun v=>g (a+bg v)-g a) (ab.comp bt),<-d8,show∫x,(g (a+x)-g a)∂expMeasure 1=∫v,(g (a+bg v)-g a)∂bF from
    eM.map_eq▸kQ bt.aemeasurable (f:=fun u=>g (a+u)-g a)
     (by rw[eM.map_eq];exact ab.aestronglyMeasurable)]
 have a0:∀(g:R->R),Continuous g->(∀x,|g x| <=i)->∀{a:R},0<a->a<b->∑j∈ac b,∫v,(if(j:R)+bu v<a then g ((j:R)+bu v)-g a else 0)∂bF=∫u in Ioo 0 a,(g u-g a):=fun g n hg0 {a} _ haK=>by
  let k:R->R:=(Iio a).indicator fun u=>g u-g a
  have a1:∀c d,IntegrableOn k (Ico c d):=fun _ _=>jO
   ((n.sub aO).measurable.indicator measurableSet_Iio).aestronglyMeasurable (2*i)
   (aH _ fun u=>by
    rw[js];by_cases h:u<a
    · dsimp[k];rw[jF (mem_Iio.2 h)];linarith[mB (g u) (g a),hg0 u,hg0 a]
    · dsimp[k];rw[jB (show u∉Iio a from h),nT];linarith[kh (g a),hg0 a])
  have bs:∀j:ℕ,∫v,(if(j:R)+bu v<a then g ((j:R)+bu v)-g a else 0)∂bF=∫u in Ico (j:R) (j+1),k u:=fun j=>by
   rw[bF,kg nD fun v hv=>show _=k (v+j) by
     dsimp[k];rw[ea hv,od (j:R) v];by_cases h:v+j<a<;>simp[mem_Iio,h],
    <-lk Ico_ae_eq_Ioc.symm,<-m5 lM,
    intervalIntegral.integral_comp_add_right k,ns,od (1:R),
    m5 (by linarith),lk Ico_ae_eq_Ioc.symm]
  have bc:∀m:ℕ,∑j∈ac m,∫u in Ico (j:R) (j+1),k u=∫u in Ico (0:R) m,k u:=fun m=>by
   induction m with
   | zero=>simp
   | succ d ih=>rw[ku,ih,<-o8 (disjoint_left.2 fun _ x y=>y.1.not_gt x.2)
     nD (a1 _ _) (a1 _ _),Ico_union_Ico_eq_Ico d.cast_nonneg (by linarith),pa]
  simp_rw[bs];rw[bc b,<-ki nD,<-ki kL]
  exact ky ((ae_iff.2 (by simp:volume {x:R | ¬x≠0}=0)).mono fun u hu=>by
   by_cases h:u∈Ioo 0 a
   · dsimp[k];rw[jF h,jF (show u∈Ico 0 (b:R) from⟨h.1.le,h.2.trans haK⟩),jF (mem_Iio.2 h.2)]
   · dsimp[k];rw[jB h];by_cases w:u∈Ico (0:R) b
     · rw[jF w,jB (show u∉Iio a from fun h2=>h ⟨kX w.1 (Ne.symm (show u≠0 from hu)),h2⟩)]
     · rw[jB w])
 have bb:∀m,∑ch∈ac (2*m+2),∫mk,(f (bG (a7 ch mk (l+r,l)))-f (l,r))∂bo=(∫mk,(f (bG (a7 0 mk (l+r,l)))-f (l,r))∂bo)+(∫mk,(f (bG (a7 1 mk (l+r,l)))-f (l,r))∂bo)+(∑j∈ac m,∫mk,(f (bG (a7 (2*j+2) mk (l+r,l)))-f (l,r))∂bo)+(∑j∈ac m,∫mk,(f (bG (a7 (2*j+1+2) mk (l+r,l)))-f (l,r))∂bo):=fun m=>by
  induction m with
  | zero=>simp[Finset.sum_range_succ]
  | succ d ih=>rw[show 2*(d+1)+2=(2*d+2)+1+1 by omega,ku,
    ku,ih,ku _ d,ku _ d,
    show 2*d+2+1=2*d+1+2 by omega];ring
 have o:Continuous (fun x=>f (x,r)):=hf.comp (by fun_prop);have q:Continuous (fun y=>f (l,y)):=hf.comp (by fun_prop)
 have a2:∀(g:R->R),Continuous g->∀(j:ℕ) (a:R),af (fun v:R=>if(j:R)+bu v<a then g ((j:R)+bu v)-g a else 0):=fun g hg j a=>j4 (jx (measurable_const.add ca) aI)
   ((hg.measurable.comp (measurable_const.add ca)).sub aI) aI
 change∑ch∈Finset.range (2*b+2),_=_;rw[bb b]
 simp_rw[show∀m:dp,bG (a7 0 m (l+r,l))=(l+bg m.1,r) from fun m=>by
   simp[a7,e,cv (add_nonneg hl.le (br _)) hr.le],
  show∀m:dp,bG (a7 1 m (l+r,l))=(l,r+bg m.1) from fun m=>by simp[a7,e,cv hl.le (add_nonneg hr.le (br _))],
  t (fun x=>f (x,r)) o l,t (fun y=>f (l,y)) q r,
  show∀j (m:dp),f (bG (a7 (2*j+2) m (l+r,l)))-f (l,r)=if(j:R)+bu m.1<l then f ((j:R)+bu m.1,r)-f (l,r) else 0 from fun j m=>by simp only[a7,e,Nat.mul_div_right _ oB,Nat.mul_mod_right,↓reduceIte];split_ifs<;>simp[e,cv (add_nonneg j.cast_nonneg (dc _).1) hr.le],
  show∀j (m:dp),f (bG (a7 (2*j+1+2) m (l+r,l)))-f (l,r)=if(j:R)+bu m.1<r then f (l,(j:R)+bu m.1)-f (l,r) else 0 from fun j m=>by simp only[a7,e,show(2*j+1)/2=j by omega,show(2*j+1) % 2=1 by omega,mW,↓reduceIte];split_ifs<;>simp[e,cv hl.le (add_nonneg j.cast_nonneg (dc _).1)],
  fun j=>s _ (a2 _ o j l),fun j=>s _ (a2 _ q j r),
  a0 _ o (fun x=>X (x,r)) hl (by dsimp[b];push_cast;linarith[jM (l+r)]),
  a0 _ q (fun y=>X (l,y)) hr (by dsimp[b];push_cast;linarith[jM (l+r)])]
 unfold barrierJumpOp;ring
lemma eQ:Integrable (fun u:R=>u) (expMeasure 1):=by simpa using dj 1
lemma iq {u:R} (hu:0<u):∀ᵐ d:WO∂WP,ContinuousAt (fun v=>(WL v d,WR v d)) u:=by
 have:=bj;have:=jy (r:=1) ks
 have w:∀(n:N) (a:R),∀ᵐ d:WO∂WP,∀k j,((d.2.2 n k).2 j).1≠a:=fun n a=>by
  rw[mD];intro k;rw[mD];intro j;have ej:bF {a}=0:=by rw[bF,jS (kq a)];exact la ok lg
  have h1:∀ᵐ e:Ev∂cE,e.1≠a:=aw jI
    (ae_iff.2 (show bF {x | ¬x≠a}=0 by convert ej;ext;simp))
  have o:∀{α:Type}[aa α] (μ:aj α) [ah μ] (i:N),(aT fun _:N=>μ).map (fun f=>f i)=μ:=by intro α _ μ _ i;ext b hE;rw[jt (aM i) hE,show(fun f:N->α=>f i) ⁻¹' b=(({i}:ap N):Set N).pi (fun _=>b) by ext;simp,j3 _ (fun _ _=>hE),Finset.prod_singleton]
  have e1:WP.map (fun d:WO=>(d.2.2 n k).2 j)=cE:=by
   have e3:WP.map (fun d:WO=>d.2.2)=bI:=(jw (μ:=WP) (g:=(Prod.snd:dT×(N->N->bi)->N->N->bi)) (f:=Prod.snd) aL aL).symm.trans (by unfold WP;rw[mV,kb,l2,mV,kb,l2]);have e0:WP.map (fun d:WO=>d.2.2 n)=aZ:=(jw (μ:=WP) (g:=fun bs:N->N->bi=>bs n) (f:=fun d:WO=>d.2.2) (aM n) (measurable_snd.comp aL)).symm.trans (by rw[e3];exact o _ n)
   have c2:WP.map (fun d:WO=>d.2.2 n k)=bD 8:=(jw (μ:=WP) (g:=fun cs:N->bi=>cs k) (f:=fun d:WO=>d.2.2 n) (aM k) ((aM n).comp (measurable_snd.comp aL))).symm.trans (by rw[e0];exact o _ k)
   refine(jw (μ:=WP) (g:=fun c:bi=>c.2 j) (f:=fun d:WO=>d.2.2 n k) ((aM j).comp aL) ((aM k).comp ((aM n).comp (measurable_snd.comp aL)))).symm.trans ?_
   rw[c2,bD,c5];exact(jw (g:=fun f:N->Ev=>f j) (f:=Prod.snd) (aM j) aL).symm.trans (by rw[mV,kb,l2];exact o _ j)
  exact ae_of_ae_map (p:=fun e:Ev=>e.1≠a) (f:=fun d:WO=>(d.2.2 n k).2 j) (by fun_prop) (by rw[e1];exact h1)
 set n:=floor u;have b4:(n:R)<=u∧u<(n:R)+1:=⟨kD hu.le,jM u⟩
 have l:∀(L:List cF) (a:R),(∀e∈L,e.1≠a)->∃δ>0,∀e∈L,δ<= |e.1-a| :=by
  intro L a;induction L with
  | nil=>exact fun _=>⟨1,ks,by simp⟩
  | cons e tl ih=>
   intro hL;obtain⟨δ,s,d0⟩:=ih fun x hx=>hL x (lF _ hx);have he:0< |e.1-a| :=abs_pos.2 (sub_ne_zero.2 (hL e kM));refine⟨min δ |e.1-a|,nl s he,fun x hx=> ?_⟩
   rcases List.mem_cons.1 hx with rfl | hx
   · exact j9 _ _
   · exact(kt _ _).trans (d0 x hx)
 rcases j7 b4.1 with hfl | hlt
 ·
   have q:0<n:=by by_contra h;simp[Nat.eq_zero_of_not_pos h,<-hfl] at hu
   obtain⟨m,cl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 q);have a1:(n:R)=(m:R)+1:=(congrArg (Nat.cast:N->R) cl).trans (pa m);have t:u=(m:R)+1:=hfl.symm.trans a1;clear cl hfl a1 b4 q n;filter_upwards[w m 1] with d a2
   have dr:al (fun v=>(WL v d,WR v d)) (Ioi u) u:=(bZ.continuousAt.comp_continuousWithinAt ((cO d).1 u hu.le)).mono Ioi_subset_Ici_self;refine continuousAt_iff_continuous_left'_right'.2 ⟨?_,dr⟩
   let evs1:N->bl:=fun k=>a5 0 1 (d.2.2 m k);let C:=bO (b7 m d) evs1;have c0:∀e∈bd C evs1,e.1≠1:=fun e he=>by obtain⟨_,hm'⟩:=cr.1 he;unfold evs1 a5 b8 at hm';rw[bh] at hm';rcases List.mem_filterMap.1 ((bJ _).subset hm') with⟨⟨j,_⟩,-,hj⟩;split_ifs at hj;simp only[Option.some.injEq] at hj;exact fun h1=>a2 e.2.1 j (by rw[hj,h1])
   obtain⟨δ,s,z⟩:=l (bd C evs1) 1 c0;let w1:=bR (a6 (m:R) d.2.1) 1 evs1 (b7 m d)
   have b2:al (fun v:R=>bG (w1.1,w1.2+(a6 (m:R) d.2.1 (v-(m:R)).toNNReal-a6 (m:R) d.2.1 1))) (Iio u) u:=(bZ.comp (continuous_const.prodMk (continuous_const.add
     (((bk (m:R) d.2.1).comp (continuous_real_toNNReal.comp
      (continuous_id.sub aO))).sub aO)))).continuousWithinAt
   have c1:bG (w1.1,w1.2+(a6 (m:R) d.2.1 (u-(m:R)).toNNReal-a6 (m:R) d.2.1 1))=(WL u d,WR u d):=by
    have h1:(u-(m:R)).toNNReal=1:=by rw[t,mv];exact Real.toNNReal_one
    rw[h1,l0,lb];have X:bU u d=w1:=by have h1:u=((m+1:N):R):=t.trans (pa m).symm;rw[h1,gs (m+1) d];rfl
    simp only[WL,WR,X]
   change Tendsto (fun v=>(WL v d,WR v d)) (𝓝[<] u) (𝓝 (WL u d,WR u d));rw[<-c1];refine b2.tendsto.congr' ?_
   filter_upwards[Ioo_mem_nhdsLT (sB u (nl s ks))] with v ⟨hv1,hv2⟩
   have bb:0<v-(m:R)∧v-(m:R)<1:=⟨by linarith[j9 δ 1],by linarith⟩;have ab:0<=v:=(by linarith[jV (α:=R) m]);have b3:floor v=m:=(qS ab).2 ⟨by linarith,by linarith⟩
   have X:bU v d=bR (a6 (m:R) d.2.1) (v-(m:R))
     (fun k=>a5 0 (v-(m:R)) (d.2.2 m k)) (b7 m d):=by
    have:=cH (kD ab) (jM v).le d;rwa[b3] at this
   have a0:bR (a6 (m:R) d.2.1) (v-(m:R))
     (fun k=>a5 0 (v-(m:R)) (d.2.2 m k)) (b7 m d)=
     (w1.1,w1.2+(a6 (m:R) d.2.1 (v-(m:R)).toNNReal-a6 (m:R) d.2.1 1)):=by
    have y:(fun k=>a5 0 (v-(m:R)) (d.2.2 m k))=fun k=>bQ 0 (v-(m:R)) (evs1 k):=funext fun k=>(cR ka bb.2.le _).symm
    rw[y,d5 _ bb.1.le bb.2.le evs1
     (fun k e he=>⟨(bv he).1,(bv he).2⟩) (bY m d),
     List.filter_eq_self.2 fun e he=>jC (by
      have hd:=z e he;have fk:=(bv (cr.1 he).2).2
      rw[ly (by linarith)] at hd;linarith[kt δ 1])]
    dsimp only[w1,bR,dN,C];rw[ef (a6 (m:R) d.2.1) (v-(m:R)) 1,Real.toNNReal_one]
   simp only[WL,WR,X,a0]
 ·
   set a:=u-(n:R);have ha:0<a∧a<1:=⟨by linarith,by linarith⟩;filter_upwards[w n a] with d a2
   let evs1:N->bl:=fun k=>a5 0 1 (d.2.2 n k);let C:=bO (b7 n d) evs1;have cf:∀e∈bd C evs1,e.1≠a:=fun e he=>by obtain⟨_,hm'⟩:=cr.1 he;unfold evs1 a5 b8 at hm';rw[bh] at hm';rcases List.mem_filterMap.1 ((bJ _).subset hm') with⟨⟨j,_⟩,-,hj⟩;split_ifs at hj;simp only[Option.some.injEq] at hj;exact fun e2=>a2 e.2.1 j (by rw[hj,e2])
   obtain⟨δ,s,z⟩:=l (bd C evs1) a cf;let L1:=(bd C evs1).filter fun e=> @ite Bool (e.1<=a) (ao _) true false;let wa:=bq (a6 (n:R) d.2.1) a L1 0 (b7 n d)
   have b2:ContinuousAt (fun v:R=>bG (wa.1,wa.2+(a6 (n:R) d.2.1 (v-(n:R)).toNNReal-a6 (n:R) d.2.1 (toNNReal a)))) u:=(bZ.comp (continuous_const.prodMk (continuous_const.add
     (((bk (n:R) d.2.1).comp (continuous_real_toNNReal.comp
      (continuous_id.sub aO))).sub aO)))).continuousAt
   refine b2.congr (lN
    (Ioo_mem_nhds (show u-min δ (min a (1-a))<u by linarith[nl s (nl ha.1 (sub_pos.2 ha.2))])
     (show u<u+min δ (min a (1-a)) by linarith[nl s (nl ha.1 (sub_pos.2 ha.2))]))
    fun v ⟨hv1,hv2⟩=> ?_)
   set bc:=min δ (min a (1-a));have fg:bc<=δ:=kt _ _
   have fc:bc<=a:=(j9 _ _).trans (kt _ _);have fa:bc<=1-a:=(j9 _ _).trans (j9 _ _);have b1:0<v-(n:R)∧v-(n:R)<1:=⟨by linarith,by linarith⟩;have ab:0<=v:=(by linarith[jV (α:=R) n]);have cd:floor v=n:=(qS (by linarith)).2 ⟨by linarith,by linarith⟩
   have X:bU v d=bR (a6 (n:R) d.2.1) (v-(n:R))
     (fun k=>a5 0 (v-(n:R)) (d.2.2 n k)) (b7 n d):=by
    have:=cH (kD ab) (jM v).le d;rwa[cd] at this
   have y:(fun k=>a5 0 (v-(n:R)) (d.2.2 n k))=fun k=>bQ 0 (v-(n:R)) (evs1 k):=funext fun k=>(cR ka b1.2.le _).symm
   have ei:((bd C evs1).filter fun e=> @ite Bool (e.1<=v-(n:R)) (ao _) true false)=L1:=nB fun e he=>by
     have hd:=z e he;by_cases b5:e.1<=a
     · rw[ly (by linarith)] at hd;rw[jC (by linarith),jC b5]
     · rw[ld (by linarith)] at hd;rw[jD (by linarith),jD b5]
   have dl:bR (a6 (n:R) d.2.1) (v-(n:R))
     (fun k=>a5 0 (v-(n:R)) (d.2.2 n k)) (b7 n d)=
     (wa.1,wa.2+(a6 (n:R) d.2.1 (v-(n:R)).toNNReal-a6 (n:R) d.2.1 (toNNReal a))):=by
    rw[y,d5 _ b1.1.le b1.2.le evs1
     (fun k e he=>⟨(bv he).1,(bv he).2⟩) (bY n d)]
    change bq _ _ ((bd C evs1).filter _) 0 _=_;rw[ei,ef _ _ a]
   simp only[WL,WR,X,dl]
lemma g9 {l r h:R}{C ch:ℕ} (v:0<h) (a1:h<=1)
  (s:ch<C) (e:dp->ℕ)
  (hC1_eq:e=fun m=>2*(floor (l+r+bg m.1)+1)+2)
  (n:Integrable (fun m:dp=>(e m:R)) bo):
  aZ.real (a9 C ch h∩{d | ∃c,C<=c∧c<e (bp (a5 0 h (d ch))).2∧(a5 0 h (d c)).1≠0})<=
  64*(∫m:dp,(e m:R)∂bo)*h^2:=by
 let X:=∫m:dp,(e m:R)∂bo;have cl:0<=X:=nt fun _=>jV _
 let f:(ℕ->bi)->Prop:=fun d=>∃c,C<=c∧c<e (bp (a5 0 h (d ch))).2∧(a5 0 h (d c)).1≠0
 have q:af e:=by
  rw[hC1_eq];exact nE (rt (aI (a:=(2:ℕ)))
   (nE (av (measurable_const.add (bt.comp aK)))
    (aI (a:=(1:ℕ))))) (aI (a:=(2:ℕ)))
 have:=bA v;have bc:a9 C ch h∩{d | f d}⊆⋃(c:ℕ) (_:C<=c),(a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2})∩{d | (a5 0 h (d c)).1≠0}:=fun d ⟨h1,c,b1,hc1,j⟩=>mem_iUnion.2 ⟨c,mem_iUnion.2 ⟨b1,⟨h1,hc1⟩,j⟩⟩
 have ab:∀c:ℕ,C<=c->aZ ((a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2})∩{d | (a5 0 h (d c)).1≠0})=aZ (a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2})*ofReal (1-exp (-8*h)):=fun c b1=>by
  have cf:ag {x:bi | c<e (bp (a5 0 h x)).2∧(a5 0 h x).1=1}:=(jx aI (q.comp (measurable_snd.comp (cb.comp (a3 0 h))))).inter
    (jv (ce.comp (a3 0 h)) aI)
  have u:ag {x:bi | (a5 0 h x).1=0}:=jv (ce.comp (a3 0 h)) aI
  let t:ℕ->Set bi:=fun i=>if i=ch then {x | c<e (bp (a5 0 h x)).2∧(a5 0 h x).1=1}
   else if i<C then {x | (a5 0 h x).1=0} else {x | (a5 0 h x).1≠0}
  have b3:(a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2})∩{d | (a5 0 h (d c)).1≠0}=(insert c (ac C):Set ℕ).pi t:=by
   ext d;simp only[km,a9,kz,Set.mem_pi,t];constructor
   · rintro⟨⟨⟨h1,h0⟩,hc1⟩,j⟩ i (rfl | o)
     · rw[jD (by omega),jD (by omega)];exact j
     · rw[mg,lw] at o;split_ifs with he;subst he;exact⟨hc1,h1⟩;exact h0 i o he
   · intro z;have g:=z ch (inr (Finset.mem_coe.2 (aB s)));simp only[↓reduceIte] at g
     have a0:=z c (inl rfl);rw[jD (by omega),jD (by omega)] at a0;exact⟨⟨⟨g.2,fun i o j=>by simpa[j,o] using z i (inr (Finset.mem_coe.2 (aB o)))⟩,g.1⟩,a0⟩
  have b2:a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2}=(ac C:Set ℕ).pi t:=by
   ext d;simp only[km,a9,kz,Set.mem_pi,mg,lw,t];constructor
   · rintro⟨⟨h1,h0⟩,hc1⟩ i o;split_ifs with he;subst he;exact⟨hc1,h1⟩;exact h0 i o he
   · intro z;have g:=z ch s;simp only[↓reduceIte] at g
     exact⟨⟨g.2,fun i o j=>by simpa[j,o] using z i o⟩,g.1⟩
  have bs:∀i,ag (t i):=fun i=>by dsimp[t];split_ifs;exact cf;exact u;exact u.compl
  rw[b3,b2,show(insert c (Finset.range C:Set ℕ))=((insert c (Finset.range C):ap ℕ):Set ℕ) by simp,aZ,j3 (fun _=>bD 8) (fun i _=>bs i),Finset.prod_insert (show c∉Finset.range C by simp;omega),k7,<-j3 _ fun i _=>bs i]
  congr 1;dsimp[t];rw[jD (by omega),jD (by omega),<-jR (kK _ _), <-jZ,show {x:bi | (a5 0 h x).1≠0}={x:bi | (a5 0 h x).1=0}ᶜ from rfl,mT u,jZ,fQ v.le a1 0];simp[ENNReal.toReal_ofReal (Real.exp_nonneg _)]
 have bb:af (fun d:ℕ->bi=>bp (a5 0 h (d ch))):=cb.comp ((a3 0 h).comp (aM ch));have p:∀c:ℕ,ag {m:dp | c<e m}:=fun c=>jx aI q
 have b4:∀c:ℕ,aZ (a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2})<=ofReal (8*h*bo.real {m | c<e m}):=fun c=>by
  have cd:a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2}=(fun d:ℕ->bi=>bp (a5 0 h (d ch))) ⁻¹' (univ×ˢ{m | c<e m})∩a9 C ch h:=by ext d;simp[and_comm]
  rw[cd,<-jS (bb (MeasurableSet.univ.prod (p c))), <-jt bb (MeasurableSet.univ.prod (p c)),cz v a1 s,jY,jU,kc,kb,lL, <-jR (kK bo _),<-jZ,<-kE (by positivity)]
  exact jJ (j5
   (by have:=aE (show -8*(C:R)*h<=0 by nlinarith[jV (α:=R) C]);nlinarith)
   ma)
 have k:(∑' c:ℕ,aZ (a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2}))<=ofReal (8*h*X):=ENNReal.tsum_le_of_sum_range_le fun b=>by
  have b5:∑c∈ac b,bo.real {m | c<e m}<=X:=by
   have a2:∀c,bo.real {m | c<e m}=∫m,({m':dp | c<e m'}.indicator (fun _=>(1:R)) m)∂bo:=fun c=>(r8 (p c)).symm;simp_rw[a2];rw[<-integral_finsetSum _ fun c _=>(aQ (1:R)).indicator (p c)]
   refine m9 (aH _ fun m=>lW fun c _=>by by_cases w:c<e m<;>simp[w])
    n (aH _ fun m=> ?_)
   calc ∑c∈ac b,{m':dp | c<e m'}.indicator (fun _=>(1:R)) m
       =(((Finset.range b).filter fun c=>c<e m).card:R):=by simp[Set.indicator_apply]
     _<=((ac (e m)).card:R):=by exact_mod_cast Finset.card_le_card fun c w=>aB (Finset.mem_filter.1 w).2
     _=(e m:R):=by simp
  calc ∑c∈ac b,aZ (a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2})
      <=∑c∈ac b,ofReal (8*h*bo.real {m | c<e m}):=qu fun c _=>b4 c
    _=ofReal (8*h*∑c∈ac b,bo.real {m | c<e m}):=by rw[<-ENNReal.ofReal_sum_of_nonneg fun _ _=>by positivity,mG]
    _<=ofReal (8*h*X):=jJ (ju b5 (by positivity))
 have y:aZ (a9 C ch h∩{d | f d})<=(∑' c:ℕ,aZ (a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2}))*ofReal (1-exp (-8*h)):=by
  calc aZ (a9 C ch h∩{d | f d})
      <=∑' c:ℕ,aZ (⋃(_:C<=c),(a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2})∩{d | (a5 0 h (d c)).1≠0}):=(md bc).trans (measure_iUnion_le _)
    _<=∑' c:ℕ,aZ (a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2})*ofReal (1-exp (-8*h)):=
        pO fun c=>by by_cases w:C<=c;(rw[show(⋃(_:C<=c),(a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2})∩{d | (a5 0 h (d c)).1≠0})=(a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2})∩{d | (a5 0 h (d c)).1≠0} by ext;simp[w],ab c w]);simp[w]
    _=_:=r1
 rw[jZ]
 calc(aZ (a9 C ch h∩{d | f d})).toReal
     <=((∑' c:ℕ,aZ (a9 C ch h∩{d | c<e (bp (a5 0 h (d ch))).2}))*ofReal (1-exp (-8*h))).toReal:=k1 (ENNReal.mul_ne_top (kG k ke).ne kY) y
   _<=(8*h*X)*(8*h):=by
       rw[nf,jQ (aC (aE (by linarith)))]
       exact kN ((k1 kY k).trans_eq (jQ (by positivity)))
         (by linarith[kO (-8*h)]) (aC (aE (by linarith))) (by positivity)
   _=64*X*h^2:=by ring
lemma gI {f:R×R->R} (hf:ContDiff R 2 f) {i o:R}
  (bc:0<=i) (b5:∀p,|f p| <=i) (cf:0<=o) (i1:∀p,‖fderiv R f p‖<=o)
  {l r:R} (hl:0<l) (hr:0<r) {C ch:ℕ}
  (hC:C=2*(floor (l+r)+1)+2) (fn:ch<C):
  Tendsto (fun h:R=>h⁻¹*∫j in a9 C ch h,(∫b,|f (bx h (a6 0 b) (fun c=>a5 0 h (j c)) (l+r,l)) -
    f (bG (a7 ch (bp (a5 0 h (j ch))).2 (l+r,l)))| ∂c3)∂aZ)
   (𝓝[>] 0) (𝓝 0):=by
 have:=bj;have:=jy (r:=1) ks
 have hV:∀p q:R×R,|f p-f q| <=o*(|p.1-q.1| + |p.2-q.2|):=fun p q=>by
  have h1:=Convex.norm_image_sub_le_of_norm_fderiv_le (s:=univ)
   (fun x _=>(hf.differentiable (by norm_num)) x) (fun x _=>i1 x) convex_univ (lQ q) (lQ p)
  rw[js] at h1
  exact h1.trans (ju
   ((max_le_add_of_nonneg (kh _) (kh _))) cf)
 refine Metric.tendsto_nhds.2 fun ε px=> ?_
 let w:R:=min ((min l r)/4) (ε/(256*(i+o+1)));have gu:0<w:=nl (by positivity) (by positivity);have pq:4*w<=l:=by linarith[kt ((min l r)/4) (ε/(256*(i+o+1))),kt l r]
 have pb:4*w<=r:=by linarith[kt ((min l r)/4) (ε/(256*(i+o+1))),j9 l r]
 let C1:dp->ℕ:=fun m=>2*(floor (l+r+bg m.1)+1)+2;have a2:∀m,C<=C1 m:=fun m=>by rw[hC];exact lp (nQ 2 (lp (nG (mz (br _))) 1)) 2
 let y:Set dp:={m | ∃k:ℕ,ch=k+2∧(|(((k/2:ℕ):R)+bu m.1)-l| <=w∨ |(((k/2:ℕ):R)+bu m.1)-r| <=w)}
 have bs:ag y:=by
  rcases ch with _ | _ | k
  · convert nP;ext;simp[y]
  · convert nP;ext;simp[y]
  · have:y={m:dp | |(((k/2:ℕ):R)+bu m.1)-l| <=w}∪{m:dp | |(((k/2:ℕ):R)+bu m.1)-r| <=w}:=by
     ext m;simp[y]
    rw[this];exact(jz ((measurable_const.add (ca.comp aK)).sub
     aI).abs aI).union
     (jz ((measurable_const.add (ca.comp aK)).sub
      aI).abs aI)
 have d0:bo.real y<=4*w:=by
  have c2:∀c:R,bo.real {m:dp | |bu m.1-c| <=w}<=2*w:=fun c=>by
   have hK:ag {v:R | |bu v-c| <=w}:=jz (ca.sub aI).abs aI;have oj:bo.real {m:dp | |bu m.1-c| <=w}=(volume ({v:R | |bu v-c| <=w}∩Ico 0 1)).toReal:=(by rw[jZ,show {m:dp | |bu m.1-c| <=w}=Prod.fst ⁻¹' {v:R | |bu v-c| <=w} from rfl, <-jt aK hK,bo,lo,kb,l2,bF,jS hK]);rw[oj];have f3:{v:R | |bu v-c| <=w}∩Ico 0 1⊆Icc (c-w) (c+w):=fun v ⟨h1,hv⟩=>by change |bu v-c| <=w at h1;rw[ea hv,abs_le] at h1;exact⟨by linarith,by linarith⟩
   calc(volume ({v | |bu v-c| <=w}∩Ico 0 1)).toReal
       <=(volume (Icc (c-w) (c+w))).toReal:=k1 (by rw[nq];exact kY) (md f3)
     _=2*w:=by rw[nq,jQ (by linarith)];ring
  rcases ch with _ | _ | k
  · simp[y];positivity
  · simp[y];positivity
  · have f3:y⊆{m:dp | |bu m.1-(l-((k/2:ℕ):R))| <=w}∪{m:dp | |bu m.1-(r-((k/2:ℕ):R))| <=w}:=fun m hm=>by
     obtain⟨k',qb,h1⟩:=hm;have h8:k'=k:=(by omega);rw[h8] at h1;rcases h1 with h1 | h1
     · obtain⟨ha,hb⟩:=abs_le.1 h1;exact inl (show |bu m.1-(l-((k/2:ℕ):R))| <=w from abs_le.2 ⟨by linarith,by linarith⟩)
     · obtain⟨ha,hb⟩:=abs_le.1 h1;exact inr (show |bu m.1-(r-((k/2:ℕ):R))| <=w from abs_le.2 ⟨by linarith,by linarith⟩)
    calc bo.real y<=bo.real _:=m8 f3 (kK _ _)
      _<=_:=pX _ _
      _<=2*w+2*w:=lK (c2 _) (c2 _)
      _=4*w:=by ring
 have dr:∀{h:R} (a0:0<h) (j:ℕ->bi) (h1:j∈a9 C ch h),
   let e1:=bp (a5 0 h (j ch))
   (∀c,C<=c->c<C1 e1.2->(a5 0 h (j c)).1=0)->
   e1.2∉y->
   ∀b:dT,cL (toNNReal h) (a6 0 b)<w->
   |f (bx h (a6 0 b) (fun c=>a5 0 h (j c)) (l+r,l)) -
    f (bG (a7 ch e1.2 (l+r,l)))| <=8*o*w:=by
  intro h a0 j h1 e1 hsec hnb b hsup;let β:=a6 0 b;have h5:Continuous β:=bk 0 b;have hu:β 0=0:=(by simp[a6]:a6 0 b 0=0)
  have b4:∀s∈Icc (0:R) h,|β (toNNReal s)| <w:=fun s hs=>(di (h:=toNNReal h) h5 (show(toNNReal s)<=toNNReal h by
    rw[<-n7,jE s hs.1,jE h a0.le];exact hs.2)).trans_lt hsup
  let ab:ℕ->bl:=fun c=>a5 0 h (j c)
  have bb:a4 (ab ch)=[e1]:=by
   rcases he:ab ch with⟨n,g⟩;have hn:n=1:=(by simpa[ab,he] using h1.1);have m2:a4 ⟨n,g⟩=[g ⟨0,hn▸pJ⟩]:=by subst hn;rfl
   have mp:bp ⟨n,g⟩=g ⟨0,hn▸pJ⟩:=by subst hn;rfl
   have hL:e1=g ⟨0,hn▸pJ⟩:=by change bp (ab ch)=_;rw[he,mp]
   rw[m2,hL]
  have a1:∀c<C1 e1.2,c≠ch->a4 (ab c)=[]:=fun c hc i2=>dv (if dl:c<C then h1.2 c dl i2 else hsec c (not_lt.1 dl) hc)
  have b1:0<e1.1∧e1.1<=h:=by
   have:e1∈a4 (ab ch):=by rw[bb];simp
   exact bv this
  have ft:bO (l+r,l) ab<=C1 e1.2:=by
   have pv:eb ab<=bg e1.2.1:=by
    unfold eb;by_cases h0:ch=0
    · subst h0;rw[bb,a1 1 (by linarith[a2 e1.2]) (by omega)];simp
    · by_cases hi:ch=1
      · subst hi;rw[a1 0 (by linarith[a2 e1.2]) (by omega),bb];simp
      · rw[a1 0 (by linarith[a2 e1.2]) (Ne.symm h0),a1 1 (by linarith[a2 e1.2]) (Ne.symm hi)];simp[br]
   simp only[bO,C1,kA (show 0<=l+r by linarith)];gcongr
  have hq:bd (bO (l+r,l) ab) ab=[(e1.1,ch,e1.2)]:=by
   have hX:ch<bO (l+r,l) ab:=by refine oo fn ?_;rw[hC];simp only[bO,kA (show 0<=l+r by linarith)];exact lp (nQ 2 (lp (nG (mz (ix ab))) 1)) 2
   have hfl:∀M≤C1 e1.2,((List.range M).flatMap fun c=>(a4 (ab c)).map fun e=>(e.1,c,e.2))=if ch<M then [(e1.1,ch,e1.2)] else []:=fun M=>by
    induction M with
    | zero=>simp
    | succ d ih=>
     intro hd;rw[lS,k2,ih (mU hd),kF];by_cases he:d=ch
     · subst he;simp[bb]
     · rw[a1 d (Nat.lt_of_succ_le hd) he];simp[show(ch<d+1)↔ch<d by omega]
   unfold bd;rw[hfl _ ft,jC hX];rfl
  have e0:∀s∈Ico (0:R) e1.1,0<(cQ β ab (l+r,l) s).1*(cQ β ab (l+r,l) s).2:=fun s hs=>by
    have qt:=abs_lt.1 (b4 s ⟨hs.1,hs.2.le.trans b1.2⟩);have gT:(@ite Bool (e1.1<=s) (ao _) true false)=false:=jD (not_le.2 hs.2)
    have it:cQ β ab (l+r,l) s=(l+β (toNNReal s),r-β (toNNReal s)):=by
     dsimp only[cQ];rw[hq,j1,gT];change bG (l+r,l+(β (toNNReal s)-β (0:R).toNNReal))=_
     rw[Real.toNNReal_zero,hu,kv];exact dx (by linarith) (by linarith)
    rw[it];exact mul_pos (by linarith) (by linarith)
  have fg:e1.1<=fR h β ab (l+r,l):=nI ⟨h,k3 h _⟩ (by
    rintro s (rfl | ⟨hs0,_,h0⟩);exact b1.2
    by_contra dl;exact(e0 s ⟨hs0,not_le.1 dl⟩).ne' h0)
  set τ:=fR h β ab (l+r,l);have fm:e1.1<=τ∧τ<=h:=⟨fg,(d7 a0.le β ab _).2⟩
  have hD:bx h β ab (l+r,l)=
    let p1:=a7 ch e1.2 (l+r,l+β e1.1.toNNReal)
    bG (p1.1,p1.2+(β (toNNReal τ)-β e1.1.toNNReal)):=by
   have gT:(@ite Bool (e1.1<=τ) (ao _) true false)=true:=jC fm.1;dsimp only[bx,cQ,τ] at gT ⊢;rw[hq,j1,gT,List.filter_nil];simp[bq,hu]
  set z1:=β e1.1.toNNReal;have hR: |z1| <w:=b4 e1.1 ⟨b1.1.le,b1.2⟩;have pf:=abs_lt.1 hR;have b3:bG (l+r,l+z1)=(l+z1,r-z1):=dx (by linarith) (by linarith);have b2:bG (l+r,l)=(l,r):=(by simpa only[lb,kv] using dx (z:=0) (by linarith) (by linarith));set p1:=a7 ch e1.2 (l+r,l+z1);set q0:=bG (a7 ch e1.2 (l+r,l))
  have hz: |(bG p1).1-q0.1| + |(bG p1).2-q0.2| <=2*w:=by
   rcases ch with _ | _ | k
   · simp only[p1,q0,a7,b3,b2,cv (show 0<=l+z1+bg e1.2.1 by linarith[br e1.2.1]) (show 0<=r-z1 by linarith),cv (kB hl.le (br _)) hr.le]
     rw[show l+z1+bg e1.2.1-(l+bg e1.2.1)=z1 by ring,show r-z1-r= -z1 by ring,p6];linarith
   · simp only[p1,q0,a7,b3,b2,cv (show 0<=l+z1 by linarith) (show 0<=r-z1+bg e1.2.1 by linarith[br e1.2.1]),cv hl.le (kB hr.le (br _))]
     rw[show l+z1-l=z1 by ring,show r-z1+bg e1.2.1-(r+bg e1.2.1)= -z1 by ring,p6];linarith
   · set u:=((k/2:ℕ):R)+bu e1.2.1
     have g3:0<=u:=kB (jV _) (dc _).1;have hJ:w< |u-l| ∧w< |u-r| :=⟨qD fun h=>hnb ⟨k,rfl,inl h⟩,qD fun h=>hnb ⟨k,rfl,inr h⟩⟩;by_cases hk:k % 2=0
     · have cd:u<l+z1↔u<l:=by
        have h1:=hJ.1;rcases ol (show u≠l from fun e=>by rw[e,l0,nT] at h1;linarith) with h | h
        · rw[abs_of_neg (sub_neg.2 h)] at h1;exact⟨fun _=>h,fun _=>by linarith⟩
        · rw[ld (sub_pos.2 h)] at h1;exact⟨fun _=>by linarith,fun _=>by linarith⟩
       simp only[p1,q0,a7,b3,b2,jC hk];by_cases g2:u<l
       · rw[jC (cd.2 g2),jC g2,cv g3 (by linarith),cv g3 hr.le]
         simp[show r-z1-r= -z1 by ring];linarith
       · rw[jD (mt cd.1 g2),jD g2,b3,b2]
         rw[show l+z1-l=z1 by ring,show r-z1-r= -z1 by ring,p6];linarith
     · have cd:u<r-z1↔u<r:=by
        have h2:=hJ.2;rcases ol (show u≠r from fun e=>by rw[e,l0,nT] at h2;linarith) with h | h
        · rw[abs_of_neg (sub_neg.2 h)] at h2;exact⟨fun _=>h,fun _=>by linarith⟩
        · rw[ld (sub_pos.2 h)] at h2;exact⟨fun _=>by linarith,fun _=>by linarith⟩
       simp only[p1,q0,a7,b3,b2,jD hk];by_cases hj:u<r
       · rw[jC (cd.2 hj),jC hj,cv (by linarith) g3,cv hl.le g3]
         simp[show l+z1-l=z1 by ring];linarith
       · rw[jD (mt cd.1 hj),jD hj,b3,b2]
         rw[show l+z1-l=z1 by ring,show r-z1-r= -z1 by ring,p6];linarith
  set p2:R×R:=(p1.1,p1.2+(β (toNNReal τ)-β e1.1.toNNReal));have hd: |β (toNNReal τ)-β e1.1.toNNReal| <=2*w:=(mB _ _).trans (by linarith[b4 τ ⟨(b1.1.trans_le fm.1).le,fm.2⟩,hR]);have hfl: |(bG p2).1-(bG p1).1| <=2*w:=(jd p1.1 p2.2 p1.2).trans (by simpa[p2] using hd)
  have qc: |(bG p2).2-(bG p1).2| <=2*w:=by
   have:(bG p2).2-(bG p1).2= -((bG p2).1-(bG p1).1):=by dsimp[bG,p2];ring
   rwa[this,p6]
  rw[hD];refine(hV (bG p2) q0).trans ?_
  have pc: |(bG p2).1-q0.1| + |(bG p2).2-q0.2| <=6*w:=(by linarith[abs_sub_le (bG p2).1 (bG p1).1 q0.1,abs_sub_le (bG p2).2 (bG p1).2 q0.2]);nlinarith
 have e2:Integrable (fun m:dp=>(C1 m:R)) bo:=by
  have c0:Integrable (fun u:R=>u) (expMeasure 1):=eQ
  have h3:Integrable (fun m:dp=>bg m.1) bo:=by
   have h1:Integrable bg bF:=by rw[<-eM.map_eq] at c0;exact c0.comp_measurable bt
   exact Integrable.comp_fst h1 cx
  refine Integrable.mono' ((h3.add (aQ (l+r+3))).const_mul 2)
   (by
    have fk:af C1:=nE (rt (aI (a:=(2:ℕ))) (nE (av (measurable_const.add (bt.comp aK))) (aI (a:=(1:ℕ))))) (aI (a:=(2:ℕ)))
    exact(measurable_from_nat.comp fk).aestronglyMeasurable)
   (aH _ fun m=> ?_)
  rw[kd (jV _)];have:(floor (l+r+bg m.1):R)<=l+r+bg m.1:=kD (by linarith[br m.1]);dsimp[C1];push_cast;linarith
 have f2:Tendsto (fun h:R=>exp (-w^2/(2*h))) (𝓝[>] 0) (𝓝 0):=by
  refine Real.tendsto_exp_atBot.comp ?_
  rw[Filter.tendsto_atBot];intro B;filter_upwards[Ioo_mem_nhdsGT (show(0:R)<w^2/(2*(max 1 (-B))) by positivity)] with h ⟨a0,dl⟩
  have hS:(0:R)<2*h:=(by positivity);rw[lm hS];have hM:(0:R)<max 1 (-B):=oo ks (kr _ _);have:=(ph (show(0:R)<2*max 1 (-B) by positivity)).1 dl;nlinarith[kZ (1:R) (-B)]
 obtain⟨e3,hh,ej⟩:=Metric.tendsto_nhdsWithin_nhds.1 f2 (ε/(512*(i+1))) (by positivity);set IC:=∫m:dp,(C1 m:R)∂bo;have hw:0<=IC:=nt fun m=>jV _
 let δ:R:=min 1 (min e3 (ε/(512*(i+1)*(IC+1))));have m1:0<δ:=nl ks (nl hh (by positivity));filter_upwards[Ioo_mem_nhdsGT m1] with h ⟨a0,fE⟩
 have hF:h<=1:=fE.le.trans (kt _ _);have hZ:h<e3:=fE.trans_le ((j9 _ _).trans (kt _ _));have hI:h<ε/(512*(i+1)*(IC+1)):=fE.trans_le ((j9 _ _).trans (j9 _ _))
 have lr:0<=h⁻¹*∫j in a9 C ch h,(∫b,|f (bx h (a6 0 b) (fun c=>a5 0 h (j c)) (l+r,l)) -
    f (bG (a7 ch (bp (a5 0 h (j ch))).2 (l+r,l)))| ∂c3)∂aZ:=
  jG (aD a0.le) (nt fun _=>nt fun _=>kh _)
 rw[lB,kv,jL lr];let X:(ℕ->bi)->Prop:=fun j=>∃c,C<=c∧c<C1 (bp (a5 0 h (j ch))).2∧(a5 0 h (j c)).1≠0
 have cl:ag {j:ℕ->bi | X j}:=by
  have:{j:ℕ->bi | X j}=⋃c:ℕ,{j | C<=c∧c<C1 (bp (a5 0 h (j ch))).2}∩{j | (a5 0 h (j c)).1≠0}:=by ext j;simp[X,and_assoc]
  have fk:af C1:=nE (rt (aI (a:=(2:ℕ))) (nE (av (measurable_const.add (bt.comp aK))) (aI (a:=(1:ℕ))))) (aI (a:=(2:ℕ)))
  rw[this];refine jT fun c=>((sH (C<=c)).inter (jx aI
    (fk.comp (measurable_snd.comp (cb.comp ((a3 0 h).comp (aM ch))))))).inter
   (jv (ce.comp ((a3 0 h).comp (aM c)))
    aI).compl
 have g1:∀j∈a9 C ch h,(∫b,|f (bx h (a6 0 b) (fun c=>a5 0 h (j c)) (l+r,l)) -
    f (bG (a7 ch (bp (a5 0 h (j ch))).2 (l+r,l)))| ∂c3)<=
   8*o*w+2*i*c3.real {b | w<=cL (toNNReal h) (a6 0 b)}+
   (@ite R ((bp (a5 0 h (j ch))).2∈y) (ao _) (2*i) 0)+
   (@ite R (X j) (ao _) (2*i) 0):=fun j hA=>by
  by_cases hy:(bp (a5 0 h (j ch))).2∈y
  · rw[jC hy]
    have h1:(∫b,|f (bx h (a6 0 b) (fun c=>a5 0 h (j c)) (l+r,l)) -
      f (bG (a7 ch (bp (a5 0 h (j ch))).2 (l+r,l)))| ∂c3)<=2*i:=
     (m9 (aH _ fun _=>kh _) (aQ (2*i))
      (aH _ fun b=>(mB _ _).trans (by linarith[b5 (bx h (a6 0 b) (fun c=>a5 0 h (j c)) (l+r,l)),b5 (bG (a7 ch (bp (a5 0 h (j ch))).2 (l+r,l)))]))).trans (by simp)
    have h4:0<= @ite R (X j) (ao _) (2*i) 0:=by split_ifs<;>linarith
    linarith[show 0<=8*o*w by positivity,show 0<=2*i*c3.real {b | w<=cL (toNNReal h) (a6 0 b)} by positivity]
  · rw[jD hy]
    by_cases fs:X j
    · rw[jC fs]
      have h1:(∫b,|f (bx h (a6 0 b) (fun c=>a5 0 h (j c)) (l+r,l)) -
        f (bG (a7 ch (bp (a5 0 h (j ch))).2 (l+r,l)))| ∂c3)<=2*i:=
       (m9 (aH _ fun _=>kh _) (aQ (2*i))
        (aH _ fun b=>(mB _ _).trans (by linarith[b5 (bx h (a6 0 b) (fun c=>a5 0 h (j c)) (l+r,l)),b5 (bG (a7 ch (bp (a5 0 h (j ch))).2 (l+r,l)))]))).trans (by simp)
      linarith[show 0<=8*o*w by positivity,show 0<=2*i*c3.real {b | w<=cL (toNNReal h) (a6 0 b)} by positivity]
    · rw[jD fs];dsimp only[X] at fs;push Not at fs
      let c1:Set dT:={b | w<=cL (toNNReal h) (a6 0 b)}
      have hB:ag c1:=jz aI
       ((e5 (toNNReal h)).comp (bw 0))
      refine(m9 (aH _ fun _=>kh _)
       (show Integrable (fun b:dT=>8*o*w+c1.indicator (fun _=>2*i) b) c3 from(aQ (8*o*w)).add ((aQ (2*i)).indicator hB))
       (aH _ fun b=> ?_)).trans ?_
      · by_cases hb:b∈c1
        · dsimp only;rw[jF hb]
          have ha:=b5 (bx h (a6 0 b) (fun c=>a5 0 h (j c)) (l+r,l));have hc:=b5 (bG (a7 ch (bp (a5 0 h (j ch))).2 (l+r,l)));have hd:0<=8*o*w:=jG (jG (by norm_num) cf) gu.le;exact(mB _ _).trans (by linarith)
        · dsimp only;rw[jB hb,lb]
          exact dr a0 j hA fs hy b (not_le.1 hb)
      · rw[me (aQ (8*o*w)) ((aQ (2*i)).indicator hB),pW,nv,l2,ki hB,lD,jU,k7 (c3.real c1)];linarith
 have hO:=cU C ch h fn;have mP:aZ.real (a9 C ch h)<=8*h:=by rw[gG a0 hF fn];have:exp (-8*(C:R)*h)<=1:=aE (by nlinarith[jV (α:=R) C]);nlinarith
 have ei:c3.real {b | w<=cL (toNNReal h) (a6 0 b)}<=4*exp (-w^2/(2*h)):=by
  have ht:=gL dG (fun b=>(dF b).comp mN)
   (fun t=>co (t:R)) (toNNReal h) (Real.toNNReal_pos.2 a0) gu (fun _ ha=>fy ha)
  rw[jE h a0.le] at ht;simpa only[gM] using ht
 have hg:aZ.real (a9 C ch h∩{j | (bp (a5 0 h (j ch))).2∈y})<=32*h*w:=by
  have:=bA a0;have hN:af (fun j:ℕ->bi=>bp (a5 0 h (j ch))):=cb.comp ((a3 0 h).comp (aM ch));have h1:(aZ.restrict (a9 C ch h)).real ((fun j:ℕ->bi=>bp (a5 0 h (j ch))) ⁻¹' (univ×ˢy))=8*h*exp (-8*(C:R)*h)*bo.real y:=(by rw[jZ,<-jt hN (MeasurableSet.univ.prod bs),cz a0 hF fn,jY,jU,kc,kb,lL,nf,jQ (by positivity),jZ]);rw[rA (hN (MeasurableSet.univ.prod bs)),ql] at h1;have j0:exp (-8*(C:R)*h)<=1:=aE (by nlinarith[jV (α:=R) C]);have oi:aZ.real (a9 C ch h∩{j | (bp (a5 0 h (j ch))).2∈y})=8*h*exp (-8*(C:R)*h)*bo.real y:=by rw[<-h1];congr 1;ext j;simp
  rw[oi]
  calc 8*h*exp (-8*(C:R)*h)*bo.real y
      <=8*h*1*(4*w):=kN (ju j0 (by positivity)) d0 ma (by positivity)
    _=32*h*w:=by ring
 have gd:aZ.real (a9 C ch h∩{j | X j})<=64*IC*h^2:=g9 a0 hF fn C1 rfl e2;have ga:ag {j:ℕ->bi | (bp (a5 0 h (j ch))).2∈y}:=bs.preimage (measurable_snd.comp (cb.comp ((a3 0 h).comp (aM ch))));let rhs:(ℕ->bi)->R:=fun j=>(8*o*w+2*i*c3.real {b | w<=cL (toNNReal h) (a6 0 b)})+{j | (bp (a5 0 h (j ch))).2∈y}.indicator (fun _=>2*i) j+{j | X j}.indicator (fun _=>2*i) j
 have fa:(∫j in a9 C ch h,(∫b,|f (bx h (a6 0 b) (fun c=>a5 0 h (j c)) (l+r,l)) -
    f (bG (a7 ch (bp (a5 0 h (j ch))).2 (l+r,l)))| ∂c3)∂aZ)<=
   (8*o*w+2*i*(4*exp (-w^2/(2*h))))*(8*h)+
   2*i*(32*h*w)+2*i*(64*IC*h^2):=by
  have f1:Integrable (fun _:ℕ->bi=>8*o*w+2*i*c3.real {b | w<=cL (toNNReal h) (a6 0 b)}) aZ:=aQ _
  have fc:Integrable ({j:ℕ->bi | (bp (a5 0 h (j ch))).2∈y}.indicator fun _=>(2*i:R)) aZ:=(aQ _).indicator ga;have ho:Integrable ({j:ℕ->bi | X j}.indicator fun _=>(2*i:R)) aZ:=(aQ _).indicator cl
  have mA:Integrable (fun j:ℕ->bi=>∫b,|f (bx h (a6 0 b) (fun c=>a5 0 h (j c)) (l+r,l))-f (bG (a7 ch (bp (a5 0 h (j ch))).2 (l+r,l)))| ∂c3) aZ:=by
   have k0:Integrable (fun q:dT×(ℕ->bi)=> |f (bx h (a6 0 q.1) (fun c=>a5 0 h (q.2 c)) (l+r,l))-f (bG (a7 ch (bp (a5 0 h (q.2 ch))).2 (l+r,l)))|) (c3.prod aZ):=jO (((hf.continuous.measurable.comp_aemeasurable (fr a0.le (by linarith))).sub
     ((hf.continuous.measurable.comp (bn.comp ((dX ch).comp
      ((measurable_snd.comp (cb.comp ((a3 0 h).comp ((aM ch).comp aL)))).prodMk aI)))).aemeasurable)).abs.aestronglyMeasurable)
     (2*i) (aH _ fun q=>by rw[kd (kh _)];exact(mB _ _).trans ((lK (b5 _) (b5 _)).trans_eq (by ring)))
   exact((l8 (μ:=aZ) (ν:=c3)).integrable_comp_of_integrable k0).integral_prod_left
  refine(setIntegral_mono_on mA.integrableOn ((f1.add fc).add ho).integrableOn hO fun j hA=> ?_).trans ?_
  · have hp:=g1 j hA
    change _<=(8*o*w+2*i*c3.real {b | w<=cL (toNNReal h) (a6 0 b)})+{j | (bp (a5 0 h (j ch))).2∈y}.indicator (fun _=>2*i) j+{j | X j}.indicator (fun _=>2*i) j;by_cases hi:(bp (a5 0 h (j ch))).2∈y<;>by_cases nc:X j<;>simp only[kz,hi,nc,o4,jF,jB,if_true,if_false] at hp ⊢<;>exact hp
  · have hG:(∫j in a9 C ch h,rhs j∂aZ)=(∫j in a9 C ch h,(8*o*w+2*i*c3.real {b | w<=cL (toNNReal h) (a6 0 b)})∂aZ)+(∫j in a9 C ch h,{j | (bp (a5 0 h (j ch))).2∈y}.indicator (fun _=>(2*i:R)) j∂aZ)+(∫j in a9 C ch h,{j | X j}.indicator (fun _=>(2*i:R)) j∂aZ):=(me (f1.add fc).integrableOn ho.integrableOn).trans (congrArg (· +_) (me f1.integrableOn fc.integrableOn))
    change(∫j in a9 C ch h,rhs j∂aZ)<=_;rw[hG,lD,jU,k7 (aZ.real _),ny ga,lD,jU,k7 (aZ.real _),ny cl,lD,jU,k7 (aZ.real _)]
    have mr:(8*o*w+2*i*c3.real {b | w<=cL (toNNReal h) (a6 0 b)})*aZ.real (a9 C ch h)<=(8*o*w+2*i*(4*exp (-w^2/(2*h))))*(8*h):=kN (pu (ju ei (jG nH bc)) (8*o*w))
      mP ma (kB (jG (jG (by norm_num) cf) gu.le) (jG (jG nH bc) (jG (by norm_num) (jA _).le)))
    have hU:0<=2*i:=jG nH bc;exact lK (lK mr (ju hg hU)) (ju gd hU)
 have gm:exp (-w^2/(2*h))<ε/(512*(i+1)):=by
  simpa[Real.dist_eq,abs_of_pos (Real.exp_pos _)] using
   ej (show h∈Ioi (0:R) from a0) (by simpa[Real.dist_eq,abs_of_pos a0] using hZ)
 have hT:h⁻¹*((8*o*w+2*i*(4*exp (-w^2/(2*h))))*(8*h)+2*i*(32*h*w)+2*i*(64*IC*h^2))=64*(i+o)*w+64*i*exp (-w^2/(2*h))+128*i*IC*h:=by field_simp[a0.ne'];ring
 have hE:∀(a b x k:R),0<=a->a<=b->0<=x->x<=ε/(k*b)->0<k->0<b->a*x<=ε/k:=fun _ b _ k _ m0 hx kl _ hb=>(kN m0 kl hx hb.le).trans_eq (by rw[mul_div_assoc',k7 k b,mul_div_mul_left _ _ hb.ne']);have pt:64*(i+o)*w<=ε/4:=by linarith[hE (i+o) (i+o+1) w 256 (by linarith) (by linarith) gu.le (j9 _ _) (by norm_num) (by linarith)]
 have pr:64*i*exp (-w^2/(2*h))<=ε/8:=by linarith[hE i (i+1) _ 512 bc (by linarith) (jA _).le gm.le (by norm_num) (by linarith)]
 have p3:128*i*IC*h<=ε/4:=by
  linarith[hE (i*IC) ((i+1)*(IC+1)) h 512 (jG bc hw)
   (kN (by linarith) (by linarith) hw (by linarith)) a0.le
   (by simpa only[lE] using hI.le) (by norm_num) (mul_pos (by linarith) (by linarith))]
 calc h⁻¹*∫j in a9 C ch h,_∂aZ
     <=h⁻¹*((8*o*w+2*i*(4*exp (-w^2/(2*h))))*(8*h)+2*i*(32*h*w)+2*i*(64*IC*h^2)):=ju fa (aD a0.le)
   _=64*(i+o)*w+64*i*exp (-w^2/(2*h))+128*i*IC*h:=hT
   _<ε:=by linarith
lemma ir {f:R×R->R} (hf:aV f) {l r:R} (hl:0<l) (hr:0<r):Tendsto (fun h:R=>h⁻¹*dK f h l r) (𝓝[>] 0) (𝓝 (aU 8 f (l,r))):=by
 have:=bj;obtain⟨n,⟨bc,b5⟩,⟨b1,hf1'⟩,⟨b4,hf2'⟩⟩:=hf;set g:=max 0 bc;set a1:=max 0 b1;set a2:=max 0 b4;have k:0<=g:=kr _ _;have v:∀p,|f p| <=g:=fun p=>(b5 p).trans (kZ _ _);have b2:0<=a1:=kr _ _;have dl:∀p,‖fderiv R f p‖<=a1:=fun p=>(hf1' p).trans (kZ _ _);have bs:0<=a2:=kr _ _;have fn:∀p,‖fderiv R (fderiv R f) p‖<=a2:=fun p=>(hf2' p).trans (kZ _ _);have i:∀x y,|f x-f y| <=2*g:=fun x y=>(mB _ _).trans (by linarith[v x,v y]);set C:=2*(floor (l+r)+1)+2;let ψ:R->dT×(ℕ->bi)->R:=fun h q=>f (bx h (a6 0 q.1) (fun c=>a5 0 h (q.2 c)) (l+r,l))-f (l,r)
 have X:∀{h:R},0<=h->Integrable (ψ h) (c3.prod aZ):=fun {h} hh=>jO ((n.continuous.measurable.comp_aemeasurable
   (fr hh (by linarith))).aestronglyMeasurable.sub oY)
   (2*g) (aH _ fun q=>(js _).trans_le (i _ _))
 have c0:∀{h:R},0<=h->Integrable (fun j=>∫b,ψ h (b,j)∂c3) aZ:=fun hh=>((l8 (μ:=aZ) (ν:=c3)).integrable_comp_of_integrable
   (X hh)).integral_prod_left
 let F:Set (ℕ->bi)->R->R:=fun S h=>h⁻¹*∫j in S,(∫b,ψ h (b,j)∂c3)∂aZ;obtain⟨dr,fg,c1⟩:=ie n fn l r;have ab:Tendsto (fun h:R=>exp (-8*(C:R)*h)) (𝓝[>] 0) (𝓝 1):=by have hc:Continuous (fun h:R=>exp (-8*(C:R)*h)):=Real.continuous_exp.comp (continuous_const.mul aP);simpa using(hc.continuousAt (x:=0)).tendsto.mono_left n1
 have e3:Tendsto (fun h=>F (b0 C h) h) (𝓝[>] 0) (𝓝 ((1/2:R)*(deriv (fun x=>deriv (fun x'=>f (x',r)) x) l -
    2*deriv (fun x=>deriv (fun y=>f (x,y)) r) l+
    deriv (fun y=>deriv (fun y'=>f (l,y')) y) r))):=by
  rw[<-c1,<-lL ((1/2:R)*_)]
  refine(ab.mul (gl dG (fun b=>(dF b).comp mN)
   (fun b=>dC ka b) (fun t=>co (t:R)) (fun _ ha=>fy ha)
   dr k (fun z=>v (l+z,r-z)) bs fg hl hr).2).congr' ?_
  filter_upwards[Ioo_mem_nhdsGT ks] with h ⟨hh0,hh1⟩
  dsimp only[F,ψ]
  rw[kg (c6 C h) fun j ei=>ky (aH _ fun b=>by
     rw[fL hh0.le hl hr ei (bk 0 b) (by simp[a6])]),
   lD,jU,eE hh0.le hh1.le C]
  simp_rw[gM];simp[add_zero,sub_zero];ring
 let o:ℕ->dp->R:=fun d m=>f (bG (a7 d m (l+r,l)))-f (l,r)
 have b3:∀d,af (o d):=fun d=>(n.continuous.measurable.comp
  (bn.comp ((dX d).comp (measurable_id.prodMk aI)))).sub aI
 have d0:∀d∈ac C,Tendsto (fun h=>F (a9 C d h) h) (𝓝[>] 0)
   (𝓝 (8*∫m,o d m∂bo)):=fun d e1=>by
  have w:=aA e1;have cf:∀h,af (fun j:ℕ->bi=>bp (a5 0 h (j d))):=fun h=>cb.comp ((a3 0 h).comp (aM d));let J1:R->R:=fun h=>h⁻¹*∫j in a9 C d h,o d (bp (a5 0 h (j d))).2∂aZ
  have fs:Tendsto J1 (𝓝[>] 0) (𝓝 (8*∫m,o d m∂bo)):=by
   have h0:Tendsto (fun h:R=>8*exp (-8*(C:R)*h)*∫m,o d m∂bo) (𝓝[>] 0)
    (𝓝 (8*1*∫m,o d m∂bo)):=(tendsto_const_nhds.mul ab).mul kx
   rw[kJ] at h0;refine h0.congr' ?_
   filter_upwards[Ioo_mem_nhdsGT ks] with h ⟨hh0,hh1⟩
   have:=bA hh0
   have h1:=(kQ (μ:=aZ.restrict (a9 C d h)) (cf h).aemeasurable
    (f:=o d∘Prod.snd) (by rw[cz hh0 hh1.le w];exact((b3 d).comp aL).aestronglyMeasurable)).symm
   rw[cz hh0 hh1.le w,integral_smul_measure,jQ (by positivity),jU] at h1;dsimp only[comp_apply] at h1;rw[<-kQ (μ:=Measure.prod (db 0 h hh0) bo) (f:=o d) measurable_snd.aemeasurable (by rw[mV,kb,l2];exact(b3 d).aestronglyMeasurable),mV,kb,l2] at h1
   dsimp only[J1];rw[h1];field_simp[hh0.ne']
  suffices hd:Tendsto (fun h=>F (a9 C d h) h - J1 h) (𝓝[>] 0) (𝓝 0) by simpa using fs.add hd
  refine oT ?_ (gI n k v b2 dl hl hr rfl w)
  filter_upwards[Ioo_mem_nhdsGT ks] with h ⟨hh0,_⟩
  have s:∀h,af (fun j:ℕ->bi=>o d (bp (a5 0 h (j d))).2):=fun h=>(b3 d).comp (measurable_snd.comp (cf h))
  have e2:IntegrableOn (fun j=>o d (bp (a5 0 h (j d))).2) (a9 C d h) aZ:=(jO (s h).aestronglyMeasurable (2*g)
    (aH _ fun _=>(js _).trans_le (i _ _))).integrableOn
  dsimp only[F,J1];rw[<-mul_sub,<-k8 (c0 hh0.le).integrableOn e2,norm_mul,kd (aD hh0.le)]
  refine ju ((ox _).trans
   (m9 (aH _ fun _=>lG _) ?_ (aH _ fun j=> ?_))) (aD hh0.le)
  · simpa only[IntegrableOn,comp_apply,Prod.swap,Pi.sub_apply,ψ,o,pj,js] using((jO (((X hh0.le).aestronglyMeasurable.sub
     ((s h).comp aL).aestronglyMeasurable).norm) (2*g)
     (aH _ fun q=>by rw[kd (lG _),js];dsimp[ψ,o];rw[pj];exact i _ _)|>(l8 (μ:=aZ) (ν:=c3)).integrable_comp_of_integrable).integral_prod_left).integrableOn
  · obtain⟨G,fc,ej⟩:=dQ hh0.le
    have fa:Integrable (fun b=>ψ h (b,j)) c3:=jO
     (((n.continuous.measurable.comp (fc.comp ((bw 0).prodMk aI))).aestronglyMeasurable.congr
      (aH _ fun b=>by
       have hc:=bT (bk 0 b)
       dsimp;rw[ej (a6 0 b,(fun c=>a5 0 h (j c),(l+r,l)))
        (hc.symm▸bk 0 b) (by linarith) (fun c e he=>(bv he).1.le),hc])).sub
      oY) (2*g) (aH _ fun _=>(js _).trans_le (i _ _))
    let z:=o d (bp (a5 0 h (j d))).2;have hz:(∫b,ψ h (b,j)∂c3)-z=∫b,(ψ h (b,j)-z)∂c3:=by simpa using(k8 fa (aQ z)).symm
    dsimp only;rw[hz];exact(ox _).trans_eq (by simp only[z,ψ,o,pj,js])
 have fk:Tendsto (fun h=>F (ed C h) h) (𝓝[>] 0) (𝓝 0):=oT (a:=fun h:R=>64*g*(C:R)^2*h) (by
   filter_upwards[Ioo_mem_nhdsGT ks] with h ⟨hh0,hh1⟩
   dsimp only[F];rw[norm_mul,kd (aD hh0.le)]
   exact(ju ((qe (mL _ _) fun j _=>(qq (aH _ fun _=>(js _).trans_le (i _ _))).trans_eq
     (by rw[nv,kJ])).trans
    (ju (fJ hh0 hh1.le C) (by positivity)))
    (aD hh0.le)).trans_eq (by field_simp[hh0.ne'];ring))
   (by have hc:Continuous fun h:R=>64*g*(C:R)^2*h:=continuous_const.mul aP;simpa using(hc.continuousAt (x:=0)).tendsto.mono_left n1)
 have bb:=(e3.add (o6 (ac C) d0)).add fk
 rw[lb,<-mG,iI f k n.continuous v hl hr,show(1/2:R)*(deriv (fun x=>deriv (fun x'=>f (x',r)) x) l -
   2*deriv (fun x=>deriv (fun y=>f (x,y)) r) l+
   deriv (fun y=>deriv (fun y'=>f (l,y')) y) r)+
   8*(barrierJumpOp (fun u=>f (u,r)) l+barrierJumpOp (fun u=>f (l,u)) r)=
   aU 8 f (l,r) by
   unfold aU barrierGenerator;ring] at bb
 refine bb.congr' ?_
 filter_upwards[Ioo_mem_nhdsGT ks] with h ⟨hh0,_⟩
 have cl:∀d∈ac C,ag (a9 C d h):=fun d hc=>cU C d h (aA hc);have cd:=nr _ cl;have a0:=c0 hh0.le;dsimp only[F];rw[<-mG,<-mul_add,<-mul_add];congr 1
 rw[<-integral_biUnion_finset (Finset.range C) cl
   (fun _ _ c2 fm e0=>Set.disjoint_left.2 fun j a b=>by
    have:=a.2 c2 (aA fm) e0.symm;have:=b.1;omega) (fun _ _=>a0.integrableOn),
  <-o8 (Set.disjoint_left.2 fun j a b=>by
    simp only[mK,lw] at b;rcases b with⟨d,hc,h1,_⟩;have:=a d hc;omega)
   cd a0.integrableOn a0.integrableOn,
  ed,integral_add_compl ((c6 C h).union cd) a0,
  dK,nZ _ (X hh0.le)]
lemma c4 (r:K):af (fun q:R×WO=>(WL (max 0 (min (r:R) q.1)) q.2,WR (max 0 (min (r:R) q.1)) q.2)):=dE r.2
  (fun s _=>(bn.comp (cC s)).comp aL)
  (fun q s a=>bZ.continuousAt.comp_continuousWithinAt ((cO q.2).1 s a.1))
  ((continuous_const.max (continuous_const.min aP)).measurable.comp aK)
  (fun _=>⟨kr _ _,max_le r.2 (kt _ _)⟩)
lemma gg (d C₁:R) (b1:0<=d) (a1:0<=C₁):(∀u:R,0<=u->Integrable (fun c=>d+C₁*(WL u c+WR u c)) WP∧∫c,(d+C₁*(WL u c+WR u c))∂WP=d+2*C₁)∧(∀a b:R,0<=a->a<=b->Integrable (fun q:WO×R=>d+C₁*(WL (max 0 (min b q.2)) q.1+WR (max 0 (min b q.2)) q.1))
    (WP.prod (volume.restrict (Icc a b))))∧
  (∀(T:R) (c:WO),∃B:R,0<=B∧∀u∈Icc (0:R) T,WL u c+WR u c<=B):=by
 have:=de
 have h1:∀u:R,0<=u->Integrable (fun c=>d+C₁*(WL u c+WR u c)) WP∧∫c,(d+C₁*(WL u c+WR u c))∂WP=d+2*C₁:=fun u hu=>by
  have o:=(il u hu).map_eq;have r:af (WL u):=measurable_fst.comp (bn.comp (cC u));have p:af (WR u):=measurable_snd.comp (bn.comp (cC u));have t:Integrable (id:R->R) (expMeasure 1):=eQ;have bb:∫x:R,x∂expMeasure 1=1:=(by simpa using dB 1);have y:∀{Y:WO->R},af Y->WP.map Y=expMeasure 1->Integrable Y WP∧∫c,Y c∂WP=1:=fun {Y} hmY hmp=>⟨(pC (f:=Y) (g:=id) (hmp.symm▸t.aestronglyMeasurable) hmY.aemeasurable).1 (hmp.symm▸t),(kQ (φ:=Y) (f:=id) hmY.aemeasurable (hmp.symm▸t.aestronglyMeasurable)).symm.trans (by rw[hmp];exact bb)⟩
  have hL:=y r (by rw[show WL u=Prod.fst∘fun c=>(WL u c,WR u c) from rfl,<-jw aK (r.prodMk p),o,lo,kb,l2]);have hR:=y p (by rw[show WR u=Prod.snd∘fun c=>(WL u c,WR u c) from rfl,<-jw aL (r.prodMk p),o,mV,kb,l2]);have n:Integrable (fun c=>C₁*(WL u c+WR u c)) WP:=(hL.1.add hR.1).const_mul C₁;refine⟨(aQ d).add n,?_⟩
  have X:∫c,(WL u c+WR u c)∂WP=2:=by rw[me hL.1 hR.1,hL.2,hR.2];norm_num
  rw[me (aQ d) n,pW,nv,l2,kj,X];ring
 refine⟨h1,fun a b ha bs=> ?_,fun T c=> ?_⟩
 · have:ai (volume.restrict (Icc a b)):=⟨by rw[kT,nq];exact ke⟩
   have w:af (fun q:WO×R=>d+C₁*(WL (max 0 (min b q.2)) q.1+WR (max 0 (min b q.2)) q.1)):=by
    have z:af (fun q:WO×R=>(WL (max 0 (min b q.2)) q.1,WR (max 0 (min b q.2)) q.1)):=by have h0:=(c4 (toNNReal b)).comp nW;simpa only[comp_def,Prod.swap,jE b (ha.trans bs)] using h0
    exact measurable_const.add (measurable_const.mul ((measurable_fst.comp z).add (measurable_snd.comp z)))
   refine⟨w.aestronglyMeasurable,?_⟩
   rw[hasFiniteIntegral_def,sM _ w.aemeasurable.enorm];have v:∀u:R,∫⁻ c,‖d+C₁*(WL (max 0 (min b u)) c+WR (max 0 (min b u)) c)‖ₑ∂WP=ofReal (d+2*C₁):=fun u=>by rw[<-ofReal_integral_norm_eq_lintegral_enorm (h1 _ (kr _ _)).1,ky (aH _ fun c=>kd (by have:=dU (max 0 (min b u)) c;have:=dV (max 0 (min b u)) c;positivity)),(h1 _ (kr _ _)).2]
   simp_rw[v];rw[rg];exact qj ke (mL _ _)
 · have a0:∀l:List Ev,0<=(l.map fun e=>bg e.2.1).sum:=fun _=>mo fun _ hm=>by rcases List.mem_map.1 hm with⟨_,_,rfl⟩;exact br _
   have s:∀j,0<=eb (fun i=>a5 0 1 (c.2.2 j i)):=fun _=>kB (a0 _) (a0 _)
   have a2:∀k:N,(b7 k c).1<=(eK c.1).1+∑j∈ac k,eb (fun i=>a5 0 1 (c.2.2 j i)):=fun k=>by
    induction k with
    | zero=>simp[b7]
    | succ m ih=>
     rw[ku];dsimp only[b7];linarith[(cZ (a6 (m:R) c.2.1) 1 (fun i=>a5 0 1 (c.2.2 m i)) (bY m c)).2]
   refine⟨(eK c.1).1+∑j∈ac (floor T+1),eb (fun i=>a5 0 1 (c.2.2 j i)),kB (fp c.1) (lW fun j _=>s j),fun u hu=> ?_⟩
   change(bG (bU u c)).1+(bG (bU u c)).2<=_;rw[(dW (cN u c)).2.2];by_cases ab:u<=0
   · rw[show bU u c=eK c.1 from jC ab]
     linarith[lW fun j (_:j∈ac (floor T+1))=>s j]
   · rw[show bU u c=_ from jD ab];set k:=floor u
     have b3:=(cZ (a6 (k:R) c.2.1) (u-(k:R)) (fun i=>a5 0 (u-(k:R)) (c.2.2 k i)) (bY k c)).2;have b2:=gN (by linarith[jM u]:u-(k:R)<=1) (c.2.2 k);have bc:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (lX (nG hu.2))) fun j _ _=>s j;rw[ku] at bc;linarith[a2 k]
lemma i6:aW 8 WF WP WL WR where
 nonneg_left:=fun t _ d=>dU t d
 nonneg_right:=fun t _ d=>dV t d
 adapted_left:=jl
 adapted_right:=jm
 cadlag_left:=jn
 cadlag_right:=jo
 stopped_martingale:=fun f o=>by
  refine⟨dR o,fun s t b2=> ?_⟩
  obtain⟨gm,hx⟩:=o.2.1;obtain⟨ho,hG⟩:=o.2.2.2;obtain⟨a0,y,hg,c1,hO⟩:=cX (lam:=8) (by norm_num) o;have e1:∀u d,|aU 8 f (WL u d,WR u d)| <=a0+y*(WL u d+WR u d):=fun u d=>hO _ _ (dU u d) (dV u d);set Mg:=a0+2*y;have m0:0<=Mg:=(by positivity);set i:=max 0 gm;set bc:=max 0 ho;have g2:0<=i:=kr _ _;have a1:∀p,|f p| <=i:=fun p=>(hx p).trans (kZ _ _);have gT:0<=bc:=kr _ _;have mA:∀p,‖fderiv R (fderiv R f) p‖<=bc:=fun p=>(hG p).trans (kZ _ _);obtain⟨hLR_int,z,b4⟩:=gg a0 y hg c1
  have cs:∀(r:K) (d:WO) (b:Set R),ag b->b⊆Icc 0 (r:R)->IntegrableOn (fun u=>aU 8 f (WL u d,WR u d)) b:=fun r d b m g3=>by
   obtain⟨B,_,h8⟩:=b4 (r:R) d;have:ai (volume.restrict b):=⟨by rw[kT];exact(md g3).trans_lt (by rw[nq];exact ke)⟩
   have hm:af (fun u:R=>aU 8 f (WL (max 0 (min (r:R) u)) d,WR (max 0 (min (r:R) u)) d)):=(bK 8 o).measurable.comp
     ((c4 r).comp (measurable_id.prodMk aI))
   refine(jO hm.aestronglyMeasurable.restrict (a0+y*B) (aH _ fun u=>by
    rw[js];have h1:=e1 (max 0 (min (r:R) u)) d;have h2:=ju (h8 (max 0 (min (r:R) u)) ⟨kr _ _,max_le r.2 (kt _ _)⟩) c1;linarith)).congr ?_
   filter_upwards[k5 m] with u l
   rw[j2 (g3 l).2,kA (g3 l).1]
  have dr:∀r:K,Integrable (stoppedMartingaleProcess 8 WL WR f r) WP:=fun r=>by
   have h1:Integrable (fun d=>f (WL (min (exitTime WL WR d) (r:E)).toReal d,WR (min (exitTime WL WR d) (r:E)).toReal d)-f (WL 0 d,WR 0 d)) WP:=jO (((o.1.continuous.measurable.comp ((dn r).mono (WF.le r) ka)).sub
     (o.1.continuous.measurable.comp (bn.comp (cC 0)))).aestronglyMeasurable)
     (2*i) (aH _ fun d=>by rw[js];exact(mB _ _).trans (by linarith[a1 (WL (min (exitTime WL WR d) (r:E)).toReal d,WR (min (exitTime WL WR d) (r:E)).toReal d),a1 (WL 0 d,WR 0 d)]))
   have h2:Integrable (fun d=>∫u in Icc (0:R) (r:R)∩beforeExit WL WR d,aU 8 f (WL u d,WR u d)) WP:=by
    let G:WO×R->R:=fun q=>if 0<=q.2∧q.2<(min (exitTime WL WR q.1) (r:E)).toReal
     then aU 8 f (WL (max 0 (min (r:R) q.2)) q.1,WR (max 0 (min (r:R) q.2)) q.1) else 0
    have j0:af G:=j4
     ((jz aI aL).inter
      (jx aL (((eg r).mono (WF.le r) ka).comp aK)))
     ((bK 8 o).measurable.comp ((c4 r).comp nW))
     aI
    have h5:Integrable G (WP.prod (volume.restrict (Icc 0 (r:R)))):=(z 0 (r:R) ka r.2).mono' j0.aestronglyMeasurable (aH _ fun q=>by
      rw[js];dsimp only[G];split_ifs
      · exact e1 _ q.1
      · rw[nT];have:=dU (max 0 (min (r:R) q.2)) q.1;have:=dV (max 0 (min (r:R) q.2)) q.1;positivity)
    refine h5.integral_prod_left.congr (aH _ fun d=> ?_)
    have b5:ag (beforeExit WL WR d):=(jz aI aJ).inter (jx measurable_id.ennreal_ofReal aI)
    have e0:(∫u in Icc (0:R) (r:R),G (d,u))=∫u in Icc (0:R) (r:R)∩beforeExit WL WR d,aU 8 f (WL u d,WR u d):=by
     rw[<-ny b5,<-lk (Ico_ae_eq_Icc (α:=R))]
     refine kg nD fun u l=>by
      dsimp only[G,beforeExit];have k0:min (exitTime WL WR d) (r:E)≠ ⊤ :=((j9 _ _).trans_lt qk).ne;have hB:ofReal u<(r:E):=by rw[<-lJ];exact(kw (l.1.trans_lt l.2)).2 l.2
      have f1:u<(min (exitTime WL WR d) (r:E)).toReal↔ofReal u<exitTime WL WR d:=(by rw[<-os l.1 k0,lt_min_iff,and_iff_left hB]);by_cases hc:ofReal u<exitTime WL WR d
      · have hm:u∈beforeExit WL WR d:=⟨l.1,hc⟩
        rw[jC ⟨l.1,f1.2 hc⟩,j2 l.2.le,kA l.1];exact(ss hm (fun v=>aU 8 f (WL v d,WR v d))).symm
      · have hm:u∉beforeExit WL WR d:=fun h=>hc h.2
        rw[jD fun h=>hc (f1.1 h.2)];exact(rQ hm (fun v=>aU 8 f (WL v d,WR v d))).symm
    exact e0
   exact h1.sub h2
  refine(ae_eq_condExp_of_forall_setIntegral_eq (WF.le s) (dr t) (fun A hA _=>(dr s).integrableOn)
   (fun A hA _=> ?_) (dR o s).aestronglyMeasurable).symm
  have bs:ag A:=WF.le s A hA;let φ:R->R:=fun u=>∫d in A,f (WL (min (exitTime WL WR d) (ofReal u)).toReal d,WR (min (exitTime WL WR d) (ofReal u)).toReal d)∂WP;let ψ:R->R:=fun u=>∫d in A,(if ofReal u<exitTime WL WR d then aU 8 f (WL u d,WR u d) else 0)∂WP
  have cl:ContinuousOn φ (Icc (s:R) (t:R)):=fun u l=>by
   have j:0<=u:=s.2.trans l.1
   refine continuousWithinAt_of_dominated (bound:=fun _=>i)
    (aq fun v=>((o.1.continuous.measurable.comp
     ((dn (toNNReal v)).mono (WF.le _) ka)).aestronglyMeasurable.congr
     (aH _ fun d=>by
      by_cases hv:0<=v
      · change f (WL (min (exitTime WL WR d) (toNNReal v:E)).toReal d,WR (min (exitTime WL WR d) (toNNReal v:E)).toReal d)=_;rfl
      · change f (WL (min (exitTime WL WR d) (toNNReal v:E)).toReal d,WR (min (exitTime WL WR d) (toNNReal v:E)).toReal d)=_;rw[pd (not_le.1 hv).le,m6 (not_le.1 hv).le];simp)).restrict)
    (aq fun v=>aH _ fun d=>by rw[js];exact a1 _)
    (aQ i) ?_
   have hh:∀ᵐ d:WO∂WP,al (fun x=>f (WL x d,WR x d)) (Ici 0) u:=by
    rcases j7 j with rfl | g1
    · exact aH _ fun d=>o.1.continuous.continuousAt.comp_continuousWithinAt
       (bZ.continuousAt.comp_continuousWithinAt ((cO d).1 0 ka))
    · exact(iq g1).mono fun d h=>(o.1.continuous.continuousAt.comp h).continuousWithinAt
   filter_upwards[ml hh] with d gd
   have fm:al (fun v:R=>(min (exitTime WL WR d) (ofReal v)).toReal)
     (Icc (s:R) (t:R)) u:=
    (ContinuousAt.comp (g:=toReal) (f:=fun v:R=>min (exitTime WL WR d) (ofReal v)) (ENNReal.continuousAt_toReal (((j9 _ _).trans_lt ke).ne)) (continuous_const.min ENNReal.continuous_ofReal).continuousAt).continuousWithinAt
   by_cases k:exitTime WL WR d<ofReal u
   · have w:exitTime WL WR d≠ ⊤ :=k.ne_top
     have hE:0<u:=by by_contra h;rw[pd (not_lt.1 h)] at k;exact not_lt_zero k
     have hi:(exitTime WL WR d).toReal<u:=by rwa[<-kw hE,jR w]
     exact continuousWithinAt_const.congr_of_eventuallyEq
      (by
        filter_upwards[n1 (Ioi_mem_nhds hi)] with v hv
        have b1:exitTime WL WR d<=ofReal v:=by rw[<-jR w];exact jJ (le_of_lt hv)
        change f (WL (min (exitTime WL WR d) (ofReal v)).toReal d,WR (min (exitTime WL WR d) (ofReal v)).toReal d)=_;rw[kC b1]) (by rw[kC k.le])
   · have hb:(min (exitTime WL WR d) (ofReal u)).toReal=u:=by
      rw[j2 (not_lt.1 k),jQ j]
     have hK:al (fun x=>f (WL x d,WR x d)) (Ici 0)
       (min (exitTime WL WR d) (ofReal u)).toReal:=hb.symm▸gd
     exact ContinuousWithinAt.comp (g:=fun x:R=>f (WL x d,WR x d)) hK fm fun _ _=>kf
  have ej:IntervalIntegrable ψ volume (s:R) (t:R):=(rI (μ:=volume) (c:=Mg)).mono_fun'
    (by
     have i1:af (fun q:R×WO=>A.indicator (fun d=>if ofReal q.1<exitTime WL WR d then
        aU 8 f (WL (max 0 (min (t:R) q.1)) d,WR (max 0 (min (t:R) q.1)) d) else 0) q.2):=
      pP (j4
       (jx (measurable_id.ennreal_ofReal.comp aK)
        (dD.comp aL))
       ((bK 8 o).measurable.comp
        (c4 t))
       aI) (bs.preimage aL)
     have hd:StronglyMeasurable (fun u:R=>∫d,A.indicator (fun d=>if ofReal u<exitTime WL WR d then aU 8 f (WL (max 0 (min (t:R) u)) d,WR (max 0 (min (t:R) u)) d) else 0) d∂WP):=i1.stronglyMeasurable.integral_prod_right';refine hd.aestronglyMeasurable.restrict.congr ?_
     rw[uIoc_of_le (show(s:R)<=(t:R) from b2)];filter_upwards[k5 mm] with u l
     dsimp only[ψ];rw[<-ki bs];refine ky (aH _ fun d=> ?_)
     by_cases cf:d∈A
     · simp[cf,min_eq_right l.2,max_eq_right (s.2.trans l.1.le)]
     · simp[cf])
    (by
     rw[uIoc_of_le (show(s:R)<=(t:R) from b2)];filter_upwards[k5 mm] with u l
     dsimp only[ψ];have j:0<=u:=s.2.trans l.1.le;have hn:=(hLR_int u j).1
     have mr:af (fun d=>if ofReal u<exitTime WL WR d then aU 8 f (WL u d,WR u d) else 0):=j4 (jx aI dD)
       ((bK 8 o).measurable.comp (bn.comp (cC u))) aI
     have fc:∀d,0<=a0+y*(WL u d+WR u d):=fun d=>by have:=dU u d;have:=dV u d;positivity
     have b1:∀d,‖if ofReal u<exitTime WL WR d then aU 8 f (WL u d,WR u d) else 0‖<=a0+y*(WL u d+WR u d):=fun d=>by split_ifs;(rw[js];exact e1 u d);(rw[norm_zero];exact fc d)
     exact(ox _).trans
      (((qh (hn.restrict.mono' mr.aestronglyMeasurable.restrict (aH _ b1)).norm hn.restrict
       (fun d=>by simpa using b1 d)).trans (po hn (aH _ fc))).trans (by linarith[(hLR_int u j).2])))
  have fa:∀u∈Ico (s:R) (t:R),HasDerivWithinAt φ (ψ u) (Ioi u) u:=fun u l=>by
   have j:0<=u:=s.2.trans l.1;have ih:s<=toNNReal u:=by rw[<-n7,jE u j];exact l.1
   have h4:MeasurableSet[WF (toNNReal u)] A:=WF.mono ih A hA;rcases h4 with⟨Ap,fE,fs⟩;obtain⟨gu,X,ei⟩:=e8 (s:=u) (t:=toNNReal u) (by rw[jE u j])
   have hk:MeasurableSet[WF (toNNReal u)] {d | ofReal u<exitTime WL WR d}:=by
    have e2:{d:WO | ofReal u<exitTime WL WR d}={d:WO | ∃r∈Icc 0 u,WL r d*WR r d=0}ᶜ:=by
     ext d;simp only[kz,nU];constructor
     · rintro k ⟨r,⟨hr0,fn⟩,h0⟩
       exact nk k ((sa (show ofReal r∈{x:E | ∃v:R,0<=v∧x=ofReal v∧WL v d*WR v d=0} from⟨r,hr0,rfl,h0⟩)).trans (jJ fn))
     · intro hq
       have g1:0<WL u d*WR u d:=kX (jG (dU u d) (dV u d)) fun h0=>hq ⟨u,⟨j,ka⟩,h0.symm⟩
       have kl:al (fun r=>WL r d*WR r d) (Ici u) u:=((continuous_fst.comp bZ).continuousAt.comp_continuousWithinAt ((cO d).1 u j)).mul
         ((continuous_snd.comp bZ).continuousAt.comp_continuousWithinAt ((cO d).1 u j))
       obtain⟨δ,mP,hs⟩:=Metric.mem_nhdsWithin_iff.1 (kl.eventually (Ioi_mem_nhds g1));refine oo ((kw (by linarith)).2 (show u<u+δ/2 by linarith)) (le_sInf ?_)
       rintro _ ⟨r,hr0,rfl,h0⟩;refine jJ ?_
       by_contra k;push Not at k;by_cases fn:r<=u
       · exact hq ⟨r,⟨hr0,fn⟩,h0⟩
       · have:0<WL r d*WR r d:=hs ⟨by simp[Real.dist_eq,abs_of_pos (show 0<r-u by linarith)];linarith,(not_le.1 fn).le⟩
         linarith
    rw[e2];exact(fX j (by rw[jE u j])).compl
   rcases hk with⟨Bp,hz,ht⟩;let b:Set (gA (toNNReal u)):=Ap∩Bp;have m:ag b:=fE.inter hz;have n:bB (toNNReal u) ⁻¹' b=bB (toNNReal u) ⁻¹' Ap∩{d | ofReal u<exitTime WL WR d}:=by change bB (toNNReal u) ⁻¹' Ap∩bB (toNNReal u) ⁻¹' Bp=_;rw[ht]
   have hZ:∀{h:R},0<h->h<=1->u+h<=(floor u:R)+1->h⁻¹*(φ (u+h)-φ u)=∫d in bB (toNNReal u) ⁻¹' b,h⁻¹*dK f h (WL u d) (WR u d)∂WP:=by
    intro h hh0 hh1 huh
    have bb:∀v:R,IntegrableOn (fun d=>f (WL (min (exitTime WL WR d) (ofReal v)).toReal d,WR (min (exitTime WL WR d) (ofReal v)).toReal d)) (bB (toNNReal u) ⁻¹' Ap) WP:=fun v=>(jO (((o.1.continuous.measurable.comp
      ((dn (toNNReal v)).mono (WF.le _) ka)).aestronglyMeasurable.congr
      (aH _ fun d=>by
       by_cases hv:0<=v
       · change f (WL (min (exitTime WL WR d) (toNNReal v:E)).toReal d,WR (min (exitTime WL WR d) (toNNReal v:E)).toReal d)=_;rfl
       · change f (WL (min (exitTime WL WR d) (toNNReal v:E)).toReal d,WR (min (exitTime WL WR d) (toNNReal v:E)).toReal d)=_;rw[pd (not_le.1 hv).le,m6 (not_le.1 hv).le];simp)))
      i (aH _ fun d=>by rw[js];exact a1 _)).integrableOn
    dsimp only[φ];rw[<-fs,<-k8 (bb (u+h)) (bb u)]
    have hR:(∫d in bB (toNNReal u) ⁻¹' Ap,(f (WL (min (exitTime WL WR d) (ofReal (u+h))).toReal d,WR (min (exitTime WL WR d) (ofReal (u+h))).toReal d) -
      f (WL (min (exitTime WL WR d) (ofReal u)).toReal d,WR (min (exitTime WL WR d) (ofReal u)).toReal d))∂WP)=
      ∫d in bB (toNNReal u) ⁻¹' b,(f (bx h (cD (toNNReal u) h d).1 (cD (toNNReal u) h d).2 (bU u d)) -
       f (bG (bU u d)))∂WP:=by
     rw[<-ki (WF.le _ _ ⟨Ap,fE,rfl⟩), <-ki (WF.le _ _ ⟨b,m,rfl⟩)];refine ky (aH _ fun d=> ?_)
     by_cases h1:d∈bB (toNNReal u) ⁻¹' Ap
     · by_cases h2:ofReal u<exitTime WL WR d
       · have c0:d∈bB (toNNReal u) ⁻¹' b:=by rw[n];exact⟨h1,h2⟩
         rw[jF h1,jF c0,gV j hh0.le huh h2,j2 h2.le,jQ j];rfl
       · have c0:d∉bB (toNNReal u) ⁻¹' b:=by rw[n];exact fun h=>h2 h.2
         have b1:exitTime WL WR d<=ofReal u:=not_lt.1 h2;rw[jF h1,jB c0,kC b1,kC (b1.trans (jJ (by linarith))),l0]
     · have c0:d∉bB (toNNReal u) ⁻¹' b:=fun h=>h1 h.1
       rw[jB h1,jB c0]
    obtain⟨F,hF,hJ⟩:=dQ hh0.le;let a2:gA (toNNReal u)×((K->R)×(N->bl))->R:=fun q=>b.indicator (fun p=>if 0<=(gu p).1 then f (F (q.2.1,(q.2.2,gu p)))-f (bG (gu p)) else 0) q.1
    have hI:af a2:=pP
     (j4 (jz aI (measurable_fst.comp (X.comp aK)))
      ((o.1.continuous.measurable.comp (hF.comp ((measurable_fst.comp aL).prodMk
       ((measurable_snd.comp aL).prodMk (X.comp aK))))).sub
       (o.1.continuous.measurable.comp (bn.comp (X.comp aK))))
      aI) (m.preimage aK)
    have hj:af (fun d:WO=>(bB (toNNReal u) d,cD (toNNReal u) h d)):=(dA (toNNReal u)).prodMk
      ((bw _).comp (measurable_fst.comp aL)|>.prodMk
       (aN _ fun ch=>(cA _ _).comp
        ((aM ch).comp ((aM _).comp (measurable_snd.comp aL)))))
    have h1:(∫d in bB (toNNReal u) ⁻¹' b,(f (bx h (cD (toNNReal u) h d).1 (cD (toNNReal u) h d).2 (bU u d)) -
      f (bG (bU u d)))∂WP)=∫d,a2 (bB (toNNReal u) d,cD (toNNReal u) h d)∂WP:=by
     rw[<-ki (WF.le _ _ ⟨b,m,rfl⟩)];refine ky (aH _ fun d=> ?_)
     by_cases hm:bB (toNNReal u) d∈b
     · have hS:0<=(bU u d).1:=cN u d
       have hT:bS (cD (toNNReal u) h d).1=(cD (toNNReal u) h d).1:=bT (bk _ _)
       have he:=hJ ((cD (toNNReal u) h d).1,((cD (toNNReal u) h d).2,bU u d))
        (hT.symm▸bk _ _) hS
        (fun ch e he=>(cI he).1.le)
       have hm':d∈bB (toNNReal u) ⁻¹' b:=hm;rw[jF hm'];dsimp only[a2];rw[jF hm,<-ei d,jC hS,he,hT]
     · have hm':d∉bB (toNNReal u) ⁻¹' b:=hm
       rw[jB hm'];dsimp only[a2];rw[jB hm]
    have e3:∀ᵐ p∂WP.map (bB (toNNReal u)),p∈b->0<=(gu p).1∧0<(bG (gu p)).1∧0<(bG (gu p)).2:=by
     have f2:ag {p:gA (toNNReal u) | p∈b->0<=(gu p).1∧0<(bG (gu p)).1∧0<(bG (gu p)).2}:=by
      convert m.compl.union ((jz aI (measurable_fst.comp X)).inter
       ((jx aI (measurable_fst.comp (bn.comp X))).inter
        (jx aI (measurable_snd.comp (bn.comp X))))) using 1
      ext p;simp only[kz,nM,nU,km,comp_apply];tauto
     refine(qn (dA (toNNReal u)).aemeasurable f2).2
      (aH _ fun d=>by
       intro hm;rw[<-ei d];have hm':d∈bB (toNNReal u) ⁻¹' Ap∩{d | ofReal u<exitTime WL WR d}:=n▸hm;have w:WL u d*WR u d≠0:=fun h0=>nk hm'.2 (sa (show ofReal u∈{x:E | ∃v:R,0<=v∧x=ofReal v∧WL v d*WR v d=0} from⟨u,j,rfl,h0⟩))
       exact⟨cN u d,kX (dU u d) (mul_ne_zero_iff.1 w).1.symm,kX (dV u d) (mul_ne_zero_iff.1 w).2.symm⟩)
    have:=jr (μ:=WP) (dA (toNNReal u)).aemeasurable
    rw[hR,h1,<-kQ hj.aemeasurable hI.aestronglyMeasurable,iR (toNNReal u) hh0.le (by rwa[jE u j]),integral_prod _ (jO hI.aestronglyMeasurable (2*i) (aH _ fun q=>by
      dsimp only[a2];rw[js];by_cases hD:q.1∈b
      · rw[jF hD];split_ifs
        · exact(mB _ _).trans (by linarith[a1 (F (q.2.1,(q.2.2,gu q.1))),a1 (bG (gu q.1))])
        · rw[nT];linarith
      · rw[jB hD,nT];linarith))]
    let ab:R×R->R:=fun lr=>if 0<=lr.1+lr.2 then dK f h lr.1 lr.2 else 0;have ga:af ab:=eV o.1.continuous hh0.le
    have h3:(∫p,(∫fg,a2 (p,fg)∂fD h)∂WP.map (bB (toNNReal u)))=∫p,b.indicator (fun p=>ab (bG (gu p))) p∂WP.map (bB (toNNReal u)):=ky (e3.mono fun p hp=>by
      by_cases hm:p∈b
      · obtain⟨hS,hl,hr⟩:=hp hm
        simp only[a2,ab,jF hm,jC hS,jC (show 0<=(bG (gu p)).1+(bG (gu p)).2 by linarith)];exact g8 o hh0.le F hF hJ hS hl hr
      · simp[a2,indicator_of_notMem hm])
    have it:=kQ (μ:=WP) (dA (toNNReal u)).aemeasurable
     (f:=b.indicator fun p=>ab (bG (gu p)))
     ((ga.comp (bn.comp X)).indicator m).aestronglyMeasurable
    rw[h3,it,<-MeasureTheory.integral_const_mul,<-kg (WF.le _ _ ⟨b,m,rfl⟩) fun _ _=>rfl];have d0:(∫x,h⁻¹*b.indicator (fun p=>ab (bG (gu p))) (bB (toNNReal u) x)∂WP)=∫x in bB (toNNReal u) ⁻¹' b,h⁻¹*ab (bG (gu (bB (toNNReal u) x)))∂WP:=by rw[<-ki (WF.le _ _ ⟨b,m,rfl⟩)];exact ky (aH _ fun d=>by by_cases hm:bB (toNNReal u) d∈b<;>simp[mem_preimage,hm])
    rw[d0];refine kg (WF.le _ _ ⟨b,m,rfl⟩) fun d _=> ?_
    rw[<-ei d];dsimp only[ab];have fk:0<=(bG (bU u d)).1+(bG (bU u d)).2:=kB (dU u d) (dV u d);rw[jC fk];rfl
   have cd:Integrable (fun d:WO=>bc+32*i*(WL u d+WR u d+3)) WP:=by have h1:=(gg (bc+96*i) (32*i) (by positivity) (by positivity)).1 u j|>.1;exact h1.congr (aH _ fun d=>by dsimp;ring)
   rw[hasDerivWithinAt_iff_tendsto_slope,show Ioi u \ {u}=Ioi u by ext x;exact⟨fun h=>h.1,fun(h:u<x)=>⟨h,h.ne'⟩⟩]
   have i2:Tendsto (fun h:R=>h⁻¹*(φ (u+h)-φ u)) (𝓝[>] 0) (𝓝 (ψ u)):=by
    have hC:ψ u=∫d in bB (toNNReal u) ⁻¹' b,aU 8 f (WL u d,WR u d)∂WP:=by
     dsimp only[ψ];rw[<-ki bs,<-fs,<-ki (WF.le _ _ ⟨b,m,rfl⟩),n];refine ky (aH _ fun d=> ?_)
     by_cases h1:d∈bB (toNNReal u) ⁻¹' Ap<;>by_cases h2:ofReal u<exitTime WL WR d<;>simp[h1,h2]
    rw[hC];have c2:0<min 1 ((floor u:R)+1-u):=nl ks (by linarith[jM u])
    refine(oZ (F:=fun h d=>h⁻¹*dK f h (WL u d) (WR u d)) (μ:=WP.restrict (bB (toNNReal u) ⁻¹' b))
     (bound:=fun d=>bc+32*i*(WL u d+WR u d+3)) ?_ ?_ cd.integrableOn ?_).congr' ?_
    · filter_upwards[Ioo_mem_nhdsGT c2] with h ⟨hh0,_⟩
      refine(((aI (a:=h⁻¹)).mul ((eV o.1.continuous hh0.le).comp
       (bn.comp (cC u)))).aestronglyMeasurable.restrict).congr
       (aH _ fun d=> ?_)
      have fc:0<=(bG (bU u d)).1+(bG (bU u d)).2:=kB (dU u d) (dV u d);simp only[Pi.mul_apply,comp_apply,jC fc];rfl
    · filter_upwards[Ioo_mem_nhdsGT c2] with h ⟨hh0,k⟩
      refine mS (WF.le _ _ ⟨b,m,rfl⟩) fun d cf=> ?_
      have dl:ofReal u<exitTime WL WR d:=(n▸cf).2;have w:WL u d*WR u d≠0:=fun h0=>nk dl (sa (show ofReal u∈{x:E | ∃v:R,0<=v∧x=ofReal v∧WL v d*WR v d=0} from⟨u,j,rfl,h0⟩));have hl:=kX (dU u d) (mul_ne_zero_iff.1 w).1.symm;have hr:=kX (dV u d) (mul_ne_zero_iff.1 w).2.symm;rw[js,lC,ld (inv_pos.2 hh0)]
      exact(ju (iH o.1 g2 a1 gT mA hh0
       (k.le.trans (kt _ _)) hl hr) (aD hh0.le)).trans_eq (by field_simp[hh0.ne'])
    · refine mS (WF.le _ _ ⟨b,m,rfl⟩) fun d cf=> ?_
      have dl:ofReal u<exitTime WL WR d:=(n▸cf).2;have w:WL u d*WR u d≠0:=fun h0=>nk dl (sa (show ofReal u∈{x:E | ∃v:R,0<=v∧x=ofReal v∧WL v d*WR v d=0} from⟨u,j,rfl,h0⟩))
      exact ir o
       (kX (dU u d) (mul_ne_zero_iff.1 w).1.symm)
       (kX (dV u d) (mul_ne_zero_iff.1 w).2.symm)
    · filter_upwards[Ioo_mem_nhdsGT c2] with h ⟨hh0,k⟩
      exact(hZ hh0 (k.le.trans (kt _ _))
       (by linarith[k.le.trans (j9 1 ((floor u:R)+1-u))])).symm
   have hN:Tendsto (fun v:R=>v-u) (𝓝[>] u) (𝓝[>] 0):=tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
     (((continuous_id.sub aO).continuousAt).tendsto.mono_left n1|>.trans (by simp))
     (lN nS fun v (hv:u<v)=>sub_pos.2 hv)
   exact(i2.comp hN).congr fun v=>by rw[comp_apply,slope_def_field,oV,div_eq_inv_mul]
  have ft:=intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (show(s:R)<=(t:R) from b2)
   cl (fun u l=>fa u ⟨l.1.le,l.2⟩) ej
  rw[m5 (show(s:R)<=(t:R) from b2)] at ft
  have hV:∫u in Ioc (s:R) (t:R),ψ u=∫d in A,((∫u in Icc (0:R) (t:R)∩beforeExit WL WR d,aU 8 f (WL u d,WR u d)) -
     (∫u in Icc (0:R) (s:R)∩beforeExit WL WR d,aU 8 f (WL u d,WR u d)))∂WP:=by
   let H2:R×WO->R:=fun q=>if ofReal q.1<exitTime WL WR q.2 then
     aU 8 f (WL (max 0 (min (t:R) q.1)) q.2,WR (max 0 (min (t:R) q.1)) q.2) else 0
   have hw:af H2:=j4
    (jx (measurable_id.ennreal_ofReal.comp aK)
     (dD.comp aL))
    ((bK 8 o).measurable.comp
     (c4 t))
    aI
   have:ai (volume.restrict (Ioc (s:R) (t:R))):=⟨by rw[kT,Real.volume_Ioc];exact ke⟩
   have:ai (WP.restrict A):=inferInstance
   have hX:Integrable H2 ((volume.restrict (Ioc (s:R) (t:R))).prod (WP.restrict A)):=by
    have hy:Integrable ((fun q:WO×R=>a0+y*(WL (max 0 (min (t:R) q.2)) q.1+WR (max 0 (min (t:R) q.2)) q.1))∘Prod.swap) ((volume.restrict (Icc (s:R) (t:R))).prod WP):=(l8 (μ:=volume.restrict (Icc (s:R) (t:R))) (ν:=WP)).integrable_comp_of_integrable (z (s:R) (t:R) s.2 b2);have mt:=hy.mono_measure (Measure.prod_mono (Measure.restrict_mono (μ:=volume) Ioc_subset_Icc_self ka) (Measure.restrict_le_self (μ:=WP) (s:=A)))
    exact mt.mono' hw.aestronglyMeasurable (aH _ fun q=>by
     rw[js];dsimp only[H2,comp_apply,Prod.swap];split_ifs
     · exact e1 _ q.2
     · rw[nT];have:=dU (max 0 (min (t:R) q.1)) q.2;have:=dV (max 0 (min (t:R) q.1)) q.2;positivity)
   have mp:∫u in Ioc (s:R) (t:R),ψ u=∫u in Ioc (s:R) (t:R),(∫d in A,H2 (u,d)∂WP):=kg mm fun u l=>kg bs fun d _=>by dsimp[H2];rw[j2 l.2,kA (s.2.trans l.1.le)]
   rw[mp,integral_integral_swap hX];refine kg bs fun d _=> ?_
   have b5:ag (beforeExit WL WR d):=(jz aI aJ).inter
     (jx measurable_id.ennreal_ofReal aI)
   have hL:Icc (0:R) (t:R)∩beforeExit WL WR d=(Icc (0:R) (s:R)∩beforeExit WL WR d)∪(Ioc (s:R) (t:R)∩beforeExit WL WR d):=by have f3:Icc (0:R) (s:R)∪Ioc (s:R) (t:R)=Icc (0:R) (t:R):=Icc_union_Ioc_eq_Icc s.2 (show(s:R)<=(t:R) from b2);rw[<-union_inter_distrib_right,f3]
   have ha:Disjoint (Icc (0:R) (s:R)∩beforeExit WL WR d) (Ioc (s:R) (t:R)∩beforeExit WL WR d):=Set.disjoint_left.2 fun u h1 h2=>not_lt.2 h1.1.2 h2.1.1;have b3:=cs t d
   rw[hL,o8 ha (measurableSet_Ioc.inter b5)
     (b3 _ (measurableSet_Icc.inter b5) (inter_subset_left.trans (Icc_subset_Icc_right (show(s:R)<=(t:R) from b2))))
     (b3 _ (measurableSet_Ioc.inter b5) (inter_subset_left.trans fun u l=>⟨s.2.trans l.1.le,l.2⟩)),
    mv,<-ny b5]
   exact kg mm fun u l=>by
    dsimp only[H2,beforeExit];by_cases k:ofReal u<exitTime WL WR d
    · have hm:u∈beforeExit WL WR d:=⟨s.2.trans l.1.le,k⟩
      rw[jC k,j2 l.2,kA (s.2.trans l.1.le)];exact(ss hm (fun v=>aU 8 f (WL v d,WR v d))).symm
    · have hm:u∉beforeExit WL WR d:=fun h=>k h.2
      rw[jD k];exact(rQ hm (fun v=>aU 8 f (WL v d,WR v d))).symm
  have bb:∀r:K,IntegrableOn (fun d=>f (WL (min (exitTime WL WR d) (r:E)).toReal d,WR (min (exitTime WL WR d) (r:E)).toReal d)) A WP:=fun r=>(jO (o.1.continuous.measurable.comp ((dn r).mono (WF.le r) ka)).aestronglyMeasurable i (aH _ fun _=>(js _).trans_le (a1 _))).integrableOn;have hU:IntegrableOn (fun d=>f (WL 0 d,WR 0 d)) A WP:=(jO (o.1.continuous.measurable.comp (bn.comp (cC 0))).aestronglyMeasurable i (aH _ fun _=>(js _).trans_le (a1 _))).integrableOn;have hM:∀r:K,IntegrableOn (fun d=>∫u in Icc (0:R) r∩beforeExit WL WR d,aU 8 f (WL u d,WR u d)) A WP:=fun r=>(((bb r).sub hU).sub (dr r).integrableOn).congr_fun (fun _ _=>by dsimp[stoppedMartingaleProcess];ring) bs
  have hi:(∫d in A,stoppedMartingaleProcess 8 WL WR f t d∂WP)-∫d in A,stoppedMartingaleProcess 8 WL WR f s d∂WP=(φ t-φ s)-∫u in Ioc (s:R) t,ψ u:=by
   rw[<-k8 (dr t).integrableOn (dr s).integrableOn,hV,show(∫d in A,(stoppedMartingaleProcess 8 WL WR f t d-stoppedMartingaleProcess 8 WL WR f s d)∂WP)=∫d in A,((f (WL (min (exitTime WL WR d) (t:E)).toReal d,WR (min (exitTime WL WR d) (t:E)).toReal d) -
      f (WL (min (exitTime WL WR d) (s:E)).toReal d,WR (min (exitTime WL WR d) (s:E)).toReal d)) -
      ((∫u in Icc (0:R) t∩beforeExit WL WR d,aU 8 f (WL u d,WR u d)) -
      ∫u in Icc (0:R) s∩beforeExit WL WR d,aU 8 f (WL u d,WR u d)))∂WP from
     kg bs fun _ _=>by dsimp[stoppedMartingaleProcess];ring,
    k8 (f:=fun d=>f (WL (min (exitTime WL WR d) (t:E)).toReal d,WR (min (exitTime WL WR d) (t:E)).toReal d)-f (WL (min (exitTime WL WR d) (s:E)).toReal d,WR (min (exitTime WL WR d) (s:E)).toReal d)) (g:=fun d=>(∫u in Icc (0:R) t∩beforeExit WL WR d,aU 8 f (WL u d,WR u d))-∫u in Icc (0:R) s∩beforeExit WL WR d,aU 8 f (WL u d,WR u d)) ((bb t).sub (bb s)) ((hM t).sub (hM s)),k8 (bb t) (bb s)];simp[φ]
  linarith[ft,hi]
end N4
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366208.main) := by
 intro hmain
 have h0:=hmain 8 (by norm_num) N4.WO N4.WF N4.WP
  N4.WL N4.WR N4.i6 N4.il
 exact(N1.iu N4.i6
  N4.il N4.dD).ne h0
end
